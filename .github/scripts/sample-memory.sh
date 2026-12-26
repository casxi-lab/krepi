#!/bin/bash
# Samples the memory of a job of the gate for a measurement. Not for main.
#
#   sample-memory.sh watch CONTAINER FILE   appends one line a second to FILE until FILE.stop exists
#   sample-memory.sh report FILE            stops the watch and prints the extremes with their times
#
# A line has the memory of the host, of /proc/meminfo, and of the cgroup of the
# container, of memory.stat, memory.current and memory.events, in bytes, and
# the kills of the host for want of memory since the start of the watch; `-` is
# no reading. `fixed` is what cannot be reclaimed: anon, shmem and the kernel
# memory less its reclaimable slab. `file` holds shmem too.
set -u
ROOT=${SAMPLE_ROOT-} # another root, for a test
HEAD="seconds available swap_free current fixed anon shmem file file_mapped kernel slab_reclaimable oom oom_kill host_oom_kill"

# value FILE KEY: the number after KEY, with or without a colon, or `-`.
value() {
  local key number rest
  while read -r key number rest; do
    if [ "${key%:}" = "$2" ]; then echo "$number"; return; fi
  done 2> /dev/null < "$ROOT$1"
  echo -
}

group_of() {
  local id pid path line
  read -r id pid < <(docker inspect --format '{{.Id}} {{.State.Pid}}' "$1" 2> /dev/null) || return 1
  [ -n "${pid-}" ] || return 1
  line=$(grep '^0::/' "$ROOT/proc/$pid/cgroup" 2> /dev/null)
  for path in "/sys/fs/cgroup/system.slice/docker-$id.scope" "/sys/fs/cgroup/docker/$id" "/sys/fs/cgroup${line#0::}"; do
    if [ -e "$ROOT$path/memory.stat" ]; then echo "$path"; return; fi
  done
  return 1
}

watch() {
  local name=$1 out=$2 group="" kills available swap current fixed key number rest
  local anon shmem file mapped kernel slab oom killed host
  kills=$(value /proc/vmstat oom_kill); [ "$kills" != - ] || kills=0
  SECONDS=0
  echo "$HEAD" | tr ' ' '\t' > "$out"
  while [ ! -e "$out.stop" ]; do
    if [ -z "$group" ] || [ ! -e "$ROOT$group/memory.stat" ]; then group=$(group_of "$name") || group=""; fi
    available=- swap=- current=- fixed=- anon=- shmem=- file=- mapped=- kernel=- slab=- oom=- killed=-
    while read -r key number rest; do
      case $key in
        MemAvailable:) available=$((number * 1024)) ;;
        SwapFree:) swap=$((number * 1024)) ;;
      esac
    done < "$ROOT/proc/meminfo"
    if [ -n "$group" ]; then
      while read -r key number; do
        case $key in
          anon) anon=$number ;;
          shmem) shmem=$number ;;
          file) file=$number ;;
          file_mapped) mapped=$number ;;
          kernel) kernel=$number ;;
          slab_reclaimable) slab=$number ;;
        esac
      done 2> /dev/null < "$ROOT$group/memory.stat"
      read -r current 2> /dev/null < "$ROOT$group/memory.current" || current=-
      while read -r key number; do
        case $key in
          oom) oom=$number ;;
          oom_kill) killed=$number ;;
        esac
      done 2> /dev/null < "$ROOT$group/memory.events"
      case "$anon $shmem $kernel $slab" in
        *-*) ;;
        *) fixed=$((anon + shmem + kernel - slab)) ;;
      esac
    fi
    host=$(value /proc/vmstat oom_kill); [ "$host" = - ] || host=$((host - kills))
    printf '%s\t' "$SECONDS" "$available" "$swap" "$current" "$fixed" "$anon" "$shmem" "$file" "$mapped" "$kernel" "$slab" "$oom" "$killed" >> "$out"
    printf '%s\n' "$host" >> "$out"
    sleep 1
  done
}

report() {
  local out=$1 rows=0 inside=0 gap=0 last="" spec key pick index best line row
  touch "$out.stop"
  sleep 3
  while read -r -a row; do
    [ "${#row[@]}" = 14 ] && [ "${row[0]}" != seconds ] || continue
    rows=$((rows + 1))
    [ "${row[4]}" = - ] || inside=$((inside + 1))
    if [ -n "$last" ] && [ $((row[0] - last)) -gt "$gap" ]; then gap=$((row[0] - last)); fi
    last=${row[0]}
  done < "$out"
  echo "memory samples: $rows, $inside with the container, longest gap $gap s"
  for spec in available:min:1 swap_free:min:2 current:max:3 fixed:max:4 anon:max:5 shmem:max:6 file:max:7 file_mapped:max:8 kernel:max:9 oom:max:11 oom_kill:max:12 host_oom_kill:max:13; do
    IFS=: read -r key pick index <<< "$spec"
    best="" line=""
    while read -r -a row; do
      [ "${#row[@]}" = 14 ] && [ "${row[0]}" != seconds ] && [ "${row[index]}" != - ] || continue
      [ "$key" = host_oom_kill ] || [ "${row[4]}" != - ] || continue
      if [ -z "$best" ] || { [ "$pick" = min ] && [ "${row[index]}" -lt "$best" ]; } || { [ "$pick" = max ] && [ "${row[index]}" -gt "$best" ]; }; then
        best=${row[index]}
        line="at ${row[0]} s (available ${row[1]}, fixed ${row[4]}, anon ${row[5]}, file ${row[7]}, current ${row[3]})"
      fi
    done < "$out"
    if [ -n "$best" ]; then echo "memory $pick $key: $best $line"; else echo "memory $key: no reading"; fi
  done
}

"$@"
