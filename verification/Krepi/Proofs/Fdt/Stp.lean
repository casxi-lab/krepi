module

public import Krepi.SpecTests.Fdt.Stp
import Mathlib.Util.CountHeartbeats
import Krepi.Proofs.Fdt.StpLemmas
import Krepi.Proofs.Fdt.StpParse
import Krepi.Proofs.Fdt.StpMemory
import Krepi.Proofs.Fdt.StpPi5

/-!
# Device tree: proofs of the specification tests

One theorem for each specification test of `Krepi.SpecTests.Fdt`, whose
type is exactly that test: for each requirement of the component, FDT-R01 to
FDT-R10, the input that the specification accepts with its result and the
input that it rejects with its error.

Every theorem here is proved, and `verification/statements.json` registers
each as `proved`. The tests are decided by the kernel on their concrete
inputs. The tests that parse a tree that `Builder` finishes without
overwrites rewrite the parse into the walk of its structure block first
(`parse_fast` of `Krepi.Proofs.Fdt.StpLemmas`), so that no decision copies a
whole tree; the small trees of FDT-R01 are decided on their bytes. The tests
of FDT-R01 to FDT-R06 and FDT-R10 are proved in `Krepi.Proofs.Fdt.StpParse`,
`Krepi.Proofs.Fdt.StpMemory` and `Krepi.Proofs.Fdt.StpPi5`, which keeps each
module quick to build, and restated here; those of FDT-R07 to FDT-R09 are
proved here. Mathlib is imported so that the gate counts the heartbeats of
each theorem.
-/

namespace Krepi.Proofs.Fdt.Stp

open Krepi.SpecTests.Fdt

attribute [local instance] decEqExcept

/-! ## FDT-R01 -/

/-- Proves `ParseAcceptsNameAtLimit`. Feature: `krepi.platform.device-tree`. -/
public theorem parseAcceptsNameAtLimit : ParseAcceptsNameAtLimit :=
  StpParse.parseAcceptsNameAtLimit

/-- Proves `ParseRejectsNameAboveLimit`. Feature: `krepi.platform.device-tree`. -/
public theorem parseRejectsNameAboveLimit : ParseRejectsNameAboveLimit :=
  StpParse.parseRejectsNameAboveLimit

/-! ## FDT-R02 -/

/-- Proves `EntriesReturnOnChangedByte`. Feature: `krepi.platform.device-tree`. -/
public theorem entriesReturnOnChangedByte : EntriesReturnOnChangedByte :=
  StpParse.entriesReturnOnChangedByte

/-- Proves `ParseRejectsPrefix`. Feature: `krepi.platform.device-tree`. -/
public theorem parseRejectsPrefix : ParseRejectsPrefix :=
  StpParse.parseRejectsPrefix

/-! ## FDT-R03 -/

/-- Proves `DiscoveryAcceptsMaxRamRanges`. Feature: `krepi.platform.device-tree`. -/
public theorem discoveryAcceptsMaxRamRanges : DiscoveryAcceptsMaxRamRanges :=
  StpMemory.discoveryAcceptsMaxRamRanges

/-- Proves `DiscoveryRejectsExcessRamRanges`. Feature: `krepi.platform.device-tree`. -/
public theorem discoveryRejectsExcessRamRanges : DiscoveryRejectsExcessRamRanges :=
  StpMemory.discoveryRejectsExcessRamRanges

/-! ## FDT-R04 -/

/-- Proves `DiscoveryRecordsDynamicReservations`. Feature: `krepi.platform.device-tree`. -/
public theorem discoveryRecordsDynamicReservations : DiscoveryRecordsDynamicReservations :=
  StpMemory.discoveryRecordsDynamicReservations

/-- Proves `DiscoveryRejectsEmptyStaticReservation`. Feature: `krepi.platform.device-tree`. -/
public theorem discoveryRejectsEmptyStaticReservation : DiscoveryRejectsEmptyStaticReservation :=
  StpMemory.discoveryRejectsEmptyStaticReservation

/-! ## FDT-R05 -/

/-- Proves `Pi5AcceptsTreeAtLimit`. Feature: `krepi.platform.device-tree`. -/
public theorem pi5AcceptsTreeAtLimit : Pi5AcceptsTreeAtLimit :=
  StpPi5.pi5AcceptsTreeAtLimit

/-- Proves `Pi5RejectsTreeAboveLimit`. Feature: `krepi.platform.device-tree`. -/
public theorem pi5RejectsTreeAboveLimit : Pi5RejectsTreeAboveLimit :=
  StpPi5.pi5RejectsTreeAboveLimit

/-! ## FDT-R06 -/

/-- Proves `Pi5ModelsBuildBootMemoryMaps`. Feature: `krepi.platform.device-tree`. -/
public theorem pi5ModelsBuildBootMemoryMaps : Pi5ModelsBuildBootMemoryMaps :=
  StpPi5.pi5ModelsBuildBootMemoryMaps

/-- Proves `BootMemoryMapRejectsRamAboveCapacity`. Feature: `krepi.platform.device-tree`. -/
public theorem bootMemoryMapRejectsRamAboveCapacity : BootMemoryMapRejectsRamAboveCapacity :=
  StpPi5.bootMemoryMapRejectsRamAboveCapacity

/-! ## FDT-R07 -/

/-- Proves `AllRamAcceptsMaxBootStorage`. Feature: `krepi.platform.device-tree`. -/
public theorem allRamAcceptsMaxBootStorage : AllRamAcceptsMaxBootStorage := by
  unfold AllRamAcceptsMaxBootStorage; decide +kernel

/-- Proves `AllRamRejectsExcessBootStorage`. Feature: `krepi.platform.device-tree`. -/
public theorem allRamRejectsExcessBootStorage : AllRamRejectsExcessBootStorage := by
  unfold AllRamRejectsExcessBootStorage; decide +kernel

/-! ## FDT-R08 -/

/-- Proves `CpusAcceptsQemuPair`. Feature: `krepi.platform.device-tree`. -/
public theorem cpusAcceptsQemuPair : CpusAcceptsQemuPair := by
  unfold CpusAcceptsQemuPair cpusTree; rw [parse_fast0]; decide +kernel

/-- Proves `CpusRejectsRepeatedId`. Feature: `krepi.platform.device-tree`. -/
public theorem cpusRejectsRepeatedId : CpusRejectsRepeatedId := by
  unfold CpusRejectsRepeatedId cpusTree; rw [parse_fast0]; decide +kernel

/-! ## FDT-R09 -/

/-- Proves `TranslateRegThroughBus`. Feature: `krepi.platform.device-tree`. -/
public theorem translateRegThroughBus : TranslateRegThroughBus := by
  unfold TranslateRegThroughBus onNode busTree; rw [parse_fast0]; decide +kernel

/-- Proves `TranslationRejectsTwoWindows`. Feature: `krepi.platform.device-tree`. -/
public theorem translationRejectsTwoWindows : TranslationRejectsTwoWindows := by
  unfold TranslationRejectsTwoWindows; decide +kernel

/-! ## FDT-R10 -/

/-- Proves `SeedsDoNotReachResults`. Feature: `krepi.platform.device-tree`. -/
public theorem seedsDoNotReachResults : SeedsDoNotReachResults :=
  StpMemory.seedsDoNotReachResults

/-- Proves `ChosenDeviceTypeIsRead`. Feature: `krepi.platform.device-tree`. -/
public theorem chosenDeviceTypeIsRead : ChosenDeviceTypeIsRead :=
  StpMemory.chosenDeviceTypeIsRead

end Krepi.Proofs.Fdt.Stp
