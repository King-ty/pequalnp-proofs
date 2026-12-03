import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134532
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 4]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [14, 10]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [17, 11]⟩], 18⟩

end PEqualNP.Outside.L_meta_134532

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134532 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17725980121083203328 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134532.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134532.witness],
    by decide, by decide +kernel⟩
