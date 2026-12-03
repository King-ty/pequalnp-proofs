import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134534
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [10, 2]⟩, ⟨.and, [12, 0]⟩, ⟨.or, [13, 8]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [15, 11]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_134534

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134534 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149687373546063109 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134534.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134534.witness],
    by decide, by decide +kernel⟩
