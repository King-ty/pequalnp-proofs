import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134529
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [13, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 8]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_134529

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134529 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8573445192332410368 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134529.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134529.witness],
    by decide, by decide +kernel⟩
