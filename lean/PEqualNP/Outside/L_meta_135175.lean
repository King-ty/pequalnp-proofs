import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135175
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [13, 8]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 12]⟩, ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135175

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135175 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229498682043048096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135175.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135175.witness],
    by decide, by decide +kernel⟩
