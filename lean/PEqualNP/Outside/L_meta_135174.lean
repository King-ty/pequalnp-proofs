import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135174
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [11, 0]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [13, 12]⟩, ⟨.and, [14, 9]⟩, ⟨.not, [9]⟩, ⟨.and, [16, 4]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135174

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135174 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12613174812269608840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135174.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135174.witness],
    by decide, by decide +kernel⟩
