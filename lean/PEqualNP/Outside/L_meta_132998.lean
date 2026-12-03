import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132998
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [12, 3]⟩, ⟨.or, [13, 7]⟩, ⟨.or, [14, 4]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_132998

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829730151000261888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132998.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_132998.witness],
    by decide, by decide +kernel⟩
