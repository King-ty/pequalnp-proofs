import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133007
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 8]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [12, 6]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_133007

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133007 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15420064760262054128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133007.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133007.witness],
    by decide, by decide +kernel⟩
