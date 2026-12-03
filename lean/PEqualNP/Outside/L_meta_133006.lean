import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133006
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [12, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 11]⟩, ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_133006

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17159817321362483951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133006.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133006.witness],
    by decide, by decide +kernel⟩
