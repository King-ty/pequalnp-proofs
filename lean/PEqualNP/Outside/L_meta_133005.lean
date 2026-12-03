import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133005
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [12, 7]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_133005

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133005 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (909824916514187424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133005.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133005.witness],
    by decide, by decide +kernel⟩
