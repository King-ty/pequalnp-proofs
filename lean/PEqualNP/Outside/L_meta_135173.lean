import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135173
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [0, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [10, 7]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 11]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135173

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135173 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14760829618946248543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135173.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135173.witness],
    by decide, by decide +kernel⟩
