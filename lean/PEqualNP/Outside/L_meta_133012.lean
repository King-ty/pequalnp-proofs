import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133012
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [4, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [14, 12]⟩, ⟨.not, [13]⟩, ⟨.or, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133012

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133012 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12611767591745484229 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133012.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133012.witness],
    by decide, by decide +kernel⟩
