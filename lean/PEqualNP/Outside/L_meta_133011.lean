import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133011
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 14]⟩, ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_133011

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133011 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5796966107292239142 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133011.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133011.witness],
    by decide, by decide +kernel⟩
