import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135253
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [13, 7]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_135253

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135253 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11854881667339452467 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135253.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135253.witness],
    by decide, by decide +kernel⟩
