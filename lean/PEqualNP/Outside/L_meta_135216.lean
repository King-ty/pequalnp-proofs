import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135216
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [11, 10]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [13, 8]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [12, 7]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135216

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422799493848051213 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135216.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135216.witness],
    by decide, by decide +kernel⟩
