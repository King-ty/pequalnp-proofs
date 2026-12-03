import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135162
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [5]⟩, ⟨.or, [11, 8]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [14, 9]⟩, ⟨.and, [13, 7]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135162

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135162 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432294953234967179 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135162.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135162.witness],
    by decide, by decide +kernel⟩
