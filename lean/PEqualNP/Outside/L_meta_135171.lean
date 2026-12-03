import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135171
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 2]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [13, 11]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135171

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135171 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085132261949242056 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135171.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135171.witness],
    by decide, by decide +kernel⟩
