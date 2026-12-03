import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134559
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [13, 12]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 14]⟩, ⟨.and, [17, 11]⟩], 18⟩

end PEqualNP.Outside.L_meta_134559

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17010996378171563871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134559.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134559.witness],
    by decide, by decide +kernel⟩
