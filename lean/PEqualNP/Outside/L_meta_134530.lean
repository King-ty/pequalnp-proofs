import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134530
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [12, 11]⟩, ⟨.and, [13, 7]⟩, ⟨.or, [13, 7]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_134530

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134530 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1233704800588844234 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134530.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134530.witness],
    by decide, by decide +kernel⟩
