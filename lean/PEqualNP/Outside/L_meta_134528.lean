import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134528
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.not, [5]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [8, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [11, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_134528

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134528 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9862196950961483005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134528.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134528.witness],
    by decide, by decide +kernel⟩
