import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134552
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 1]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [12, 7]⟩, ⟨.and, [12, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 8]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [17, 13]⟩], 18⟩

end PEqualNP.Outside.L_meta_134552

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134552 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12451344660498483448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134552.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134552.witness],
    by decide, by decide +kernel⟩
