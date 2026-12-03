import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134556
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [11, 7]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [13, 10]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_134556

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134556 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1081092387192753288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134556.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134556.witness],
    by decide, by decide +kernel⟩
