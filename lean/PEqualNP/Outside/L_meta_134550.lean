import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134550
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [12, 7]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [11, 9]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_134550

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134550 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388505979887791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134550.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134550.witness],
    by decide, by decide +kernel⟩
