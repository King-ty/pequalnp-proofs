import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134551
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [12, 2]⟩, ⟨.and, [13, 6]⟩, ⟨.or, [13, 10]⟩, ⟨.not, [14]⟩, ⟨.or, [16, 9]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_134551

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134551 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8964428291019164808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134551.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134551.witness],
    by decide, by decide +kernel⟩
