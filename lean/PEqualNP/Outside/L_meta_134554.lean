import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134554
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [12, 0]⟩, ⟨.and, [13, 7]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [15, 9]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_134554

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134554 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17053161463975881643 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134554.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134554.witness],
    by decide, by decide +kernel⟩
