import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134558
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [12, 8]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_134558

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17370930216021528830 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134558.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134558.witness],
    by decide, by decide +kernel⟩
