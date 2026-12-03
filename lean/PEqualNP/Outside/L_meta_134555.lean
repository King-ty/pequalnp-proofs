import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134555
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [9, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [11, 7]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [13, 12]⟩, ⟨.or, [14, 8]⟩, ⟨.or, [12, 10]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_134555

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134555 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408744584490778794 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134555.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134555.witness],
    by decide, by decide +kernel⟩
