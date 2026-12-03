import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135168
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [11, 3]⟩, ⟨.not, [14]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_135168

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135168 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8357081088899678208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135168.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135168.witness],
    by decide, by decide +kernel⟩
