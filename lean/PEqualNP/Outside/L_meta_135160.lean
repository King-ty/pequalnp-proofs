import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135160
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [12, 10]⟩, ⟨.and, [13, 11]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 6]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135160

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135160 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398423823313075452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135160.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135160.witness],
    by decide, by decide +kernel⟩
