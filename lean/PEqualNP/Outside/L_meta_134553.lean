import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134553
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [9]⟩, ⟨.and, [11, 7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [4, 5]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 10]⟩, ⟨.or, [16, 13]⟩, ⟨.and, [17, 12]⟩], 18⟩

end PEqualNP.Outside.L_meta_134553

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134553 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1881079677439769338 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134553.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134553.witness],
    by decide, by decide +kernel⟩
