import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134557
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [14, 12]⟩, ⟨.and, [13, 1]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_134557

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134557 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689562934477837808 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134557.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134557.witness],
    by decide, by decide +kernel⟩
