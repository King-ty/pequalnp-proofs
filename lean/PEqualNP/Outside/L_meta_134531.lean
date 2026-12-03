import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134531
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [13, 5]⟩, ⟨.or, [14, 11]⟩, ⟨.not, [12]⟩, ⟨.and, [16, 9]⟩, ⟨.or, [17, 15]⟩], 18⟩

end PEqualNP.Outside.L_meta_134531

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134531 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446180874530111937 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134531.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134531.witness],
    by decide, by decide +kernel⟩
