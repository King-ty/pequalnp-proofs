import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133010
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [2, 5]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [12, 10]⟩, ⟨.or, [13, 4]⟩, ⟨.and, [14, 11]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [16, 7]⟩], 17⟩

end PEqualNP.Outside.L_meta_133010

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133010 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229572937395735564 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133010.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133010.witness],
    by decide, by decide +kernel⟩
