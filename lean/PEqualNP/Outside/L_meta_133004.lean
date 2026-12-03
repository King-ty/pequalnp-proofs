import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133004
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [13, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 14]⟩, ⟨.and, [16, 9]⟩], 17⟩

end PEqualNP.Outside.L_meta_133004

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3710121601440481104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133004.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133004.witness],
    by decide, by decide +kernel⟩
