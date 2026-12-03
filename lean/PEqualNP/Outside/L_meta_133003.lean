import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133003
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [11, 7]⟩, ⟨.not, [13]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_133003

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133003 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18444764336308123511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133003.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133003.witness],
    by decide, by decide +kernel⟩
