import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133000
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 7]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [11, 8]⟩, ⟨.not, [14]⟩, ⟨.or, [13, 12]⟩, ⟨.and, [16, 15]⟩], 17⟩

end PEqualNP.Outside.L_meta_133000

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133000 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4611451308128087948 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133000.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133000.witness],
    by decide, by decide +kernel⟩
