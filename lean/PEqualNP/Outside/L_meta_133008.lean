import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133008
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 1]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [12, 1]⟩, ⟨.or, [13, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 8]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_133008

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133008 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13883471389436609283 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133008.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133008.witness],
    by decide, by decide +kernel⟩
