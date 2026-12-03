import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133001
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [14, 9]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_133001

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133001 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4551730889536618496 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133001.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133001.witness],
    by decide, by decide +kernel⟩
