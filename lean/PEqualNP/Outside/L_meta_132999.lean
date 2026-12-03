import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132999
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [7, 0]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [14, 12]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 13]⟩], 17⟩

end PEqualNP.Outside.L_meta_132999

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132999 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480194018440196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132999.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_132999.witness],
    by decide, by decide +kernel⟩
