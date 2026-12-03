import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133009
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [11, 5]⟩, ⟨.not, [13]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_133009

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133009 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442505387764991172 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133009.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133009.witness],
    by decide, by decide +kernel⟩
