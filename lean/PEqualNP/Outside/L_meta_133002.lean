import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133002
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [0, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [12, 10]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [15, 9]⟩, ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_133002

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133002 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726507241730085 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_133002.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133002.witness],
    by decide, by decide +kernel⟩
