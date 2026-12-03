import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134535
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 5]⟩, ⟨.and, [13, 3]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [14, 4]⟩, ⟨.or, [15, 1]⟩, ⟨.and, [17, 16]⟩], 18⟩

end PEqualNP.Outside.L_meta_134535

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17072279775921118464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134535.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134535.witness],
    by decide, by decide +kernel⟩
