import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132997
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [13]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 11]⟩], 17⟩

end PEqualNP.Outside.L_meta_132997

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_132997 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16131837276352105642 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 :=
  ⟨PEqualNP.Outside.L_meta_132997.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_132997.witness],
    by decide, by decide +kernel⟩
