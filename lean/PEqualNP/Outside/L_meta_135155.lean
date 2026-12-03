import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135155
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 3]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [12]⟩, ⟨.and, [11, 8]⟩, ⟨.and, [11, 5]⟩, ⟨.or, [15, 4]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135155

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6867051035788577288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135155.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135155.witness],
    by decide, by decide +kernel⟩
