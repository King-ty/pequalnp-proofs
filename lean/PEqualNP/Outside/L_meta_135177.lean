import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135177
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [3, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [11, 2]⟩, ⟨.or, [12, 6]⟩, ⟨.or, [12, 8]⟩, ⟨.and, [13, 8]⟩, ⟨.not, [15]⟩, ⟨.or, [16, 10]⟩, ⟨.and, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_135177

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135177 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365756534662330231 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_135177.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135177.witness],
    by decide, by decide +kernel⟩
