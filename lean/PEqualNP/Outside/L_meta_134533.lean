import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_134533
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 5]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [11, 4]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [13, 10]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [15, 8]⟩, ⟨.not, [16]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_134533

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_134533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18157312738597024725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_134533.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_134533.witness],
    by decide, by decide +kernel⟩
