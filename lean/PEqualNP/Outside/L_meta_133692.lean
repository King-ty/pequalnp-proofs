import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133692
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [11, 6]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [14, 9]⟩, ⟨.or, [15, 13]⟩, ⟨.and, [15, 13]⟩, ⟨.not, [17]⟩, ⟨.and, [18, 16]⟩], 19⟩

end PEqualNP.Outside.L_meta_133692

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133692 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20563437 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133692.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133692.witness],
    by decide +kernel, by decide, by decide +kernel⟩
