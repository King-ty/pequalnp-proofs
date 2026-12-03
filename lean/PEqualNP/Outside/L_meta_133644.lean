import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133644
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [3, 6]⟩, ⟨.or, [2, 9]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 5]⟩, ⟨.or, [11, 4]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 10]⟩, ⟨.or, [17, 14]⟩], 18⟩

end PEqualNP.Outside.L_meta_133644

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133644 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18322531 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133644.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133644.witness],
    by decide +kernel, by decide, by decide +kernel⟩
