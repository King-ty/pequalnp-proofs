import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133678
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 0]⟩, ⟨.or, [12, 9]⟩, ⟨.and, [13, 9]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 14]⟩], 17⟩

end PEqualNP.Outside.L_meta_133678

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133678 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20497889 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133678.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133678.witness],
    by decide +kernel, by decide, by decide +kernel⟩
