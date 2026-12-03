import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133676
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [12, 6]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [15, 11]⟩, ⟨.or, [14, 11]⟩, ⟨.not, [17]⟩, ⟨.or, [18, 16]⟩], 19⟩

theorem readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  have h : ∀ j : Fin 10, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs, i < 10 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j, hj⟩

end PEqualNP.Outside.L_meta_133676

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133676 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495853 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133676.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133676.witness],
    PEqualNP.Outside.L_meta_133676.readsBack, by decide, by decide +kernel⟩
