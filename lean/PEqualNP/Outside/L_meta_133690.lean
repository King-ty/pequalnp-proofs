import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133690
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [5, 6]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [11, 9]⟩, ⟨.not, [14]⟩, ⟨.or, [15, 13]⟩], 16⟩

theorem readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  have h : ∀ j : Fin 7, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs, i < 10 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j, hj⟩

end PEqualNP.Outside.L_meta_133690

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133690 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 7 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20561391 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133690.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133690.witness],
    PEqualNP.Outside.L_meta_133690.readsBack, by decide, by decide +kernel⟩
