import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133650
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [4, 7]⟩, ⟨.or, [1, 2]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [11, 6]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [14, 10]⟩, ⟨.and, [15, 12]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [18, 13]⟩, ⟨.or, [19, 17]⟩], 20⟩

theorem readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  have h : ∀ j : Fin 11, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs, i < 10 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j, hj⟩

end PEqualNP.Outside.L_meta_133650

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133650 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20493735 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133650.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133650.witness],
    PEqualNP.Outside.L_meta_133650.readsBack, by decide, by decide +kernel⟩
