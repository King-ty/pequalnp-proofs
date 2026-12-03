import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_133696
open PEqualNP.CircuitLowerBounds

def witness : Circuit := ⟨[⟨.or, [2, 6]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [11, 10]⟩, ⟨.and, [13, 10]⟩, ⟨.or, [15, 3]⟩, ⟨.or, [16, 12]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [18, 17]⟩, ⟨.or, [14, 12]⟩, ⟨.and, [20, 19]⟩, ⟨.or, [20, 19]⟩, ⟨.not, [22]⟩, ⟨.or, [23, 21]⟩], 24⟩

theorem readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness := by
  have h : ∀ j : Fin 15, ∀ i ∈ (PEqualNP.MetaComplexity.NestedCover.gateAt witness j.val).inputs, i < 10 + j.val := by decide +kernel
  intro j hj
  exact h ⟨j, hj⟩

end PEqualNP.Outside.L_meta_133696

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_133696 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 15 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 21607751 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_133696.witness, by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_133696.witness],
    PEqualNP.Outside.L_meta_133696.readsBack, by decide, by decide +kernel⟩
