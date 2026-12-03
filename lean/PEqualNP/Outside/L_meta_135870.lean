import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135870
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [1, 4]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 8]⟩], 14⟩
end PEqualNP.Outside.L_meta_135870

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135870 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (18424156276711720068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
  ⟨PEqualNP.Outside.L_meta_135870.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135870.witness],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
       intro j hj
       change j < 9 at hj
       interval_cases j <;> decide,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
