import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_135861
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [1, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [10, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [13, 7]⟩], 14⟩
end PEqualNP.Outside.L_meta_135861

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_135861 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (15986877955235643400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x :=
  ⟨PEqualNP.Outside.L_meta_135861.witness,
    by simp [PEqualNP.MetaComplexity.FanInTwo, PEqualNP.Outside.L_meta_135861.witness],
    by unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
       intro j hj
       change j < 9 at hj
       interval_cases j <;> decide,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
