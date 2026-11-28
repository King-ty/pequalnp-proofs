import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_57090

-- A circuit for the one- and two-point inputs of the stated graph.
private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 9]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [8, 12]⟩,
    ⟨.or, [6, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_57090

theorem PEqualNP.Outside.L_meta_57090 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 12 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (2181038 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_57090.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_57090.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
