import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_55856

-- A circuit for the one- and two-point inputs of the stated graph.
private def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 10]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.or, [8, 12]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.not, [14]⟩], 15⟩

end PEqualNP.Outside.L_meta_55856

theorem PEqualNP.Outside.L_meta_55856 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 11 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270582689 : ℕ).testBit (6 * min i.val j.val + max i.val j.val) := by
  refine ⟨PEqualNP.Outside.L_meta_55856.witness, ?_, ?_, ?_⟩
  · intro g hg
    simp only [PEqualNP.Outside.L_meta_55856.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
