import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_67448

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[⟨.or, [9, 11]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.and, [0, 13]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [15, 2]⟩,
    ⟨.or, [11, 7]⟩,
    ⟨.and, [16, 17]⟩,
    ⟨.or, [14, 18]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.or, [21, 10]⟩,
    ⟨.and, [20, 22]⟩,
    ⟨.or, [19, 23]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [25, 26]⟩,
    ⟨.or, [24, 27]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.and, [4, 29]⟩,
    ⟨.or, [28, 30]⟩], 31⟩

def good (g : Gate) : Bool :=
  (match g.op with
    | .and | .or => true
    | _ => false) && decide (g.inputs.length ≤ 2)

theorem arity : Monotone2 witness := by
  have checked : witness.gates.all good = true := by decide +kernel
  intro g hg
  have h := List.all_eq_true.mp checked g hg
  obtain ⟨op, ins⟩ := g
  cases op <;> simp_all [good, Set.mem_insert_iff, Set.mem_singleton_iff]

theorem earlier : NestedCover.ReadsBack 12 witness := by
  have checked : ∀ j : Fin witness.gates.length,
      (NestedCover.gateAt witness j.val).inputs.all (fun i => decide (i < 12 + j.val)) = true := by
    decide +kernel
  intro j hj i hi
  exact of_decide_eq_true (List.all_eq_true.mp (checked ⟨j, hj⟩) i hi)

end PEqualNP.Outside.L_meta_67448

open PEqualNP.Outside.L_meta_67448 in
theorem PEqualNP.Outside.L_meta_67448 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 24 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 41985763177 (6 * i.val + j.val)) C := by
  refine ⟨witness, arity, earlier, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
