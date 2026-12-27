import Mathlib
import PEqualNP.Outside.pnp34f01ea9_generic_orbit

/-! P2 rank-6 route, kernel brick: if the A-side factor set spans the whole
    vector space and the B-side factor set spans the whole vector space, then
    the outer-product grid {outerM a b} spans the whole matrix space.
    Combined with core6 (each orbit vector lives in the span of its two letter
    functionals), this is the structural engine of the generic span-TOP
    lemma: the nine outer products of the orbit directions are rank-1
    generators with spanning left/right factors.  0-sorry. -/

namespace OG.GridTop

open OG.GenericOrbit

theorem span_image2_outerM_top {SA SB : Set (Fin 3 → ℚ)}
    (hA : Submodule.span ℚ SA = ⊤) (hB : Submodule.span ℚ SB = ⊤) :
    Submodule.span ℚ (Set.image2 outerM SA SB) = ⊤ := by
  refine le_antisymm le_top (fun M _ => ?_)
  have hE : ∀ i j : Fin 3, outerM (Pi.single i (1 : ℚ)) (Pi.single j (1 : ℚ)) ∈
      Submodule.span ℚ (Set.image2 outerM SA SB) := fun i j =>
    outerM_span_grid (by rw [hA]; exact Submodule.mem_top)
      (by rw [hB]; exact Submodule.mem_top)
  have hdec : M = ∑ i, ∑ j, M i j • outerM (Pi.single i (1 : ℚ)) (Pi.single j (1 : ℚ)) := by
    funext i' j'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, outerM, Pi.single_apply,
      mul_ite, mul_zero, mul_one, Finset.sum_ite_eq, Finset.sum_ite_eq']
    simp
  rw [hdec]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (hE i j)

end OG.GridTop

/-- Three-coordinate decomposition engine: if the standard unit vectors lie in
    the span of `S`, then `S` spans the whole space. -/
theorem span3_top {S : Set (Fin 3 → ℚ)}
    (h0 : (![1, 0, 0] : Fin 3 → ℚ) ∈ Submodule.span ℚ S)
    (h1 : (![0, 1, 0] : Fin 3 → ℚ) ∈ Submodule.span ℚ S)
    (h2 : (![0, 0, 1] : Fin 3 → ℚ) ∈ Submodule.span ℚ S) :
    Submodule.span ℚ S = ⊤ := by
  refine le_antisymm le_top (fun M _ => ?_)
  have hdec : M = M 0 • (![1, 0, 0] : Fin 3 → ℚ) + M 1 • (![0, 1, 0] : Fin 3 → ℚ)
      + M 2 • (![0, 0, 1] : Fin 3 → ℚ) := by
    funext j
    fin_cases j <;>
      norm_num [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [hdec]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h0)
    (Submodule.smul_mem _ _ h1)) (Submodule.smul_mem _ _ h2)
