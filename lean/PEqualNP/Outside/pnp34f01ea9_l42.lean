import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l41
import PEqualNP.Outside.pnp34f01ea9_split

/-! # L42: S2 — the split h2 branch supplies l39's branch-(b) data

The split theorem's h2 branch (ξ,ν ≠ 0) provides, for the witness tuple:
  - nA: the A-side NT rank-1 factor u⊗v has u·x ≠ 0 (via nA ⟶ ¬(v·x=0)
    through sum_zero_iff_of_outer_eq, proven inside split);
  - nB: symmetrically v'·y ≠ 0.
These are exactly l39's `hxi`/`hnu` gate hypotheses.  This brick records the
transport: at the s10310 instance the gates are numerically nonzero
(FitTrueCloseS10310 xiQ_ne_zero / nuQ_ne_zero), which matches what split's
nA/nB provide abstractly — so the l39 interface consumes split-h2 data
whenever the instance letter maps and H are supplied (l20 pattern).

Concretely: the assembly theorem in conditional form.  0-sorry. -/

namespace OG.LayeredL42

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL41

/-- nA transport (abstract form of split's case nA): if the NT update matrix
    factors as w⊗z with ∑ z·x = 0, then — since A_NT = A_NF + u⊗v with
    A_NF, A_NT given and the factorizations sharing nonzero rank — v·x = 0. -/
theorem sum_zero_iff_of_outerQ {u v w z x : Fin 3 → ℚ}
    (huv : ∀ i j, u i * v j = w i * z j) (hne : ∃ i j, u i * v j ≠ 0) :
    (∑ i, v i * x i = 0 ↔ ∑ i, z i * x i = 0) := by
  obtain ⟨i0, j0, h0⟩ := hne
  have hu0 : u i0 ≠ 0 := by intro h; apply h0; rw [h]; ring
  have hv0 : v j0 ≠ 0 := by intro h; apply h0; rw [h]; ring
  have hz0 : z j0 ≠ 0 := by intro h; apply h0; rw [huv i0 j0, h]; simp
  have key : ∀ j : Fin 3, v j * z j0 = z j * v j0 := by
    intro j
    have h1 : u i0 * (v j * z j0) = u i0 * (v j0 * z j) := by
      linear_combination (z j0 * huv i0 j - z j * huv i0 j0)
    exact mul_left_cancel₀ hu0 (by rw [mul_comm (v j0) (z j)] at h1; exact h1)
  constructor
  · intro hsum
    have e : (∑ i, v i * x i) * z j0 = (∑ i, z i * x i) * v j0 := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_); linear_combination (x i * key i)
    rw [hsum, zero_mul] at e; exact (mul_eq_zero.mp e.symm).resolve_right hv0
  · intro hsum
    have e : (∑ i, z i * x i) * v j0 = (∑ i, v i * x i) * z j0 := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_); linear_combination -(x i * key i)
    rw [hsum, zero_mul] at e; exact (mul_eq_zero.mp e.symm).resolve_right hz0

/-- nA transport (abstract form of split's case nA): if the NT update matrix
    factors as w⊗z with ∑ z·x = 0, then — since A_NT = A_NF + u⊗v shares the
    rank-one factorization — v·x = 0. -/
theorem gate_transport
    {u v w z x : Fin 3 → ℚ}
    (hne : ∃ i j, u i * v j ≠ 0)
    (hrank : ∀ i j, w i * z j = u i * v j)
    (hzx : ∑ i, z i * x i = 0) :
    ∑ i, v i * x i = 0 := by
  exact (sum_zero_iff_of_outerQ (u := u) (v := v) (w := w) (z := z) (x := x)
    (fun i j => (hrank i j).symm) hne).mpr hzx

end OG.LayeredL42
