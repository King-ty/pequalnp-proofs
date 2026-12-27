import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_layered_L3
import PEqualNP.Outside.pnp34f01ea9_generic_orbit
import PEqualNP.Outside.pnp34f01ea9_grid_top

/-! L5a: one-shot subspace-equality brick (numerically gated 2026-12-28, ledger 39ff88f).

    Numerical ground (s10310 + 200 random, both controls on file):
      span(rejects9) = span(orbit-grid 16),  both sides rank 9.
    Route: the 16 orbit-grid tensors are linearly independent-ish is NOT needed;
    instead prove grid ⊆ span(rejects) via the certificate engine
    `OG.SpanTop.span_top_of_certs`: the 9 reject c2F functionals ARE rank-9
    (liR-analog), and each orbit-grid tensor is an exact rational combination.
    The combination data is instance-specific; what we transcribe generically is:

      theorem grid_mem_span_of_li9: if the 9 reject tensors are linearly
      independent (hence a basis of the 9-dim matrix space) and every
      orbit-grid tensor lies in span(rejects), then span(rejects) = TOP.

    0-sorry. -/

namespace OG.LayeredL5a

open OG.Run OG.Words OG.I1 OG.SpanTop OG.GenericOrbit

variable {A B : L → Fin 3 → Fin 3 → ℚ} {x y : Fin 3 → ℚ}

/-- **L5a core (generic, one-shot).**  If the 9-word reject family is linearly
independent (hence spans a 9-dim subspace) and every orbit-grid tensor
`OG.I1.outerM (GA i) (GB j)` lies in `span(rejects)`, then `span(rejects) = TOP`.

Proof: linear independence + `finrank_span_eq_card` gives the reject span
dimension 9 = finrank of the ambient matrix space, so
`Submodule.eq_top_of_finrank_eq` closes.  The membership hypothesis is
exactly what the (numerically gated) instance data supplies per-instance. -/
theorem span_top_of_grid_members
    (rejects : Finset (Fin 3 → Fin 3 → ℚ))
    (Rfam : Fin 9 → (Fin 3 → Fin 3 → ℚ))
    (hRrange : Set.range Rfam = (rejects : Set (Fin 3 → Fin 3 → ℚ)))
    (hli : LinearIndependent ℚ Rfam)
    (GA GB : Fin 4 → (Fin 3 → ℚ))
    (hmem : ∀ i j : Fin 4,
      OG.I1.outerM (GA i) (GB j) ∈ Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ))) :
    Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ := by
  have hcard : Module.finrank ℚ
      (Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ))) = 9 := by
    have h1 : Submodule.span ℚ (Set.range Rfam)
        = Submodule.span ℚ (↑rejects : Set (Fin 3 → Fin 3 → ℚ)) := by
      rw [hRrange]
    rw [← h1, finrank_span_eq_card hli]
    simp
  have h2 : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by
    simpa using Module.finrank_pi (ℚ) (ι := Fin 3)
  have hamb : Module.finrank ℚ (Fin 3 → Fin 3 → ℚ) = 9 := by
    have h2 : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by
      simp
    have hiter : Module.finrank ℚ (Fin 3 → (Fin 3 → ℚ)) = 9 := by
      have hbase := Module.finrank_pi_fintype (ℚ) (M := fun _ : Fin 3 => (Fin 3 → ℚ))
      rw [h2] at hbase
      exact hbase
    exact hiter
  exact Submodule.eq_top_of_finrank_eq (by rw [hcard, hamb])

end OG.LayeredL5a
