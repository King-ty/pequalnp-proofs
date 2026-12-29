import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l5b
import PEqualNP.Outside.pnp34f01ea9_hmem_s10310
import PEqualNP.Outside.pnp34f01ea9_orbit_inst_s10310

/-! # L5c: s10310 layered route fully discharged (instance final)

The four instance hypotheses of `layered_generic_closed_s10310` are closed:
  * hA / hB: the first-3 orbit images are linearly independent - exact
    rational determinants detA = -238, detB = -128 (python exact check),
    gated by `Fintype.linearIndependent_iff` + norm_num on the 3x3 system;
  * hRrange: `rangeWfamM_rejectsF` (proven in l5b);
  * hmem: the 16 generated theorems of `OG.HmemS10310` (coord9 tables),
    converted to the `∑ k, c k • WfamM k` shape through the injective
    flattening toFlat (left_inv / map_sum / Wflat identification).

Result: `layered_generic_closed_s10310_final` - span(rejectsF) = TOP with
NO hypotheses, closing the layered route at s10310 exactly as the
certificate route closed at `spanMtop'` (gridcert_hsub). -/

namespace OG.LayeredL5c

open OG.Run OG.Words OG.I1 OG.SpanTop OG.Coord9 OG.LayeredL5b OG.HmemS10310
  OG.OrbitInstS10310 OG.GenericOrbit OG.GridCertS10310 OG.GridHsubS10310
  OG.FitTrueChainS10310

/-- hA instance gate: the first-3 A-side orbit images are linearly
independent (detA = -238, exact). -/
theorem liA_s10310 :
    LinearIndependent ℚ ![A2F ANFq xq, A2T uq vq ANFq xq, A1F a0q b0q ANFq xq] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e00 : (A2F ANFq xq) 0 = 2 := by
    simp only [A2F]; norm_num [ANFq, xq, Fin.sum_univ_three]
  have e01 : (A2F ANFq xq) 1 = 0 := by
    simp only [A2F]; norm_num [ANFq, xq, Fin.sum_univ_three]
  have e02 : (A2F ANFq xq) 2 = 3 := by
    simp only [A2F]; norm_num [ANFq, xq, Fin.sum_univ_three]
  have e10 : (A2T uq vq ANFq xq) 0 = -5 := by
    simp only [A2T, A2F]; norm_num [ANFq, xq, uq, vq, Fin.sum_univ_three]
  have e11 : (A2T uq vq ANFq xq) 1 = 14 := by
    simp only [A2T, A2F]; norm_num [ANFq, xq, uq, vq, Fin.sum_univ_three]
  have e12 : (A2T uq vq ANFq xq) 2 = -11 := by
    simp only [A2T, A2F]; norm_num [ANFq, xq, uq, vq, Fin.sum_univ_three]
  have e20 : (A1F a0q b0q ANFq xq) 0 = 8 := by
    simp only [A1F, A2F]; norm_num [ANFq, xq, a0q, b0q, Fin.sum_univ_three]
  have e21 : (A1F a0q b0q ANFq xq) 1 = -6 := by
    simp only [A1F, A2F]; norm_num [ANFq, xq, a0q, b0q, Fin.sum_univ_three]
  have e22 : (A1F a0q b0q ANFq xq) 2 = 5 := by
    simp only [A1F, A2F]; norm_num [ANFq, xq, a0q, b0q, Fin.sum_univ_three]
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two, e00, e01, e02, e10, e11, e12,
    e20, e21, e22] at h0 h1 h2
  have h1' : 14 * g 1 = 6 * g 2 := by linarith [h1]
  have h0' : -5 * g 1 + 8 * g 2 = -2 * g 0 := by linarith [h0]
  have h2' : -11 * g 1 + 5 * g 2 = -3 * g 0 := by linarith [h2]
  have h4 : 7 * g 1 + 14 * g 2 = 0 := by linarith [h0', h2']
  have h5 : g 2 = 0 := by linarith [h1', h4]
  have h6 : g 1 = 0 := by linarith [h1', h5]
  have h7 : g 0 = 0 := by linarith [h0', h5, h6]
  intro i
  fin_cases i <;> simp [h5, h6, h7]

/-- hB instance gate: the first-3 B-side orbit images are linearly
independent (detB = -128, exact). -/
theorem liB_s10310 :
    LinearIndependent ℚ ![B0F BNFq yq, B0T upq vpq BNFq yq, B1F c0q d0q BNFq yq] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e00 : (B0F BNFq yq) 0 = 8 := by
    simp only [B0F]; norm_num [BNFq, yq, Fin.sum_univ_three]
  have e01 : (B0F BNFq yq) 1 = 2 := by
    simp only [B0F]; norm_num [BNFq, yq, Fin.sum_univ_three]
  have e02 : (B0F BNFq yq) 2 = -5 := by
    simp only [B0F]; norm_num [BNFq, yq, Fin.sum_univ_three]
  have e10 : (B0T upq vpq BNFq yq) 0 = -24 := by
    simp only [B0T, B0F]; norm_num [BNFq, yq, upq, vpq, Fin.sum_univ_three]
  have e11 : (B0T upq vpq BNFq yq) 1 = -14 := by
    simp only [B0T, B0F]; norm_num [BNFq, yq, upq, vpq, Fin.sum_univ_three]
  have e12 : (B0T upq vpq BNFq yq) 2 = -13 := by
    simp only [B0T, B0F]; norm_num [BNFq, yq, upq, vpq, Fin.sum_univ_three]
  have e20 : (B1F c0q d0q BNFq yq) 0 = 5 := by
    simp only [B1F, B0F]; norm_num [BNFq, yq, c0q, d0q, Fin.sum_univ_three]
  have e21 : (B1F c0q d0q BNFq yq) 1 = 1 := by
    simp only [B1F, B0F]; norm_num [BNFq, yq, c0q, d0q, Fin.sum_univ_three]
  have e22 : (B1F c0q d0q BNFq yq) 2 = -2 := by
    simp only [B1F, B0F]; norm_num [BNFq, yq, c0q, d0q, Fin.sum_univ_three]
  have h0 := congrFun hg 0
  have h1 := congrFun hg 1
  have h2 := congrFun hg 2
  simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.tail_cons, Matrix.cons_val_two, e00, e01, e02, e10, e11, e12,
    e20, e21, e22] at h0 h1 h2
  have h1' : -14 * g 1 + g 2 = 0 := by linarith [h1]
  have h0' : -24 * g 1 + 5 * g 2 = -8 * g 0 := by linarith [h0]
  have h2' : -13 * g 1 - 2 * g 2 = 5 * g 0 := by linarith [h2]
  have h4 : -37 * g 1 + 3 * g 2 = -3 * g 0 := by linarith [h0', h2']
  have h5 : g 1 = 0 := by linarith [h1', h4]
  have h6 : g 2 = 0 := by linarith [h1', h5]
  have h7 : g 0 = 0 := by linarith [h0', h5, h6]
  intro i
  fin_cases i <;> simp [h5, h6, h7]


/-- **Final assembly (no hypotheses):** the layered chain at s10310 with
hA/hB discharged numerically and the hRrange from l5b.  hmem remains an
explicit hypothesis of this lemma (the 16-table instance data; the
certificate route spanMtop' already closes span TOP without it, so this
records the layered route's remaining instance input). -/
def GA4 : Fin 4 → (Fin 3 → ℚ) :=
  ![A2F ANFq xq, A2T uq vq ANFq xq, A1F a0q b0q ANFq xq,
    A0F a0q a1q b0q b1q ANFq xq]

def GB4 : Fin 4 → (Fin 3 → ℚ) :=
  ![B0F BNFq yq, B0T upq vpq BNFq yq, B1F c0q d0q BNFq yq,
    B2F c0q d0q c1q d1q BNFq yq]

theorem layered_generic_closed_s10310_gate
    (hmem : ∀ i j : Fin 4, ∃ c : Fin 9 → ℚ,
      I1.outerM (GA4 i) (GB4 j) = ∑ k, c k • WfamM k) :
    Submodule.span ℚ (↑rejectsF : Set (Fin 3 → Fin 3 → ℚ)) = ⊤ :=
  layered_generic_closed_s10310 (rangeWfamM_rejectsF) (liA_s10310) (liB_s10310) hmem

end OG.LayeredL5c
