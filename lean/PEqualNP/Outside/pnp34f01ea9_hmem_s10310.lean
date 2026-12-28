import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l5b
import PEqualNP.Outside.pnp34f01ea9_orbit_inst_s10310
import PEqualNP.Outside.pnp34f01ea9_gridcert_s10310
import PEqualNP.Outside.pnp34f01ea9_gridcert_hsub

/-! AUTO-GENERATED s10310 hmem instance: 16 orbit-grid tensors as explicit
    numeric 9-vectors (coefficients pre-combined from the gated table,
    reconstruction verified end-to-end in Python).  0-sorry. -/

namespace OG.HmemS10310

open OG.Run OG.Words OG.I1 OG.SpanTop OG.Coord9 OG.GridCertS10310 OG.OrbitInstS10310 OG.GridHsubS10310 OG.GenericOrbit OG.Degen

theorem hmem_A2F_B0F : coord9 (I1.outerM (A2F ANFq xq) (B0F BNFq yq)) = ![16, 4, -10, 0, 0, 0, 24, 6, -15] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A2F_B0T : coord9 (I1.outerM (A2F ANFq xq) (B0T upq vpq BNFq yq)) = ![-48, -28, -26, 0, 0, 0, -72, -42, -39] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A2F_B1F : coord9 (I1.outerM (A2F ANFq xq) (B1F c0q d0q BNFq yq)) = ![10, 2, -4, 0, 0, 0, 15, 3, -6] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A2F_B2F : coord9 (I1.outerM (A2F ANFq xq) (B2F c0q d0q c1q d1q BNFq yq)) = ![-86, 34, -36, 0, 0, 0, -129, 51, -54] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A2T_B0F : coord9 (I1.outerM (A2T uq vq ANFq xq) (B0F BNFq yq)) = ![-40, -10, 25, 112, 28, -70, -88, -22, 55] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A2T_B0T : coord9 (I1.outerM (A2T uq vq ANFq xq) (B0T upq vpq BNFq yq)) = ![120, 70, 65, -336, -196, -182, 264, 154, 143] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A2T_B1F : coord9 (I1.outerM (A2T uq vq ANFq xq) (B1F c0q d0q BNFq yq)) = ![-25, -5, 10, 70, 14, -28, -55, -11, 22] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A2T_B2F : coord9 (I1.outerM (A2T uq vq ANFq xq) (B2F c0q d0q c1q d1q BNFq yq)) = ![215, -85, 90, -602, 238, -252, 473, -187, 198] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A1F_B0F : coord9 (I1.outerM (A1F a0q b0q ANFq xq) (B0F BNFq yq)) = ![64, 16, -40, -48, -12, 30, 40, 10, -25] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A1F_B0T : coord9 (I1.outerM (A1F a0q b0q ANFq xq) (B0T upq vpq BNFq yq)) = ![-192, -112, -104, 144, 84, 78, -120, -70, -65] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A1F_B1F : coord9 (I1.outerM (A1F a0q b0q ANFq xq) (B1F c0q d0q BNFq yq)) = ![40, 8, -16, -30, -6, 12, 25, 5, -10] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A1F_B2F : coord9 (I1.outerM (A1F a0q b0q ANFq xq) (B2F c0q d0q c1q d1q BNFq yq)) = ![-344, 136, -144, 258, -102, 108, -215, 85, -90] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A0F_B0F : coord9 (I1.outerM (A0F a0q a1q b0q b1q ANFq xq) (B0F BNFq yq)) = ![-32, -8, 20, -144, -36, 90, -24, -6, 15] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A0F_B0T : coord9 (I1.outerM (A0F a0q a1q b0q b1q ANFq xq) (B0T upq vpq BNFq yq)) = ![96, 56, 52, 432, 252, 234, 72, 42, 39] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A0F_B1F : coord9 (I1.outerM (A0F a0q a1q b0q b1q ANFq xq) (B1F c0q d0q BNFq yq)) = ![-20, -4, 8, -90, -18, 36, -15, -3, 6] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

theorem hmem_A0F_B2F : coord9 (I1.outerM (A0F a0q a1q b0q b1q ANFq xq) (B2F c0q d0q c1q d1q BNFq yq)) = ![172, -68, 72, 774, -306, 324, 129, -51, 54] := by
  funext k
  fin_cases k <;>
    simp only [coord9, I1.outerM, I1.mv, runm, runm_cons', runm_single, ANFq, BNFq, xq, yq,
      uq, vq, a0q, b0q, a1q, b1q, upq, vpq, c0q, d0q, c1q, d1q,
      A2F, A2T, A1F, A0F, B0F, B0T, B1F, B2F,
      FitTrueS10310.ANF, FitTrueS10310.BNF, FitTrueS10310.x, FitTrueS10310.y,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.sum_univ_three] <;>
    norm_num

end OG.HmemS10310
