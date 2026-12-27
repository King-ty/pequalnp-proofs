import Mathlib
import PEqualNP.Outside.pnp34f01ea9_unified
import PEqualNP.Outside.pnp34f01ea9_gridcert_s10310
import PEqualNP.Outside.pnp34f01ea9_coord9
import PEqualNP.Outside.pnp34f01ea9_fittrue_chain_s10310
import PEqualNP.Outside.pnp34f01ea9_fittrue_close_s10310
import PEqualNP.Outside.pnp34f01ea9_words
set_option maxHeartbeats 2000000

namespace OG.GridHsubS10310

open OG.Run OG.Words OG.I1 OG.SpanTop OG.FitTrueChainS10310 OG.FitTrueCloseS10310
open OG.GridCertS10310 OG.Coord9

def w0 : List L := [(none, false), (none, false)]
def w1 : List L := [(none, false), (none, true)]
def w2 : List L := [(none, false), (some 0, false)]
def w3 : List L := [(none, false), (some 0, true)]
def w4 : List L := [(none, false), (some 1, false)]
def w5 : List L := [(none, false), (some 1, true)]
def w6 : List L := [(none, false), (some 2, false)]
def w7 : List L := [(none, false), (some 2, true)]
def w8 : List L := [(none, true), (none, false)]

def w9list : Fin 9 → List L := ![w0, w1, w2, w3, w4, w5, w6, w7, w8]
@[simp] theorem w9list_0 : w9list 0 = w0 := rfl
@[simp] theorem w9list_1 : w9list 1 = w1 := rfl
@[simp] theorem w9list_2 : w9list 2 = w2 := rfl
@[simp] theorem w9list_3 : w9list 3 = w3 := rfl
@[simp] theorem w9list_4 : w9list 4 = w4 := rfl
@[simp] theorem w9list_5 : w9list 5 = w5 := rfl
@[simp] theorem w9list_6 : w9list 6 = w6 := rfl
@[simp] theorem w9list_7 : w9list 7 = w7 := rfl
@[simp] theorem w9list_8 : w9list 8 = w8 := rfl

def WfamM : Fin 9 → (Fin 3 → Fin 3 → ℚ) :=
  fun k => c2F AmatQ BmatQ vxQ vyQ (w9list k)

def rejectsF : Finset (Fin 3 → Fin 3 → ℚ) := Finset.image WfamM Finset.univ

theorem wmem_0 : NF ∈ w0 := List.mem_cons.mpr (Or.inl rfl)
theorem wmem_1 : NF ∈ w1 := List.mem_cons.mpr (Or.inl rfl)
theorem wmem_2 : NF ∈ w2 := List.mem_cons.mpr (Or.inl rfl)
theorem wmem_3 : NF ∈ w3 := List.mem_cons.mpr (Or.inl rfl)
theorem wmem_4 : NF ∈ w4 := List.mem_cons.mpr (Or.inl rfl)
theorem wmem_5 : NF ∈ w5 := List.mem_cons.mpr (Or.inl rfl)
theorem wmem_6 : NF ∈ w6 := List.mem_cons.mpr (Or.inl rfl)
theorem wmem_7 : NF ∈ w7 := List.mem_cons.mpr (Or.inl rfl)
theorem wmem_8 : NF ∈ w8 := List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))

theorem wrej_0 : ¬ Acc w0 2 := nf_rej_all w0 (wmem_0) 2
theorem wrej_1 : ¬ Acc w1 2 := nf_rej_all w1 (wmem_1) 2
theorem wrej_2 : ¬ Acc w2 2 := nf_rej_all w2 (wmem_2) 2
theorem wrej_3 : ¬ Acc w3 2 := nf_rej_all w3 (wmem_3) 2
theorem wrej_4 : ¬ Acc w4 2 := nf_rej_all w4 (wmem_4) 2
theorem wrej_5 : ¬ Acc w5 2 := nf_rej_all w5 (wmem_5) 2
theorem wrej_6 : ¬ Acc w6 2 := nf_rej_all w6 (wmem_6) 2
theorem wrej_7 : ¬ Acc w7 2 := nf_rej_all w7 (wmem_7) 2
theorem wrej_8 : ¬ Acc w8 2 := nf_rej_all w8 (wmem_8) 2

set_option maxHeartbeats 4000000 in
theorem Wflat_0 : coord9 (WfamM 0) = Wfam 0 := by
  funext k'
  fin_cases k'
  · show c2F AmatQ BmatQ vxQ vyQ w0 0 0 = Wfam 0 0
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_0, AmatQ, BmatQ, vxQ, vyQ, w0, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W0, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w0 0 1 = Wfam 0 1
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_0, AmatQ, BmatQ, vxQ, vyQ, w0, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W0, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w0 0 2 = Wfam 0 2
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_0, AmatQ, BmatQ, vxQ, vyQ, w0, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W0, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w0 1 0 = Wfam 0 3
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_0, AmatQ, BmatQ, vxQ, vyQ, w0, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W0, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w0 1 1 = Wfam 0 4
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_0, AmatQ, BmatQ, vxQ, vyQ, w0, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W0, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w0 1 2 = Wfam 0 5
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_0, AmatQ, BmatQ, vxQ, vyQ, w0, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W0, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w0 2 0 = Wfam 0 6
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_0, AmatQ, BmatQ, vxQ, vyQ, w0, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W0, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w0 2 1 = Wfam 0 7
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_0, AmatQ, BmatQ, vxQ, vyQ, w0, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W0, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w0 2 2 = Wfam 0 8
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_0, AmatQ, BmatQ, vxQ, vyQ, w0, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W0, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
set_option maxHeartbeats 4000000 in
theorem Wflat_1 : coord9 (WfamM 1) = Wfam 1 := by
  funext k'
  fin_cases k'
  · show c2F AmatQ BmatQ vxQ vyQ w1 0 0 = Wfam 1 0
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_1, AmatQ, BmatQ, vxQ, vyQ, w1, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W1, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w1 0 1 = Wfam 1 1
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_1, AmatQ, BmatQ, vxQ, vyQ, w1, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W1, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w1 0 2 = Wfam 1 2
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_1, AmatQ, BmatQ, vxQ, vyQ, w1, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W1, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w1 1 0 = Wfam 1 3
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_1, AmatQ, BmatQ, vxQ, vyQ, w1, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W1, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w1 1 1 = Wfam 1 4
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_1, AmatQ, BmatQ, vxQ, vyQ, w1, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W1, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w1 1 2 = Wfam 1 5
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_1, AmatQ, BmatQ, vxQ, vyQ, w1, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W1, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w1 2 0 = Wfam 1 6
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_1, AmatQ, BmatQ, vxQ, vyQ, w1, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W1, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w1 2 1 = Wfam 1 7
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_1, AmatQ, BmatQ, vxQ, vyQ, w1, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W1, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w1 2 2 = Wfam 1 8
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_1, AmatQ, BmatQ, vxQ, vyQ, w1, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W1, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
set_option maxHeartbeats 4000000 in
theorem Wflat_2 : coord9 (WfamM 2) = Wfam 2 := by
  funext k'
  fin_cases k'
  · show c2F AmatQ BmatQ vxQ vyQ w2 0 0 = Wfam 2 0
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_2, AmatQ, BmatQ, vxQ, vyQ, w2, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W2, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w2 0 1 = Wfam 2 1
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_2, AmatQ, BmatQ, vxQ, vyQ, w2, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W2, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w2 0 2 = Wfam 2 2
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_2, AmatQ, BmatQ, vxQ, vyQ, w2, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W2, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w2 1 0 = Wfam 2 3
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_2, AmatQ, BmatQ, vxQ, vyQ, w2, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W2, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w2 1 1 = Wfam 2 4
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_2, AmatQ, BmatQ, vxQ, vyQ, w2, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W2, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w2 1 2 = Wfam 2 5
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_2, AmatQ, BmatQ, vxQ, vyQ, w2, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W2, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w2 2 0 = Wfam 2 6
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_2, AmatQ, BmatQ, vxQ, vyQ, w2, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W2, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w2 2 1 = Wfam 2 7
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_2, AmatQ, BmatQ, vxQ, vyQ, w2, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W2, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w2 2 2 = Wfam 2 8
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_2, AmatQ, BmatQ, vxQ, vyQ, w2, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W2, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
set_option maxHeartbeats 4000000 in
theorem Wflat_3 : coord9 (WfamM 3) = Wfam 3 := by
  funext k'
  fin_cases k'
  · show c2F AmatQ BmatQ vxQ vyQ w3 0 0 = Wfam 3 0
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_3, AmatQ, BmatQ, vxQ, vyQ, w3, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W3, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w3 0 1 = Wfam 3 1
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_3, AmatQ, BmatQ, vxQ, vyQ, w3, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W3, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w3 0 2 = Wfam 3 2
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_3, AmatQ, BmatQ, vxQ, vyQ, w3, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W3, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w3 1 0 = Wfam 3 3
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_3, AmatQ, BmatQ, vxQ, vyQ, w3, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W3, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w3 1 1 = Wfam 3 4
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_3, AmatQ, BmatQ, vxQ, vyQ, w3, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W3, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w3 1 2 = Wfam 3 5
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_3, AmatQ, BmatQ, vxQ, vyQ, w3, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W3, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w3 2 0 = Wfam 3 6
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_3, AmatQ, BmatQ, vxQ, vyQ, w3, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W3, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w3 2 1 = Wfam 3 7
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_3, AmatQ, BmatQ, vxQ, vyQ, w3, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W3, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w3 2 2 = Wfam 3 8
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_3, AmatQ, BmatQ, vxQ, vyQ, w3, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W3, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
set_option maxHeartbeats 4000000 in
theorem Wflat_4 : coord9 (WfamM 4) = Wfam 4 := by
  funext k'
  fin_cases k'
  · show c2F AmatQ BmatQ vxQ vyQ w4 0 0 = Wfam 4 0
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_4, AmatQ, BmatQ, vxQ, vyQ, w4, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W4, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w4 0 1 = Wfam 4 1
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_4, AmatQ, BmatQ, vxQ, vyQ, w4, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W4, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w4 0 2 = Wfam 4 2
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_4, AmatQ, BmatQ, vxQ, vyQ, w4, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W4, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w4 1 0 = Wfam 4 3
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_4, AmatQ, BmatQ, vxQ, vyQ, w4, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W4, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w4 1 1 = Wfam 4 4
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_4, AmatQ, BmatQ, vxQ, vyQ, w4, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W4, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w4 1 2 = Wfam 4 5
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_4, AmatQ, BmatQ, vxQ, vyQ, w4, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W4, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w4 2 0 = Wfam 4 6
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_4, AmatQ, BmatQ, vxQ, vyQ, w4, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W4, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w4 2 1 = Wfam 4 7
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_4, AmatQ, BmatQ, vxQ, vyQ, w4, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W4, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w4 2 2 = Wfam 4 8
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_4, AmatQ, BmatQ, vxQ, vyQ, w4, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W4, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
set_option maxHeartbeats 4000000 in
theorem Wflat_5 : coord9 (WfamM 5) = Wfam 5 := by
  funext k'
  fin_cases k'
  · show c2F AmatQ BmatQ vxQ vyQ w5 0 0 = Wfam 5 0
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_5, AmatQ, BmatQ, vxQ, vyQ, w5, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W5, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w5 0 1 = Wfam 5 1
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_5, AmatQ, BmatQ, vxQ, vyQ, w5, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W5, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w5 0 2 = Wfam 5 2
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_5, AmatQ, BmatQ, vxQ, vyQ, w5, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W5, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w5 1 0 = Wfam 5 3
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_5, AmatQ, BmatQ, vxQ, vyQ, w5, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W5, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w5 1 1 = Wfam 5 4
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_5, AmatQ, BmatQ, vxQ, vyQ, w5, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W5, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w5 1 2 = Wfam 5 5
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_5, AmatQ, BmatQ, vxQ, vyQ, w5, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W5, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w5 2 0 = Wfam 5 6
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_5, AmatQ, BmatQ, vxQ, vyQ, w5, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W5, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w5 2 1 = Wfam 5 7
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_5, AmatQ, BmatQ, vxQ, vyQ, w5, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W5, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w5 2 2 = Wfam 5 8
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_5, AmatQ, BmatQ, vxQ, vyQ, w5, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W5, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
set_option maxHeartbeats 4000000 in
theorem Wflat_6 : coord9 (WfamM 6) = Wfam 6 := by
  funext k'
  fin_cases k'
  · show c2F AmatQ BmatQ vxQ vyQ w6 0 0 = Wfam 6 0
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_6, AmatQ, BmatQ, vxQ, vyQ, w6, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W6, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w6 0 1 = Wfam 6 1
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_6, AmatQ, BmatQ, vxQ, vyQ, w6, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W6, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w6 0 2 = Wfam 6 2
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_6, AmatQ, BmatQ, vxQ, vyQ, w6, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W6, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w6 1 0 = Wfam 6 3
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_6, AmatQ, BmatQ, vxQ, vyQ, w6, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W6, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w6 1 1 = Wfam 6 4
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_6, AmatQ, BmatQ, vxQ, vyQ, w6, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W6, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w6 1 2 = Wfam 6 5
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_6, AmatQ, BmatQ, vxQ, vyQ, w6, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W6, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w6 2 0 = Wfam 6 6
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_6, AmatQ, BmatQ, vxQ, vyQ, w6, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W6, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w6 2 1 = Wfam 6 7
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_6, AmatQ, BmatQ, vxQ, vyQ, w6, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W6, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w6 2 2 = Wfam 6 8
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_6, AmatQ, BmatQ, vxQ, vyQ, w6, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W6, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
set_option maxHeartbeats 4000000 in
theorem Wflat_7 : coord9 (WfamM 7) = Wfam 7 := by
  funext k'
  fin_cases k'
  · show c2F AmatQ BmatQ vxQ vyQ w7 0 0 = Wfam 7 0
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_7, AmatQ, BmatQ, vxQ, vyQ, w7, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W7, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w7 0 1 = Wfam 7 1
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_7, AmatQ, BmatQ, vxQ, vyQ, w7, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W7, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w7 0 2 = Wfam 7 2
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_7, AmatQ, BmatQ, vxQ, vyQ, w7, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W7, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w7 1 0 = Wfam 7 3
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_7, AmatQ, BmatQ, vxQ, vyQ, w7, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W7, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w7 1 1 = Wfam 7 4
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_7, AmatQ, BmatQ, vxQ, vyQ, w7, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W7, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w7 1 2 = Wfam 7 5
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_7, AmatQ, BmatQ, vxQ, vyQ, w7, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W7, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w7 2 0 = Wfam 7 6
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_7, AmatQ, BmatQ, vxQ, vyQ, w7, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W7, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w7 2 1 = Wfam 7 7
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_7, AmatQ, BmatQ, vxQ, vyQ, w7, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W7, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w7 2 2 = Wfam 7 8
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_7, AmatQ, BmatQ, vxQ, vyQ, w7, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W7, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
set_option maxHeartbeats 4000000 in
theorem Wflat_8 : coord9 (WfamM 8) = Wfam 8 := by
  funext k'
  fin_cases k'
  · show c2F AmatQ BmatQ vxQ vyQ w8 0 0 = Wfam 8 0
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_8, AmatQ, BmatQ, vxQ, vyQ, w8, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W8, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w8 0 1 = Wfam 8 1
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_8, AmatQ, BmatQ, vxQ, vyQ, w8, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W8, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w8 0 2 = Wfam 8 2
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_8, AmatQ, BmatQ, vxQ, vyQ, w8, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W8, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w8 1 0 = Wfam 8 3
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_8, AmatQ, BmatQ, vxQ, vyQ, w8, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W8, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w8 1 1 = Wfam 8 4
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_8, AmatQ, BmatQ, vxQ, vyQ, w8, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W8, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w8 1 2 = Wfam 8 5
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_8, AmatQ, BmatQ, vxQ, vyQ, w8, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W8, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w8 2 0 = Wfam 8 6
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_8, AmatQ, BmatQ, vxQ, vyQ, w8, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W8, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w8 2 1 = Wfam 8 7
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_8, AmatQ, BmatQ, vxQ, vyQ, w8, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W8, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]
  · show c2F AmatQ BmatQ vxQ vyQ w8 2 2 = Wfam 8 8
    norm_num [Fin.sum_univ_three, c2F, runm, runm_cons', runm_single, outerM, mv,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_cons,
      w9list_8, AmatQ, BmatQ, vxQ, vyQ, w8, FitTrueS10310.Amat,
      FitTrueS10310.Bmat, FitTrueS10310.ANF, FitTrueS10310.BNF,
      FitTrueS10310.x, FitTrueS10310.y, W8, Wfam, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Pi.mul_apply, mul_comm,
      FitTrueS10310.u, FitTrueS10310.v, FitTrueS10310.up, FitTrueS10310.vp,
      FitTrueS10310.c0, FitTrueS10310.c1, FitTrueS10310.d0, FitTrueS10310.d1,
      FitTrueS10310.a0, FitTrueS10310.a1, FitTrueS10310.b0, FitTrueS10310.b1,
      FitTrueS10310.h0, FitTrueS10310.h1, FitTrueS10310.g0, FitTrueS10310.g1]

theorem Wflat : ∀ k : Fin 9, coord9 (WfamM k) = Wfam k := by
  intro k
  fin_cases k <;> first | exact Wflat_0 | exact Wflat_1 | exact Wflat_2 | exact Wflat_3 | exact Wflat_4 | exact Wflat_5 | exact Wflat_6 | exact Wflat_7 | exact Wflat_8

theorem spanMtop : Submodule.span ℚ (Set.range WfamM) = ⊤ := by
  have hpt : Set.range Wfam = (coord9E : (Fin 3 → Fin 3 → ℚ) →ₗ[ℚ] (Fin 9 → ℚ)) '' (Set.range WfamM) := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      rw [Set.mem_image]
      refine ⟨WfamM k, Set.mem_range.mpr ⟨k, rfl⟩, ?_⟩
      exact Wflat k
    · rintro ⟨M, hM, rfl⟩
      obtain ⟨k, rfl⟩ := hM
      exact ⟨k, (Wflat k).symm⟩
  have h2 := Submodule.map_span (coord9E : (Fin 3 → Fin 3 → ℚ) →ₗ[ℚ] (Fin 9 → ℚ)) (Set.range WfamM)
  rw [<- hpt, W_span_top] at h2
  have h5 : Submodule.span ℚ (Set.range WfamM)
      = Submodule.comap (coord9E : (Fin 3 → Fin 3 → ℚ) →ₗ[ℚ] (Fin 9 → ℚ))
        (Submodule.map (coord9E : (Fin 3 → Fin 3 → ℚ) →ₗ[ℚ] (Fin 9 → ℚ)) (Submodule.span ℚ (Set.range WfamM))) :=
    by
    rw [Submodule.comap_map_eq_of_injective coord9E.injective]
  rw [h5, h2]
  exact Submodule.comap_top _

theorem spanMtop' : Submodule.span ℚ ((rejectsF : Set (Fin 3 → Fin 3 → ℚ))) = ⊤ := by
  have hle : Set.range WfamM ⊆ ((rejectsF : Set (Fin 3 → Fin 3 → ℚ))) := by
    rintro x ⟨k, rfl⟩
    show WfamM k ∈ Finset.image WfamM Finset.univ
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have key : Submodule.span ℚ (Set.range WfamM) ≤
      Submodule.span ℚ ((rejectsF : Set (Fin 3 → Fin 3 → ℚ))) := Submodule.span_mono hle
  rw [spanMtop] at key
  exact le_antisymm le_top key

theorem hsub : ∀ r ∈ rejectsF, ∃ w : List L, ¬ Acc w 2 ∧
    r = c2F AmatQ BmatQ vxQ vyQ w := by
  rintro r hr
  simp only [rejectsF, Finset.mem_image] at hr
  obtain ⟨k, hk, rfl⟩ := hr
  fin_cases k
  · exact ⟨w0, wrej_0, rfl⟩
  · exact ⟨w1, wrej_1, rfl⟩
  · exact ⟨w2, wrej_2, rfl⟩
  · exact ⟨w3, wrej_3, rfl⟩
  · exact ⟨w4, wrej_4, rfl⟩
  · exact ⟨w5, wrej_5, rfl⟩
  · exact ⟨w6, wrej_6, rfl⟩
  · exact ⟨w7, wrej_7, rfl⟩
  · exact ⟨w8, wrej_8, rfl⟩

theorem grid_generic_closed (P Qv : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm AmatQ vxQ w i)
        * (∑ j, Qv 2 k j * runm BmatQ vyQ w.reverse j)) ≠ 0 ↔ Acc w 2) : False :=
  OG.Unified.generic_branch_unified AmatQ BmatQ vxQ vyQ P Qv H uQ vQ upQ vpQ
    AmatQ_NT rejectsF hsub spanMtop'

end OG.GridHsubS10310
