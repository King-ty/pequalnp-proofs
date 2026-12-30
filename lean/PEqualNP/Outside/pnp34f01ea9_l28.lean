import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l27

/-! # L28: batch 3 binds (seeds 601-610).  0-sorry. -/

namespace OG.LayeredL28

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL12 OG.LayeredL27

def word927 : Fin 9 → List L :=
  ![ [(none, false)], [(some 0, false)], [(some 1, false)],
     [(none, false), (some 2, false)], [(none, false), (some 2, true)],
     [(none, false), (some 1, false)], [(none, false), (some 1, true)],
     [(none, false), (some 0, false)], [(none, false), (some 0, true)] ]

set_option maxHeartbeats 4000000 in
theorem FwvL_bind_0 : c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 0) = FwvL 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFL, BNFL, uL, vL, a0L, b0L, a1L, b1L, upL, vpL, c0L, d0L, c1L, d1L, xL, yL, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvL]

set_option maxHeartbeats 4000000 in
theorem FwvL_bind_1 : c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 1) = FwvL 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFL, BNFL, uL, vL, a0L, b0L, a1L, b1L, upL, vpL, c0L, d0L, c1L, d1L, xL, yL, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvL]

set_option maxHeartbeats 4000000 in
theorem FwvL_bind_2 : c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 2) = FwvL 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFL, BNFL, uL, vL, a0L, b0L, a1L, b1L, upL, vpL, c0L, d0L, c1L, d1L, xL, yL, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvL]

set_option maxHeartbeats 4000000 in
theorem FwvL_bind_3 : c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 3) = FwvL 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFL, BNFL, uL, vL, a0L, b0L, a1L, b1L, upL, vpL, c0L, d0L, c1L, d1L, xL, yL, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvL]

set_option maxHeartbeats 4000000 in
theorem FwvL_bind_4 : c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 4) = FwvL 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFL, BNFL, uL, vL, a0L, b0L, a1L, b1L, upL, vpL, c0L, d0L, c1L, d1L, xL, yL, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvL]

set_option maxHeartbeats 4000000 in
theorem FwvL_bind_5 : c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 5) = FwvL 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFL, BNFL, uL, vL, a0L, b0L, a1L, b1L, upL, vpL, c0L, d0L, c1L, d1L, xL, yL, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvL]

set_option maxHeartbeats 4000000 in
theorem FwvL_bind_6 : c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 6) = FwvL 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFL, BNFL, uL, vL, a0L, b0L, a1L, b1L, upL, vpL, c0L, d0L, c1L, d1L, xL, yL, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvL]

set_option maxHeartbeats 4000000 in
theorem FwvL_bind_7 : c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 7) = FwvL 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFL, BNFL, uL, vL, a0L, b0L, a1L, b1L, upL, vpL, c0L, d0L, c1L, d1L, xL, yL, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvL]

set_option maxHeartbeats 4000000 in
theorem FwvL_bind_8 : c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 8) = FwvL 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFL, BNFL, uL, vL, a0L, b0L, a1L, b1L, upL, vpL, c0L, d0L, c1L, d1L, xL, yL, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvL]

set_option maxHeartbeats 4000000 in
theorem word9L_bind (k : Fin 9) : c2F (AmatG ANFL uL vL a0L b0L a1L b1L)
    (BmatG BNFL upL vpL c0L d0L c1L d1L) xL yL (word927 k) = FwvL k := by
  fin_cases k
  · exact FwvL_bind_0
  · exact FwvL_bind_1
  · exact FwvL_bind_2
  · exact FwvL_bind_3
  · exact FwvL_bind_4
  · exact FwvL_bind_5
  · exact FwvL_bind_6
  · exact FwvL_bind_7
  · exact FwvL_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvM_bind_0 : c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 0) = FwvM 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFM, BNFM, uM, vM, a0M, b0M, a1M, b1M, upM, vpM, c0M, d0M, c1M, d1M, xM, yM, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvM]

set_option maxHeartbeats 4000000 in
theorem FwvM_bind_1 : c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 1) = FwvM 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFM, BNFM, uM, vM, a0M, b0M, a1M, b1M, upM, vpM, c0M, d0M, c1M, d1M, xM, yM, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvM]

set_option maxHeartbeats 4000000 in
theorem FwvM_bind_2 : c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 2) = FwvM 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFM, BNFM, uM, vM, a0M, b0M, a1M, b1M, upM, vpM, c0M, d0M, c1M, d1M, xM, yM, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvM]

set_option maxHeartbeats 4000000 in
theorem FwvM_bind_3 : c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 3) = FwvM 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFM, BNFM, uM, vM, a0M, b0M, a1M, b1M, upM, vpM, c0M, d0M, c1M, d1M, xM, yM, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvM]

set_option maxHeartbeats 4000000 in
theorem FwvM_bind_4 : c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 4) = FwvM 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFM, BNFM, uM, vM, a0M, b0M, a1M, b1M, upM, vpM, c0M, d0M, c1M, d1M, xM, yM, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvM]

set_option maxHeartbeats 4000000 in
theorem FwvM_bind_5 : c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 5) = FwvM 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFM, BNFM, uM, vM, a0M, b0M, a1M, b1M, upM, vpM, c0M, d0M, c1M, d1M, xM, yM, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvM]

set_option maxHeartbeats 4000000 in
theorem FwvM_bind_6 : c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 6) = FwvM 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFM, BNFM, uM, vM, a0M, b0M, a1M, b1M, upM, vpM, c0M, d0M, c1M, d1M, xM, yM, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvM]

set_option maxHeartbeats 4000000 in
theorem FwvM_bind_7 : c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 7) = FwvM 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFM, BNFM, uM, vM, a0M, b0M, a1M, b1M, upM, vpM, c0M, d0M, c1M, d1M, xM, yM, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvM]

set_option maxHeartbeats 4000000 in
theorem FwvM_bind_8 : c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 8) = FwvM 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFM, BNFM, uM, vM, a0M, b0M, a1M, b1M, upM, vpM, c0M, d0M, c1M, d1M, xM, yM, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvM]

set_option maxHeartbeats 4000000 in
theorem word9M_bind (k : Fin 9) : c2F (AmatG ANFM uM vM a0M b0M a1M b1M)
    (BmatG BNFM upM vpM c0M d0M c1M d1M) xM yM (word927 k) = FwvM k := by
  fin_cases k
  · exact FwvM_bind_0
  · exact FwvM_bind_1
  · exact FwvM_bind_2
  · exact FwvM_bind_3
  · exact FwvM_bind_4
  · exact FwvM_bind_5
  · exact FwvM_bind_6
  · exact FwvM_bind_7
  · exact FwvM_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvN_bind_0 : c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 0) = FwvN 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFN, BNFN, uN, vN, a0N, b0N, a1N, b1N, upN, vpN, c0N, d0N, c1N, d1N, xN, yN, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvN]

set_option maxHeartbeats 4000000 in
theorem FwvN_bind_1 : c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 1) = FwvN 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFN, BNFN, uN, vN, a0N, b0N, a1N, b1N, upN, vpN, c0N, d0N, c1N, d1N, xN, yN, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvN]

set_option maxHeartbeats 4000000 in
theorem FwvN_bind_2 : c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 2) = FwvN 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFN, BNFN, uN, vN, a0N, b0N, a1N, b1N, upN, vpN, c0N, d0N, c1N, d1N, xN, yN, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvN]

set_option maxHeartbeats 4000000 in
theorem FwvN_bind_3 : c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 3) = FwvN 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFN, BNFN, uN, vN, a0N, b0N, a1N, b1N, upN, vpN, c0N, d0N, c1N, d1N, xN, yN, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvN]

set_option maxHeartbeats 4000000 in
theorem FwvN_bind_4 : c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 4) = FwvN 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFN, BNFN, uN, vN, a0N, b0N, a1N, b1N, upN, vpN, c0N, d0N, c1N, d1N, xN, yN, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvN]

set_option maxHeartbeats 4000000 in
theorem FwvN_bind_5 : c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 5) = FwvN 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFN, BNFN, uN, vN, a0N, b0N, a1N, b1N, upN, vpN, c0N, d0N, c1N, d1N, xN, yN, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvN]

set_option maxHeartbeats 4000000 in
theorem FwvN_bind_6 : c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 6) = FwvN 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFN, BNFN, uN, vN, a0N, b0N, a1N, b1N, upN, vpN, c0N, d0N, c1N, d1N, xN, yN, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvN]

set_option maxHeartbeats 4000000 in
theorem FwvN_bind_7 : c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 7) = FwvN 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFN, BNFN, uN, vN, a0N, b0N, a1N, b1N, upN, vpN, c0N, d0N, c1N, d1N, xN, yN, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvN]

set_option maxHeartbeats 4000000 in
theorem FwvN_bind_8 : c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 8) = FwvN 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFN, BNFN, uN, vN, a0N, b0N, a1N, b1N, upN, vpN, c0N, d0N, c1N, d1N, xN, yN, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvN]

set_option maxHeartbeats 4000000 in
theorem word9N_bind (k : Fin 9) : c2F (AmatG ANFN uN vN a0N b0N a1N b1N)
    (BmatG BNFN upN vpN c0N d0N c1N d1N) xN yN (word927 k) = FwvN k := by
  fin_cases k
  · exact FwvN_bind_0
  · exact FwvN_bind_1
  · exact FwvN_bind_2
  · exact FwvN_bind_3
  · exact FwvN_bind_4
  · exact FwvN_bind_5
  · exact FwvN_bind_6
  · exact FwvN_bind_7
  · exact FwvN_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvO_bind_0 : c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 0) = FwvO 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFO, BNFO, uO, vO, a0O, b0O, a1O, b1O, upO, vpO, c0O, d0O, c1O, d1O, xO, yO, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvO]

set_option maxHeartbeats 4000000 in
theorem FwvO_bind_1 : c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 1) = FwvO 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFO, BNFO, uO, vO, a0O, b0O, a1O, b1O, upO, vpO, c0O, d0O, c1O, d1O, xO, yO, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvO]

set_option maxHeartbeats 4000000 in
theorem FwvO_bind_2 : c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 2) = FwvO 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFO, BNFO, uO, vO, a0O, b0O, a1O, b1O, upO, vpO, c0O, d0O, c1O, d1O, xO, yO, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvO]

set_option maxHeartbeats 4000000 in
theorem FwvO_bind_3 : c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 3) = FwvO 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFO, BNFO, uO, vO, a0O, b0O, a1O, b1O, upO, vpO, c0O, d0O, c1O, d1O, xO, yO, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvO]

set_option maxHeartbeats 4000000 in
theorem FwvO_bind_4 : c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 4) = FwvO 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFO, BNFO, uO, vO, a0O, b0O, a1O, b1O, upO, vpO, c0O, d0O, c1O, d1O, xO, yO, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvO]

set_option maxHeartbeats 4000000 in
theorem FwvO_bind_5 : c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 5) = FwvO 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFO, BNFO, uO, vO, a0O, b0O, a1O, b1O, upO, vpO, c0O, d0O, c1O, d1O, xO, yO, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvO]

set_option maxHeartbeats 4000000 in
theorem FwvO_bind_6 : c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 6) = FwvO 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFO, BNFO, uO, vO, a0O, b0O, a1O, b1O, upO, vpO, c0O, d0O, c1O, d1O, xO, yO, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvO]

set_option maxHeartbeats 4000000 in
theorem FwvO_bind_7 : c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 7) = FwvO 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFO, BNFO, uO, vO, a0O, b0O, a1O, b1O, upO, vpO, c0O, d0O, c1O, d1O, xO, yO, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvO]

set_option maxHeartbeats 4000000 in
theorem FwvO_bind_8 : c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 8) = FwvO 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFO, BNFO, uO, vO, a0O, b0O, a1O, b1O, upO, vpO, c0O, d0O, c1O, d1O, xO, yO, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvO]

set_option maxHeartbeats 4000000 in
theorem word9O_bind (k : Fin 9) : c2F (AmatG ANFO uO vO a0O b0O a1O b1O)
    (BmatG BNFO upO vpO c0O d0O c1O d1O) xO yO (word927 k) = FwvO k := by
  fin_cases k
  · exact FwvO_bind_0
  · exact FwvO_bind_1
  · exact FwvO_bind_2
  · exact FwvO_bind_3
  · exact FwvO_bind_4
  · exact FwvO_bind_5
  · exact FwvO_bind_6
  · exact FwvO_bind_7
  · exact FwvO_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvP_bind_0 : c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 0) = FwvP 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFP, BNFP, uP, vP, a0P, b0P, a1P, b1P, upP, vpP, c0P, d0P, c1P, d1P, xP, yP, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvP]

set_option maxHeartbeats 4000000 in
theorem FwvP_bind_1 : c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 1) = FwvP 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFP, BNFP, uP, vP, a0P, b0P, a1P, b1P, upP, vpP, c0P, d0P, c1P, d1P, xP, yP, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvP]

set_option maxHeartbeats 4000000 in
theorem FwvP_bind_2 : c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 2) = FwvP 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFP, BNFP, uP, vP, a0P, b0P, a1P, b1P, upP, vpP, c0P, d0P, c1P, d1P, xP, yP, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvP]

set_option maxHeartbeats 4000000 in
theorem FwvP_bind_3 : c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 3) = FwvP 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFP, BNFP, uP, vP, a0P, b0P, a1P, b1P, upP, vpP, c0P, d0P, c1P, d1P, xP, yP, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvP]

set_option maxHeartbeats 4000000 in
theorem FwvP_bind_4 : c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 4) = FwvP 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFP, BNFP, uP, vP, a0P, b0P, a1P, b1P, upP, vpP, c0P, d0P, c1P, d1P, xP, yP, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvP]

set_option maxHeartbeats 4000000 in
theorem FwvP_bind_5 : c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 5) = FwvP 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFP, BNFP, uP, vP, a0P, b0P, a1P, b1P, upP, vpP, c0P, d0P, c1P, d1P, xP, yP, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvP]

set_option maxHeartbeats 4000000 in
theorem FwvP_bind_6 : c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 6) = FwvP 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFP, BNFP, uP, vP, a0P, b0P, a1P, b1P, upP, vpP, c0P, d0P, c1P, d1P, xP, yP, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvP]

set_option maxHeartbeats 4000000 in
theorem FwvP_bind_7 : c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 7) = FwvP 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFP, BNFP, uP, vP, a0P, b0P, a1P, b1P, upP, vpP, c0P, d0P, c1P, d1P, xP, yP, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvP]

set_option maxHeartbeats 4000000 in
theorem FwvP_bind_8 : c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 8) = FwvP 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFP, BNFP, uP, vP, a0P, b0P, a1P, b1P, upP, vpP, c0P, d0P, c1P, d1P, xP, yP, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvP]

set_option maxHeartbeats 4000000 in
theorem word9P_bind (k : Fin 9) : c2F (AmatG ANFP uP vP a0P b0P a1P b1P)
    (BmatG BNFP upP vpP c0P d0P c1P d1P) xP yP (word927 k) = FwvP k := by
  fin_cases k
  · exact FwvP_bind_0
  · exact FwvP_bind_1
  · exact FwvP_bind_2
  · exact FwvP_bind_3
  · exact FwvP_bind_4
  · exact FwvP_bind_5
  · exact FwvP_bind_6
  · exact FwvP_bind_7
  · exact FwvP_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvQ_bind_0 : c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 0) = FwvQ 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFQ, BNFQ, uQ, vQ, a0Q, b0Q, a1Q, b1Q, upQ, vpQ, c0Q, d0Q, c1Q, d1Q, xQ, yQ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvQ]

set_option maxHeartbeats 4000000 in
theorem FwvQ_bind_1 : c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 1) = FwvQ 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFQ, BNFQ, uQ, vQ, a0Q, b0Q, a1Q, b1Q, upQ, vpQ, c0Q, d0Q, c1Q, d1Q, xQ, yQ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvQ]

set_option maxHeartbeats 4000000 in
theorem FwvQ_bind_2 : c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 2) = FwvQ 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFQ, BNFQ, uQ, vQ, a0Q, b0Q, a1Q, b1Q, upQ, vpQ, c0Q, d0Q, c1Q, d1Q, xQ, yQ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvQ]

set_option maxHeartbeats 4000000 in
theorem FwvQ_bind_3 : c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 3) = FwvQ 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFQ, BNFQ, uQ, vQ, a0Q, b0Q, a1Q, b1Q, upQ, vpQ, c0Q, d0Q, c1Q, d1Q, xQ, yQ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvQ]

set_option maxHeartbeats 4000000 in
theorem FwvQ_bind_4 : c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 4) = FwvQ 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFQ, BNFQ, uQ, vQ, a0Q, b0Q, a1Q, b1Q, upQ, vpQ, c0Q, d0Q, c1Q, d1Q, xQ, yQ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvQ]

set_option maxHeartbeats 4000000 in
theorem FwvQ_bind_5 : c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 5) = FwvQ 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFQ, BNFQ, uQ, vQ, a0Q, b0Q, a1Q, b1Q, upQ, vpQ, c0Q, d0Q, c1Q, d1Q, xQ, yQ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvQ]

set_option maxHeartbeats 4000000 in
theorem FwvQ_bind_6 : c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 6) = FwvQ 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFQ, BNFQ, uQ, vQ, a0Q, b0Q, a1Q, b1Q, upQ, vpQ, c0Q, d0Q, c1Q, d1Q, xQ, yQ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvQ]

set_option maxHeartbeats 4000000 in
theorem FwvQ_bind_7 : c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 7) = FwvQ 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFQ, BNFQ, uQ, vQ, a0Q, b0Q, a1Q, b1Q, upQ, vpQ, c0Q, d0Q, c1Q, d1Q, xQ, yQ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvQ]

set_option maxHeartbeats 4000000 in
theorem FwvQ_bind_8 : c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 8) = FwvQ 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFQ, BNFQ, uQ, vQ, a0Q, b0Q, a1Q, b1Q, upQ, vpQ, c0Q, d0Q, c1Q, d1Q, xQ, yQ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvQ]

set_option maxHeartbeats 4000000 in
theorem word9Q_bind (k : Fin 9) : c2F (AmatG ANFQ uQ vQ a0Q b0Q a1Q b1Q)
    (BmatG BNFQ upQ vpQ c0Q d0Q c1Q d1Q) xQ yQ (word927 k) = FwvQ k := by
  fin_cases k
  · exact FwvQ_bind_0
  · exact FwvQ_bind_1
  · exact FwvQ_bind_2
  · exact FwvQ_bind_3
  · exact FwvQ_bind_4
  · exact FwvQ_bind_5
  · exact FwvQ_bind_6
  · exact FwvQ_bind_7
  · exact FwvQ_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvR_bind_0 : c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 0) = FwvR 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFR, BNFR, uR, vR, a0R, b0R, a1R, b1R, upR, vpR, c0R, d0R, c1R, d1R, xR, yR, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvR]

set_option maxHeartbeats 4000000 in
theorem FwvR_bind_1 : c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 1) = FwvR 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFR, BNFR, uR, vR, a0R, b0R, a1R, b1R, upR, vpR, c0R, d0R, c1R, d1R, xR, yR, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvR]

set_option maxHeartbeats 4000000 in
theorem FwvR_bind_2 : c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 2) = FwvR 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFR, BNFR, uR, vR, a0R, b0R, a1R, b1R, upR, vpR, c0R, d0R, c1R, d1R, xR, yR, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvR]

set_option maxHeartbeats 4000000 in
theorem FwvR_bind_3 : c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 3) = FwvR 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFR, BNFR, uR, vR, a0R, b0R, a1R, b1R, upR, vpR, c0R, d0R, c1R, d1R, xR, yR, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvR]

set_option maxHeartbeats 4000000 in
theorem FwvR_bind_4 : c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 4) = FwvR 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFR, BNFR, uR, vR, a0R, b0R, a1R, b1R, upR, vpR, c0R, d0R, c1R, d1R, xR, yR, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvR]

set_option maxHeartbeats 4000000 in
theorem FwvR_bind_5 : c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 5) = FwvR 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFR, BNFR, uR, vR, a0R, b0R, a1R, b1R, upR, vpR, c0R, d0R, c1R, d1R, xR, yR, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvR]

set_option maxHeartbeats 4000000 in
theorem FwvR_bind_6 : c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 6) = FwvR 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFR, BNFR, uR, vR, a0R, b0R, a1R, b1R, upR, vpR, c0R, d0R, c1R, d1R, xR, yR, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvR]

set_option maxHeartbeats 4000000 in
theorem FwvR_bind_7 : c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 7) = FwvR 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFR, BNFR, uR, vR, a0R, b0R, a1R, b1R, upR, vpR, c0R, d0R, c1R, d1R, xR, yR, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvR]

set_option maxHeartbeats 4000000 in
theorem FwvR_bind_8 : c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 8) = FwvR 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFR, BNFR, uR, vR, a0R, b0R, a1R, b1R, upR, vpR, c0R, d0R, c1R, d1R, xR, yR, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvR]

set_option maxHeartbeats 4000000 in
theorem word9R_bind (k : Fin 9) : c2F (AmatG ANFR uR vR a0R b0R a1R b1R)
    (BmatG BNFR upR vpR c0R d0R c1R d1R) xR yR (word927 k) = FwvR k := by
  fin_cases k
  · exact FwvR_bind_0
  · exact FwvR_bind_1
  · exact FwvR_bind_2
  · exact FwvR_bind_3
  · exact FwvR_bind_4
  · exact FwvR_bind_5
  · exact FwvR_bind_6
  · exact FwvR_bind_7
  · exact FwvR_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvS_bind_0 : c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 0) = FwvS 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFS, BNFS, uS, vS, a0S, b0S, a1S, b1S, upS, vpS, c0S, d0S, c1S, d1S, xS, yS, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvS]

set_option maxHeartbeats 4000000 in
theorem FwvS_bind_1 : c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 1) = FwvS 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFS, BNFS, uS, vS, a0S, b0S, a1S, b1S, upS, vpS, c0S, d0S, c1S, d1S, xS, yS, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvS]

set_option maxHeartbeats 4000000 in
theorem FwvS_bind_2 : c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 2) = FwvS 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFS, BNFS, uS, vS, a0S, b0S, a1S, b1S, upS, vpS, c0S, d0S, c1S, d1S, xS, yS, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvS]

set_option maxHeartbeats 4000000 in
theorem FwvS_bind_3 : c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 3) = FwvS 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFS, BNFS, uS, vS, a0S, b0S, a1S, b1S, upS, vpS, c0S, d0S, c1S, d1S, xS, yS, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvS]

set_option maxHeartbeats 4000000 in
theorem FwvS_bind_4 : c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 4) = FwvS 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFS, BNFS, uS, vS, a0S, b0S, a1S, b1S, upS, vpS, c0S, d0S, c1S, d1S, xS, yS, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvS]

set_option maxHeartbeats 4000000 in
theorem FwvS_bind_5 : c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 5) = FwvS 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFS, BNFS, uS, vS, a0S, b0S, a1S, b1S, upS, vpS, c0S, d0S, c1S, d1S, xS, yS, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvS]

set_option maxHeartbeats 4000000 in
theorem FwvS_bind_6 : c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 6) = FwvS 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFS, BNFS, uS, vS, a0S, b0S, a1S, b1S, upS, vpS, c0S, d0S, c1S, d1S, xS, yS, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvS]

set_option maxHeartbeats 4000000 in
theorem FwvS_bind_7 : c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 7) = FwvS 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFS, BNFS, uS, vS, a0S, b0S, a1S, b1S, upS, vpS, c0S, d0S, c1S, d1S, xS, yS, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvS]

set_option maxHeartbeats 4000000 in
theorem FwvS_bind_8 : c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 8) = FwvS 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFS, BNFS, uS, vS, a0S, b0S, a1S, b1S, upS, vpS, c0S, d0S, c1S, d1S, xS, yS, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvS]

set_option maxHeartbeats 4000000 in
theorem word9S_bind (k : Fin 9) : c2F (AmatG ANFS uS vS a0S b0S a1S b1S)
    (BmatG BNFS upS vpS c0S d0S c1S d1S) xS yS (word927 k) = FwvS k := by
  fin_cases k
  · exact FwvS_bind_0
  · exact FwvS_bind_1
  · exact FwvS_bind_2
  · exact FwvS_bind_3
  · exact FwvS_bind_4
  · exact FwvS_bind_5
  · exact FwvS_bind_6
  · exact FwvS_bind_7
  · exact FwvS_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvT_bind_0 : c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 0) = FwvT 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T, upT, vpT, c0T, d0T, c1T, d1T, xT, yT, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvT]

set_option maxHeartbeats 4000000 in
theorem FwvT_bind_1 : c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 1) = FwvT 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T, upT, vpT, c0T, d0T, c1T, d1T, xT, yT, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvT]

set_option maxHeartbeats 4000000 in
theorem FwvT_bind_2 : c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 2) = FwvT 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T, upT, vpT, c0T, d0T, c1T, d1T, xT, yT, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvT]

set_option maxHeartbeats 4000000 in
theorem FwvT_bind_3 : c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 3) = FwvT 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T, upT, vpT, c0T, d0T, c1T, d1T, xT, yT, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvT]

set_option maxHeartbeats 4000000 in
theorem FwvT_bind_4 : c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 4) = FwvT 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T, upT, vpT, c0T, d0T, c1T, d1T, xT, yT, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvT]

set_option maxHeartbeats 4000000 in
theorem FwvT_bind_5 : c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 5) = FwvT 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T, upT, vpT, c0T, d0T, c1T, d1T, xT, yT, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvT]

set_option maxHeartbeats 4000000 in
theorem FwvT_bind_6 : c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 6) = FwvT 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T, upT, vpT, c0T, d0T, c1T, d1T, xT, yT, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvT]

set_option maxHeartbeats 4000000 in
theorem FwvT_bind_7 : c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 7) = FwvT 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T, upT, vpT, c0T, d0T, c1T, d1T, xT, yT, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvT]

set_option maxHeartbeats 4000000 in
theorem FwvT_bind_8 : c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 8) = FwvT 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFT, BNFT, uT, vT, a0T, b0T, a1T, b1T, upT, vpT, c0T, d0T, c1T, d1T, xT, yT, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvT]

set_option maxHeartbeats 4000000 in
theorem word9T_bind (k : Fin 9) : c2F (AmatG ANFT uT vT a0T b0T a1T b1T)
    (BmatG BNFT upT vpT c0T d0T c1T d1T) xT yT (word927 k) = FwvT k := by
  fin_cases k
  · exact FwvT_bind_0
  · exact FwvT_bind_1
  · exact FwvT_bind_2
  · exact FwvT_bind_3
  · exact FwvT_bind_4
  · exact FwvT_bind_5
  · exact FwvT_bind_6
  · exact FwvT_bind_7
  · exact FwvT_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvU_bind_0 : c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 0) = FwvU 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U, upU, vpU, c0U, d0U, c1U, d1U, xU, yU, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvU]

set_option maxHeartbeats 4000000 in
theorem FwvU_bind_1 : c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 1) = FwvU 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U, upU, vpU, c0U, d0U, c1U, d1U, xU, yU, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvU]

set_option maxHeartbeats 4000000 in
theorem FwvU_bind_2 : c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 2) = FwvU 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U, upU, vpU, c0U, d0U, c1U, d1U, xU, yU, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvU]

set_option maxHeartbeats 4000000 in
theorem FwvU_bind_3 : c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 3) = FwvU 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U, upU, vpU, c0U, d0U, c1U, d1U, xU, yU, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvU]

set_option maxHeartbeats 4000000 in
theorem FwvU_bind_4 : c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 4) = FwvU 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U, upU, vpU, c0U, d0U, c1U, d1U, xU, yU, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvU]

set_option maxHeartbeats 4000000 in
theorem FwvU_bind_5 : c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 5) = FwvU 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U, upU, vpU, c0U, d0U, c1U, d1U, xU, yU, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvU]

set_option maxHeartbeats 4000000 in
theorem FwvU_bind_6 : c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 6) = FwvU 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U, upU, vpU, c0U, d0U, c1U, d1U, xU, yU, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvU]

set_option maxHeartbeats 4000000 in
theorem FwvU_bind_7 : c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 7) = FwvU 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U, upU, vpU, c0U, d0U, c1U, d1U, xU, yU, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvU]

set_option maxHeartbeats 4000000 in
theorem FwvU_bind_8 : c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 8) = FwvU 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word927, AmatG, BmatG, ANFU, BNFU, uU, vU, a0U, b0U, a1U, b1U, upU, vpU, c0U, d0U, c1U, d1U, xU, yU, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvU]

set_option maxHeartbeats 4000000 in
theorem word9U_bind (k : Fin 9) : c2F (AmatG ANFU uU vU a0U b0U a1U b1U)
    (BmatG BNFU upU vpU c0U d0U c1U d1U) xU yU (word927 k) = FwvU k := by
  fin_cases k
  · exact FwvU_bind_0
  · exact FwvU_bind_1
  · exact FwvU_bind_2
  · exact FwvU_bind_3
  · exact FwvU_bind_4
  · exact FwvU_bind_5
  · exact FwvU_bind_6
  · exact FwvU_bind_7
  · exact FwvU_bind_8

end OG.LayeredL28
