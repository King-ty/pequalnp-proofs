import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l24

/-! # L25: batch binds (seeds 501-508) — word924 table + per-instance binds.  0-sorry. -/

namespace OG.LayeredL25

open OG.Run OG.Words OG.I1 OG.SpanTop OG.LayeredL12 OG.LayeredL24

def word924 : Fin 9 → List L :=
  ![ [(none, false)], [(some 0, false)], [(some 1, false)],
     [(none, false), (some 2, false)], [(none, false), (some 2, true)],
     [(none, false), (some 1, false)], [(none, false), (some 1, true)],
     [(none, false), (some 0, false)], [(none, false), (some 0, true)] ]

set_option maxHeartbeats 4000000 in
theorem FwvD_bind_0 : c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 0) = FwvD 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFD, BNFD, uD, vD, a0D, b0D, a1D, b1D, upD, vpD, c0D, d0D, c1D, d1D, xD, yD, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvD]

set_option maxHeartbeats 4000000 in
theorem FwvD_bind_1 : c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 1) = FwvD 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFD, BNFD, uD, vD, a0D, b0D, a1D, b1D, upD, vpD, c0D, d0D, c1D, d1D, xD, yD, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvD]

set_option maxHeartbeats 4000000 in
theorem FwvD_bind_2 : c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 2) = FwvD 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFD, BNFD, uD, vD, a0D, b0D, a1D, b1D, upD, vpD, c0D, d0D, c1D, d1D, xD, yD, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvD]

set_option maxHeartbeats 4000000 in
theorem FwvD_bind_3 : c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 3) = FwvD 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFD, BNFD, uD, vD, a0D, b0D, a1D, b1D, upD, vpD, c0D, d0D, c1D, d1D, xD, yD, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvD]

set_option maxHeartbeats 4000000 in
theorem FwvD_bind_4 : c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 4) = FwvD 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFD, BNFD, uD, vD, a0D, b0D, a1D, b1D, upD, vpD, c0D, d0D, c1D, d1D, xD, yD, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvD]

set_option maxHeartbeats 4000000 in
theorem FwvD_bind_5 : c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 5) = FwvD 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFD, BNFD, uD, vD, a0D, b0D, a1D, b1D, upD, vpD, c0D, d0D, c1D, d1D, xD, yD, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvD]

set_option maxHeartbeats 4000000 in
theorem FwvD_bind_6 : c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 6) = FwvD 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFD, BNFD, uD, vD, a0D, b0D, a1D, b1D, upD, vpD, c0D, d0D, c1D, d1D, xD, yD, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvD]

set_option maxHeartbeats 4000000 in
theorem FwvD_bind_7 : c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 7) = FwvD 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFD, BNFD, uD, vD, a0D, b0D, a1D, b1D, upD, vpD, c0D, d0D, c1D, d1D, xD, yD, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvD]

set_option maxHeartbeats 4000000 in
theorem FwvD_bind_8 : c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 8) = FwvD 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFD, BNFD, uD, vD, a0D, b0D, a1D, b1D, upD, vpD, c0D, d0D, c1D, d1D, xD, yD, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvD]

set_option maxHeartbeats 4000000 in
theorem word9D_bind (k : Fin 9) : c2F (AmatG ANFD uD vD a0D b0D a1D b1D)
    (BmatG BNFD upD vpD c0D d0D c1D d1D) xD yD (word924 k) = FwvD k := by
  fin_cases k
  · exact FwvD_bind_0
  · exact FwvD_bind_1
  · exact FwvD_bind_2
  · exact FwvD_bind_3
  · exact FwvD_bind_4
  · exact FwvD_bind_5
  · exact FwvD_bind_6
  · exact FwvD_bind_7
  · exact FwvD_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvE_bind_0 : c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 0) = FwvE 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFE, BNFE, uE, vE, a0E, b0E, a1E, b1E, upE, vpE, c0E, d0E, c1E, d1E, xE, yE, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvE]

set_option maxHeartbeats 4000000 in
theorem FwvE_bind_1 : c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 1) = FwvE 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFE, BNFE, uE, vE, a0E, b0E, a1E, b1E, upE, vpE, c0E, d0E, c1E, d1E, xE, yE, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvE]

set_option maxHeartbeats 4000000 in
theorem FwvE_bind_2 : c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 2) = FwvE 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFE, BNFE, uE, vE, a0E, b0E, a1E, b1E, upE, vpE, c0E, d0E, c1E, d1E, xE, yE, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvE]

set_option maxHeartbeats 4000000 in
theorem FwvE_bind_3 : c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 3) = FwvE 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFE, BNFE, uE, vE, a0E, b0E, a1E, b1E, upE, vpE, c0E, d0E, c1E, d1E, xE, yE, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvE]

set_option maxHeartbeats 4000000 in
theorem FwvE_bind_4 : c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 4) = FwvE 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFE, BNFE, uE, vE, a0E, b0E, a1E, b1E, upE, vpE, c0E, d0E, c1E, d1E, xE, yE, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvE]

set_option maxHeartbeats 4000000 in
theorem FwvE_bind_5 : c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 5) = FwvE 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFE, BNFE, uE, vE, a0E, b0E, a1E, b1E, upE, vpE, c0E, d0E, c1E, d1E, xE, yE, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvE]

set_option maxHeartbeats 4000000 in
theorem FwvE_bind_6 : c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 6) = FwvE 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFE, BNFE, uE, vE, a0E, b0E, a1E, b1E, upE, vpE, c0E, d0E, c1E, d1E, xE, yE, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvE]

set_option maxHeartbeats 4000000 in
theorem FwvE_bind_7 : c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 7) = FwvE 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFE, BNFE, uE, vE, a0E, b0E, a1E, b1E, upE, vpE, c0E, d0E, c1E, d1E, xE, yE, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvE]

set_option maxHeartbeats 4000000 in
theorem FwvE_bind_8 : c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 8) = FwvE 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFE, BNFE, uE, vE, a0E, b0E, a1E, b1E, upE, vpE, c0E, d0E, c1E, d1E, xE, yE, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvE]

set_option maxHeartbeats 4000000 in
theorem word9E_bind (k : Fin 9) : c2F (AmatG ANFE uE vE a0E b0E a1E b1E)
    (BmatG BNFE upE vpE c0E d0E c1E d1E) xE yE (word924 k) = FwvE k := by
  fin_cases k
  · exact FwvE_bind_0
  · exact FwvE_bind_1
  · exact FwvE_bind_2
  · exact FwvE_bind_3
  · exact FwvE_bind_4
  · exact FwvE_bind_5
  · exact FwvE_bind_6
  · exact FwvE_bind_7
  · exact FwvE_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvF_bind_0 : c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 0) = FwvF 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFF, BNFF, uF, vF, a0F, b0F, a1F, b1F, upF, vpF, c0F, d0F, c1F, d1F, xF, yF, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvF]

set_option maxHeartbeats 4000000 in
theorem FwvF_bind_1 : c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 1) = FwvF 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFF, BNFF, uF, vF, a0F, b0F, a1F, b1F, upF, vpF, c0F, d0F, c1F, d1F, xF, yF, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvF]

set_option maxHeartbeats 4000000 in
theorem FwvF_bind_2 : c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 2) = FwvF 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFF, BNFF, uF, vF, a0F, b0F, a1F, b1F, upF, vpF, c0F, d0F, c1F, d1F, xF, yF, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvF]

set_option maxHeartbeats 4000000 in
theorem FwvF_bind_3 : c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 3) = FwvF 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFF, BNFF, uF, vF, a0F, b0F, a1F, b1F, upF, vpF, c0F, d0F, c1F, d1F, xF, yF, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvF]

set_option maxHeartbeats 4000000 in
theorem FwvF_bind_4 : c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 4) = FwvF 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFF, BNFF, uF, vF, a0F, b0F, a1F, b1F, upF, vpF, c0F, d0F, c1F, d1F, xF, yF, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvF]

set_option maxHeartbeats 4000000 in
theorem FwvF_bind_5 : c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 5) = FwvF 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFF, BNFF, uF, vF, a0F, b0F, a1F, b1F, upF, vpF, c0F, d0F, c1F, d1F, xF, yF, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvF]

set_option maxHeartbeats 4000000 in
theorem FwvF_bind_6 : c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 6) = FwvF 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFF, BNFF, uF, vF, a0F, b0F, a1F, b1F, upF, vpF, c0F, d0F, c1F, d1F, xF, yF, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvF]

set_option maxHeartbeats 4000000 in
theorem FwvF_bind_7 : c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 7) = FwvF 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFF, BNFF, uF, vF, a0F, b0F, a1F, b1F, upF, vpF, c0F, d0F, c1F, d1F, xF, yF, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvF]

set_option maxHeartbeats 4000000 in
theorem FwvF_bind_8 : c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 8) = FwvF 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFF, BNFF, uF, vF, a0F, b0F, a1F, b1F, upF, vpF, c0F, d0F, c1F, d1F, xF, yF, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvF]

set_option maxHeartbeats 4000000 in
theorem word9F_bind (k : Fin 9) : c2F (AmatG ANFF uF vF a0F b0F a1F b1F)
    (BmatG BNFF upF vpF c0F d0F c1F d1F) xF yF (word924 k) = FwvF k := by
  fin_cases k
  · exact FwvF_bind_0
  · exact FwvF_bind_1
  · exact FwvF_bind_2
  · exact FwvF_bind_3
  · exact FwvF_bind_4
  · exact FwvF_bind_5
  · exact FwvF_bind_6
  · exact FwvF_bind_7
  · exact FwvF_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvG_bind_0 : c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 0) = FwvG 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFG, BNFG, uG, vG, a0G, b0G, a1G, b1G, upG, vpG, c0G, d0G, c1G, d1G, xG, yG, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvG]

set_option maxHeartbeats 4000000 in
theorem FwvG_bind_1 : c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 1) = FwvG 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFG, BNFG, uG, vG, a0G, b0G, a1G, b1G, upG, vpG, c0G, d0G, c1G, d1G, xG, yG, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvG]

set_option maxHeartbeats 4000000 in
theorem FwvG_bind_2 : c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 2) = FwvG 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFG, BNFG, uG, vG, a0G, b0G, a1G, b1G, upG, vpG, c0G, d0G, c1G, d1G, xG, yG, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvG]

set_option maxHeartbeats 4000000 in
theorem FwvG_bind_3 : c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 3) = FwvG 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFG, BNFG, uG, vG, a0G, b0G, a1G, b1G, upG, vpG, c0G, d0G, c1G, d1G, xG, yG, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvG]

set_option maxHeartbeats 4000000 in
theorem FwvG_bind_4 : c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 4) = FwvG 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFG, BNFG, uG, vG, a0G, b0G, a1G, b1G, upG, vpG, c0G, d0G, c1G, d1G, xG, yG, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvG]

set_option maxHeartbeats 4000000 in
theorem FwvG_bind_5 : c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 5) = FwvG 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFG, BNFG, uG, vG, a0G, b0G, a1G, b1G, upG, vpG, c0G, d0G, c1G, d1G, xG, yG, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvG]

set_option maxHeartbeats 4000000 in
theorem FwvG_bind_6 : c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 6) = FwvG 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFG, BNFG, uG, vG, a0G, b0G, a1G, b1G, upG, vpG, c0G, d0G, c1G, d1G, xG, yG, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvG]

set_option maxHeartbeats 4000000 in
theorem FwvG_bind_7 : c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 7) = FwvG 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFG, BNFG, uG, vG, a0G, b0G, a1G, b1G, upG, vpG, c0G, d0G, c1G, d1G, xG, yG, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvG]

set_option maxHeartbeats 4000000 in
theorem FwvG_bind_8 : c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 8) = FwvG 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFG, BNFG, uG, vG, a0G, b0G, a1G, b1G, upG, vpG, c0G, d0G, c1G, d1G, xG, yG, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvG]

set_option maxHeartbeats 4000000 in
theorem word9G_bind (k : Fin 9) : c2F (AmatG ANFG uG vG a0G b0G a1G b1G)
    (BmatG BNFG upG vpG c0G d0G c1G d1G) xG yG (word924 k) = FwvG k := by
  fin_cases k
  · exact FwvG_bind_0
  · exact FwvG_bind_1
  · exact FwvG_bind_2
  · exact FwvG_bind_3
  · exact FwvG_bind_4
  · exact FwvG_bind_5
  · exact FwvG_bind_6
  · exact FwvG_bind_7
  · exact FwvG_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvH_bind_0 : c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 0) = FwvH 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFH, BNFH, uH, vH, a0H, b0H, a1H, b1H, upH, vpH, c0H, d0H, c1H, d1H, xH, yH, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvH]

set_option maxHeartbeats 4000000 in
theorem FwvH_bind_1 : c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 1) = FwvH 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFH, BNFH, uH, vH, a0H, b0H, a1H, b1H, upH, vpH, c0H, d0H, c1H, d1H, xH, yH, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvH]

set_option maxHeartbeats 4000000 in
theorem FwvH_bind_2 : c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 2) = FwvH 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFH, BNFH, uH, vH, a0H, b0H, a1H, b1H, upH, vpH, c0H, d0H, c1H, d1H, xH, yH, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvH]

set_option maxHeartbeats 4000000 in
theorem FwvH_bind_3 : c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 3) = FwvH 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFH, BNFH, uH, vH, a0H, b0H, a1H, b1H, upH, vpH, c0H, d0H, c1H, d1H, xH, yH, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvH]

set_option maxHeartbeats 4000000 in
theorem FwvH_bind_4 : c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 4) = FwvH 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFH, BNFH, uH, vH, a0H, b0H, a1H, b1H, upH, vpH, c0H, d0H, c1H, d1H, xH, yH, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvH]

set_option maxHeartbeats 4000000 in
theorem FwvH_bind_5 : c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 5) = FwvH 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFH, BNFH, uH, vH, a0H, b0H, a1H, b1H, upH, vpH, c0H, d0H, c1H, d1H, xH, yH, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvH]

set_option maxHeartbeats 4000000 in
theorem FwvH_bind_6 : c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 6) = FwvH 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFH, BNFH, uH, vH, a0H, b0H, a1H, b1H, upH, vpH, c0H, d0H, c1H, d1H, xH, yH, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvH]

set_option maxHeartbeats 4000000 in
theorem FwvH_bind_7 : c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 7) = FwvH 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFH, BNFH, uH, vH, a0H, b0H, a1H, b1H, upH, vpH, c0H, d0H, c1H, d1H, xH, yH, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvH]

set_option maxHeartbeats 4000000 in
theorem FwvH_bind_8 : c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 8) = FwvH 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFH, BNFH, uH, vH, a0H, b0H, a1H, b1H, upH, vpH, c0H, d0H, c1H, d1H, xH, yH, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvH]

set_option maxHeartbeats 4000000 in
theorem word9H_bind (k : Fin 9) : c2F (AmatG ANFH uH vH a0H b0H a1H b1H)
    (BmatG BNFH upH vpH c0H d0H c1H d1H) xH yH (word924 k) = FwvH k := by
  fin_cases k
  · exact FwvH_bind_0
  · exact FwvH_bind_1
  · exact FwvH_bind_2
  · exact FwvH_bind_3
  · exact FwvH_bind_4
  · exact FwvH_bind_5
  · exact FwvH_bind_6
  · exact FwvH_bind_7
  · exact FwvH_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvI_bind_0 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 0) = FwvI 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
theorem FwvI_bind_1 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 1) = FwvI 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
theorem FwvI_bind_2 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 2) = FwvI 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
theorem FwvI_bind_3 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 3) = FwvI 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
theorem FwvI_bind_4 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 4) = FwvI 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
theorem FwvI_bind_5 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 5) = FwvI 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
theorem FwvI_bind_6 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 6) = FwvI 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
theorem FwvI_bind_7 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 7) = FwvI 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
theorem FwvI_bind_8 : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 8) = FwvI 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFI, BNFI, uI, vI, a0I, b0I, a1I, b1I, upI, vpI, c0I, d0I, c1I, d1I, xI, yI, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvI]

set_option maxHeartbeats 4000000 in
theorem word9I_bind (k : Fin 9) : c2F (AmatG ANFI uI vI a0I b0I a1I b1I)
    (BmatG BNFI upI vpI c0I d0I c1I d1I) xI yI (word924 k) = FwvI k := by
  fin_cases k
  · exact FwvI_bind_0
  · exact FwvI_bind_1
  · exact FwvI_bind_2
  · exact FwvI_bind_3
  · exact FwvI_bind_4
  · exact FwvI_bind_5
  · exact FwvI_bind_6
  · exact FwvI_bind_7
  · exact FwvI_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvJ_bind_0 : c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 0) = FwvJ 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFJ, BNFJ, uJ, vJ, a0J, b0J, a1J, b1J, upJ, vpJ, c0J, d0J, c1J, d1J, xJ, yJ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvJ]

set_option maxHeartbeats 4000000 in
theorem FwvJ_bind_1 : c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 1) = FwvJ 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFJ, BNFJ, uJ, vJ, a0J, b0J, a1J, b1J, upJ, vpJ, c0J, d0J, c1J, d1J, xJ, yJ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvJ]

set_option maxHeartbeats 4000000 in
theorem FwvJ_bind_2 : c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 2) = FwvJ 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFJ, BNFJ, uJ, vJ, a0J, b0J, a1J, b1J, upJ, vpJ, c0J, d0J, c1J, d1J, xJ, yJ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvJ]

set_option maxHeartbeats 4000000 in
theorem FwvJ_bind_3 : c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 3) = FwvJ 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFJ, BNFJ, uJ, vJ, a0J, b0J, a1J, b1J, upJ, vpJ, c0J, d0J, c1J, d1J, xJ, yJ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvJ]

set_option maxHeartbeats 4000000 in
theorem FwvJ_bind_4 : c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 4) = FwvJ 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFJ, BNFJ, uJ, vJ, a0J, b0J, a1J, b1J, upJ, vpJ, c0J, d0J, c1J, d1J, xJ, yJ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvJ]

set_option maxHeartbeats 4000000 in
theorem FwvJ_bind_5 : c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 5) = FwvJ 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFJ, BNFJ, uJ, vJ, a0J, b0J, a1J, b1J, upJ, vpJ, c0J, d0J, c1J, d1J, xJ, yJ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvJ]

set_option maxHeartbeats 4000000 in
theorem FwvJ_bind_6 : c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 6) = FwvJ 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFJ, BNFJ, uJ, vJ, a0J, b0J, a1J, b1J, upJ, vpJ, c0J, d0J, c1J, d1J, xJ, yJ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvJ]

set_option maxHeartbeats 4000000 in
theorem FwvJ_bind_7 : c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 7) = FwvJ 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFJ, BNFJ, uJ, vJ, a0J, b0J, a1J, b1J, upJ, vpJ, c0J, d0J, c1J, d1J, xJ, yJ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvJ]

set_option maxHeartbeats 4000000 in
theorem FwvJ_bind_8 : c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 8) = FwvJ 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFJ, BNFJ, uJ, vJ, a0J, b0J, a1J, b1J, upJ, vpJ, c0J, d0J, c1J, d1J, xJ, yJ, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvJ]

set_option maxHeartbeats 4000000 in
theorem word9J_bind (k : Fin 9) : c2F (AmatG ANFJ uJ vJ a0J b0J a1J b1J)
    (BmatG BNFJ upJ vpJ c0J d0J c1J d1J) xJ yJ (word924 k) = FwvJ k := by
  fin_cases k
  · exact FwvJ_bind_0
  · exact FwvJ_bind_1
  · exact FwvJ_bind_2
  · exact FwvJ_bind_3
  · exact FwvJ_bind_4
  · exact FwvJ_bind_5
  · exact FwvJ_bind_6
  · exact FwvJ_bind_7
  · exact FwvJ_bind_8

set_option maxHeartbeats 4000000 in
theorem FwvK_bind_0 : c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 0) = FwvK 0 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFK, BNFK, uK, vK, a0K, b0K, a1K, b1K, upK, vpK, c0K, d0K, c1K, d1K, xK, yK, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvK]

set_option maxHeartbeats 4000000 in
theorem FwvK_bind_1 : c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 1) = FwvK 1 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFK, BNFK, uK, vK, a0K, b0K, a1K, b1K, upK, vpK, c0K, d0K, c1K, d1K, xK, yK, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvK]

set_option maxHeartbeats 4000000 in
theorem FwvK_bind_2 : c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 2) = FwvK 2 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFK, BNFK, uK, vK, a0K, b0K, a1K, b1K, upK, vpK, c0K, d0K, c1K, d1K, xK, yK, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvK]

set_option maxHeartbeats 4000000 in
theorem FwvK_bind_3 : c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 3) = FwvK 3 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFK, BNFK, uK, vK, a0K, b0K, a1K, b1K, upK, vpK, c0K, d0K, c1K, d1K, xK, yK, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvK]

set_option maxHeartbeats 4000000 in
theorem FwvK_bind_4 : c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 4) = FwvK 4 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFK, BNFK, uK, vK, a0K, b0K, a1K, b1K, upK, vpK, c0K, d0K, c1K, d1K, xK, yK, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvK]

set_option maxHeartbeats 4000000 in
theorem FwvK_bind_5 : c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 5) = FwvK 5 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFK, BNFK, uK, vK, a0K, b0K, a1K, b1K, upK, vpK, c0K, d0K, c1K, d1K, xK, yK, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvK]

set_option maxHeartbeats 4000000 in
theorem FwvK_bind_6 : c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 6) = FwvK 6 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFK, BNFK, uK, vK, a0K, b0K, a1K, b1K, upK, vpK, c0K, d0K, c1K, d1K, xK, yK, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvK]

set_option maxHeartbeats 4000000 in
theorem FwvK_bind_7 : c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 7) = FwvK 7 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFK, BNFK, uK, vK, a0K, b0K, a1K, b1K, upK, vpK, c0K, d0K, c1K, d1K, xK, yK, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvK]

set_option maxHeartbeats 4000000 in
theorem FwvK_bind_8 : c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 8) = FwvK 8 := by
  simp only [c2F, List.reverse_cons, List.reverse_nil, List.nil_append]
  funext i j
  simp only [word924, AmatG, BmatG, ANFK, BNFK, uK, vK, a0K, b0K, a1K, b1K, upK, vpK, c0K, d0K, c1K, d1K, xK, yK, Fin.sum_univ_three,
    OG.I1.outerM, mv, runm, Matrix.head_cons, Matrix.tail_cons,
    List.reverse_cons, List.reverse_nil, List.nil_append,
    Option.some.injEq, reduceCtorEq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
    Fin.val_zero, Fin.val_succ]
  fin_cases i <;> fin_cases j <;> norm_num [FwvK]

set_option maxHeartbeats 4000000 in
theorem word9K_bind (k : Fin 9) : c2F (AmatG ANFK uK vK a0K b0K a1K b1K)
    (BmatG BNFK upK vpK c0K d0K c1K d1K) xK yK (word924 k) = FwvK k := by
  fin_cases k
  · exact FwvK_bind_0
  · exact FwvK_bind_1
  · exact FwvK_bind_2
  · exact FwvK_bind_3
  · exact FwvK_bind_4
  · exact FwvK_bind_5
  · exact FwvK_bind_6
  · exact FwvK_bind_7
  · exact FwvK_bind_8

end OG.LayeredL25
