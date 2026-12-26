import Mathlib

namespace OG.FitTrueS10310

/-! Integer-domain (ℤ) fit-true instance, seed 10310.  Main theorem 34f01ea9 lives
over `V := Fin 3 → ℤ`; this file anchors a concrete instance to the fit family
with machine-checked `fitW` proofs.  Matrices are DEFINED by the update formulas,
so the fit equalities hold by `simp` + `norm_num`. -/

abbrev L3 := Option (Fin 3) × Bool

/-- Verbatim transcription of the fit predicate from task 34f01ea9 (ℤ-domain). -/
def fitW (Amat : L3 → Fin 3 → Fin 3 → ℤ) (r p : Fin 3 → ℕ) : Prop :=
  ∃ u v : Fin 3 → ℤ, (∀ i j, Amat (none,true) i j = Amat (none,false) i j + u i * v j) ∧
  ∀ c, ∃ (a b : Fin 2 → Fin 3 → ℤ) (h : Fin 2 → ℤ), ∀ i j,
    Amat (some c,false) i j = Amat (none,false) i j + (∑ k : Fin 2, if k.val < r c then a k i * b k j else 0) ∧
    Amat (some c,true) i j = Amat (some c,false) i j +
      (u i + ∑ k : Fin 2, if p c ≤ k.val ∧ k.val < r c then h k * a k i else 0) *
      (v j + ∑ k : Fin 2, if k.val < p c then h k * b k j else 0)

def x : Fin 3 → ℤ := ![(1 : ℤ), (0 : ℤ), (1 : ℤ)]
def y : Fin 3 → ℤ := ![(-3 : ℤ), (4 : ℤ), (0 : ℤ)]
def u : Fin 3 → ℤ := ![(1 : ℤ), (-2 : ℤ), (2 : ℤ)]
def v : Fin 3 → ℤ := ![(-3 : ℤ), (-3 : ℤ), (-4 : ℤ)]
def a0 : Fin 3 → ℤ := ![(-3 : ℤ), (3 : ℤ), (-1 : ℤ)]
def a1 : Fin 3 → ℤ := ![(-3 : ℤ), (-3 : ℤ), (-2 : ℤ)]
def b0 : Fin 3 → ℤ := ![(2 : ℤ), (4 : ℤ), (-4 : ℤ)]
def b1 : Fin 3 → ℤ := ![(1 : ℤ), (-2 : ℤ), (3 : ℤ)]
def up : Fin 3 → ℤ := ![(-4 : ℤ), (-2 : ℤ), (-1 : ℤ)]
def vp : Fin 3 → ℤ := ![(0 : ℤ), (2 : ℤ), (1 : ℤ)]
def c0 : Fin 3 → ℤ := ![(-3 : ℤ), (-1 : ℤ), (3 : ℤ)]
def c1 : Fin 3 → ℤ := ![(-3 : ℤ), (1 : ℤ), (-1 : ℤ)]
def d0 : Fin 3 → ℤ := ![(-3 : ℤ), (-2 : ℤ), (2 : ℤ)]
def d1 : Fin 3 → ℤ := ![(-4 : ℤ), (1 : ℤ), (-2 : ℤ)]
def h0 : ℤ := (3 : ℤ)
def h1 : ℤ := (0 : ℤ)
def g0 : ℤ := (-3 : ℤ)
def g1 : ℤ := (0 : ℤ)
def ANF : Fin 3 → Fin 3 → ℤ := ![![(-2 : ℤ), (-3 : ℤ), (4 : ℤ)], ![(3 : ℤ), (-1 : ℤ), (-3 : ℤ)], ![(1 : ℤ), (4 : ℤ), (2 : ℤ)]]
def BNF : Fin 3 → Fin 3 → ℤ := ![![(0 : ℤ), (2 : ℤ), (-3 : ℤ)], ![(-2 : ℤ), (-1 : ℤ), (3 : ℤ)], ![(3 : ℤ), (1 : ℤ), (0 : ℤ)]]

def Amat : L3 → Fin 3 → Fin 3 → ℤ := fun e => match e with
  | (Option.none, false) => ANF
  | (Option.none, true) => fun i j => ANF i j + u i * v j
  | (Option.some 2, false) => ANF
  | (Option.some 2, true) => fun i j => ANF i j + u i * v j
  | (Option.some 1, false) => fun i j => ANF i j + a0 i * b0 j
  | (Option.some 1, true) => fun i j => ANF i j + a0 i * b0 j + u i * (v j + h0 * b0 j)
  | (Option.some 0, false) => fun i j => ANF i j + a0 i * b0 j + a1 i * b1 j
  | (Option.some 0, true) => fun i j => ANF i j + a0 i * b0 j + a1 i * b1 j + (u i + h1 * a1 i) * (v j + h0 * b0 j)

def Bmat : L3 → Fin 3 → Fin 3 → ℤ := fun e => match e with
  | (Option.none, false) => BNF
  | (Option.none, true) => fun i j => BNF i j + up i * vp j
  | (Option.some 0, false) => BNF
  | (Option.some 0, true) => fun i j => BNF i j + up i * vp j
  | (Option.some 1, false) => fun i j => BNF i j + c0 i * d0 j
  | (Option.some 1, true) => fun i j => BNF i j + c0 i * d0 j + up i * (vp j + g0 * d0 j)
  | (Option.some 2, false) => fun i j => BNF i j + c0 i * d0 j + c1 i * d1 j
  | (Option.some 2, true) => fun i j => BNF i j + c0 i * d0 j + c1 i * d1 j + up i * (vp j + g0 * d0 j + g1 * d1 j)

set_option maxHeartbeats 4000000 in
theorem fitAmat : fitW Amat ![2,1,0] ![1,1,0] := by
  refine ⟨u, v, ?_⟩
  refine ⟨?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Amat, ANF, u, v] <;> norm_num
  · intro c
    fin_cases c
    · refine ⟨![a0, a1], ![b0, b1], ![h0, h1], ?_⟩
      intro i j
      refine ⟨?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [Amat, ANF, a0, a1, b0, b1] <;> norm_num [Fin.sum_univ_two]
      · fin_cases i <;> fin_cases j <;> simp [Amat, ANF, u, v, a1, b0, h0, h1] <;> norm_num [Fin.sum_univ_two]
    · refine ⟨![a0, a1], ![b0, b1], ![h0, h1], ?_⟩
      intro i j
      refine ⟨?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [Amat, ANF, a0, b0] <;> norm_num [Fin.sum_univ_two]
      · fin_cases i <;> fin_cases j <;> simp [Amat, ANF, u, v, a0, b0, h0] <;> norm_num [Fin.sum_univ_two]
    · refine ⟨![a0, a1], ![b0, b1], ![h0, h1], ?_⟩
      intro i j
      refine ⟨?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [Amat, ANF] <;> norm_num [Fin.sum_univ_two]
      · fin_cases i <;> fin_cases j <;> simp [Amat, ANF, u, v] <;> norm_num [Fin.sum_univ_two]

set_option maxHeartbeats 4000000 in
theorem fitBmat : fitW Bmat ![0,1,2] ![0,1,2] := by
  refine ⟨up, vp, ?_⟩
  refine ⟨?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [Bmat, BNF, up, vp] <;> norm_num
  · intro c
    fin_cases c
    · refine ⟨![c0, c1], ![d0, d1], ![g0, g1], ?_⟩
      intro i j
      refine ⟨?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [Bmat, BNF] <;> norm_num [Fin.sum_univ_two]
      · fin_cases i <;> fin_cases j <;> simp [Bmat, BNF, up, vp] <;> norm_num [Fin.sum_univ_two]
    · refine ⟨![c0, c1], ![d0, d1], ![g0, g1], ?_⟩
      intro i j
      refine ⟨?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [Bmat, BNF, c0, d0] <;> norm_num [Fin.sum_univ_two]
      · fin_cases i <;> fin_cases j <;> simp [Bmat, BNF, up, vp, d0, g0] <;> norm_num [Fin.sum_univ_two]
    · refine ⟨![c0, c1], ![d0, d1], ![g0, g1], ?_⟩
      intro i j
      refine ⟨?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [Bmat, BNF, c0, d0, c1, d1] <;> norm_num [Fin.sum_univ_two]
      · fin_cases i <;> fin_cases j <;> simp [Bmat, BNF, up, vp, d0, d1, g0, g1] <;> norm_num [Fin.sum_univ_two]

/-- xi = v·x ≠ 0 -/
theorem xi_ne_zero : ∑ i, v i * x i ≠ 0 := by
  simp [Fin.sum_univ_three, v, x] <;> norm_num

/-- nu = vp·y ≠ 0 -/
theorem nu_ne_zero : ∑ i, vp i * y i ≠ 0 := by
  simp [Fin.sum_univ_three, vp, y] <;> norm_num

end OG.FitTrueS10310