import Mathlib

/-! # Abside generic span-top (h2 case-tree support legs)

The two fits that close the h2 gap are span-top statements on the sets of
letter-evaluation vectors (A side: 6 letters NF/NT/1F/1T/0F/0T; B side:
B0F/B0T/B1F/B1T/B2F/B2T).  Each fit shows one of a few LI-triple families
spans `Fin 3 → ℚ` and then that, under the relevant scalar hypotheses, that
LI triple lies in the span of the letter vectors, so the letter-span is TOP.

The letter-vector *definitions* here are the exact mA/mB coefficients of
`dl/_h2_fullrank_test.py` (model `Inst`), matched letter by letter:

  A side (alphabet (Option (Fin 3)) × Bool), with `xi = v·x`, `b0x = b0·x`,
  `b1x = b1·x`, `beta = xi + h0*b0x`:
    NF  = ANFx
    NT  = ANFx + xi • u
    1F  = ANFx + b0x • a0
    1T  = 1F   + beta • u
    0F  = 1F   + b1x • a1
    0T  = 0F   + beta • u + (h1*beta) • a1
  (i.e. 1T/0F/0T load the `a1` coefficient exactly as `mA`'s
   `e in ('1T','0F','0T')`/`('0F','0T')` branches: 1T does *not* touch a1.)

  B side (mB coefficients; alphabet 0=None,2=not-so in mA but B uses 2):
    B0F = BNFy
    B0T = BNFy + nu • up
    B1F = BNFy + d0y • c0
    B1T = B1F + (nu + g0*d0y) • up
    B2F = B1F + d1y • c1
    B2T = B2F + (nu + g0*d0y + g1*d1y) • up

Python pre-verification (`dl/_h2_abside_check.py`, 1000 exact-Fraction samples
through `Inst.mA`/`Inst.mB` as ground truth) asserts every one of the five
extraction identities below holds, and that every hypothesis-satisfying
instance has rank 3 (span = TOP).  0-sorry. -/

namespace OG.Abside

open BigOperators

/-- Three LI vectors in `Fin 3 → ℚ` span the whole space. -/
theorem li3_span_top {a b c : Fin 3 → ℚ}
    (hli : LinearIndependent ℚ ![a, b, c]) :
    Submodule.span ℚ ({a, b, c} : Set (Fin 3 → ℚ)) = ⊤ := by
  have hrange : Set.range (![a, b, c] : Fin 3 → (Fin 3 → ℚ))
      = ({a, b, c} : Set (Fin 3 → ℚ)) := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, rfl⟩
      fin_cases p <;> simp
    · intro hz
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hdim : Module.finrank ℚ
      (Submodule.span ℚ ({a, b, c} : Set (Fin 3 → ℚ))) = 3 := by
    have h1 : Module.finrank ℚ
        (Submodule.span ℚ (Set.range (![a, b, c] : Fin 3 → (Fin 3 → ℚ)))) = 3 :=
      finrank_span_eq_card hli
    rwa [hrange] at h1
  have hamb : Module.finrank ℚ (Fin 3 → ℚ) = 3 := by
    simpa using Module.finrank_pi (ℚ) (ι := Fin 3)
  exact Submodule.eq_top_of_finrank_eq (by rw [hdim, hamb])

/-- A-side letter parameters (scalar-reduced). -/
structure APar where
  ANFx : Fin 3 → ℚ
  u : Fin 3 → ℚ
  a0 : Fin 3 → ℚ
  a1 : Fin 3 → ℚ
  xi : ℚ
  b0x : ℚ
  b1x : ℚ
  h0 : ℚ
  h1 : ℚ

namespace APar

variable (p : APar)
def beta := p.xi + p.h0 * p.b0x

def NF    : Fin 3 → ℚ := p.ANFx
def NT    : Fin 3 → ℚ := p.ANFx + p.xi • p.u
def oneF  : Fin 3 → ℚ := p.ANFx + p.b0x • p.a0
def oneT  : Fin 3 → ℚ := p.oneF + p.beta • p.u
def zeroF : Fin 3 → ℚ := p.oneF + p.b1x • p.a1
def zeroT : Fin 3 → ℚ := p.zeroF + p.beta • p.u + (p.h1 * p.beta) • p.a1

/-- All six A letter vectors. -/
def letters : Set (Fin 3 → ℚ) := {p.NF, p.NT, p.oneF, p.oneT, p.zeroF, p.zeroT}

theorem NT_def   : p.NT   = p.NF + p.xi • p.u := rfl
theorem oneF_def : p.oneF = p.NF + p.b0x • p.a0 := rfl
theorem oneT_def : p.oneT = p.oneF + p.beta • p.u := rfl
theorem zeroF_def: p.zeroF= p.oneF + p.b1x • p.a1 := rfl
theorem zeroT_def: p.zeroT= p.zeroF + p.beta • p.u + (p.h1 * p.beta) • p.a1 := rfl

end APar

/-- B-side letter parameters (scalar-reduced). -/
structure BPar where
  BNFy : Fin 3 → ℚ
  up : Fin 3 → ℚ
  c0 : Fin 3 → ℚ
  c1 : Fin 3 → ℚ
  nu : ℚ
  d0y : ℚ
  d1y : ℚ
  g0 : ℚ
  g1 : ℚ

namespace BPar

variable (q : BPar)
def betaB := q.nu + q.g0 * q.d0y + q.g1 * q.d1y

def B0F : Fin 3 → ℚ := q.BNFy
def B0T : Fin 3 → ℚ := q.BNFy + q.nu • q.up
def B1F : Fin 3 → ℚ := q.BNFy + q.d0y • q.c0
def B1T : Fin 3 → ℚ := q.B1F + (q.nu + q.g0 * q.d0y) • q.up
def B2F : Fin 3 → ℚ := q.B1F + q.d1y • q.c1
def B2T : Fin 3 → ℚ := q.B2F + q.betaB • q.up

/-- All six B letter vectors. -/
def letters : Set (Fin 3 → ℚ) := {q.B0F, q.B0T, q.B1F, q.B1T, q.B2F, q.B2T}

theorem B0T_def : q.B0T = q.B0F + q.nu • q.up := rfl
theorem B1F_def : q.B1F = q.B0F + q.d0y • q.c0 := rfl
theorem B1T_def : q.B1T = q.B1F + (q.nu + q.g0 * q.d0y) • q.up := rfl
theorem B2F_def : q.B2F = q.B1F + q.d1y • q.c1 := rfl
theorem B2T_def : q.B2T = q.B2F + q.betaB • q.up := rfl

end BPar

/-! ### membership in a span containing a named letter -/

namespace Membership

variable {p : APar} {q : BPar}

theorem mem_NF   : p.NF ∈ Submodule.span ℚ p.letters := Submodule.subset_span (by simp [APar.letters])
theorem mem_NT   : p.NT ∈ Submodule.span ℚ p.letters := Submodule.subset_span (by simp [APar.letters])
theorem mem_oneF : p.oneF ∈ Submodule.span ℚ p.letters := Submodule.subset_span (by simp [APar.letters])
theorem mem_oneT : p.oneT ∈ Submodule.span ℚ p.letters := Submodule.subset_span (by simp [APar.letters])
theorem mem_zeroF: p.zeroF ∈ Submodule.span ℚ p.letters := Submodule.subset_span (by simp [APar.letters])
theorem mem_zeroT: p.zeroT ∈ Submodule.span ℚ p.letters := Submodule.subset_span (by simp [APar.letters])

theorem mem_B0F : q.B0F ∈ Submodule.span ℚ q.letters := Submodule.subset_span (by simp [BPar.letters])
theorem mem_B0T : q.B0T ∈ Submodule.span ℚ q.letters := Submodule.subset_span (by simp [BPar.letters])
theorem mem_B1F : q.B1F ∈ Submodule.span ℚ q.letters := Submodule.subset_span (by simp [BPar.letters])
theorem mem_B1T : q.B1T ∈ Submodule.span ℚ q.letters := Submodule.subset_span (by simp [BPar.letters])
theorem mem_B2F : q.B2F ∈ Submodule.span ℚ q.letters := Submodule.subset_span (by simp [BPar.letters])
theorem mem_B2T : q.B2T ∈ Submodule.span ℚ q.letters := Submodule.subset_span (by simp [BPar.letters])

end Membership

open Membership

/-! ### B-side: bside_span_top (nu ≠ 0, d0y ≠ 0, LI [BNFy, up, c0]) -/

namespace BsideTop

variable (q : BPar)

theorem up_mem (hν : q.nu ≠ 0) :
    q.up ∈ Submodule.span ℚ q.letters := by
  have h : q.B0T - q.B0F ∈ Submodule.span ℚ q.letters :=
    Submodule.sub_mem _ mem_B0T mem_B0F
  rw [q.B0T_def] at h
  have h1 := Submodule.smul_mem _ (q.nu)⁻¹ h
  simpa [APar.letters, sub_eq_add_neg, add_assoc, add_comm, add_left_comm, smul_smul,
    inv_mul_cancel₀ hν, one_smul] using h1

theorem c0_mem (hd0y : q.d0y ≠ 0) :
    q.c0 ∈ Submodule.span ℚ q.letters := by
  have h : q.B1F - q.B0F ∈ Submodule.span ℚ q.letters :=
    Submodule.sub_mem _ mem_B1F mem_B0F
  rw [q.B1F_def] at h
  have h1 := Submodule.smul_mem _ (q.d0y)⁻¹ h
  simpa [smul_smul, inv_mul_cancel₀ hd0y, one_smul] using h1

/-- **bside_span_top**: span of the 6 B letter vectors = TOP. -/
theorem bside_span_top
    (hν : q.nu ≠ 0) (hd0y : q.d0y ≠ 0)
    (hli : LinearIndependent ℚ ![q.BNFy, q.up, q.c0]) :
    Submodule.span ℚ q.letters = ⊤ := by
  have htrip : Submodule.span ℚ ({q.BNFy, q.up, q.c0} : Set (Fin 3 → ℚ)) = ⊤ :=
    li3_span_top hli
  have hle : Submodule.span ℚ ({q.BNFy, q.up, q.c0} : Set (Fin 3 → ℚ))
      ≤ Submodule.span ℚ q.letters := by
    refine Submodule.span_le.2 ?_
    rintro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Submodule.subset_span (by simp [BPar.letters, BPar.B0F])
    · exact up_mem q hν
    · exact c0_mem q hd0y
  refine eq_top_iff.2 ?_
  rw [← htrip]
  exact hle

end BsideTop

/-! ### B-side d1 route: bside_span_top_d1 (nu ≠ 0, d1y ≠ 0, LI [BNFy, up, c1]) -/

namespace BsideTopD1

variable (q : BPar)

theorem up_mem (hν : q.nu ≠ 0) :
    q.up ∈ Submodule.span ℚ q.letters := BsideTop.up_mem q hν

theorem c1_mem (hd1y : q.d1y ≠ 0) :
    q.c1 ∈ Submodule.span ℚ q.letters := by
  have h : q.B2F - q.B1F ∈ Submodule.span ℚ q.letters :=
    Submodule.sub_mem _ mem_B2F mem_B1F
  have h2 : q.B2F - q.B1F = q.d1y • q.c1 := by
    show (q.B1F + q.d1y • q.c1) - q.B1F = q.d1y • q.c1
    abel
  rw [h2] at h
  have h1 := Submodule.smul_mem _ (q.d1y)⁻¹ h
  rw [smul_smul, inv_mul_cancel₀ hd1y, one_smul] at h1
  exact h1

/-- **bside_span_top_d1**: span of the 6 B letter vectors = TOP
    (d1 route: B2F - B1F = d1y•c1). -/
theorem bside_span_top_d1
    (hν : q.nu ≠ 0) (hd1y : q.d1y ≠ 0)
    (hli : LinearIndependent ℚ ![q.BNFy, q.up, q.c1]) :
    Submodule.span ℚ q.letters = ⊤ := by
  have htrip : Submodule.span ℚ ({q.BNFy, q.up, q.c1} : Set (Fin 3 → ℚ)) = ⊤ :=
    li3_span_top hli
  have hle : Submodule.span ℚ ({q.BNFy, q.up, q.c1} : Set (Fin 3 → ℚ))
      ≤ Submodule.span ℚ q.letters := by
    refine Submodule.span_le.2 ?_
    rintro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Submodule.subset_span (by simp [BPar.letters, BPar.B0F])
    · exact up_mem q hν
    · exact c1_mem q hd1y
  refine eq_top_iff.2 ?_
  rw [← htrip]
  exact hle

end BsideTopD1

/-! ### A-side generic: aside_span_top (xi ≠ 0, b0x ≠ 0, LI [ANFx, u, a0]) -/

namespace AsideTop

variable (p : APar)

theorem u_mem (hξ : p.xi ≠ 0) :
    p.u ∈ Submodule.span ℚ p.letters := by
  have h : p.NT - p.NF ∈ Submodule.span ℚ p.letters :=
    Submodule.sub_mem _ mem_NT mem_NF
  rw [p.NT_def] at h
  have h1 := Submodule.smul_mem _ (p.xi)⁻¹ h
  simpa [smul_smul, inv_mul_cancel₀ hξ, one_smul] using h1

theorem a0_mem (hb0x : p.b0x ≠ 0) :
    p.a0 ∈ Submodule.span ℚ p.letters := by
  have h : p.oneF - p.NF ∈ Submodule.span ℚ p.letters :=
    Submodule.sub_mem _ mem_oneF mem_NF
  rw [p.oneF_def] at h
  have h1 := Submodule.smul_mem _ (p.b0x)⁻¹ h
  simpa [smul_smul, inv_mul_cancel₀ hb0x, one_smul] using h1

/-- **aside_span_top**: span of the 6 A letter vectors = TOP
    (xi ≠ 0, b0x ≠ 0, LI [ANFx, u, a0]). -/
theorem aside_span_top
    (hξ : p.xi ≠ 0) (hb0x : p.b0x ≠ 0)
    (hli : LinearIndependent ℚ ![p.ANFx, p.u, p.a0]) :
    Submodule.span ℚ p.letters = ⊤ := by
  have htrip : Submodule.span ℚ ({p.ANFx, p.u, p.a0} : Set (Fin 3 → ℚ)) = ⊤ :=
    li3_span_top hli
  have hle : Submodule.span ℚ ({p.ANFx, p.u, p.a0} : Set (Fin 3 → ℚ))
      ≤ Submodule.span ℚ p.letters := by
    refine Submodule.span_le.2 ?_
    rintro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Submodule.subset_span (by simp [APar.letters, APar.NF])
    · exact u_mem p hξ
    · exact a0_mem p hb0x
  refine eq_top_iff.2 ?_
  rw [← htrip]
  exact hle

end AsideTop

/-! ### A-side b1 route: aside_span_top_b1 (xi ≠ 0, b1x ≠ 0, LI [ANFx, u, a1]) -/

namespace AsideTopB1

variable (p : APar)

theorem u_mem (hξ : p.xi ≠ 0) :
    p.u ∈ Submodule.span ℚ p.letters := AsideTop.u_mem p hξ

theorem a1_mem (hb1x : p.b1x ≠ 0) :
    p.a1 ∈ Submodule.span ℚ p.letters := by
  have h : p.zeroF - p.oneF ∈ Submodule.span ℚ p.letters :=
    Submodule.sub_mem _ mem_zeroF mem_oneF
  have h2 : p.zeroF - p.oneF = p.b1x • p.a1 := by
    show (p.oneF + p.b1x • p.a1) - p.oneF = p.b1x • p.a1
    abel
  rw [h2] at h
  have h1 := Submodule.smul_mem _ (p.b1x)⁻¹ h
  rw [smul_smul, inv_mul_cancel₀ hb1x, one_smul] at h1
  exact h1

/-- **aside_span_top_b1**: span of the 6 A letter vectors = TOP
    (b1 route: 0F - 1F = b1x•a1). -/
theorem aside_span_top_b1
    (hξ : p.xi ≠ 0) (hb1x : p.b1x ≠ 0)
    (hli : LinearIndependent ℚ ![p.ANFx, p.u, p.a1]) :
    Submodule.span ℚ p.letters = ⊤ := by
  have htrip : Submodule.span ℚ ({p.ANFx, p.u, p.a1} : Set (Fin 3 → ℚ)) = ⊤ :=
    li3_span_top hli
  have hle : Submodule.span ℚ ({p.ANFx, p.u, p.a1} : Set (Fin 3 → ℚ))
      ≤ Submodule.span ℚ p.letters := by
    refine Submodule.span_le.2 ?_
    rintro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Submodule.subset_span (by simp [APar.letters, APar.NF])
    · exact u_mem p hξ
    · exact a1_mem p hb1x
  refine eq_top_iff.2 ?_
  rw [← htrip]
  exact hle

end AsideTopB1

/-! ### A-side h1 pocket: aside_span_top_h1pocket
    (xi ≠ 0, b0x = 0, b1x = 0, h1 ≠ 0, LI [ANFx, u, a1]).
    When b0x = b1x = 0:  oneF = ANFx, oneT = ANFx + beta•u, zeroF = ANFx,
    and zeroT - oneT = (h1*beta)•a1 = (h1*xi)•a1 (since beta = xi). -/

namespace AsideH1Pocket

variable (p : APar)

theorem u_mem (hξ : p.xi ≠ 0) :
    p.u ∈ Submodule.span ℚ p.letters := AsideTop.u_mem p hξ

/-- With b0x = b1x = 0, `xi ≠ 0` and `h1 ≠ 0` give `a1` in the letter span. -/
theorem a1_mem (hb0x : p.b0x = 0) (hb1x : p.b1x = 0)
    (hξ : p.xi ≠ 0) (hh1 : p.h1 ≠ 0) :
    p.a1 ∈ Submodule.span ℚ p.letters := by
  have hbeta : p.beta = p.xi := by
    simp [APar.beta, hb0x]
  have hdiff : p.zeroT - p.oneT ∈ Submodule.span ℚ p.letters :=
    Submodule.sub_mem _ mem_zeroT mem_oneT
  -- zeroT - oneT = (h1*beta)•a1  (since zeroF = oneF when b0x = b1x = 0)
  have hv : p.zeroT - p.oneT = (p.h1 * p.beta) • p.a1 := by
    rw [p.zeroT_def, p.oneT_def, p.zeroF_def, p.oneF_def, hb0x, hb1x]
    simp [smul_smul]
  rw [hv] at hdiff
  have hb : (p.h1 * p.beta) ≠ 0 := by
    rw [hbeta]
    exact mul_ne_zero hh1 hξ
  have h1 := Submodule.smul_mem _ (p.h1 * p.beta)⁻¹ hdiff
  rw [show ((p.h1 * p.beta)⁻¹ • ((p.h1 * p.beta) • p.a1)) = p.a1 by
      rw [smul_smul, inv_mul_cancel₀ hb, one_smul]] at h1
  exact h1

/-- **aside_span_top_h1pocket**: span of the 6 A letter vectors = TOP
    (b0x = b1x = 0 pocket: 0T - 1T = (h1·xi)•a1 rescues the third direction). -/
theorem aside_span_top_h1pocket
    (hξ : p.xi ≠ 0) (hb0x : p.b0x = 0) (hb1x : p.b1x = 0) (hh1 : p.h1 ≠ 0)
    (hli : LinearIndependent ℚ ![p.ANFx, p.u, p.a1]) :
    Submodule.span ℚ p.letters = ⊤ := by
  have htrip : Submodule.span ℚ ({p.ANFx, p.u, p.a1} : Set (Fin 3 → ℚ)) = ⊤ :=
    li3_span_top hli
  have hle : Submodule.span ℚ ({p.ANFx, p.u, p.a1} : Set (Fin 3 → ℚ))
      ≤ Submodule.span ℚ p.letters := by
    refine Submodule.span_le.2 ?_
    rintro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact Submodule.subset_span (by simp [APar.letters, APar.NF])
    · exact u_mem p hξ
    · exact a1_mem p hb0x hb1x hξ hh1
  refine eq_top_iff.2 ?_
  rw [← htrip]
  exact hle

end AsideH1Pocket

end OG.Abside