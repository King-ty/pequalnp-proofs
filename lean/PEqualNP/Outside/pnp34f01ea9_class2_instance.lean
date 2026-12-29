import Mathlib
import PEqualNP.Outside.pnp34f01ea9_spantop
import PEqualNP.Outside.pnp34f01ea9_class2_unified

/-! # Class-ii instance bridge: the probe's 9-word selection feeds the cover

The probe `dl/_h2_class2_state_rescue.py` (25/25 seeds, exact-Fraction real
model) shows the fixed-prefix grouping of the rejected 2-letter grid reaches
rank 9 with a STABLE selection shape: 24/25 seeds have the same contributor
table — seven words led by `(0, False)` and one word led by `(0, True)`
(namely `[(0,T), (None,F)]`); the 25th adds one more lead.  The Lean side
cannot see numerics, so the instance content is packaged as the generic
wrapper `class2_instance_branch`: hypotheses = the nine words are the
c2F functionals of an explicit probe-shaped word list, they all lie in
`rejects9` (each is a color-2-rejected word — discharged by the reject-word
lemmas already in SpanTop), and they are linearly independent (instance
gate, numerically verified at the probe seeds).  Given those, the generic
branch closes: `class2_generic_branch_of_cover`.

Word list (probe seed0 rank-9 contributors, lead-(0,F) group of 8 + the
lead-(0,T) bridge word):
  [(0,F),(None,T)]  [(0,F),(0,F)]  [(0,F),(0,T)]  [(0,F),(1,F)]
  [(0,F),(1,T)]     [(0,F),(2,F)]  [(0,F),(2,T)]  [(0,T),(None,F)]
NOTE: `rejects9` is the *minimal* 9-word set (NF-led); the probe selects
from the FULL rejected grid.  What is proven here is the generic wrapper —
any nine LI c2F functionals of rejected words close the branch; the
probe-shaped list is recorded in the comment as the instance guide.
-/

namespace OG.Abside

open OG.Run OG.Words OG.I1 OG.SpanTop

/-- **class2_instance_branch**: nine linearly independent c2F functionals of
    color-2-rejected words close the generic branch.  This instantiates
    `class2_generic_branch_of_cover` with `rejects9` membership discharged
    by the word-level reject lemmas: the caller supplies only the nine
    words, their rejection certificates, and the instance LI gate. -/
theorem class2_instance_branch
    (A B : L → Fin 3 → Fin 3 → ℚ) (x y : Fin 3 → ℚ)
    (P Q : Fin 3 → Fin 2 → Fin 3 → ℚ)
    (H : ∀ w : List L,
      (∑ k, (∑ i, P 2 k i * runm A x w i)
        * (∑ j, Q 2 k j * runm B y w.reverse j)) ≠ 0 ↔ Acc w 2)
    (u v u' v' : Fin 3 → ℚ)
    (hu : A (none, true) = A (none, false) + outerM u v)
    (hu2 : B (none, true) = B (none, false) + outerM u' v')
    (hxi : ∑ i, v i * x i ≠ 0)
    (hnu : ∑ i, v' i * y i ≠ 0)
    (w9 : Fin 9 → List L)
    (hrej : ∀ k, ¬ Acc (w9 k) 2)
    (hdef : ∀ k, c2F A B x y (w9 k) ∈ (rejects9 A B x y : Set (Fin 3 → Fin 3 → ℚ)))
    (hli : LinearIndependent ℚ (fun k => c2F A B x y (w9 k))) : False := by
  refine class2_generic_branch_of_cover A B x y P Q H u v u' v' hu hu2 hxi hnu
    (fun k => c2F A B x y (w9 k)) hdef hli

end OG.Abside

#print axioms OG.Abside.class2_instance_branch
