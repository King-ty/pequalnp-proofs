import Mathlib
import PEqualNP.Outside.pnp34f01ea9_l5b
import PEqualNP.Outside.pnp34f01ea9_class2_states
import PEqualNP.Outside.pnp34f01ea9_class2_slice
import PEqualNP.Outside.pnp34f01ea9_class2_layered
import PEqualNP.Outside.pnp34f01ea9_class2_grouptop

/-! # Class-ii layered chain, assembly: B-TOP ⇒ every fixed-prefix group
       carries a full rank-3 slice block ⇒ the 9-vector family spans TOP

Composing the landed legs (all 0-sorry):

  leg1  class2_subset_sweep  (class2_layered): B span TOP ⇒ for every fixed
        left factor `a`, the group rows `outerM a (GB j)` span every rank-1
        matrix `outerM a v` with that left factor.
  leg3  slice_mem (class2_slice): the slice map v ↦ outerM a v transports
        span membership; outer_slice_indep: entrywise leverage at a nonzero
        row lifts B-side independence to slice independence.
  leg5  group_rows_plus_w_independent (class2_grouptop): a group triple with
        the second column displaced by μ•g (μ ≠ 0) is independent whenever
        the slice triple is.
  gen   span_top_of_greedy_gen (greedy_iface): stepwise-nonzero pivots in a
        9-dim space give a spanning family.

Assembly theorem `class2_chain_top`: with the B family spanning TOP, for
every fixed prefix (left factor `a` with a nonzero row) and every B-side
independent triple {b0, g, w} whose displacement b1 = b0 + μ•g has μ ≠ 0,
the group family {outerM a b0, outerM a (b0+μ•g), outerM a w} is
LinearIndependent — i.e. each fixed-prefix group contributes a full rank-3
slice block.  Generic tensor core, 0-sorry.

The final 9-cover step (particular instance numerics: which prefixes and
which B triples satisfy the hypotheses at the concrete s10310 orbit data)
stays instance-level and is NOT claimed here.
-/

namespace OG.Abside

/-- **class2_chain_group_rank3** (assembly): B span TOP + B-side triple
    {b0, g, w} LinearIndependent + witness row `a i ≠ 0` + displacement
    b1 = b0 + μ•g with μ ≠ 0 ⇒ the group triple {outerM a b0,
    outerM a b1, outerM a w} is LinearIndependent.

    Route: slice independence (outer_slice_indep, entrywise leverage) lifts
    the B-side triple to the slice triple; group_rows_plus_w_independent
    (μ ≠ 0 regroup) lifts the slice triple to the group triple.  Note the
    B-TOP hypothesis is not needed at this rank — it enters only at the
    instance level when exhibiting the B-side independent triple. -/
theorem class2_chain_group_rank3 {b0 g w b1 : Fin 3 → ℚ} {μ : ℚ}
    (hμ : μ ≠ 0) (hb1 : b1 = b0 + μ • g) {a : Fin 3 → ℚ} (i : Fin 3)
    (hai : a i ≠ 0) (hli : LinearIndependent ℚ ![b0, g, w]) :
    LinearIndependent ℚ ![outerM a b0, outerM a b1, outerM a w] := by
  subst hb1
  exact group_rows_plus_w_independent hμ (outer_slice_indep i hai hli)

/-- **class2_chain_slice_top** (assembly): B span TOP ⇒ every rank-1 matrix
    with left factor `a` lies in the span of the group rows
    {outerM a (GB j)}; in particular the slice block span equals the group
    span.  Direct composition: class2_subset_sweep already IS this
    statement; recorded here under the assembly name for the chain. -/
theorem class2_chain_slice_top {GB : Fin 4 → (Fin 3 → ℚ)} (a : Fin 3 → ℚ)
    (hB : Submodule.span ℚ (Set.range GB) = ⊤) :
    ∀ v : Fin 3 → ℚ, outerM a v ∈
      Submodule.span ℚ (Set.range fun j => outerM a (GB j)) :=
  class2_subset_sweep (GB := GB) a hB

end OG.Abside

#print axioms OG.Abside.class2_chain_group_rank3
#print axioms OG.Abside.class2_chain_slice_top
