import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_124876__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
section LiveT
variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)
def buildT : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, t, av => buildT k t av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, buildT k t (insert z av)) ∨
      (1 ≤ t ∧ ∃ a ∈ av, ∃ z ∈ uop a, buildT k (t - 1) (insert z av))
def reachAvT : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, _, av0, av => av ⊆ av0
  | u + 1, t, av0, av => reachAvT u t av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAvT u t (insert z av0) av) ∨
      (1 ≤ t ∧ ∃ a ∈ av0, ∃ z ∈ uop a, reachAvT u (t - 1) (insert z av0) av)
def stepOkT (isUop : Bool) (A : Finset α) (z : α) : Prop :=
  match isUop with
  | false => ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b
  | true => ∃ a, A = {a} ∧ z ∈ uop a
def liveStepT (s : Finset α) (isUop : Bool) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOkT bop uop isUop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def liveTraceT : List (Bool × α) → ℕ → Finset α → Prop
  | [], _, s => s = {goal}
  | (false, z) :: zs, t, s => ∃ s', liveStepT bop uop s false z s' ∧ liveTraceT zs t s'
  | (true, z) :: zs, t, s => 1 ≤ t ∧ ∃ s', liveStepT bop uop s true z s' ∧ liveTraceT zs (t - 1) s'
variable {bop uop goal}
theorem buildT_mono_k {k n t : ℕ} {av : Finset α} (h : buildT bop uop goal k t av) (hle : k ≤ n) :
    buildT bop uop goal n t av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih
theorem buildT_mono_t {k t1 t2 : ℕ} {av : Finset α} (h : buildT bop uop goal k t1 av) (hle : t1 ≤ t2) :
    buildT bop uop goal k t2 av := by
  induction k generalizing t1 t2 av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, ih tail (by omega)⟩)
theorem buildT_trim_t {k t : ℕ} {av : Finset α} (h : buildT bop uop goal k t av) :
    buildT bop uop goal k (min t k) av := by
  induction k generalizing t av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (buildT_mono_t (ih skip) (by omega))
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, buildT_mono_t (ih tail) (by omega)⟩)
    · have hsub : min (t - 1) k = min t (k + 1) - 1 := by omega
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, hsub ▸ ih tail⟩)
theorem buildT_subset {k t : ℕ} {av1 av2 : Finset α} (h : buildT bop uop goal k t av1) (hsub : av1 ⊆ av2) :
    buildT bop uop goal k t av2 := by
  induction k generalizing t av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨ht, a, hsub ha, z, hz, ih tail (Finset.insert_subset_insert z hsub)⟩)
theorem reachAvT_mono_t {u t1 t2 : ℕ} {av0 av : Finset α}
    (h : reachAvT bop uop u t1 av0 av) (hle : t1 ≤ t2) : reachAvT bop uop u t2 av0 av := by
  induction u generalizing t1 t2 av0 with
  | zero => exact h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, ih tail (by omega)⟩)
theorem reachAvT_subset_right {u t : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAvT bop uop u t av0 av1) (hsub : av2 ⊆ av1) : reachAvT bop uop u t av0 av2 := by
  induction u generalizing t av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨ht, a, ha, z, hz, ih tail⟩)
theorem reachAvT_buildT {u m tu tm : ℕ} {av0 av : Finset α}
    (hr : reachAvT bop uop u tu av0 av) (hb : buildT bop uop goal m tm av) :
    buildT bop uop goal (u + m) (tu + tm) av0 := by
  induction u generalizing tu av0 with
  | zero => simpa using buildT_mono_t (buildT_subset hb hr) (Nat.le_add_left tm tu)
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, b, hb', hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb', hab, z, hz, ih tail⟩)
    · have hsub : tu - 1 + tm = tu + tm - 1 := by omega
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz, hsub ▸ ih tail⟩)
theorem reachAvT_snoc_noop {u t : ℕ} {av0 av : Finset α} (h : reachAvT bop uop u t av0 av) :
    reachAvT bop uop (u + 1) t av0 av := Or.inl h
theorem reachAvT_snoc_bop {u t : ℕ} {av0 av : Finset α} (h : reachAvT bop uop u t av0 av)
    {a b z : α} (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAvT bop uop (u + 1) t av0 (insert z av) := by
  induction u generalizing t av0 with
  | zero => exact Or.inr (Or.inl ⟨a, h ha, b, h hb, hab, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨ht, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · exact Or.inr (Or.inr ⟨ht, x, hx, w, hw, ih tail⟩)
theorem reachAvT_snoc_uop {u t : ℕ} {av0 av : Finset α} (h : reachAvT bop uop u t av0 av)
    {a z : α} (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAvT bop uop (u + 1) (t + 1) av0 (insert z av) := by
  induction u generalizing t av0 with
  | zero => exact Or.inr (Or.inr ⟨Nat.succ_pos t, a, h ha, z, hz, Finset.insert_subset_insert z h⟩)
  | succ u ih =>
    rcases h with skip | ⟨x, hx, y, hy, hxy, w, hw, tail⟩ | ⟨ht, x, hx, w, hw, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨x, hx, y, hy, hxy, w, hw, ih tail⟩)
    · have hsub : t - 1 + 1 = t := by omega
      exact Or.inr (Or.inr ⟨by omega, x, hx, w, hw, by simpa [hsub] using ih tail⟩)
theorem liveStepT_reachAvT {u t : ℕ} {av0 s s' : Finset α} {isUop : Bool} {z : α}
    (hr : reachAvT bop uop u t av0 s) (hs : liveStepT bop uop s isUop z s') :
    reachAvT bop uop (u + 1) (t + isUop.toNat) av0 s' := by
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  cases isUop with
  | false =>
    rcases hok with ⟨a, b, hab, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    have hb : b ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAvT_subset_right (reachAvT_snoc_bop hr ha hb hab hz) (Finset.insert_subset_insert z hsub)
  | true =>
    rcases hok with ⟨a, rfl, hz⟩
    have ha : a ∈ s := hseq ▸ Finset.mem_union_left _ (by simp)
    simpa using reachAvT_subset_right (reachAvT_snoc_uop hr ha hz) (Finset.insert_subset_insert z hsub)
theorem liveTraceT_mono_t {zs : List (Bool × α)} {t1 t2 : ℕ} {s : Finset α}
    (h : liveTraceT bop uop goal zs t1 s) (hle : t1 ≤ t2) : liveTraceT bop uop goal zs t2 s := by
  induction zs generalizing t1 t2 s with
  | nil => exact h
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', hs, htl⟩
      exact ⟨s', hs, ih htl hle⟩
    | true =>
      rcases h with ⟨ht, s', hs, htl⟩
      exact ⟨by omega, s', hs, ih htl (by omega)⟩
theorem compress_traceT {k t : ℕ} {av : Finset α} (h : buildT bop uop goal k t av) :
    ∃ zs : List (Bool × α), zs.length ≤ k ∧ ∃ s ⊆ av, liveTraceT bop uop goal zs t s := by
  induction k generalizing t av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨ht, a, ha, z, hz, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, s1, hs1, htr⟩ := ih tail
      by_cases sub : s1 ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, s1, sub, htr⟩
      · have hzmem : z ∈ s1 := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (hs1 hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ hs1)
        let rest := s1.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (hs1 hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨(false, z) :: zs, Nat.succ_le_succ hlen, s, hs, insert z rest,
          ⟨{a, b}, rest, ⟨a, b, hab, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, s1, hs1, htr⟩ := ih tail
      by_cases sub : s1 ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, s1, sub, liveTraceT_mono_t htr (by omega)⟩
      · have hzmem : z ∈ s1 := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (hs1 hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ hs1)
        let rest := s1.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (hs1 hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨(true, z) :: zs, Nat.succ_le_succ hlen, s, hs, ht, insert z rest,
          ⟨{a}, rest, ⟨a, rfl, hz⟩, fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
theorem liveTraceT_to_buildT {zs : List (Bool × α)} {t : ℕ} {s : Finset α}
    (h : liveTraceT bop uop goal zs t s) : buildT bop uop goal zs.length t s := by
  induction zs generalizing t s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, _, hseq, rfl⟩, htl⟩
      have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        b, hseq ▸ Finset.mem_union_left _ (by simp), hab, z, hz, buildT_subset hb hsub⟩)
    | true =>
      rcases h with ⟨ht, s', ⟨A, rest, ⟨a, rfl, hz⟩, _, hseq, rfl⟩, htl⟩
      have hb := ih htl
      have hsub : insert z rest ⊆ insert z s := Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
      exact Or.inr (Or.inr ⟨ht, a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz, buildT_subset hb hsub⟩)
theorem liveTraceT_card {zs : List (Bool × α)} {t : ℕ} {s : Finset α}
    (h : liveTraceT bop uop goal zs t s) : s.card ≤ zs.length + 1 := by
  induction zs generalizing t s with
  | nil => change s = {goal} at h; simp [h]
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, _, rfl, _⟩, hout, rfl, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a, b} : Finset α) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      simp only [List.length_cons]; omega
    | true =>
      rcases h with ⟨_, s', ⟨A, rest, ⟨a, rfl, _⟩, hout, rfl, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := ih htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a} : Finset α) rest
      simp only [Finset.card_singleton, List.length_cons] at hu ⊢; omega
theorem liveTraceT_separates (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    (huop : ∀ a, ∀ z ∈ uop a, D z → D a)
    {zs : List (Bool × α)} {t : ℕ} {s : Finset α} (h : liveTraceT bop uop goal zs t s) :
    ∃ w ∈ s, D w := by
  induction zs generalizing t s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, _, rfl, hz⟩, _, rfl, rfl⟩, htl⟩
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    | true =>
      rcases h with ⟨_, s', ⟨A, rest, ⟨a, rfl, hz⟩, _, rfl, rfl⟩, htl⟩
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact ⟨a, Finset.mem_union_left _ (by simp), huop a w hz hD⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
theorem liveTraceT_mono0 (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List (Bool × α)} {s : Finset α} (h : liveTraceT bop uop goal zs 0 s) :
    ∃ w ∈ s, D w := by
  induction zs generalizing s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, _, rfl, hz⟩, _, rfl, rfl⟩, htl⟩
      obtain ⟨w, hw, hD⟩ := ih htl
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    | true =>
      rcases h with ⟨ht, _⟩; omega
theorem liveTraceT_tight (D : α → Prop) (hd : D goal)
    (hbop : ∀ a b, ∀ z ∈ bop a b, D z → D a ∨ D b)
    {zs : List (Bool × α)} {t : ℕ} {s : Finset α}
    (h : liveTraceT bop uop goal zs t s) (hc : s.card = zs.length + 1) :
    ∃ w ∈ s, D w := by
  induction zs generalizing t s with
  | nil => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, _, rfl, hz⟩, hout, rfl, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := liveTraceT_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a, b} : Finset α) rest
      have h1 := Finset.card_insert_le a {b}; simp only [Finset.card_singleton] at h1
      have hcard' : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      obtain ⟨w, hw, hD⟩ := ih htl hcard'
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hbop a b w hz hD with ha | hb
        · exact ⟨a, Finset.mem_union_left _ (by simp), ha⟩
        · exact ⟨b, Finset.mem_union_left _ (by simp), hb⟩
      · exact ⟨w, Finset.mem_union_right _ hw, hD⟩
    | true =>
      rcases h with ⟨_, s', ⟨A, rest, ⟨a, rfl, _⟩, hout, rfl, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (Finset.mem_union_right _ hm)
      have ht := liveTraceT_card htl; rw [Finset.card_insert_of_notMem hzr] at ht
      have hu := Finset.card_union_le ({a} : Finset α) rest
      simp only [Finset.card_singleton, List.length_cons] at hu hc; omega
end LiveT
section PorT
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) (goal : ℕ)
def liveStepPorT (ls : ℕ) (s : Finset ℕ) (isUop : Bool) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOkT bop uop isUop A z ∧ (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest
def livePorT : ℕ → List (Bool × ℕ) → ℕ → Finset ℕ → Prop
  | _, [], _, s => s = {goal}
  | ls, (false, z) :: zs, t, s => ∃ s', liveStepPorT bop uop ls s false z s' ∧ livePorT z zs t s'
  | ls, (true, z) :: zs, t, s => 1 ≤ t ∧ ∃ s', liveStepPorT bop uop ls s true z s' ∧ livePorT z zs (t - 1) s'
variable {bop uop goal}
theorem livePorT_to_traceT {ls : ℕ} {zs : List (Bool × ℕ)} {t : ℕ} {s : Finset ℕ}
    (h : livePorT bop uop goal ls zs t s) : liveTraceT bop uop goal zs t s := by
  induction zs generalizing ls t s with
  | nil => exact h
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
      exact ⟨s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
    | true =>
      rcases h with ⟨ht, s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
      exact ⟨ht, s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩
theorem livePorT_mono_t {ls : ℕ} {zs : List (Bool × ℕ)} {t1 t2 : ℕ} {s : Finset ℕ}
    (h : livePorT bop uop goal ls zs t1 s) (hle : t1 ≤ t2) : livePorT bop uop goal ls zs t2 s := by
  induction zs generalizing ls t1 t2 s with
  | nil => exact h
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', hs, htl⟩
      exact ⟨s', hs, ih htl hle⟩
    | true =>
      rcases h with ⟨ht, s', hs, htl⟩
      exact ⟨by omega, s', hs, ih htl (by omega)⟩
theorem livePorT_trim_t {ls : ℕ} {zs : List (Bool × ℕ)} {t : ℕ} {s : Finset ℕ}
    (h : livePorT bop uop goal ls zs t s) : livePorT bop uop goal ls zs (min t zs.length) s := by
  induction zs generalizing ls t s with
  | nil => exact h
  | cons p zs ih =>
    rcases p with ⟨u, z⟩
    cases u with
    | false =>
      rcases h with ⟨s', hs, htl⟩
      exact ⟨s', hs, livePorT_mono_t (ih htl) (by simp only [List.length_cons]; omega)⟩
    | true =>
      rcases h with ⟨ht, s', hs, htl⟩
      have hsub : min (t - 1) zs.length = min t (zs.length + 1) - 1 := by omega
      exact ⟨by simp only [List.length_cons]; omega, s', hs, by simpa [List.length_cons, hsub] using ih htl⟩
lemma swap_or_shortenT {s0 s1 s2 : Finset ℕ} {u1 u2 : Bool} {z1 z2 : ℕ}
    (h1 : liveStepT bop uop s0 u1 z1 s1) (h2 : liveStepT bop uop s1 u2 z2 s2)
    (hnot : ¬ liveStepPorT bop uop z1 s1 u2 z2 s2) :
    (∃ s' ⊆ s0, liveStepT bop uop s' u1 z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStepT bop uop s0 u2 z2 sm ∧ liveStepT bop uop sm u1 z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]
def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False
lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩
lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'
def uopCount : List (Bool × ℕ) → ℕ
  | [] => 0
  | (u, _) :: zs => u.toNat + uopCount zs
lemma uopCount_append (p q : List (Bool × ℕ)) : uopCount (p ++ q) = uopCount p + uopCount q := by
  induction p with
  | nil => simp [uopCount]
  | cons a p ih => rcases a with ⟨u, z⟩; simp [uopCount, ih, Nat.add_assoc]
def traceReachT (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ) :
    List (Bool × ℕ) → Finset ℕ → Finset ℕ → Prop
  | [], s0, s => s = s0
  | (u, z) :: zs, s0, s => ∃ sm, liveStepT bop uop s0 u z sm ∧ traceReachT bop uop zs sm s
lemma traceReachT_append {p q : List (Bool × ℕ)} {s0 s1 s2 : Finset ℕ}
    (h1 : traceReachT bop uop p s0 s1) (h2 : traceReachT bop uop q s1 s2) :
    traceReachT bop uop (p ++ q) s0 s2 := by
  induction p generalizing s0 with
  | nil => subst h1; exact h2
  | cons a p ih =>
    rcases a with ⟨u, z⟩
    rcases h1 with ⟨sm, hs, htr⟩
    exact ⟨sm, hs, ih htr⟩
lemma traceReachT_to_liveTraceT {p q : List (Bool × ℕ)} {t : ℕ} {s0 s1 : Finset ℕ}
    (h1 : traceReachT bop uop p s0 s1) (h2 : liveTraceT bop uop goal q t s1) :
    liveTraceT bop uop goal (p ++ q) (uopCount p + t) s0 := by
  induction p generalizing s0 with
  | nil => subst h1; simpa [uopCount] using h2
  | cons a p ih =>
    rcases a with ⟨u, z⟩
    rcases h1 with ⟨sm, hs, htr⟩
    cases u with
    | false =>
      simpa [uopCount] using ⟨sm, hs, ih htr⟩
    | true =>
      have hsub : 1 + uopCount p + t - 1 = uopCount p + t := by omega
      exact ⟨by simp [uopCount]; omega, sm, hs, by simpa [uopCount, Nat.add_assoc, hsub] using ih htr⟩
lemma traceReachT_reachAvT {p : List (Bool × ℕ)} {av0 s0 s : Finset ℕ}
    (hsub : s0 ⊆ av0) (h : traceReachT bop uop p s0 s) :
    reachAvT bop uop p.length (uopCount p) av0 s := by
  have go : ∀ (p : List (Bool × ℕ)) (u tu : ℕ) (s1 s2 : Finset ℕ),
      reachAvT bop uop u tu av0 s1 → traceReachT bop uop p s1 s2 →
      reachAvT bop uop (u + p.length) (tu + uopCount p) av0 s2 := by
    intro p; induction p with
    | nil => intro u tu s1 s2 hr heq; subst heq; simpa [uopCount] using hr
    | cons a p ih =>
      rcases a with ⟨isU, z⟩
      intro u tu s1 s2 hr ⟨sm, hst, htr⟩
      have hr' := liveStepT_reachAvT hr hst
      have res := ih (u + 1) (tu + isU.toNat) sm s2 hr' htr
      simpa [List.length_cons, uopCount, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using res
  simpa using go p 0 0 s0 s hsub h
lemma suffix_porT_of_min {len_min t_tot : ℕ} {av0 s0 : Finset ℕ} {full_zs : List (Bool × ℕ)}
    (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < len_min → ∀ s ⊆ av0, ¬ liveTraceT bop uop goal zs t_tot s)
    (hmin_lex : ∀ ys, ys.length = len_min →
      (∃ s' ⊆ av0, liveTraceT bop uop goal ys t_tot s') → ¬ listLex (ys.map Prod.snd) (full_zs.map Prod.snd)) :
    ∀ (sfx pfx : List (Bool × ℕ)) (t_rem : ℕ) (s : Finset ℕ),
      pfx ++ sfx = full_zs →
      full_zs.length = len_min →
      uopCount pfx + t_rem ≤ t_tot →
      traceReachT bop uop pfx s0 s →
      liveTraceT bop uop goal sfx t_rem s →
      livePorT bop uop goal ((pfx.map Prod.snd).getLastD 0) sfx t_rem s := by
  intro sfx; induction sfx with
  | nil => intro pfx t_rem s _ _ _ _ htr; exact htr
  | cons p2 sfx ih =>
    rcases p2 with ⟨u2, z2⟩
    intro pfx t_rem s heq_full hlen htb hreach htr
    have hstep_data : (u2 = true → 1 ≤ t_rem) ∧
        ∃ s_next, liveStepT bop uop s u2 z2 s_next ∧ liveTraceT bop uop goal sfx (t_rem - u2.toNat) s_next := by
      cases u2 with
      | false =>
        rcases htr with ⟨s_next, hst2, htl⟩
        exact ⟨(fun h => by cases h), s_next, hst2, by simpa using htl⟩
      | true =>
        rcases htr with ⟨ht1, s_next, hst2, htl⟩
        exact ⟨fun _ => ht1, s_next, hst2, by simpa using htl⟩
    obtain ⟨hu2_t, s_next, hst2, htr_tl⟩ := hstep_data
    have hpor2 : liveStepPorT bop uop ((pfx.map Prod.snd).getLastD 0) s u2 z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons p1 prev_rev =>
        rcases p1 with ⟨u1, z1⟩
        have hp : pfx = prev_rev.reverse ++ [(u1, z1)] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : (pfx.map Prod.snd).getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        have hsplit : ∃ s_prev, traceReachT bop uop prev_rev.reverse s0 s_prev ∧ liveStepT bop uop s_prev u1 z1 s := by
          rw [hp] at hreach
          have go : ∀ L s_cur, traceReachT bop uop (L ++ [(u1, z1)]) s_cur s →
              ∃ s_prev, traceReachT bop uop L s_cur s_prev ∧ liveStepT bop uop s_prev u1 z1 s := by
            intro L; induction L with
            | nil =>
              intro s_cur hr
              simp only [List.nil_append] at hr
              rcases hr with ⟨sm, hs1, hsm⟩
              change s = sm at hsm; subst hsm
              exact ⟨s_cur, rfl, hs1⟩
            | cons a us ihp =>
              rcases a with ⟨ua, za⟩
              intro s_cur hr
              rcases hr with ⟨sm, hsu, htr_u⟩
              obtain ⟨s_prev, htr_p, hst1⟩ := ihp sm htr_u
              exact ⟨s_prev, ⟨sm, hsu, htr_p⟩, hst1⟩
          exact go prev_rev.reverse s0 hreach
        obtain ⟨s_prev, hr_prev, hst1⟩ := hsplit
        have huc_pfx : uopCount pfx = uopCount prev_rev.reverse + u1.toNat := by
          rw [hp, uopCount_append]; simp [uopCount]
        rcases swap_or_shortenT hst1 hst2 hnot with ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAvT bop uop prev_rev.reverse.length (uopCount prev_rev.reverse) av0 s' :=
            reachAvT_subset_right (traceReachT_reachAvT hs0 hr_prev) hs'sub
          have htr_short : liveTraceT bop uop goal ((u1, z1) :: sfx) (u1.toNat + (t_rem - u2.toNat)) s' := by
            cases u1 with
            | false => exact ⟨s_next, hst_short, by simpa using htr_tl⟩
            | true => exact ⟨by simp, s_next, hst_short, by simpa using htr_tl⟩
          have hb_tl := liveTraceT_to_buildT htr_short
          have hb_all := reachAvT_buildT hr_av hb_tl
          have htb' : uopCount prev_rev.reverse + (u1.toNat + (t_rem - u2.toNat)) ≤ t_tot := by
            cases u2 with
            | false => simp at *; omega
            | true => have := hu2_t rfl; simp at *; omega
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_traceT (buildT_mono_t hb_all htb')
          have hlt_t : zs'.length < len_min := by
            rw [← heq_full, hp] at hlen; simp only [List.length_append, List.length_cons, List.length_nil] at hlen hzs'_le ⊢; omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ ((u2, z2) :: (u1, z1) :: sfx)
          have htail_sw : liveTraceT bop uop goal ((u2, z2) :: (u1, z1) :: sfx) (u1.toNat + t_rem) s_prev := by
            cases u2 with
            | false =>
              cases u1 with
              | false => exact ⟨sm, hst_a, s_next, hst_b, by simpa using htr_tl⟩
              | true => exact ⟨sm, hst_a, by simp, s_next, hst_b, by simpa using htr_tl⟩
            | true =>
              have h1 := hu2_t rfl
              cases u1 with
              | false => exact ⟨by simp; omega, sm, hst_a, s_next, hst_b, by simpa using htr_tl⟩
              | true =>
                have hsub : true.toNat + t_rem - 1 - 1 = t_rem - 1 := by simp
                exact ⟨by simp, sm, hst_a, by simp; omega, s_next, hst_b, by simpa [hsub] using htr_tl⟩
          have htr_ys : liveTraceT bop uop goal ys t_tot s0 :=
            liveTraceT_mono_t (traceReachT_to_liveTraceT hr_prev htail_sw) (by omega)
          have hlen_ys : ys.length = len_min := by
            rw [← heq_full, hp] at hlen; simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
          have hlex : listLex (ys.map Prod.snd) (full_zs.map Prod.snd) := by
            have heq : full_zs = prev_rev.reverse ++ ((u1, z1) :: (u2, z2) :: sfx) := by rw [← heq_full, hp]; simp
            rw [heq]; simp only [ys, List.map_append, List.map_cons]
            exact listLex_append_left (prev_rev.reverse.map Prod.snd) (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReachT bop uop (pfx ++ [(u2, z2)]) s0 s_next :=
      traceReachT_append hreach ⟨s_next, hst2, rfl⟩
    have heq' : (pfx ++ [(u2, z2)]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : ((pfx ++ [(u2, z2)]).map Prod.snd).getLastD 0 = z2 := by simp
    have htb' : uopCount (pfx ++ [(u2, z2)]) + (t_rem - u2.toNat) ≤ t_tot := by
      rw [uopCount_append]; simp only [uopCount, Nat.add_zero]
      cases u2 with
      | false => simp at *; omega
      | true => have := hu2_t rfl; simp at *; omega
    have htl_por := ih (pfx ++ [(u2, z2)]) (t_rem - u2.toNat) s_next heq' hlen htb' hreach' htr_tl
    rw [hlast'] at htl_por
    cases u2 with
    | false => exact ⟨s_next, hpor2, by simpa using htl_por⟩
    | true => exact ⟨hu2_t rfl, s_next, hpor2, by simpa using htl_por⟩
theorem exists_min_porT {k t : ℕ} {av0 : Finset ℕ} (h : buildT bop uop goal k t av0) :
    ∃ zs : List (Bool × ℕ), zs.length ≤ k ∧ ∃ s ⊆ av0, livePorT bop uop goal 0 zs t s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_traceT h
  have hex : ∃ n : ℕ, ∃ zs : List (Bool × ℕ), zs.length = n ∧ ∃ s ⊆ av0, liveTraceT bop uop goal zs t s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let n := Nat.find hex
  have hn_le : n ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have hn_spec : ∃ xs : List ℕ, xs.length = n ∧
      ∃ zs : List (Bool × ℕ), zs.map Prod.snd = xs ∧ ∃ s ⊆ av0, liveTraceT bop uop goal zs t s := by
    obtain ⟨zs, hlen, s, hs, htr⟩ := Nat.find_spec hex
    exact ⟨zs.map Prod.snd, by simp [hlen, n], zs, rfl, s, hs, htr⟩
  have hmin_len : ∀ zs, zs.length < n → ∀ s ⊆ av0, ¬ liveTraceT bop uop goal zs t s :=
    fun zs hlt s hs htr => Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨xs, _, ⟨zs, hmap, s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min n (fun xs => ∃ zs : List (Bool × ℕ), zs.map Prod.snd = xs ∧ ∃ s ⊆ av0, liveTraceT bop uop goal zs t s) hn_spec
  have hzs_len : zs.length = n := by
    have := congrArg List.length hmap; simp only [List.length_map] at this; omega
  have hmin_lex : ∀ ys, ys.length = n → (∃ s' ⊆ av0, liveTraceT bop uop goal ys t s') →
      ¬ listLex (ys.map Prod.snd) (zs.map Prod.snd) := by
    intro ys hyl hpy
    rw [hmap]
    exact hlex_min (ys.map Prod.snd) (by simp [hyl]) ⟨ys, rfl, hpy⟩
  refine ⟨zs, hzs_len ▸ hn_le, s, hs, ?_⟩
  have hpor := suffix_porT_of_min hs hmin_len hmin_lex zs [] t s rfl hzs_len (by simp [uopCount]) rfl htr
  simpa using hpor
end PorT
section PackedAndPerm
def pack60 (hi lo : ℕ) : ℕ := Nat.lor (Nat.shiftLeft hi 60) lo
def m60Of (P : ℕ) : ℕ := Nat.sub (Nat.shiftLeft 1 P) 1
lemma m60Of_eq (P : ℕ) : m60Of P = 2 ^ P - 1 := by
  unfold m60Of; change (1 <<< P) - 1 = 2 ^ P - 1; rw [Nat.shiftLeft_eq, Nat.one_mul]
def packedGuard : ℕ → ℕ
  | 0 => 0
  | L + 1 => 32 + 64 * packedGuard L
def packedBInit (K : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (_, lb) :: rest => (32 + K - lb) + 64 * packedBInit K rest
def laneVal (x l : ℕ) : ℕ := (x >>> (6 * l)) &&& 63
lemma laneVal_eq (x l : ℕ) : laneVal x l = (x / 64 ^ l) % 64 := by
  unfold laneVal
  have h63 : (63 : ℕ) = 2 ^ 6 - 1 := by decide
  have h64 : (64 : ℕ) ^ l = 2 ^ (6 * l) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [Nat.shiftRight_eq_div_pow, h63, Nat.and_two_pow_sub_one_eq_mod, h64]
lemma laneVal_zero (x : ℕ) : laneVal x 0 = x % 64 := by rw [laneVal_eq]; simp
lemma laneVal_succ (x l : ℕ) : laneVal x (l + 1) = laneVal (x / 64) l := by
  rw [laneVal_eq, laneVal_eq, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
lemma laneVal_lt64 (x l : ℕ) : laneVal x l < 64 := by
  rw [laneVal_eq]; exact Nat.mod_lt _ (by decide)
lemma laneVal_eq_zero_of_lt {x L l : ℕ} (hx : x < 64 ^ L) (hl : L ≤ l) : laneVal x l = 0 := by
  rw [laneVal_eq]
  have hle : 64 ^ L ≤ 64 ^ l := Nat.pow_le_pow_right (by decide) hl
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma laneVal_land (x y l : ℕ) : laneVal (x &&& y) l = laneVal x l &&& laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_lor (x y l : ℕ) : laneVal (x ||| y) l = laneVal x l ||| laneVal y l := by
  unfold laneVal
  apply Nat.eq_of_testBit_eq; intro r
  simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_shiftRight]
  cases x.testBit (6 * l + r) <;> cases y.testBit (6 * l + r) <;> cases (63 : ℕ).testBit r <;> rfl
lemma laneVal_add_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal x l + laneVal y l < 64) →
    x + y < 64 ^ L ∧ ∀ l < L, laneVal (x + y) l = laneVal x l + laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hsum
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : x % 64 + y % 64 < 64 := by simpa [laneVal_zero] using hsum 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (x / 64) l + laneVal (y / 64) l < 64 := fun l hl => by
      simpa [laneVal_succ] using hsum (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hdiv : (x + y) / 64 = x / 64 + y / 64 := by omega
    have hmod : (x + y) % 64 = x % 64 + y % 64 := by omega
    refine ⟨?_, fun l hl => ?_⟩
    · have : 64 ^ (L + 1) = 64 * 64 ^ L := by rw [Nat.pow_succ, Nat.mul_comm]
      omega
    · cases l with
      | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
      | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_sub_packed : ∀ (L x y : ℕ), x < 64 ^ L → y < 64 ^ L →
    (∀ l < L, laneVal y l ≤ laneVal x l) →
    x - y < 64 ^ L ∧ ∀ l < L, laneVal (x - y) l = laneVal x l - laneVal y l := by
  intro L; induction L with
  | zero =>
    intro x y hx hy _
    have hx0 : x = 0 := by simp at hx; omega
    have hy0 : y = 0 := by simp at hy; omega
    subst hx0 hy0; exact ⟨by decide, fun l hl => by omega⟩
  | succ L ih =>
    intro x y hx hy hle
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hy' : y / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hy)
    have h0 : y % 64 ≤ x % 64 := by simpa [laneVal_zero] using hle 0 (Nat.zero_lt_succ L)
    have htail : ∀ l < L, laneVal (y / 64) l ≤ laneVal (x / 64) l := fun l hl => by
      simpa [laneVal_succ] using hle (l + 1) (Nat.succ_lt_succ hl)
    obtain ⟨hlt', hl_eq⟩ := ih (x / 64) (y / 64) hx' hy' htail
    have hge_div : y / 64 ≤ x / 64 := by
      by_contra hlt
      have hgt : x / 64 < y / 64 := Nat.lt_of_not_le hlt
      have : ∀ (k a b : ℕ), a < 64 ^ k → b < 64 ^ k → (∀ l < k, laneVal b l ≤ laneVal a l) → b ≤ a := by
        intro k; induction k with
        | zero => intro a b ha hb _; simp at ha hb; omega
        | succ k ihk =>
          intro a b ha hb h
          have ha' : a / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using ha)
          have hb' : b / 64 < 64 ^ k := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hb)
          have hhd : b % 64 ≤ a % 64 := by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ k)
          have htl := ihk (a / 64) (b / 64) ha' hb' (fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl))
          omega
      exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
    have hdiv : (x - y) / 64 = x / 64 - y / 64 := by omega
    have hmod : (x - y) % 64 = x % 64 - y % 64 := by omega
    refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx, fun l hl => ?_⟩
    cases l with
    | zero => rw [laneVal_zero, laneVal_zero, laneVal_zero, hmod]
    | succ l => rw [laneVal_succ, laneVal_succ, laneVal_succ, hdiv]; exact hl_eq l (Nat.lt_of_succ_lt_succ hl)
lemma packedGuard_lt (L : ℕ) : packedGuard L < 64 ^ L := by
  induction L with
  | zero => decide
  | succ L ih => unfold packedGuard; rw [Nat.pow_succ, Nat.mul_comm]; omega
lemma laneVal_packedGuard (L l : ℕ) (hl : l < L) : laneVal (packedGuard L) l = 32 := by
  induction L generalizing l with
  | zero => omega
  | succ L ih =>
    unfold packedGuard
    cases l with
    | zero => rw [laneVal_zero]; omega
    | succ l =>
      rw [laneVal_succ]
      have hdiv : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
      rw [hdiv]; exact ih l (Nat.lt_of_succ_lt_succ hl)
lemma laneVal_guard_iff : ∀ (L x : ℕ), x < 64 ^ L →
    (x &&& packedGuard L = packedGuard L ↔ ∀ l < L, 32 ≤ laneVal x l) := by
  intro L; induction L with
  | zero =>
    intro x hx
    have hx0 : x = 0 := by simp at hx; omega
    subst hx0; simp [packedGuard]
  | succ L ih =>
    intro x hx
    have hx' : x / 64 < 64 ^ L := Nat.div_lt_of_lt_mul (by simpa [Nat.pow_succ, Nat.mul_comm] using hx)
    have hsplit : ∀ a b : ℕ, (a &&& b = b) ↔ (a % 64 &&& b % 64 = b % 64 ∧ (a / 64) &&& (b / 64) = b / 64) := by
      intro a b
      constructor
      · intro h; constructor
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
          by_cases hr : r < 6
          · simp only [hr, decide_true, Bool.true_and]; rw [← Nat.testBit_land, h]
          · simp [hr]
        · apply Nat.eq_of_testBit_eq; intro r
          have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, ← Nat.testBit_land, h]
      · rintro ⟨hlo, hhi⟩
        apply Nat.eq_of_testBit_eq; intro r
        by_cases hr : r < 6
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have h1 := congrArg (fun n => n.testBit r) hlo
          rw [Nat.testBit_land, h64, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow] at h1
          simp only [hr, decide_true, Bool.true_and] at h1
          rw [Nat.testBit_land]; exact h1
        · have h64 : (64 : ℕ) = 2 ^ 6 := by decide
          have hr' : r = (r - 6) + 6 := by omega
          have h1 := congrArg (fun n => n.testBit (r - 6)) hhi
          rw [Nat.testBit_land, h64, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow] at h1
          rw [hr', Nat.testBit_land]; exact h1
    rw [hsplit]
    unfold packedGuard
    have hm : (32 + 64 * packedGuard L) % 64 = 32 := by omega
    have hd : (32 + 64 * packedGuard L) / 64 = packedGuard L := by omega
    rw [hm, hd, ih (x / 64) hx']
    have hbit32 : ∀ v < 64, (v &&& 32 = 32 ↔ 32 ≤ v) := by decide
    rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
    constructor
    · rintro ⟨h0, htl⟩ l hl
      cases l with
      | zero => rw [laneVal_zero]; exact h0
      | succ l => rw [laneVal_succ]; exact htl l (Nat.lt_of_succ_lt_succ hl)
    · intro h; exact ⟨by simpa [laneVal_zero] using h 0 (Nat.zero_lt_succ L),
        fun l hl => by simpa [laneVal_succ] using h (l + 1) (Nat.succ_lt_succ hl)⟩
lemma lt_64_pow_land_left {x y L : ℕ} (hx : x < 64 ^ L) : x &&& y < 64 ^ L :=
  lt_of_le_of_lt Nat.and_le_left hx
lemma lt_64_pow_lor {x y L : ℕ} (hx : x < 64 ^ L) (hy : y < 64 ^ L) : x ||| y < 64 ^ L := by
  have h64 : (64 : ℕ) ^ L = 2 ^ (6 * L) := by
    have : (64 : ℕ) = 2 ^ 6 := by decide
    rw [this, ← Nat.pow_mul]
  rw [h64] at hx hy ⊢
  exact Nat.or_lt_two_pow hx hy
lemma bit01_or {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u ||| v) ≤ 1 ∧ ((u ||| v) = 1 → u = 1 ∨ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) : (u &&& v) ≤ 1 ∧ ((u &&& v) = 1 → u = 1 ∧ v = 1) := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
lemma bit01_and_add {x y : ℕ} (hx : x ≤ 1) (hy : y ≤ 1) :
    (x = 0 ∧ y = 0 → (x &&& y) = 0 ∧ x + y = 0) ∧
    (x = 1 ∨ y = 1 → x + y = (x &&& y) + 1) := by
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_closed_and {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa ||| ba) ||| (ab &&& bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_closed_or {aa ab ba bb : ℕ} (h1 : aa ≤ 1) (h2 : ab ≤ 1) (h3 : ba ≤ 1) (h4 : bb ≤ 1) :
    ((aa ||| ab) &&& (ba ||| bb)) ≤ ((aa &&& ba) ||| (ab ||| bb)) := by
  rcases (by omega : aa = 0 ∨ aa = 1) with rfl | rfl <;> rcases (by omega : ab = 0 ∨ ab = 1) with rfl | rfl <;>
  rcases (by omega : ba = 0 ∨ ba = 1) with rfl | rfl <;> rcases (by omega : bb = 0 ∨ bb = 1) with rfl | rfl <;> decide
lemma bit01_le1_and {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u ||| x) ||| (v &&& y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma bit01_le1_or {u v x y : ℕ} (h1 : u ≤ 1) (h2 : v ≤ 1) (h3 : x ≤ 1) (h4 : y ≤ 1) :
    ((u &&& x) ||| (v ||| y)) ≤ 1 := by
  rcases (by omega : u = 0 ∨ u = 1) with rfl | rfl <;> rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;>
  rcases (by omega : x = 0 ∨ x = 1) with rfl | rfl <;> rcases (by omega : y = 0 ∨ y = 1) with rfl | rfl <;> decide
lemma packedBInit_props_v3 (K : ℕ) (lanes : List (ℕ × ℕ))
    (hK : K ≤ 15) (hLb : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31) :
    packedBInit K lanes < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (packedBInit K lanes) l = 32 + K - (lanes.getD l (0, 0)).2 := by
  induction lanes with
  | nil => exact ⟨by simp [packedBInit], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    have hp := hLb p (by simp)
    obtain ⟨hlt, hl_eq⟩ := ih (fun q hq => hLb q (List.mem_cons_of_mem _ hq))
    have hval : 32 + K - p.2 < 64 := by omega
    unfold packedBInit
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; omega
    · cases l with
      | zero => rw [laneVal_zero]; simp only [List.getD_cons_zero]; omega
      | succ l =>
        rw [laneVal_succ]
        have hdiv : ((32 + K - p.2) + 64 * packedBInit K rest) / 64 = packedBInit K rest := by omega
        rw [hdiv]; simpa [List.getD_cons_succ] using hl_eq l (Nat.lt_of_succ_lt_succ hl)
def swapIdx (i j k : ℕ) : ℕ :=
  if k = i then j else if k = j then i else k
lemma swapIdx_invol (i j k : ℕ) : swapIdx i j (swapIdx i j k) = k := by
  unfold swapIdx
  by_cases h1 : k = i
  · subst k; by_cases h2 : j = i <;> simp [h2]
  · by_cases h2 : k = j
    · subst k; simp [h1]
    · simp [h1, h2]
def swapGateWord (i j w : ℕ) : ℕ :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2 ^ i) ||| (2 ^ j))
theorem swapGateWord_bit (i j w k : ℕ) :
    (swapGateWord i j w).testBit k = w.testBit (swapIdx i j k) := by
  by_cases eqij : i = j
  · subst j; unfold swapGateWord swapIdx; split_ifs <;> simp_all
  by_cases ki : k = i
  · subst k; simp only [swapIdx, ↓reduceIte]
    by_cases h : w.testBit i = w.testBit j
    · simp only [swapGateWord, h, ↓reduceIte]
    · simp only [swapGateWord, h, ↓reduceIte, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k; simp only [swapIdx, ki, ↓reduceIte]
    by_cases h : w.testBit i = w.testBit j
    · simp only [swapGateWord, h, ↓reduceIte]
    · simp only [swapGateWord, h, ↓reduceIte, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · simp only [swapIdx, ki, kj, ↓reduceIte]
    unfold swapGateWord; split
    · rfl
    · simp [Nat.testBit_xor,
        Nat.testBit_two_pow_of_ne (Ne.symm ki), Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord : List (ℕ × ℕ) → ℕ → ℕ
  | [], w => w
  | (i, j) :: xs, w => swapGateWord i j (permGateWord xs w)
def permIdx : List (ℕ × ℕ) → ℕ → ℕ
  | [], k => k
  | (i, j) :: xs, k => permIdx xs (swapIdx i j k)
def permIdxInv : List (ℕ × ℕ) → ℕ → ℕ
  | [], k => k
  | (i, j) :: xs, k => swapIdx i j (permIdxInv xs k)
lemma permIdx_right_inv (xs : List (ℕ × ℕ)) : ∀ k, permIdx xs (permIdxInv xs k) = k := by
  induction xs with
  | nil => intro k; rfl
  | cons p xs ih => rcases p with ⟨i, j⟩; intro k; simp [permIdx, permIdxInv, swapIdx_invol, ih]
theorem permGateWord_bit (xs : List (ℕ × ℕ)) (w k : ℕ) :
    (permGateWord xs w).testBit k = w.testBit (permIdx xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih => rcases p with ⟨i, j⟩; exact (swapGateWord_bit i j _ k).trans (ih _)
theorem permGateWord_inj (xs : List (ℕ × ℕ)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun z : ℕ => z.testBit (permIdxInv xs k)) eq
  rw [permGateWord_bit, permGateWord_bit, permIdx_right_inv] at hk
  exact hk
theorem permGateWord_and (xs : List (ℕ × ℕ)) (a b : ℕ) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [permGateWord_bit, Nat.testBit_land]
theorem permGateWord_or (xs : List (ℕ × ℕ)) (a b : ℕ) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [permGateWord_bit, Nat.testBit_lor]
theorem permGateWord_xor (xs : List (ℕ × ℕ)) (a b : ℕ) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq; intro j; simp only [permGateWord_bit, Nat.testBit_xor]
theorem permGateWord_zero (xs : List (ℕ × ℕ)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro j; simp [permGateWord_bit]
def bopM (M a b : ℕ) : Finset ℕ := ({a &&& b, a ||| b} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
def uopM (M a : ℕ) : Finset ℕ := ({M ^^^ a} : Finset ℕ).filter (fun z => z ≠ 0 ∧ z ≠ M)
theorem permGateWord_buildT (xs : List (ℕ × ℕ)) (m g k t : ℕ) (s : Finset ℕ) :
    buildT (bopM m) (uopM m) g k t s →
    buildT (bopM (permGateWord xs m)) (uopM (permGateWord xs m))
      (permGateWord xs g) k t (s.image (permGateWord xs)) := by
  let f := permGateWord xs
  have fi : Function.Injective f := permGateWord_inj xs
  have z0 : f 0 = 0 := permGateWord_zero xs
  have proper {x : ℕ} (hn : x ≠ 0 ∧ x ≠ m) : f x ≠ 0 ∧ f x ≠ f m :=
    ⟨fun eq => hn.1 (fi (eq.trans z0.symm)), fun eq => hn.2 (fi eq)⟩
  induction k generalizing t s with
  | zero => intro h; exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rintro (skip | ⟨a, ha, b, hb, ne, z, hz, next⟩ | ⟨ht, a, ha, z, hz, next⟩)
    · exact Or.inl (ih t s skip)
    · obtain ⟨member, pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
        fun e => ne (fi e), f z, Finset.mem_filter.mpr ⟨?_, proper pr⟩, ?_⟩)
      · rcases Finset.mem_insert.mp member with rfl | h
        · exact Finset.mem_insert.mpr (Or.inl (permGateWord_and xs a b))
        · rcases Finset.mem_singleton.mp h with rfl
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (permGateWord_or xs a b)))
      · simpa only [Finset.image_insert] using ih t _ next
    · obtain ⟨member, pr⟩ := Finset.mem_filter.mp hz
      refine Or.inr (Or.inr ⟨ht, f a, Finset.mem_image_of_mem f ha, f z,
        Finset.mem_filter.mpr ⟨?_, proper pr⟩, ?_⟩)
      · rcases Finset.mem_singleton.mp member with rfl
        exact Finset.mem_singleton.mpr (permGateWord_xor xs m a)
      · simpa only [Finset.image_insert] using ih (t - 1) _ next
theorem permSubRefuteTBy (xs : List (ℕ × ℕ)) (TARGET_FULL : ℕ) (avM : ℕ → Finset ℕ)
    {src dst k t : ℕ}
    (maskOK : permGateWord xs dst = src)
    (goalOK : permGateWord xs (TARGET_FULL &&& dst) = TARGET_FULL &&& src)
    (inputsOK : (avM dst).image (permGateWord xs) = avM src)
    (lower : ¬ buildT (bopM src) (uopM src) (TARGET_FULL &&& src) k t (avM src)) :
    ¬ buildT (bopM dst) (uopM dst) (TARGET_FULL &&& dst) k t (avM dst) := by
  intro witness
  have transferred := permGateWord_buildT xs dst (TARGET_FULL &&& dst) k t (avM dst) witness
  rw [maskOK, goalOK, inputsOK] at transferred
  exact lower transferred
def inAvailM (M : ℕ) (av : Finset ℕ) (x : ℕ) : Prop := x = 0 ∨ x = M ∨ x ∈ av
lemma bopM_comm (M a b : ℕ) : bopM M a b = bopM M b a := by
  simp [bopM, Nat.and_comm, Nat.or_comm, Finset.pair_comm]
lemma restrict_and (M a b : ℕ) : (a &&& b) &&& M = (a &&& M) &&& (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_or (M a b : ℕ) : (a ||| b) &&& M = (a &&& M) ||| (b &&& M) := by
  apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]
  cases a.testBit r <;> cases b.testBit r <;> cases M.testBit r <;> rfl
lemma restrict_xor {M M' : ℕ} (hsub : M' &&& M = M') (a : ℕ) : (M ^^^ a) &&& M' = M' ^^^ (a &&& M') := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) hsub
  simp only [Nat.testBit_land, Nat.testBit_xor] at hm ⊢
  revert hm; cases M'.testBit r <;> cases M.testBit r <;> cases a.testBit r <;> simp
lemma lor_M_of_sub {M x : ℕ} (h : x &&& M = x) : x ||| M = M := by
  apply Nat.eq_of_testBit_eq; intro r
  have hm := congrArg (fun n => n.testBit r) h
  simp only [Nat.testBit_land, Nat.testBit_lor] at hm ⊢
  revert hm; cases x.testBit r <;> cases M.testBit r <;> simp
lemma restrict_step_bop {M M' : ℕ} (av : Finset ℕ) {a b z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hb : inAvailM M' av (b &&& M'))
    (hz : z ∈ bopM M a b) :
    inAvailM M' av (z &&& M') ∨
    (∃ a' ∈ av, ∃ b' ∈ av, a' ≠ b' ∧ (z &&& M') ∈ bopM M' a' b') := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  by_cases h0 : z &&& M' = 0
  · exact Or.inl (Or.inl h0)
  · by_cases h1 : z &&& M' = M'
    · exact Or.inl (Or.inr (Or.inl h1))
    · rcases hz.1 with rfl | rfl
      · rw [restrict_and] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · simp [ha0] at h0
        · left; rw [ha1, Nat.and_comm, restrict_and]; simpa [Nat.and_self] using hb
        · rcases hb with hb0 | hb1 | hbm
          · simp [hb0] at h0
          · left; rw [hb1, Nat.and_assoc, Nat.and_self]; exact Or.inr (Or.inr ham)
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.and_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
      · rw [restrict_or] at h0 h1 ⊢
        rcases ha with ha0 | ha1 | ham
        · left; rw [ha0, Nat.zero_or]; exact hb
        · rw [ha1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
          exact absurd rfl h1
        · rcases hb with hb0 | hb1 | hbm
          · left; rw [hb0, Nat.or_zero]; exact Or.inr (Or.inr ham)
          · rw [hb1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])] at h1
            exact absurd rfl h1
          · by_cases he : a &&& M' = b &&& M'
            · left; rw [he, Nat.or_self]; exact Or.inr (Or.inr hbm)
            · exact Or.inr ⟨a &&& M', ham, b &&& M', hbm, he,
                Finset.mem_filter.mpr ⟨by simp, h0, h1⟩⟩
lemma restrict_step_uop {M M' : ℕ} (hsub : M' &&& M = M') (av : Finset ℕ) {a z : ℕ}
    (ha : inAvailM M' av (a &&& M')) (hz : z ∈ uopM M a) :
    inAvailM M' av (z &&& M') ∨ (∃ a' ∈ av, (z &&& M') ∈ uopM M' a') := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  rw [restrict_xor hsub]
  rcases ha with ha0 | ha1 | ham
  · left; right; left; simp [ha0]
  · left; left; simp [ha1]
  · by_cases h0 : M' ^^^ (a &&& M') = 0
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : M' ^^^ (a &&& M') = M'
      · exact Or.inl (Or.inr (Or.inl h1))
      · exact Or.inr ⟨a &&& M', ham, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, h0, h1⟩⟩
def isFlatOn (M' w : ℕ) : Bool := decide (w &&& M' = 0 ∨ w &&& M' = M')
lemma isFlatOn_iff (M' w : ℕ) : isFlatOn M' w = true ↔ (w &&& M' = 0 ∨ w &&& M' = M') := by
  unfold isFlatOn; simp
theorem liveTraceT_proj_submat {M M' target : ℕ} (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M') :
    ∀ (zs : List (Bool × ℕ)) (t : ℕ) (s : Finset ℕ) (av : Finset ℕ),
      liveTraceT (bopM M) (uopM M) target zs t s →
      (∀ w ∈ s, inAvailM M' av (w &&& M')) →
      ∃ m, m + (s.filter (fun w => isFlatOn M' w = true)).card ≤ zs.length ∧
        buildT (bopM M') (uopM M') (target &&& M') m t av := by
  intro zs; induction zs with
  | nil =>
    intro t s av htr hinv
    change s = {target} at htr; subst htr
    have hnf : isFlatOn M' target = false := by
      cases h : isFlatOn M' target
      · rfl
      · rcases (isFlatOn_iff M' target).mp h with h0 | h1
        · exact absurd h0 ht0
        · exact absurd h1 ht1
    have hfc : ({target} : Finset ℕ).filter (fun w => isFlatOn M' w = true) = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; simp [hnf]
    refine ⟨0, by simp [hfc], ?_⟩
    rcases hinv target (Finset.mem_singleton_self _) with h0 | h1 | hm
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hm
  | cons p zs ih =>
    rcases p with ⟨isUop, z⟩
    intro t s av htr hinv
    cases isUop with
    | false =>
      rcases htr with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have hb_mem : b ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hb_inv := hinv b hb_mem
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card +
          (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
        rw [hs, Finset.filter_union]
        have hu := Finset.card_union_le (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true))
          (rest.filter (fun w => isFlatOn M' w = true))
        have hpair : (({a, b} : Finset ℕ).filter (fun w => isFlatOn M' w = true)).card ≤
            (if isFlatOn M' a = true then 1 else 0) + (if isFlatOn M' b = true then 1 else 0) := by
          rw [Finset.filter_insert, Finset.filter_singleton]
          split_ifs
          · exact le_trans (Finset.card_insert_le _ _) (by simp)
          · simp
          · simp
          · simp
        omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' z = true then 1 else 0) := by
        rw [Finset.filter_insert]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      have hboth_flat : isFlatOn M' a = true → isFlatOn M' b = true → isFlatOn M' z = true := by
        intro hfa hfb
        rw [isFlatOn_iff] at hfa hfb ⊢
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz.1 with rfl | rfl
        · rw [restrict_and]; rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
        · rw [restrict_or]; rcases hfa with h1 | h1 <;> rcases hfb with h2 | h2 <;> simp [h1, h2]
      by_cases htriv : isFlatOn M' a = true ∨ isFlatOn M' b = true ∨ isFlatOn M' z = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases htriv with hfa | hfb | hfz
          · rcases (isFlatOn_iff M' a).mp hfa with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.zero_or]; exact hb_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hb_inv
              · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' b).mp hfb with h0 | h1
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h0]; left; simp
              · rw [restrict_or, h0, Nat.or_zero]; exact ha_inv
            · simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz.1 with rfl | rfl
              · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact ha_inv
              · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
          · rcases (isFlatOn_iff M' z).mp hfz with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih t (insert z rest) av htl hinv'
        refine ⟨m', ?_, hb'⟩
        simp only [List.length_cons]
        cases hfa : isFlatOn M' a <;> cases hfb : isFlatOn M' b
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · simp only [hfa, hfb, Bool.false_eq_true, ↓reduceIte] at hcard_s hcard_s'; omega
        · have hfz := hboth_flat hfa hfb
          simp only [hfa, hfb, hfz, ↓reduceIte] at hcard_s hcard_s'; omega
      · push Not at htriv
        obtain ⟨hfa, hfb, hfz⟩ := htriv
        have hfa' : isFlatOn M' a = false := Bool.eq_false_iff.mpr hfa
        have hfb' : isFlatOn M' b = false := Bool.eq_false_iff.mpr hfb
        have hfz' : isFlatOn M' z = false := Bool.eq_false_iff.mpr hfz
        simp only [hfa', hfb', hfz', Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hcard_s hcard_s'
        rcases restrict_step_bop av ha_inv hb_inv hz with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hbm'⟩ := ih t (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, hbm'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hbm'⟩ := ih t (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inl ⟨a', ha', b', hb', hab', z &&& M', hz', hbm'⟩)⟩
    | true =>
      rcases htr with ⟨ht, s', ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hinv_rest : ∀ w ∈ rest, inAvailM M' av (w &&& M') := fun w hw =>
        hinv w (hs ▸ Finset.mem_union_right _ hw)
      have ha_mem : a ∈ s := hs ▸ Finset.mem_union_left _ (by simp)
      have ha_inv := hinv a ha_mem
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      have hflat_eq : isFlatOn M' z = isFlatOn M' a := by
        rw [hzeq, Bool.eq_iff_iff, isFlatOn_iff, isFlatOn_iff, restrict_xor hsub]
        constructor
        · rintro (h0 | h1)
          · right; have := congrArg (M' ^^^ ·) h0; simpa [← Nat.xor_assoc] using this
          · left; have := congrArg (M' ^^^ ·) h1; simpa [← Nat.xor_assoc] using this
        · rintro (h0 | h1)
          · right; simp [h0]
          · left; simp [h1]
      have hcard_s : (s.filter (fun w => isFlatOn M' w = true)).card ≤
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [hs, Finset.filter_union, Finset.filter_singleton]
        have hu := Finset.card_union_le (if isFlatOn M' a = true then {a} else ∅)
          (rest.filter (fun w => isFlatOn M' w = true))
        split_ifs at hu ⊢ <;> simp only [Finset.card_singleton, Finset.card_empty] at hu <;> omega
      have hcard_s' : ((insert z rest).filter (fun w => isFlatOn M' w = true)).card =
          (rest.filter (fun w => isFlatOn M' w = true)).card + (if isFlatOn M' a = true then 1 else 0) := by
        rw [Finset.filter_insert, hflat_eq]
        split_ifs with hf
        · rw [Finset.card_insert_of_notMem (fun hm => hzr (Finset.mem_filter.mp hm).1)]
        · simp
      by_cases hfa : isFlatOn M' a = true
      · have hz_in : inAvailM M' av (z &&& M') := by
          rcases (isFlatOn_iff M' z).mp (hflat_eq ▸ hfa) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
          (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
        obtain ⟨m', hm', hb'⟩ := ih (t - 1) (insert z rest) av htl hinv'
        exact ⟨m', by simp only [List.length_cons]; omega, buildT_mono_t hb' (by omega)⟩
      · rcases restrict_step_uop hsub av ha_inv hz with hz_in | ⟨a', ha', hz'⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' av (w &&& M') := fun w hw =>
            (Finset.mem_insert.mp hw).elim (fun he => he ▸ hz_in) (hinv_rest w)
          obtain ⟨m', hm', hb'⟩ := ih (t - 1) (insert z rest) av htl hinv'
          exact ⟨m', by simp only [List.length_cons]; omega, buildT_mono_t hb' (by omega)⟩
        · have hinv' : ∀ w ∈ insert z rest, inAvailM M' (insert (z &&& M') av) (w &&& M') := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
            · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
            · rcases hinv_rest w hw' with h0 | h1 | hm
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
              · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          obtain ⟨m', hm', hb'⟩ := ih (t - 1) (insert z rest) (insert (z &&& M') av) htl hinv'
          exact ⟨m' + 1, by simp only [List.length_cons]; omega,
            Or.inr (Or.inr ⟨ht, a', ha', z &&& M', hz', hb'⟩)⟩
def enc : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * enc l
theorem testBit_enc (l : List Bool) (i : ℕ) : (enc l).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp [enc]
  | cons b l ih =>
    cases i with
    | zero => simp only [enc, Nat.testBit_zero, List.getD_cons_zero]; cases b <;> simp
    | succ i =>
      rw [Nat.testBit_add_one, List.getD_cons_succ, ← ih i]
      congr 1; simp only [enc]; cases b
      · simp
      · simp; omega
def loOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.1)
def hiOf (pairs : List (ℕ × ℕ)) (w : ℕ) : ℕ := enc (pairs.map fun pq => w.testBit pq.2)
lemma getD_map_bool {α : Type} (l : List α) (f : α → Bool) (r : ℕ) :
    (l.map f).getD r false = if h : r < l.length then f l[r] else false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < l.length
  · simp [h]
  · simp [h]
lemma testBit_loOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (loOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].1 else false := by
  rw [loOf, testBit_enc, getD_map_bool]
lemma testBit_hiOf (pairs : List (ℕ × ℕ)) (w r : ℕ) :
    (hiOf pairs w).testBit r = if h : r < pairs.length then w.testBit pairs[r].2 else false := by
  rw [hiOf, testBit_enc, getD_map_bool]
lemma loOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a &&& b) = loOf pairs a &&& loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma loOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : loOf pairs (a ||| b) = loOf pairs a ||| loOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_loOf, testBit_loOf, testBit_loOf]
  split_ifs <;> simp
lemma hiOf_and (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a &&& b) = hiOf pairs a &&& hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_land, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma hiOf_or (pairs : List (ℕ × ℕ)) (a b : ℕ) : hiOf pairs (a ||| b) = hiOf pairs a ||| hiOf pairs b := by
  apply Nat.eq_of_testBit_eq; intro r; rw [Nat.testBit_lor, testBit_hiOf, testBit_hiOf, testBit_hiOf]
  split_ifs <;> simp
lemma loOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.1 = true) (a : ℕ) :
    loOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ loOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_loOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
lemma hiOf_xor {M : ℕ} {pairs : List (ℕ × ℕ)} (hM : ∀ pq ∈ pairs, M.testBit pq.2 = true) (a : ℕ) :
    hiOf pairs (M ^^^ a) = (2 ^ pairs.length - 1) ^^^ hiOf pairs a := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_hiOf, testBit_hiOf]
  by_cases hr : r < pairs.length
  · simp [hr, Nat.testBit_xor, hM _ (List.getElem_mem hr)]
  · simp [hr]
def mkPairs (M target : ℕ) (cells : List ℕ) : List (ℕ × ℕ) :=
  (cells.filter fun b => M.testBit b && target.testBit b).flatMap fun p =>
    (cells.filter fun b => M.testBit b && !target.testBit b).map fun q => (p, q)
lemma valid_mkPairs (M target : ℕ) (cells : List ℕ) :
    ∀ pq ∈ mkPairs M target cells,
      M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := by
  intro pq hpq
  simp only [mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hpq
  rcases hpq with ⟨p, ⟨_, hMp, htp⟩, q, ⟨_, hMq, htq⟩, rfl⟩
  exact ⟨hMp, htp, hMq, htq⟩
end PackedAndPerm
section UnifiedFastEval
structure W where
  tt : ℕ
  lo : ℕ
  hi : ℕ
  s0 : ℕ
  s1 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  deriving DecidableEq
structure St where
  ls : ℕ
  nt : Bool
  pz : ℕ
  ws : List W
  deriving DecidableEq
def st (n : ℕ) (f : ℕ → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) n
def stT {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n
def orB (x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y true x
def porOk (ls a b s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
        true (Nat.beq b ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def porOk1 (ls a s : ℕ) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (Nat.ble s ls))
      true (Nat.beq a ls))
    true (Nat.beq ls 0)
def wsep (d : Bool) (w : W) : ℕ := Bool.rec (motive := fun _ => ℕ) w.s0 w.s1 d
def ncuts (d : Bool) (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun w _ ih => Nat.lor (wsep d w) ih) ws
def disjPairGo (m60 : ℕ) (ws : List W) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun r0 sA => Nat.beq (Nat.lor r0 sA) m60)
    (fun w tl ih =>
      stT (Nat.land w.hi w.s1) (fun wA =>
      stT (ncuts true tl) (fun suf =>
      fun r0 sA =>
        Bool.rec (motive := fun _ => Bool)
          (st (Nat.lor r0 w.s0) (fun r1 =>
           st (Nat.lor sA wA) (fun s1 =>
             Bool.rec (motive := fun _ => Bool)
               (Bool.rec (motive := fun _ => Bool)
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                   (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60)))
                 (Bool.rec (motive := fun _ => Bool) false (ih r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) m60))
                 (Nat.beq s1 sA))
               (Bool.rec (motive := fun _ => Bool) false (ih r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) m60))
               (Nat.beq r1 r0))))
          true (Nat.beq (Nat.lor r0 sA) m60))))
    ws
def disjPair (m60 : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool) (disjPairGo m60 ws 0 0) true (Nat.beq (ncuts false ws) m60)
def memW (z : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun x _ ih => Bool.rec (motive := fun _ => Bool) ih true (Nat.beq z x.tt)) ws
def isFreshW (cell z : ℕ) (ws : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool) true false (memW z ws))
      false (Nat.beq z cell))
    false (Nat.beq z 0)
def revK (xs acc : List W) (k : List W → Bool) : Bool :=
  List.rec (motive := fun _ => List W → Bool) (fun acc => k acc)
    (fun x _ ih acc => ih (x :: acc)) xs acc
def isGoalW (target : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool) (Nat.beq a.tt target) (fun _ _ _ => false) t) ws
def reach1W (nt : Bool) (target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) nt))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (orB (Nat.beq (Nat.land a.tt b.tt) target) (Nat.beq (Nat.lor a.tt b.tt) target))
        (fun _ _ _ => false) t2)
      t)
    ws
def reach2W (nt : Bool) (cell target ngoal : ℕ) (ws : List W) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun a t _ => List.rec (motive := fun _ => Bool)
      (orB (Nat.beq a.tt target) (Bool.rec (motive := fun _ => Bool) false (Nat.beq a.tt ngoal) nt))
      (fun b t2 _ => List.rec (motive := fun _ => Bool)
        (st (Nat.land a.tt b.tt) fun ab =>
         st (Nat.lor a.tt b.tt) fun aob =>
           orB (Nat.beq a.tt target)
           (orB (Nat.beq b.tt target)
           (orB (Nat.beq ab target)
           (orB (Nat.beq aob target)
             (Bool.rec (motive := fun _ => Bool) false
               (orB (Nat.beq ab ngoal)
               (orB (Nat.beq aob ngoal)
                 (st (Nat.xor cell a.tt) fun na =>
                  st (Nat.xor cell b.tt) fun nb =>
                    orB (Nat.beq (Nat.land na b.tt) target)
                    (orB (Nat.beq (Nat.lor na b.tt) target)
                    (orB (Nat.beq (Nat.land a.tt nb) target)
                         (Nat.beq (Nat.lor a.tt nb) target)))))) nt)))))
        (fun c t3 _ => List.rec (motive := fun _ => Bool)
          (st (Nat.land a.tt b.tt) fun ab =>
           st (Nat.lor a.tt b.tt) fun aob =>
             orB (Nat.beq a.tt target)
             (orB (Nat.beq b.tt target)
             (orB (Nat.beq c.tt target)
             (orB (Nat.beq (Nat.land ab c.tt) target)
             (orB (Nat.beq (Nat.lor aob c.tt) target)
             (orB (Nat.beq (Nat.lor ab c.tt) target)
             (orB (Nat.beq (Nat.land aob c.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.land (Nat.lor a.tt c.tt) b.tt) target)
             (orB (Nat.beq (Nat.lor (Nat.land b.tt c.tt) a.tt) target)
                  (Nat.beq (Nat.land (Nat.lor b.tt c.tt) a.tt) target)))))))))))
          (fun _ _ _ => false) t3)
        t2)
      t)
    ws
def lenW (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) ws
def callChk (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → Bool → ℕ → List W → Bool)
    (ls : ℕ) (nt : Bool) (pz : ℕ) (c : List W) : Bool :=
  Bool.rec (motive := fun _ => Bool)
    (Bool.rec (motive := fun _ => Bool) (next ls nt pz c)
      (Bool.rec (motive := fun _ => Bool) false (next ls nt pz c) (disjPair m60 c)) chkS)
    (Bool.rec (motive := fun _ => Bool) false (next ls nt pz c) (Nat.beq (ncuts false c) m60))
    chkT
def bOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) : Bool :=
  st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.tt b.tt) (Nat.lor a.tt b.tt) isOr) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Bool.rec (motive := fun _ => ℕ) (Nat.lor a.a b.a) (Nat.land a.a b.a) isOr) fun x =>
       st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.b b.b) (Nat.lor a.b b.b) isOr) fun y =>
       st (Nat.lor x y) fun zc =>
       st (Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc) fun pz0 =>
         Bool.rec (motive := fun _ => Bool) false
           (Bool.rec (motive := fun _ => Bool) false
             (st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.lo b.lo) (Nat.lor a.lo b.lo) isOr) fun zlo =>
              st (Bool.rec (motive := fun _ => ℕ) (Nat.land a.hi b.hi) (Nat.lor a.hi b.hi) isOr) fun zhi =>
              st (Nat.xor zlo zhi) fun zs1 =>
              st (Nat.land zlo zs1) fun zs0 =>
              st (Nat.lor (Nat.lor pmCut (ncuts d post)) (Bool.rec (motive := fun _ => ℕ) zs0 zs1 d)) fun baseZ =>
               revK mid post fun m => revK pre m fun r =>
                 orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (Bool.rec (motive := fun _ => Bool) false
                       (callChk m60 false (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) next tt nt pz0 (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: r))
                       (Nat.beq baseZ m60))
                     (Nat.ble (Nat.sub sz 1) maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 a.c) fun pza =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt nt pza (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: r))
                           (Nat.beq (Nat.lor baseZ sa) m60))
                         (Nat.beq (Nat.land pza guard) guard))
                     (Nat.ble sz maxNext))
                 (orB
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub pz0 b.c) fun pzb =>
                       Bool.rec (motive := fun _ => Bool) false
                         (Bool.rec (motive := fun _ => Bool) false
                           (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq sz maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) next tt nt pzb (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: b :: r))
                           (Nat.beq (Nat.lor baseZ sb) m60))
                         (Nat.beq (Nat.land pzb guard) guard))
                     (Nat.ble sz maxNext))
                   (Bool.rec (motive := fun _ => Bool) false
                     (st (Nat.sub (Nat.sub pz0 a.c) b.c) fun pzab =>
                       Bool.rec (motive := fun _ => Bool) false
                         (callChk m60 (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) d) (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) d) next tt nt pzab (⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩ :: a :: b :: r))
                         (Nat.beq (Nat.land pzab guard) guard))
                     (Nat.ble (Nat.succ sz) maxNext)))))
             (isFreshW cell tt ws))
           (Nat.beq (Nat.land pz0 guard) guard))
      (porOk ls a.tt b.tt tt)
def bInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ws : List W)
    (a : W) (sa : ℕ) (pre : List W) (rem mid : List W) (pmCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun b post ih mid pmCut =>
      st (wsep d b) fun sb =>
        Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) (ih (b :: mid) (Nat.lor pmCut sb)) true
            (bOne cell m60 guard d maxNext sz ls nt pz next ws a b sa sb pmCut pre mid post true))
          true
          (bOne cell m60 guard d maxNext sz ls nt pz next ws a b sa sb pmCut pre mid post false))
    rem mid pmCut
def bOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a rest ih pre preCut =>
      st (wsep d a) fun sa =>
        Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut sa)) true
          (bInner cell m60 guard d maxNext sz ls nt pz next ws a sa pre rest [] preCut))
    rem pre preCut
def uOne (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ws : List W)
    (a : W) (preCut : ℕ) (pre post : List W) : Bool :=
  st (Nat.xor cell a.tt) fun tt =>
    Bool.rec (motive := fun _ => Bool) false
      (st (Nat.sub pz a.c) fun pz0 =>
        Bool.rec (motive := fun _ => Bool) false
          (Bool.rec (motive := fun _ => Bool) false
            (st (Nat.xor m60 a.lo) fun zlo =>
             st (Nat.xor m60 a.hi) fun zhi =>
             st (Nat.land a.hi a.s1) fun zs0 =>
             st (Nat.lor (Nat.lor preCut (ncuts true post)) a.s1) fun baseZ =>
              revK pre post fun r =>
                orB
                  (Bool.rec (motive := fun _ => Bool) false
                    (Bool.rec (motive := fun _ => Bool) false
                      (callChk m60
                        (Bool.rec (motive := fun _ => Bool) true (Nat.beq sz maxNext) unres)
                        (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ sz) maxNext) unres)
                        next tt unres pz0 (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: r))
                      (Nat.beq baseZ m60))
                    (Nat.ble sz maxNext))
                  (Bool.rec (motive := fun _ => Bool) false
                    (st (Nat.sub pz0 a.c) fun pza =>
                      Bool.rec (motive := fun _ => Bool) false
                        (callChk m60
                          (Bool.rec (motive := fun _ => Bool) true (Nat.beq (Nat.succ sz) maxNext) unres)
                          (Bool.rec (motive := fun _ => Bool) false (Nat.beq (Nat.succ (Nat.succ sz)) maxNext) unres)
                          next tt unres pza (⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩ :: a :: r))
                        (Nat.beq (Nat.land pza guard) guard))
                    (Nat.ble (Nat.succ sz) maxNext)))
            (isFreshW cell tt ws))
          (Nat.beq (Nat.land pz0 guard) guard))
      (porOk1 ls a.tt tt)
def uAux (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ws : List W)
    (rem pre : List W) (preCut : ℕ) : Bool :=
  List.rec (motive := fun _ => List W → ℕ → Bool) (fun _ _ => false)
    (fun a post ih pre preCut =>
      Bool.rec (motive := fun _ => Bool) (ih (a :: pre) (Nat.lor preCut a.s1)) true
        (uOne unres cell m60 guard maxNext sz ls pz next ws a preCut pre post))
    rem pre preCut
def stepF (unres : Bool) (cell target m60 guard : ℕ) (nk : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (ls : ℕ) (nt : Bool) (pz : ℕ) (ws : List W) : Bool :=
  st (lenW ws) fun sz =>
    st (Nat.succ nk) fun maxNext =>
      orB (isGoalW target ws)
        (Bool.rec (motive := fun _ => Bool)
          (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls false pz next ws ws [] 0)
            (Nat.beq (ncuts false ws) m60))
          (Bool.rec (motive := fun _ => Bool)
            (orB (bOuter cell m60 guard true maxNext sz ls true pz next ws ws [] 0)
                 (uAux unres cell m60 guard maxNext sz ls pz next ws ws [] 0))
            (Bool.rec (motive := fun _ => Bool) false (bOuter cell m60 guard false maxNext sz ls true pz next ws ws [] 0)
              (Nat.beq (ncuts false ws) m60))
            (Nat.beq sz (Nat.succ maxNext)))
          nt)
def noptF (unres : Bool) (cell target ngoal m60 guard : ℕ) : ℕ → ℕ → Bool → ℕ → List W → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool → ℕ → List W → Bool)
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih =>
      Nat.rec (motive := fun _ => ℕ → Bool → ℕ → List W → Bool)
        (fun _ nt _ ws => reach1W nt target ngoal ws)
        (fun k1 _ =>
          Nat.rec (motive := fun _ => ℕ → Bool → ℕ → List W → Bool)
            (fun _ nt _ ws => reach2W nt cell target ngoal ws)
            (fun k2 _ => stepF unres cell target m60 guard (Nat.succ (Nat.succ k2)) ih)
            k1)
        k)
def sumC (ws : List W) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add x.c ih) ws
def okRoot (m60 guard binit k : ℕ) (l : List W) : Bool :=
  !l.isEmpty && Nat.ble l.length (k + 1) &&
  Nat.beq (Nat.land (Nat.sub binit (sumC l)) guard) guard &&
  Nat.beq (ncuts (!Nat.beq l.length (k + 1)) l) m60 &&
  (if Nat.beq l.length k then disjPair m60 l else true)
theorem all_first {β : Type} (L : List β) (f : β → Bool) (c : ℕ)
    (h1 : (L.take c).all f = true) (h2 : (L.drop c).all f = true) : L.all f = true := by
  rw [← List.take_append_drop c L, List.all_append, h1, h2]; rfl
theorem all_next {β : Type} (L : List β) (f : β → Bool) (s c : ℕ)
    (h1 : ((L.drop s).take c).all f = true) (h2 : (L.drop (s + c)).all f = true) :
    (L.drop s).all f = true := by
  have h2' : ((L.drop s).drop c).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop c (L.drop s), List.all_append, h1, h2']; rfl
theorem ball_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := fun _ h => nomatch h
theorem ball_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (hl _)
def rOfW (pre mid post : List W) : List W := pre.reverse ++ (mid.reverse ++ post)
def keepChk (m60 : ℕ) (chkT chkS : Bool) (ls : ℕ) (nt : Bool) (pz : ℕ) (c : List W) : List St :=
  if chkT then (if Nat.beq (ncuts false c) m60 then [⟨ls, nt, pz, c⟩] else [])
  else if chkS then (if disjPair m60 c then [⟨ls, nt, pz, c⟩] else [])
  else [⟨ls, nt, pz, c⟩]
def kidsBOne (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ) (ws : List W)
    (a b : W) (sa sb pmCut : ℕ) (r post : List W) (isOr : Bool) : List St :=
  let tt := if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt
  if !porOk ls a.tt b.tt tt then [] else
  let x := if isOr then Nat.land a.a b.a else Nat.lor a.a b.a
  let y := if isOr then Nat.lor a.b b.b else Nat.land a.b b.b
  let zc := Nat.lor x y
  let pz0 := Nat.sub (Nat.add pz (Nat.land a.c b.c)) zc
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo
  let zhi := if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi
  let zs1 := Nat.xor zlo zhi
  let zs0 := Nat.land zlo zs1
  let nw : W := ⟨tt, zlo, zhi, zs0, zs1, x, y, zc⟩
  let baseZ := Nat.lor (Nat.lor pmCut (ncuts d post)) (if d then zs1 else zs0)
  (if Nat.ble (Nat.sub sz 1) maxNext && Nat.beq baseZ m60
   then keepChk m60 false (d && Nat.beq sz maxNext) tt nt pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pza guard) guard && Nat.beq (Nat.lor baseZ sa) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt nt pza (nw :: a :: r) else []) ++
  (let pzb := Nat.sub pz0 b.c
   if Nat.ble sz maxNext && Nat.beq (Nat.land pzb guard) guard && Nat.beq (Nat.lor baseZ sb) m60
   then keepChk m60 (d && Nat.beq sz maxNext) (d && Nat.beq (Nat.succ sz) maxNext) tt nt pzb (nw :: b :: r) else []) ++
  (let pzab := Nat.sub (Nat.sub pz0 a.c) b.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pzab guard) guard
   then keepChk m60 (d && Nat.beq (Nat.succ sz) maxNext) (d && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt nt pzab (nw :: a :: b :: r) else [])
def kidsBInner (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | b :: post, mid, pmCut =>
    let sb := wsep d b
    let r := rOfW pre mid post
    kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b sa sb pmCut r post false ++
    kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b sa sb pmCut r post true ++
    kidsBInner cell m60 guard d maxNext sz ls nt pz ws a sa pre post (b :: mid) (Nat.lor pmCut sb)
def kidsBOuter (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (ws : List W) : List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: rest, pre, preCut =>
    let sa := wsep d a
    kidsBInner cell m60 guard d maxNext sz ls nt pz ws a sa pre rest [] preCut ++
    kidsBOuter cell m60 guard d maxNext sz ls nt pz ws rest (a :: pre) (Nat.lor preCut sa)
def kidsUOne (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W)
    (a : W) (preCut : ℕ) (r post : List W) : List St :=
  let tt := Nat.xor cell a.tt
  if !porOk1 ls a.tt tt then [] else
  let pz0 := Nat.sub pz a.c
  if !Nat.beq (Nat.land pz0 guard) guard then [] else
  if !isFreshW cell tt ws then [] else
  let zlo := Nat.xor m60 a.lo
  let zhi := Nat.xor m60 a.hi
  let zs0 := Nat.land a.hi a.s1
  let nw : W := ⟨tt, zlo, zhi, zs0, a.s1, a.b, a.a, a.c⟩
  let baseZ := Nat.lor (Nat.lor preCut (ncuts true post)) a.s1
  (if Nat.ble sz maxNext && Nat.beq baseZ m60
   then keepChk m60 (!unres || Nat.beq sz maxNext) (unres && Nat.beq (Nat.succ sz) maxNext) tt unres pz0 (nw :: r) else []) ++
  (let pza := Nat.sub pz0 a.c
   if Nat.ble (Nat.succ sz) maxNext && Nat.beq (Nat.land pza guard) guard
   then keepChk m60 (!unres || Nat.beq (Nat.succ sz) maxNext) (unres && Nat.beq (Nat.succ (Nat.succ sz)) maxNext) tt unres pza (nw :: a :: r) else [])
def kidsU (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ) (ws : List W) :
    List W → List W → ℕ → List St
  | [], _, _ => []
  | a :: post, pre, preCut =>
    kidsUOne unres cell m60 guard maxNext sz ls pz ws a preCut (pre.reverse ++ post) post ++
    kidsU unres cell m60 guard maxNext sz ls pz ws post (a :: pre) (Nat.lor preCut a.s1)
def kidsL (unres : Bool) (cell m60 guard : ℕ) (nk : ℕ) (st0 : St) : List St :=
  let sz := lenW st0.ws
  let maxNext := Nat.succ nk
  if !st0.nt then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls false st0.pz st0.ws st0.ws [] 0 else []
  else if Nat.beq sz (Nat.succ maxNext) then
    if Nat.beq (ncuts false st0.ws) m60 then kidsBOuter cell m60 guard false maxNext sz st0.ls true st0.pz st0.ws st0.ws [] 0 else []
  else
    kidsBOuter cell m60 guard true maxNext sz st0.ls true st0.pz st0.ws st0.ws [] 0 ++
    kidsU unres cell m60 guard maxNext sz st0.ls st0.pz st0.ws st0.ws [] 0
def packFlatA (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) 0 then 1 else 0) + 64 * packFlatA tt rest
def packFlatB (tt : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (m, _) :: rest => (if Nat.beq (Nat.land tt m) m then 1 else 0) + 64 * packFlatB tt rest
def mkW (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : ℕ) : W :=
  let lo := loOf pairs w
  let hi := hiOf pairs w
  let s1 := Nat.xor lo hi
  let s0 := Nat.land lo s1
  let a := packFlatA w lanes
  let b := packFlatB w lanes
  ⟨w, lo, hi, s0, s1, a, b, Nat.lor a b⟩
def dedupNat : List ℕ → List ℕ → List ℕ
  | [], acc => acc.reverse
  | x :: xs, acc => if acc.contains x then dedupNat xs acc else dedupNat xs (x :: acc)
def mkInpw (NM : ℕ) (INP_ALL : List ℕ) (M target : ℕ) (lanes : List (ℕ × ℕ)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (INP_ALL.map (fun x => Nat.land x M)).filter (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)
def checkW (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Bool :=
  Nat.beq (Nat.land w.tt M) w.tt && !Nat.beq w.tt 0 && !Nat.beq w.tt M &&
  Nat.beq w.lo (loOf pairs w.tt) && Nat.beq w.hi (hiOf pairs w.tt) &&
  Nat.beq w.s1 (Nat.xor w.lo w.hi) && Nat.beq w.s0 (Nat.land w.lo w.s1) &&
  Nat.beq w.a (packFlatA w.tt lanes) && Nat.beq w.b (packFlatB w.tt lanes) &&
  Nat.beq w.c (Nat.lor w.a w.b)
def checkNode (NM CELL_FULL TARGET_FULL : ℕ) (INP_ALL : List ℕ)
    (M target ngoal m60 guard binit K : ℕ) (lanes : List (ℕ × ℕ)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (m60Of pairs.length) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 15 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  INP_ALL.all (fun x => let y := Nat.land x M; Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (INP_ALL.map (fun x => Nat.land x M)).contains w.tt)
def SubRefute (TARGET_FULL : ℕ) (avM : ℕ → Finset ℕ) (M k : ℕ) : Prop :=
  ¬ buildT (bopM M) (uopM M) (TARGET_FULL &&& M) k k (avM M)
def SubRefute1 (TARGET_FULL : ℕ) (avM : ℕ → Finset ℕ) (M k : ℕ) : Prop :=
  ¬ buildT (bopM M) (uopM M) (TARGET_FULL &&& M) k 1 (avM M)
theorem SubRefute.to_1not {TARGET_FULL : ℕ} {avM : ℕ → Finset ℕ} {M k : ℕ}
    (hk : 1 ≤ k) (h : SubRefute TARGET_FULL avM M k) : SubRefute1 TARGET_FULL avM M k :=
  fun hb => h (buildT_mono_t hb hk)
theorem permSubRefuteBy (xs : List (ℕ × ℕ)) {TARGET_FULL : ℕ} {avM : ℕ → Finset ℕ}
    {src dst k : ℕ}
    (maskOK : permGateWord xs dst = src)
    (goalOK : permGateWord xs (TARGET_FULL &&& dst) = TARGET_FULL &&& src)
    (inputsOK : (avM dst).image (permGateWord xs) = avM src)
    (lower : SubRefute TARGET_FULL avM src k) : SubRefute TARGET_FULL avM dst k :=
  permSubRefuteTBy xs TARGET_FULL avM maskOK goalOK inputsOK lower
theorem permSubRefute1By (xs : List (ℕ × ℕ)) {TARGET_FULL : ℕ} {avM : ℕ → Finset ℕ}
    {src dst k : ℕ}
    (maskOK : permGateWord xs dst = src)
    (goalOK : permGateWord xs (TARGET_FULL &&& dst) = TARGET_FULL &&& src)
    (inputsOK : (avM dst).image (permGateWord xs) = avM src)
    (lower : SubRefute1 TARGET_FULL avM src k) : SubRefute1 TARGET_FULL avM dst k :=
  permSubRefuteTBy xs TARGET_FULL avM maskOK goalOK inputsOK lower
theorem empty_submat_aux {α : Type} {f : α → Bool} {L : List α}
    (he : L.isEmpty = true) : L.all f = true := by
  cases L with
  | nil => rfl
  | cons _ _ => simp at he
theorem brec {α : Type} (f t : α) (b : Bool) : Bool.rec (motive := fun _ => α) f t b = if b then t else f := by
  cases b <;> rfl
lemma land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem st_eq (n : ℕ) (f : ℕ → Bool) : st n f = f n := by cases n <;> rfl
theorem stT_eq {α : Type} (n : ℕ) (f : ℕ → α) : stT n f = f n := by cases n <;> rfl
theorem orB_eq (x y : Bool) : orB x y = (x || y) := by cases x <;> rfl
theorem porOk_of (ls a b s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls = b ∨ ls < s) : porOk ls a b s = true := by
  unfold porOk; simp only [brec]
  rcases h with rfl | h | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem porOk1_of (ls a s : ℕ) (h : ls = 0 ∨ ls = a ∨ ls < s) : porOk1 ls a s = true := by
  unfold porOk1; simp only [brec]
  rcases h with rfl | h | hlt
  · simp
  · subst h; simp [Nat.beq_eq]
  · have hble : Nat.ble s ls = false := by
      cases hb : Nat.ble s ls
      · rfl
      · have := Nat.ble_eq.mp hb; omega
    split_ifs <;> simp_all
theorem ncuts_nil (d : Bool) : ncuts d [] = 0 := rfl
theorem ncuts_cons (d : Bool) (w : W) (ws : List W) : ncuts d (w :: ws) = (wsep d w) ||| ncuts d ws := rfl
theorem ncuts_append (d : Bool) (l1 l2 : List W) : ncuts d (l1 ++ l2) = ncuts d l1 ||| ncuts d l2 := by
  induction l1 with
  | nil => simp [ncuts_nil]
  | cons x xs ih => simp [ncuts_cons, ih, Nat.or_assoc]
theorem testBit_ncuts (d : Bool) (ws : List W) (r : ℕ) :
    (ncuts d ws).testBit r = ws.any (fun w => (wsep d w).testBit r) := by
  induction ws with
  | nil => simp [ncuts_nil]
  | cons w ws ih => simp [ncuts_cons, ih]
theorem memW_eq (z : ℕ) (ws : List W) : memW z ws = decide (z ∈ ws.map W.tt) := by
  induction ws with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (motive := fun _ => Bool) (memW z xs) true (Nat.beq z x.tt) = _
    rw [brec, ih]
    by_cases h : z = x.tt
    · simp [h]
    · have hb : Nat.beq z x.tt = false := by
        cases hq : Nat.beq z x.tt
        · rfl
        · exact absurd (Nat.beq_eq.mp hq) h
      simp [h, hb]
lemma isFreshW_true {cell z : ℕ} {ws : List W} (h0 : z ≠ 0) (h1 : z ≠ cell) (hm : z ∉ ws.map W.tt) :
    isFreshW cell z ws = true := by
  unfold isFreshW; simp only [brec, memW_eq]
  have hb0 : Nat.beq z 0 = false := by cases h : Nat.beq z 0; rfl; exact absurd (Nat.beq_eq.mp h) h0
  have hb1 : Nat.beq z cell = false := by cases h : Nat.beq z cell; rfl; exact absurd (Nat.beq_eq.mp h) h1
  simp [hb0, hb1, hm]
theorem revK_eq (xs acc : List W) (k : List W → Bool) : revK xs acc k = k (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => change revK xs (x :: acc) k = _; rw [ih]; simp [List.append_assoc]
theorem isGoalW_eq (target : ℕ) (ws : List W) : isGoalW target ws = decide (ws.map W.tt = [target]) := by
  cases ws with
  | nil => rfl
  | cons a t =>
    cases t with
    | nil =>
      change Nat.beq a.tt target = decide ([a.tt] = [target])
      by_cases h : a.tt = target
      · simp [h]
      · have hb : Nat.beq a.tt target = false := by
          cases hq : Nat.beq a.tt target
          · rfl
          · exact absurd (Nat.beq_eq.mp hq) h
        simp [h, hb]
    | cons b t2 =>
      change false = decide (a.tt :: b.tt :: t2.map W.tt = [target])
      simp
theorem lenW_eq (ws : List W) : lenW ws = ws.length := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
theorem callChk_eq (m60 : ℕ) (chkT chkS : Bool) (next : ℕ → Bool → ℕ → List W → Bool)
    (ls : ℕ) (nt : Bool) (pz : ℕ) (c : List W) :
    callChk m60 chkT chkS next ls nt pz c =
      (keepChk m60 chkT chkS ls nt pz c).any (fun s => next s.ls s.nt s.pz s.ws) := by
  unfold callChk keepChk; simp only [brec]
  cases chkT
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases chkS
    · simp
    · simp only [↓reduceIte]; cases disjPair m60 c <;> simp
  · simp only [↓reduceIte]; cases Nat.beq (ncuts false c) m60 <;> simp
lemma if_bool_any {α : Type} (c : Bool) (l : List α) (f : α → Bool) :
    (if c = true then l else []).any f = (c && l.any f) := by
  cases c <;> simp
theorem bOne_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool)
    (ws : List W) (a b : W) (sa sb pmCut : ℕ) (pre mid post : List W) (isOr : Bool) :
    bOne cell m60 guard d maxNext sz ls nt pz next ws a b sa sb pmCut pre mid post isOr =
      (kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b sa sb pmCut (rOfW pre mid post) post isOr).any
        (fun s => next s.ls s.nt s.pz s.ws) := by
  unfold bOne kidsBOne rOfW
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
  · cases porOk ls a.tt b.tt (Nat.land a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.lor a.a b.a) (Nat.land a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.land a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
  · cases porOk ls a.tt b.tt (Nat.lor a.tt b.tt)
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases Nat.beq (Nat.land (Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (Nat.land a.a b.a) (Nat.lor a.b b.b))) guard) guard
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        cases isFreshW cell (Nat.lor a.tt b.tt) ws
        · simp
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, Bool.or_assoc,
            if_bool_any, hd, Bool.and_assoc]
theorem bInner_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool)
    (ws : List W) (a : W) (sa : ℕ) (pre : List W) :
    ∀ rem mid pmCut,
      bInner cell m60 guard d maxNext sz ls nt pz next ws a sa pre rem mid pmCut =
        (kidsBInner cell m60 guard d maxNext sz ls nt pz ws a sa pre rem mid pmCut).any (fun s => next s.ls s.nt s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons b post ih =>
    intro mid pmCut
    change st (wsep d b) (fun sb =>
      Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool) (bInner cell m60 guard d maxNext sz ls nt pz next ws a sa pre post (b :: mid) (Nat.lor pmCut sb)) true
          (bOne cell m60 guard d maxNext sz ls nt pz next ws a b sa sb pmCut pre mid post true))
        true
        (bOne cell m60 guard d maxNext sz ls nt pz next ws a b sa sb pmCut pre mid post false)) = _
    rw [st_eq, brec, brec, ih, bOne_eq, bOne_eq]
    simp only [kidsBInner, List.any_append]
    cases (kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post false).any (fun s => next s.ls s.nt s.pz s.ws) <;>
    cases (kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b sa (wsep d b) pmCut (rOfW pre mid post) post true).any (fun s => next s.ls s.nt s.pz s.ws) <;> simp
theorem bOuter_eq (cell m60 guard : ℕ) (d : Bool) (maxNext sz ls : ℕ) (nt : Bool) (pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      bOuter cell m60 guard d maxNext sz ls nt pz next ws rem pre preCut =
        (kidsBOuter cell m60 guard d maxNext sz ls nt pz ws rem pre preCut).any (fun s => next s.ls s.nt s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a rest ih =>
    intro pre preCut
    change st (wsep d a) (fun sa =>
      Bool.rec (motive := fun _ => Bool)
        (bOuter cell m60 guard d maxNext sz ls nt pz next ws rest (a :: pre) (Nat.lor preCut sa)) true
        (bInner cell m60 guard d maxNext sz ls nt pz next ws a sa pre rest [] preCut)) = _
    rw [st_eq, brec, ih, bInner_eq]
    simp only [kidsBOuter, List.any_append]
    cases (kidsBInner cell m60 guard d maxNext sz ls nt pz ws a (wsep d a) pre rest [] preCut).any (fun s => next s.ls s.nt s.pz s.ws) <;> simp
theorem uOne_eq (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool)
    (ws : List W) (a : W) (preCut : ℕ) (pre post : List W) :
    uOne unres cell m60 guard maxNext sz ls pz next ws a preCut pre post =
      (kidsUOne unres cell m60 guard maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any
        (fun s => next s.ls s.nt s.pz s.ws) := by
  unfold uOne kidsUOne
  simp only [st_eq, brec, revK_eq, orB_eq, callChk_eq]
  have hd : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else false) = (b1 && c) := by
    intro b1 c; cases b1 <;> simp
  have ho : ∀ (b1 : Bool) (c : Bool), (if b1 = true then c else true) = (!b1 || c) := by
    intro b1 c; cases b1 <;> simp
  cases porOk1 ls a.tt (Nat.xor cell a.tt)
  · simp
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    cases Nat.beq (Nat.land (Nat.sub pz a.c) guard) guard
    · simp
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      cases isFreshW cell (Nat.xor cell a.tt) ws
      · simp
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.any_append, if_bool_any, hd, ho, Bool.and_assoc]
theorem uAux_eq (unres : Bool) (cell m60 guard : ℕ) (maxNext sz ls pz : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool)
    (ws : List W) :
    ∀ rem pre preCut,
      uAux unres cell m60 guard maxNext sz ls pz next ws rem pre preCut =
        (kidsU unres cell m60 guard maxNext sz ls pz ws rem pre preCut).any (fun s => next s.ls s.nt s.pz s.ws) := by
  intro rem; induction rem with
  | nil => intro _ _; rfl
  | cons a post ih =>
    intro pre preCut
    change Bool.rec (motive := fun _ => Bool)
      (uAux unres cell m60 guard maxNext sz ls pz next ws post (a :: pre) (Nat.lor preCut a.s1)) true
      (uOne unres cell m60 guard maxNext sz ls pz next ws a preCut pre post) = _
    rw [brec, ih, uOne_eq]
    simp only [kidsU, List.any_append]
    cases (kidsUOne unres cell m60 guard maxNext sz ls pz ws a preCut (pre.reverse ++ post) post).any (fun s => next s.ls s.nt s.pz s.ws) <;> simp
theorem stepF_eq (unres : Bool) (cell target m60 guard : ℕ) (nk : ℕ)
    (next : ℕ → Bool → ℕ → List W → Bool) (st0 : St) :
    stepF unres cell target m60 guard nk next st0.ls st0.nt st0.pz st0.ws =
      (isGoalW target st0.ws || (kidsL unres cell m60 guard nk st0).any (fun s => next s.ls s.nt s.pz s.ws)) := by
  unfold stepF kidsL
  simp only [st_eq, orB_eq, brec, bOuter_eq, uAux_eq]
  congr 1
  cases st0.nt
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte]
    cases Nat.beq (ncuts false st0.ws) m60 <;> simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases Nat.beq (lenW st0.ws) (Nat.succ (Nat.succ nk))
    · simp [List.any_append]
    · cases Nat.beq (ncuts false st0.ws) m60 <;> simp
theorem expand_refute (unres : Bool) (cell target ngoal m60 guard k : ℕ) (L : List St)
    (h1 : L.all (fun s => !isGoalW target s.ws) = true)
    (h2 : (L.flatMap (kidsL unres cell m60 guard (k + 2))).all
      (fun s => !noptF unres cell target ngoal m60 guard (k + 2) s.ls s.nt s.pz s.ws) = true) :
    L.all (fun s => !noptF unres cell target ngoal m60 guard (k + 3) s.ls s.nt s.pz s.ws) = true := by
  rw [List.all_eq_true]; intro s hs
  change !stepF unres cell target m60 guard (k + 2) (noptF unres cell target ngoal m60 guard (k + 2)) s.ls s.nt s.pz s.ws = true
  rw [stepF_eq]
  have hng : isGoalW target s.ws = false := by simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsL unres cell m60 guard (k + 2) s).any (fun c => noptF unres cell target ngoal m60 guard (k + 2) c.ls c.nt c.pz c.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap (kidsL unres cell m60 guard (k + 2)) := List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have := List.all_eq_true.mp h2 c hm
    simp [hnc] at this
end UnifiedFastEval
section Soundness
def bitLane (x L : ℕ) (P : ℕ → Prop) : Prop :=
  x < 64 ^ L ∧ ∀ l < L, laneVal x l ≤ 1 ∧ (laneVal x l = 1 → P l)
structure WWF (M : ℕ) (pairs : List (ℕ × ℕ)) (lanes : List (ℕ × ℕ)) (w : W) : Prop where
  sub : w.tt &&& M = w.tt
  hlo : w.lo = loOf pairs w.tt
  hhi : w.hi = hiOf pairs w.tt
  hs1 : w.s1 = w.lo ^^^ w.hi
  hs0 : w.s0 = w.lo &&& w.s1
  ha : bitLane w.a lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = 0)
  hb : bitLane w.b lanes.length (fun l => w.tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1)
  hc : w.c = w.a ||| w.b
lemma WWF_c_bitLane {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) :
    bitLane w.c lanes.length (fun l => isFlatOn (lanes.getD l (0, 0)).1 w.tt = true) := by
  refine ⟨hw.hc ▸ lt_64_pow_lor hw.ha.1 hw.hb.1, fun l hl => ?_⟩
  rw [hw.hc, laneVal_lor]
  have ⟨ha1, haP⟩ := hw.ha.2 l hl
  have ⟨hb1, hbP⟩ := hw.hb.2 l hl
  obtain ⟨h1, h2⟩ := bit01_or ha1 hb1
  refine ⟨h1, fun he => (isFlatOn_iff _ _).mpr ?_⟩
  rcases h2 he with ha | hb
  · exact Or.inl (haP ha)
  · exact Or.inr (hbP hb)
lemma WWF_testBit_s0 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s0.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 && !w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs0, hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_sA {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    (w.hi &&& w.s1).testBit r = if h : r < pairs.length then (!w.tt.testBit pairs[r].1 && w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_land, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_testBit_s1 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (hw : WWF M pairs lanes w) (r : ℕ) :
    w.s1.testBit r = if h : r < pairs.length then (w.tt.testBit pairs[r].1 != w.tt.testBit pairs[r].2) else false := by
  rw [hw.hs1, hw.hlo, hw.hhi, Nat.testBit_xor, testBit_loOf, testBit_hiOf]
  split_ifs with hr
  · cases w.tt.testBit pairs[r].1 <;> cases w.tt.testBit pairs[r].2 <;> rfl
  · rfl
lemma WWF_and {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt &&& b.tt
    let lo := a.lo &&& b.lo
    let hi := a.hi &&& b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a ||| b.a
    let xb := a.b &&& b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_and, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_and]
  · rw [ha.hhi, hb.hhi, hiOf_and]
  · refine ⟨lt_64_pow_lor ha.ha.1 hb.ha.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and]
    rcases h2 he with h | h
    · rw [uP h, Nat.zero_and]
    · rw [vP h, Nat.and_zero]
  · refine ⟨lt_64_pow_land_left ha.hb.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_and, uP (h2 he).1, vP (h2 he).2, Nat.and_self]
lemma WWF_or {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) :
    let tt := a.tt ||| b.tt
    let lo := a.lo ||| b.lo
    let hi := a.hi ||| b.hi
    let s1 := lo ^^^ hi
    let s0 := lo &&& s1
    let xa := a.a &&& b.a
    let xb := a.b ||| b.b
    WWF M pairs lanes ⟨tt, lo, hi, s0, s1, xa, xb, xa ||| xb⟩ := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · rw [restrict_or, ha.sub, hb.sub]
  · rw [ha.hlo, hb.hlo, loOf_or]
  · rw [ha.hhi, hb.hhi, hiOf_or]
  · refine ⟨lt_64_pow_land_left ha.ha.1, fun l hl => ?_⟩
    rw [laneVal_land]
    have ⟨u1, uP⟩ := ha.ha.2 l hl; have ⟨v1, vP⟩ := hb.ha.2 l hl
    obtain ⟨h1, h2⟩ := bit01_and u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or, uP (h2 he).1, vP (h2 he).2]; rfl
  · refine ⟨lt_64_pow_lor ha.hb.1 hb.hb.1, fun l hl => ?_⟩
    rw [laneVal_lor]
    have ⟨u1, uP⟩ := ha.hb.2 l hl; have ⟨v1, vP⟩ := hb.hb.2 l hl
    obtain ⟨h1, h2⟩ := bit01_or u1 v1
    refine ⟨h1, fun he => ?_⟩
    dsimp only; rw [restrict_or]
    rcases h2 he with h | h
    · rw [uP h, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
    · rw [vP h, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]
lemma WWF_not {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a : W}
    (hM_p : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ M.testBit pq.2 = true)
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    (ha : WWF M pairs lanes a) :
    let m60 := 2 ^ pairs.length - 1
    let lo := m60 ^^^ a.lo
    let hi := m60 ^^^ a.hi
    WWF M pairs lanes ⟨M ^^^ a.tt, lo, hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro r
    have hsub := congrArg (fun n => n.testBit r) ha.sub
    simp only [Nat.testBit_land, Nat.testBit_xor] at hsub ⊢
    revert hsub; cases M.testBit r <;> cases a.tt.testBit r <;> simp
  · rw [ha.hlo, loOf_xor (fun pq h => (hM_p pq h).1)]
  · rw [ha.hhi, hiOf_xor (fun pq h => (hM_p pq h).2)]
  · rw [ha.hs1]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_xor]
    cases (2 ^ pairs.length - 1).testBit r <;> cases a.lo.testBit r <;> cases a.hi.testBit r <;> rfl
  · rw [ha.hs1, ha.hlo, ha.hhi]
    apply Nat.eq_of_testBit_eq; intro r
    simp only [Nat.testBit_land, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, testBit_loOf, testBit_hiOf]
    by_cases hr : r < pairs.length
    · simp only [hr, ↓reduceDIte, decide_true]
      cases a.tt.testBit pairs[r].1 <;> cases a.tt.testBit pairs[r].2 <;> rfl
    · simp [hr]
  · refine ⟨ha.hb.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.hb.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_self]
  · refine ⟨ha.ha.1, fun l hl => ?_⟩
    obtain ⟨h1, hP⟩ := ha.ha.2 l hl
    refine ⟨h1, fun he => ?_⟩
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    dsimp only; rw [restrict_xor (hL_sub _ hmem), hP he, Nat.xor_zero]
  · rw [ha.hc, Nat.or_comm]
lemma flat_binary_closed {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {a b : W}
    (ha : WWF M pairs lanes a) (hb : WWF M pairs lanes b) (isOr : Bool) :
    ∀ l < lanes.length,
      let za := if isOr then a.a &&& b.a else a.a ||| b.a
      let zb := if isOr then a.b ||| b.b else a.b &&& b.b
      let zc := za ||| zb
      laneVal (a.c &&& b.c) l ≤ laneVal zc l := by
  intro l hl
  have h1 := (ha.ha.2 l hl).1; have h2 := (ha.hb.2 l hl).1
  have h3 := (hb.ha.2 l hl).1; have h4 := (hb.hb.2 l hl).1
  rw [ha.hc, hb.hc]
  cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
  · exact bit01_closed_and h1 h2 h3 h4
  · exact bit01_closed_or h1 h2 h3 h4
lemma bopM_sep (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q ∨ b.testBit p ≠ b.testBit q := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma uopM_sep (M p q : ℕ) (hp : M.testBit p = true) (hq : M.testBit q = true)
    (a z : ℕ) (hz : z ∈ uopM M a) (hd : z.testBit p ≠ z.testBit q) :
    a.testBit p ≠ a.testBit q := by
  simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
  rcases hz with ⟨rfl, _⟩
  revert hd; simp only [Nat.testBit_xor, hp, hq]
  cases a.testBit p <;> cases a.testBit q <;> simp
lemma bopM_mon (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = true ∧ z.testBit q = false) :
    (a.testBit p = true ∧ a.testBit q = false) ∨ (b.testBit p = true ∧ b.testBit q = false) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma bopM_anti (M p q a b z : ℕ) (hz : z ∈ bopM M a b)
    (hd : z.testBit p = false ∧ z.testBit q = true) :
    (a.testBit p = false ∧ a.testBit q = true) ∨ (b.testBit p = false ∧ b.testBit q = true) := by
  simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz.1 with rfl | rfl <;> revert hd <;>
    simp only [Nat.testBit_land, Nat.testBit_lor] <;>
    cases a.testBit p <;> cases a.testBit q <;> cases b.testBit p <;> cases b.testBit q <;> simp
lemma ncuts1_of_liveT {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {zs : List (Bool × ℕ)} {t : ℕ} {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset) :
    ncuts true ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 ≠ target.testBit pairs[r].2 := by simp [hpr.2.1, hpr.2.2.2]
    obtain ⟨w0, hw0, hd⟩ := liveTraceT_separates (fun w => w.testBit pairs[r].1 ≠ w.testBit pairs[r].2)
      hgd (bopM_sep M pairs[r].1 pairs[r].2) (uopM_sep M pairs[r].1 pairs[r].2 hpr.1 hpr.2.2.1) h
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw0)
    refine ⟨w, hw, ?_⟩
    change w.s1.testBit r = true
    rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hd]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep true w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s1.testBit r = true at hwr
      rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
lemma ncuts0_of_liveT {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k t : ℕ} {zs : List (Bool × ℕ)} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hcond : t = 0 ∨ ws.length = k + 1) :
    ncuts false ws = 2 ^ pairs.length - 1 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, List.any_eq_true]
    have hpr := hp _ (List.getElem_mem hr)
    have hgd : target.testBit pairs[r].1 = true ∧ target.testBit pairs[r].2 = false := ⟨hpr.2.1, hpr.2.2.2⟩
    have hex : ∃ w0 ∈ (ws.map W.tt).toFinset, w0.testBit pairs[r].1 = true ∧ w0.testBit pairs[r].2 = false := by
      rcases hcond with rfl | hc
      · exact liveTraceT_mono0 (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          hgd (bopM_mon M pairs[r].1 pairs[r].2) h
      · have hcard_le := liveTraceT_card h
        rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
        have hzeq : zs.length = k := by omega
        exact liveTraceT_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          hgd (bopM_mon M pairs[r].1 pairs[r].2) h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
    obtain ⟨w0, hw0, hd⟩ := hex
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw0)
    refine ⟨w, hw, ?_⟩
    change w.s0.testBit r = true
    rw [WWF_testBit_s0 (hwf w hw)]; simp [hr, hd.1, hd.2]
  · simp only [hr, decide_false]
    cases h1 : ws.any (fun w => (wsep false w).testBit r)
    · rfl
    · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp h1
      change w.s0.testBit r = true at hwr
      rw [WWF_testBit_s0 (hwf w hw)] at hwr; simp [hr] at hwr
theorem liveTraceT_slack1_split {M target : ℕ} {pairs : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false) :
    ∀ (zs : List (Bool × ℕ)) (t : ℕ) (s : Finset ℕ),
      liveTraceT (bopM M) (uopM M) target zs t s → s.card = zs.length →
      ∃ R S : Finset ℕ, R ⊆ s ∧ S ⊆ s ∧ Disjoint R S ∧
        ∀ r (hr : r < pairs.length),
          (∃ w ∈ R, w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false) ∨
          (∃ w ∈ S, w.testBit pairs[r].1 = false ∧ w.testBit pairs[r].2 = true) := by
  intro zs; induction zs with
  | nil => intro t s h hc; change s = {target} at h; simp [h] at hc
  | cons p zs ih =>
    rcases p with ⟨isUop, z⟩
    intro t s htr hc
    cases isUop with
    | false =>
      rcases htr with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htcard := liveTraceT_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a (insert b rest) := by rw [hs]; ext x; simp
      by_cases hreuse : a ∈ rest ∨ b ∈ rest
      · have hrc : rest.card ≥ zs.length := by
          rw [hs'] at hc; simp only [List.length_cons] at hc
          rcases hreuse with ha' | hb'
          · rw [Finset.insert_comm, Finset.insert_eq_of_mem ha'] at hc
            have := Finset.card_insert_le b rest; omega
          · rw [Finset.insert_eq_of_mem hb'] at hc
            have := Finset.card_insert_le a rest; omega
        have ht_eq : (insert z rest).card = zs.length + 1 := by
          rw [Finset.card_insert_of_notMem hzr]; omega
        refine ⟨s, ∅, Finset.Subset.refl _, Finset.empty_subset _, Finset.disjoint_empty_right _, fun r hr => ?_⟩
        have hpr := hp _ (List.getElem_mem hr)
        obtain ⟨w, hw, hd⟩ := liveTraceT_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
          ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hd with h1 | h2
          · exact Or.inl ⟨a, hs' ▸ by simp, h1⟩
          · exact Or.inl ⟨b, hs' ▸ by simp, h2⟩
        · exact Or.inl ⟨w, hs' ▸ by simp [hw'], hd⟩
      · push Not at hreuse; obtain ⟨ha_nr, hb_nr⟩ := hreuse
        have hsc : s.card = rest.card + 2 := by
          rw [hs', Finset.card_insert_of_notMem (by simp [hab, ha_nr]), Finset.card_insert_of_notMem hb_nr]
        have ht_eq : (insert z rest).card = zs.length := by
          rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
        obtain ⟨R', S', hR', hS', hdisj, hcov⟩ := ih t (insert z rest) htl ht_eq
        have hsubR : R'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hR' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        have hsubS : S'.erase z ⊆ rest := fun u hu =>
          (Finset.mem_insert.mp (hS' (Finset.mem_erase.mp hu).2)).resolve_left (Finset.mem_erase.mp hu).1
        by_cases hzR : z ∈ R'
        · have hzS : z ∉ S' := Finset.disjoint_left.mp hdisj hzR
          have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
          refine ⟨insert a (insert b (R'.erase z)), S',
            hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubR),
            hSrest.trans (fun u hu => hs' ▸ by simp [hu]), ?_, fun r hr => ?_⟩
          · rw [Finset.disjoint_left]; intro u hu huS
            rcases Finset.mem_insert.mp hu with rfl | hu1
            · exact ha_nr (hSrest huS)
            · rcases Finset.mem_insert.mp hu1 with rfl | hu2
              · exact hb_nr (hSrest huS)
              · exact Finset.disjoint_left.mp hdisj (Finset.mem_erase.mp hu2).2 huS
          · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
            · by_cases hwz : w = z
              · subst hwz
                rcases bopM_mon M pairs[r].1 pairs[r].2 a b w hz hw0 with h1 | h2
                · exact Or.inl ⟨a, by simp, h1⟩
                · exact Or.inl ⟨b, by simp, h2⟩
              · exact Or.inl ⟨w, by simp [hwz, hw], hw0⟩
            · exact Or.inr ⟨w, hw, hwA⟩
        · by_cases hzS : z ∈ S'
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            refine ⟨R', insert a (insert b (S'.erase z)),
              hRrest.trans (fun u hu => hs' ▸ by simp [hu]),
              hs' ▸ Finset.insert_subset_insert a (Finset.insert_subset_insert b hsubS), ?_, fun r hr => ?_⟩
            · rw [Finset.disjoint_right]; intro u hu huR
              rcases Finset.mem_insert.mp hu with rfl | hu1
              · exact ha_nr (hRrest huR)
              · rcases Finset.mem_insert.mp hu1 with rfl | hu2
                · exact hb_nr (hRrest huR)
                · exact Finset.disjoint_right.mp hdisj (Finset.mem_erase.mp hu2).2 huR
            · rcases hcov r hr with ⟨w, hw, hw0⟩ | ⟨w, hw, hwA⟩
              · exact Or.inl ⟨w, hw, hw0⟩
              · by_cases hwz : w = z
                · subst hwz
                  rcases bopM_anti M pairs[r].1 pairs[r].2 a b w hz hwA with h1 | h2
                  · exact Or.inr ⟨a, by simp, h1⟩
                  · exact Or.inr ⟨b, by simp, h2⟩
                · exact Or.inr ⟨w, by simp [hwz, hw], hwA⟩
          · have hRrest : R' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hR' hu)).resolve_left (fun he => hzR (he ▸ hu))
            have hSrest : S' ⊆ rest := fun u hu => (Finset.mem_insert.mp (hS' hu)).resolve_left (fun he => hzS (he ▸ hu))
            exact ⟨R', S', hRrest.trans (fun u hu => hs' ▸ by simp [hu]), hSrest.trans (fun u hu => hs' ▸ by simp [hu]), hdisj, hcov⟩
    | true =>
      rcases htr with ⟨_, s', ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htcard := liveTraceT_card htl; rw [Finset.card_insert_of_notMem hzr] at htcard
      have hs' : s = insert a rest := by rw [hs]; ext x; simp
      have ha_nr : a ∉ rest := by
        intro hm; rw [hs', Finset.insert_eq_of_mem hm] at hc; simp only [List.length_cons] at hc; omega
      have hsc : s.card = rest.card + 1 := by rw [hs', Finset.card_insert_of_notMem ha_nr]
      have ht_eq : (insert z rest).card = zs.length + 1 := by
        rw [Finset.card_insert_of_notMem hzr]; simp only [List.length_cons] at hc; omega
      have hzeq : z = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz).1
      refine ⟨rest, {a}, fun u hu => hs' ▸ by simp [hu], Finset.singleton_subset_iff.mpr (hs' ▸ by simp),
        Finset.disjoint_singleton_right.mpr ha_nr, fun r hr => ?_⟩
      have hpr := hp _ (List.getElem_mem hr)
      obtain ⟨w, hw, hd⟩ := liveTraceT_tight (fun w => w.testBit pairs[r].1 = true ∧ w.testBit pairs[r].2 = false)
        ⟨hpr.2.1, hpr.2.2.2⟩ (bopM_mon M pairs[r].1 pairs[r].2) htl ht_eq
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · right; refine ⟨a, Finset.mem_singleton_self _, ?_⟩
        rw [hzeq, Nat.testBit_xor, Nat.testBit_xor, hpr.1, hpr.2.2.1] at hd
        cases ha1 : a.testBit pairs[r].1 <;> cases ha2 : a.testBit pairs[r].2 <;> simp_all
      · exact Or.inl ⟨w, hw', hd⟩
lemma suf_eq_m60 {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (rest : List W) (hwf : ∀ w ∈ rest, WWF M pairs lanes w)
    (R S : Finset ℕ) (r0 sA : ℕ)
    (hR : R ⊆ (rest.map W.tt).toFinset) (hS : S ⊆ (rest.map W.tt).toFinset)
    (hcov : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
      (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
      (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true))
    (hhi : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) :
    Nat.beq (Nat.lor (Nat.lor r0 sA) (ncuts true rest)) (2 ^ pairs.length - 1) = true := by
  rw [Nat.beq_eq, lor_eq, lor_eq]
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, Nat.testBit_lor, testBit_ncuts, Nat.testBit_two_pow_sub_one]
  by_cases hr : r < pairs.length
  · simp only [hr, decide_true, Bool.or_eq_true]
    rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hR hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
    · right; rw [List.any_eq_true]
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (hS hu))
      refine ⟨w, hw, ?_⟩
      change w.s1.testBit r = true; rw [WWF_testBit_s1 (hwf w hw)]; simp [hr, hu1, hu2]
  · simp only [hr, decide_false]
    have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr)
    have h3 : rest.any (fun w => (wsep true w).testBit r) = false := by
      cases hq : rest.any (fun w => (wsep true w).testBit r)
      · rfl
      · exfalso; obtain ⟨w, hw, hwr⟩ := List.any_eq_true.mp hq
        change w.s1.testBit r = true at hwr
        rw [WWF_testBit_s1 (hwf w hw)] at hwr; simp [hr] at hwr
    simp [h1, h2, h3]
lemma disjPairGo_of_split {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} :
    ∀ (ws : List W), (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
    ∀ (R S : Finset ℕ) (r0 sA : ℕ),
      R ⊆ (ws.map W.tt).toFinset → S ⊆ (ws.map W.tt).toFinset → Disjoint R S →
      (∀ r (hr : r < pairs.length), r0.testBit r = true ∨ sA.testBit r = true ∨
        (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
        (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true)) →
      (∀ r, pairs.length ≤ r → r0.testBit r = false ∧ sA.testBit r = false) →
      disjPairGo (2 ^ pairs.length - 1) ws r0 sA = true := by
  intro ws; induction ws with
  | nil =>
    intro _ _ R S r0 sA hR hS _ hcov hhi
    have hR0 : R = ∅ := Finset.subset_empty.mp (by simpa using hR)
    have hS0 : S = ∅ := Finset.subset_empty.mp (by simpa using hS)
    subst hR0 hS0
    change Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    rw [Nat.beq_eq, lor_eq]; apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_lor, Nat.testBit_two_pow_sub_one]
    by_cases hr : r < pairs.length
    · simp only [hr, decide_true, Bool.or_eq_true]
      rcases hcov r hr with h1 | h2 | ⟨_, hw, _⟩ | ⟨_, hw, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
      · simp at hw
      · simp at hw
    · simp only [hr, decide_false]
      have ⟨h1, h2⟩ := hhi r (Nat.le_of_not_lt hr); simp [h1, h2]
  | cons w rest ih =>
    intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
    have hnd' : w.tt ∉ rest.map W.tt ∧ (rest.map W.tt).Nodup := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    change (stT (Nat.land w.hi w.s1) (fun wA => stT (ncuts true rest) (fun suf =>
      fun r0 sA => Bool.rec (st (Nat.lor r0 w.s0) (fun r1 => st (Nat.lor sA wA) (fun s1 =>
        Bool.rec (Bool.rec (orB
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1))))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r1 sA) (Nat.beq (Nat.lor (Nat.lor r1 sA) suf) (2 ^ pairs.length - 1)))
          (Nat.beq s1 sA))
          (Bool.rec false (disjPairGo (2 ^ pairs.length - 1) rest r0 s1) (Nat.beq (Nat.lor (Nat.lor r0 s1) suf) (2 ^ pairs.length - 1)))
          (Nat.beq r1 r0))))
        true (Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1))))) r0 sA = true
    simp only [stT_eq, st_eq, brec]
    by_cases hdone : Nat.beq (Nat.lor r0 sA) (2 ^ pairs.length - 1) = true
    · simp only [hdone, ↓reduceIte]
    · simp only [hdone, Bool.false_eq_true, ↓reduceIte]
      have hsub_er : ∀ (A : Finset ℕ), A ⊆ ((w :: rest).map W.tt).toFinset → A.erase w.tt ⊆ (rest.map W.tt).toFinset := by
        intro A hA u hu
        have hu' := Finset.mem_erase.mp hu
        have hm := List.mem_toFinset.mp (hA hu'.2)
        exact List.mem_toFinset.mpr ((List.mem_cons.mp hm).resolve_left hu'.1)
      have hhi_r1 : ∀ r, pairs.length ≤ r → (Nat.lor r0 w.s0).testBit r = false ∧ sA.testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [h1, h2, hlt]
      have hhi_s1 : ∀ r, pairs.length ≤ r → r0.testBit r = false ∧ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = false := by
        intro r hr; have ⟨h1, h2⟩ := hhi r hr
        have hlt : ¬ r < pairs.length := by omega
        rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [h1, h2, hlt]
      have hcov_R : w.tt ∉ S → ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
          (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwS r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
        · right; left; exact h2
        · by_cases huw : u = w.tt
          · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
          · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        · right; right; right; exact ⟨u, hu, hu1, hu2⟩
      have hcov_S : w.tt ∉ R → ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
          (∃ u ∈ R, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
          (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
        intro hwR r hr
        rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
        · left; exact h1
        · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
        · right; right; left; exact ⟨u, hu, hu1, hu2⟩
        · by_cases huw : u = w.tt
          · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
          · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
      by_cases hr1 : Nat.beq (Nat.lor r0 w.s0) r0 = true
      · simp only [hr1, ↓reduceIte]
        have heq_r : Nat.lor r0 w.s0 = r0 := Nat.beq_eq.mp hr1
        have hcov' : ∀ r (hr : r < pairs.length), r0.testBit r = true ∨ (Nat.lor sA (Nat.land w.hi w.s1)).testBit r = true ∨
            (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
            (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
          intro r hr
          rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
          · left; exact h1
          · right; left; rw [lor_eq, Nat.testBit_lor, h2]; rfl
          · by_cases huw : u = w.tt
            · subst huw; left; rw [← heq_r, lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
            · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          · by_cases huw : u = w.tt
            · subst huw; right; left; rw [lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
            · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
        have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
        simp only [hsuf, ↓reduceIte]
        exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
          (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_s1
      · simp only [hr1, Bool.false_eq_true, ↓reduceIte]
        by_cases hs1 : Nat.beq (Nat.lor sA (Nat.land w.hi w.s1)) sA = true
        · simp only [hs1, ↓reduceIte]
          have heq_s : Nat.lor sA (Nat.land w.hi w.s1) = sA := Nat.beq_eq.mp hs1
          have hcov' : ∀ r (hr : r < pairs.length), (Nat.lor r0 w.s0).testBit r = true ∨ sA.testBit r = true ∨
              (∃ u ∈ R.erase w.tt, u.testBit pairs[r].1 = true ∧ u.testBit pairs[r].2 = false) ∨
              (∃ u ∈ S.erase w.tt, u.testBit pairs[r].1 = false ∧ u.testBit pairs[r].2 = true) := by
            intro r hr
            rcases hcov r hr with h1 | h2 | ⟨u, hu, hu1, hu2⟩ | ⟨u, hu, hu1, hu2⟩
            · left; rw [lor_eq, Nat.testBit_lor, h1]; rfl
            · right; left; exact h2
            · by_cases huw : u = w.tt
              · subst huw; left; rw [lor_eq, Nat.testBit_lor, WWF_testBit_s0 hwf_w]; simp [hr, hu1, hu2]
              · right; right; left; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
            · by_cases huw : u = w.tt
              · subst huw; right; left; rw [← heq_s, lor_eq, Nat.testBit_lor, land_eq, WWF_testBit_sA hwf_w]; simp [hr, hu1, hu2]
              · right; right; right; exact ⟨u, Finset.mem_erase.mpr ⟨huw, hu⟩, hu1, hu2⟩
          have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
          simp only [hsuf, ↓reduceIte]
          exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (Nat.lor r0 w.s0) sA
            (hsub_er R hR) (hsub_er S hS) (hdisj.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hcov' hhi_r1
        · simp only [hs1, Bool.false_eq_true, ↓reduceIte, orB_eq, Bool.or_eq_true]
          by_cases hwS : w.tt ∈ S
          · right
            have hwR : w.tt ∉ R := Finset.disjoint_right.mp hdisj hwS
            have hRrest : R ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hR hu))).resolve_left (fun he => hwR (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (Nat.lor sA (Nat.land w.hi w.s1))
              hRrest (hsub_er S hS) (hdisj.mono_right (Finset.erase_subset _ _)) (hcov_S hwR) hhi_s1
          · left
            have hSrest : S ⊆ (rest.map W.tt).toFinset := fun u hu =>
              List.mem_toFinset.mpr ((List.mem_cons.mp (List.mem_toFinset.mp (hS hu))).resolve_left (fun he => hwS (he ▸ hu)))
            have hsuf := suf_eq_m60 rest hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
            simp only [hsuf, ↓reduceIte]
            exact ih hnd'.2 hwf_r (R.erase w.tt) S (Nat.lor r0 w.s0) sA
              (hsub_er R hR) hSrest (hdisj.mono_left (Finset.erase_subset _ _)) (hcov_R hwS) hhi_r1
lemma disjPair_of_liveT {M target : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    {k t : ℕ} {zs : List (Bool × ℕ)} {ws : List W} (hnd : (ws.map W.tt).Nodup)
    (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (h : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (hc : ws.length = k) :
    disjPair (2 ^ pairs.length - 1) ws = true := by
  unfold disjPair; rw [brec]
  by_cases h0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true
  · simp only [h0, ↓reduceIte]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hcard_le := liveTraceT_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hc] at hcard_le
    by_cases htight : zs.length + 1 = k
    · exfalso
      have hcut0 := ncuts0_of_liveT hp hnd hwf h (Nat.le_refl _) (Or.inr (by omega))
      simp [hcut0] at h0
    · have hzeq : zs.length = k := by omega
      obtain ⟨R, S, hR, hS, hdisj, hcov⟩ :=
        liveTraceT_slack1_split hp zs t (ws.map W.tt).toFinset h (by rw [List.toFinset_card_of_nodup hnd, List.length_map, hc, hzeq])
      exact disjPairGo_of_split ws hnd hwf R S 0 0 hR hS hdisj
        (fun r hr => Or.inr (Or.inr (hcov r hr))) (fun _ _ => ⟨by simp, by simp⟩)
lemma singleton_list_map {ws : List W} {x : ℕ} (hnd : (ws.map W.tt).Nodup)
    (h : (ws.map W.tt).toFinset = {x}) : ∃ a, ws = [a] ∧ a.tt = x := by
  have hlen : ws.length = 1 := by rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, h, Finset.card_singleton]
  match ws, hlen, h with
  | [a], _, h =>
    have ha : a.tt ∈ ({x} : Finset ℕ) := h ▸ by simp
    exact ⟨a, rfl, Finset.mem_singleton.mp ha⟩
lemma split_two {α : Type} {ws : List α} {a b : α} (ha : a ∈ ws) (hb : b ∈ ws) (hab : a ≠ b) :
    ∃ l0 l1 post,
      ws = l0 ++ (a :: (l1 ++ (b :: post))) ∨ ws = l0 ++ (b :: (l1 ++ (a :: post))) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left (Ne.symm hab)
      obtain ⟨l1, post, hxs⟩ := List.append_of_mem hb'
      exact ⟨[], l1, post, Or.inl (by simp [hxs])⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · obtain ⟨l1, post, hxs⟩ := List.append_of_mem ha'
        exact ⟨[], l1, post, Or.inr (by simp [hxs])⟩
      · obtain ⟨l0, l1, post, h | h⟩ := ih ha' hb'
        · exact ⟨x :: l0, l1, post, Or.inl (by simp [h])⟩
        · exact ⟨x :: l0, l1, post, Or.inr (by simp [h])⟩
lemma reach1W_complete {M target : ℕ} {nt : Bool} {t : ℕ} {zs : List (Bool × ℕ)} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hnt : nt = false → t = 0)
    (h : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset) (hle : zs.length ≤ 1) :
    reach1W nt target (M ^^^ target) ws = true := by
  cases zs with
  | nil =>
    obtain ⟨a, rfl, ha⟩ := singleton_list_map hnd h
    simp [reach1W, orB_eq, ha]
  | cons p zs =>
    rcases p with ⟨isUop, z⟩
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hle; omega)
    subst hz0
    cases isUop with
    | false =>
      rcases h with ⟨s', ⟨A, rest, ⟨a, b, hab, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      change insert z rest = {target} at htl
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hr0 : rest = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr0
      have hzg : z = target := Finset.singleton_injective (by simpa using htl)
      subst hzg
      have hs' : (ws.map W.tt).toFinset = {a, b} := by simpa using hs
      have hlen : ws.length = 2 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs', Finset.card_pair hab]
      match ws, hlen, hs' with
      | [x, y], _, hs' =>
        have hxy_fs : ({x.tt, y.tt} : Finset ℕ) = {a, b} := by simpa using hs'
        have hxy : (x.tt = a ∧ y.tt = b) ∨ (x.tt = b ∧ y.tt = a) := by
          have hx : x.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          have hy : y.tt ∈ ({a, b} : Finset ℕ) := hxy_fs ▸ by simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have hne : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
          rcases hx with h1 | h1 <;> rcases hy with h2 | h2 <;>
            first | exact absurd (h1.trans h2.symm) hne | exact Or.inl ⟨h1, h2⟩ | exact Or.inr ⟨h1, h2⟩
        simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hz.1 with he | he <;> simp [reach1W, orB_eq, h1, h2, ← he]
        · rcases hz.1 with he | he
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq]; left; rw [h1, h2, Nat.and_comm, ← he]
          · simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq, lor_eq]; right; rw [h1, h2, Nat.or_comm, ← he]
    | true =>
      rcases h with ⟨ht, s', ⟨A, rest, ⟨a, rfl, hz⟩, hout, hs, rfl⟩, htl⟩
      have hnt_t : nt = true := by cases nt; exact absurd (hnt rfl) (by omega); rfl
      subst hnt_t
      change insert z rest = {target} at htl
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have hr0 : rest = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr0
      have hzg : z = target := Finset.singleton_injective (by simpa using htl)
      subst hzg
      have hs' : (ws.map W.tt).toFinset = {a} := by simpa using hs
      obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hs'
      simp only [uopM, Finset.mem_filter, Finset.mem_singleton] at hz
      have hae : a = M ^^^ z := by
        have := congrArg (M ^^^ ·) hz.1; simpa [← Nat.xor_assoc] using this.symm
      simp [reach1W, orB_eq, hx, hae]
lemma reach2W_complete {M target : ℕ} {nt : Bool} {t : ℕ} {zs : List (Bool × ℕ)} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hnt : nt = false → t = 0)
    (h : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset) (hle : zs.length ≤ 2) :
    reach2W nt M target (M ^^^ target) ws = true := by
  have hcomp_and_or : ∀ a : ℕ, a &&& M = a → (M ^^^ a) &&& a = 0 ∧ (M ^^^ a) ||| a = M := by
    intro a ha; constructor
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_xor, Nat.zero_testBit] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
    · apply Nat.eq_of_testBit_eq; intro r
      have hr := congrArg (fun n => n.testBit r) ha
      simp only [Nat.testBit_land, Nat.testBit_lor, Nat.testBit_xor] at hr ⊢
      revert hr; cases M.testBit r <;> cases a.testBit r <;> simp
  by_cases h1 : zs.length ≤ 1
  · have hr1 := reach1W_complete hnd hnt h h1
    cases ws with
    | nil => simp [reach1W] at hr1
    | cons a t =>
      cases t with
      | nil => simpa [reach2W, reach1W] using hr1
      | cons b t2 =>
        cases t2 with
        | nil =>
          simp only [reach1W, orB_eq, Bool.or_eq_true, Nat.beq_eq] at hr1
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq]
          rcases hr1 with h | h
          · right; right; left; exact h
          · right; right; right; left; exact h
        | cons _ _ => simp [reach1W] at hr1
  · have hlen2 : zs.length = 2 := by omega
    have hcard_ws := liveTraceT_card h
    rw [List.toFinset_card_of_nodup hnd, List.length_map, hlen2] at hcard_ws
    match zs, hlen2 with
    | [(u1, z1), (u2, z2)], _ =>
      have hdecomp : (u1 = true → 1 ≤ t) ∧ (u2 = true → 1 ≤ t - u1.toNat) ∧
          ∃ s1 s2, liveStepT (bopM M) (uopM M) (ws.map W.tt).toFinset u1 z1 s1 ∧
            liveStepT (bopM M) (uopM M) s1 u2 z2 s2 ∧ s2 = {target} := by
        cases u1 <;> cases u2
        · rcases h with ⟨s1, hs1, s2, hs2, htl⟩; exact ⟨(fun h => by cases h), (fun h => by cases h), s1, s2, hs1, hs2, htl⟩
        · rcases h with ⟨s1, hs1, ht2, s2, hs2, htl⟩; exact ⟨(fun h => by cases h), (fun _ => ht2), s1, s2, hs1, hs2, htl⟩
        · rcases h with ⟨ht1, s1, hs1, s2, hs2, htl⟩; exact ⟨(fun _ => ht1), (fun h => by cases h), s1, s2, hs1, hs2, htl⟩
        · rcases h with ⟨ht1, s1, hs1, ht2, s2, hs2, htl⟩; exact ⟨(fun _ => ht1), (fun _ => ht2), s1, s2, hs1, hs2, htl⟩
      obtain ⟨hu1_t, hu2_t, s1, s2, ⟨A1, rest1, hok1, hout1, hs0, rfl⟩, ⟨A2, rest2, hok2, hout2, hs1, rfl⟩, htl⟩ := hdecomp
      have hzr2 : z2 ∉ rest2 := fun hm => hout2 (hs1 ▸ Finset.mem_union_right _ hm)
      have hr20 : rest2 = ∅ := by
        have hc := congrArg Finset.card htl
        rw [Finset.card_insert_of_notMem hzr2, Finset.card_singleton] at hc
        exact Finset.card_eq_zero.mp (by omega)
      subst hr20
      have hz2g : z2 = target := Finset.singleton_injective (by simpa using htl)
      subst z2
      have hs1' : insert z1 rest1 = A2 := by simpa using hs1
      have hzr1 : z1 ∉ rest1 := fun hm => hout1 (hs0 ▸ Finset.mem_union_right _ hm)
      have hws_ne : ws ≠ [] := by
        intro he; subst he; simp only [List.map_nil, List.toFinset_nil] at hs0
        cases u1
        · rcases hok1 with ⟨a, _, _, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
        · rcases hok1 with ⟨a, rfl, _⟩
          exact absurd (hs0 ▸ Finset.mem_union_left _ (by simp) : a ∈ (∅ : Finset ℕ)) (Finset.notMem_empty a)
      match ws, hcard_ws, hws_ne with
      | [x], _, _ =>
        have hxfs : ({x.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        cases u1
        · exfalso
          rcases hok1 with ⟨a, b, hab, rfl, _⟩
          have ha : a ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          have hb : b ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_left _ (by simp)
          simp only [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
        · rcases hok1 with ⟨a, rfl, hz1⟩
          have hxa : x.tt = a := (Finset.mem_singleton.mp (hxfs ▸ Finset.mem_union_left _ (by simp))).symm
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          have hr1_sub : rest1 ⊆ {a} := by
            intro u hu; have : u ∈ ({x.tt} : Finset ℕ) := hxfs ▸ Finset.mem_union_right _ hu
            simpa [hxa] using this
          cases u2
          · exfalso
            rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hsub2 : ({u, v} : Finset ℕ) ⊆ {z1, a} := hs1' ▸ Finset.insert_subset_insert z1 hr1_sub
            have hu : u = z1 ∨ u = a := by simpa using hsub2 (by simp)
            have hv : v = z1 ∨ v = a := by simpa using hsub2 (by simp)
            have huv_pair : (u = z1 ∧ v = a) ∨ (u = a ∧ v = z1) := by
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have hza := hcomp_and_or a (hxa ▸ hsub x (by simp))
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases hz2.1 with h | h
              · exact ht0 (h.trans (Nat.and_comm _ _ ▸ hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (Nat.or_comm _ _ ▸ hz1_eq ▸ hza.2))
          · rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at this
            have hxt : x.tt = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, hxa]
            simp [reach2W, orB_eq, hxt]
      | [x, y], _, _ =>
        have hndxy : x.tt ≠ y.tt := by simpa using (List.nodup_cons.mp hnd).1
        have hxyfs : ({x.tt, y.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hmem_xy : ∀ u, u ∈ A1 ∪ rest1 → u = x.tt ∨ u = y.tt := fun u hu => by
          rw [← hxyfs] at hu; simpa only [Finset.mem_insert, Finset.mem_singleton] using hu
        cases u1
        · rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          have hab_xy : (a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt) := by
            have ha := hmem_xy a (Finset.mem_union_left _ (by simp))
            have hb := hmem_xy b (Finset.mem_union_left _ (by simp))
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
              first | exact absurd rfl hab | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
          have hz1_op : z1 = x.tt &&& y.tt ∨ z1 = x.tt ||| y.tt := by
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1
            rcases hab_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hz1.1
            · rcases hz1.1 with h | h
              · left; rw [h, Nat.and_comm]
              · right; rw [h, Nat.or_comm]
          cases u2
          · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            have habsorb : ∀ p q : ℕ, (p &&& q) &&& p = p &&& q ∧ (p &&& q) ||| p = p ∧
                (p ||| q) &&& p = p ∧ (p ||| q) ||| p = p ||| q := fun p q => by
              refine ⟨?_, ?_, ?_, ?_⟩ <;> (apply Nat.eq_of_testBit_eq; intro r; simp only [Nat.testBit_land, Nat.testBit_lor]; cases p.testBit r <;> cases q.testBit r <;> rfl)
            rcases hz1_op with rfl | rfl <;> rcases hw with rfl | rfl <;> rcases htz with h | h
            · right; right; left; rw [h, (habsorb x.tt y.tt).1]
            · left; rw [h, (habsorb x.tt y.tt).2.1]
            · right; right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).1, Nat.and_comm]
            · right; left; rw [h, Nat.and_comm x.tt y.tt, (habsorb y.tt x.tt).2.1]
            · left; rw [h, (habsorb x.tt y.tt).2.2.1]
            · right; right; right; left; rw [h, (habsorb x.tt y.tt).2.2.2]
            · right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.1]
            · right; right; right; left; rw [h, Nat.or_comm x.tt y.tt, (habsorb y.tt x.tt).2.2.2, Nat.or_comm]
          · rcases hok2 with ⟨u, rfl, hz2⟩
            have hnt_t : nt = true := by
              cases nt
              · have := hu2_t rfl; have := hnt rfl; simp at *; omega
              · rfl
            subst hnt_t
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : z1 = M ^^^ target := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rw [← hu_eq] at h1
              have := congrArg (M ^^^ ·) h1; simpa [← Nat.xor_assoc] using this.symm
            rcases hz1_op with he | he
            · right; right; right; right; left; exact he.symm.trans hz2_eq
            · right; right; right; right; right; left; exact he.symm.trans hz2_eq
        · rcases hok1 with ⟨a, rfl, hz1⟩
          have hnt_t : nt = true := by
            cases nt
            · have := hu1_t rfl; have := hnt rfl; omega
            · rfl
          subst hnt_t
          simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq, xor_eq]
          have ha_xy : a = x.tt ∨ a = y.tt := hmem_xy a (Finset.mem_union_left _ (by simp))
          have hz1_eq : z1 = M ^^^ a := Finset.mem_singleton.mp (Finset.mem_filter.mp hz1).1
          cases u2
          · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hz1_uv : z1 = u ∨ z1 = v := by
              have : z1 ∈ ({u, v} : Finset ℕ) := hs1' ▸ Finset.mem_insert_self _ _
              simpa using this
            have hother : ∃ w, (w = x.tt ∨ w = y.tt) ∧ ((u = z1 ∧ v = w) ∨ (u = w ∧ v = z1)) := by
              rcases hz1_uv with rfl | rfl
              · have hv : v ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : v ∈ ({z1, v} : Finset ℕ)))).resolve_left huv.symm
                exact ⟨v, hmem_xy v (Finset.mem_union_right _ hv), Or.inl ⟨rfl, rfl⟩⟩
              · have hu : u ∈ rest1 := (Finset.mem_insert.mp (hs1'.symm ▸ (by simp : u ∈ ({u, z1} : Finset ℕ)))).resolve_left huv
                exact ⟨u, hmem_xy u (Finset.mem_union_right _ hu), Or.inr ⟨rfl, rfl⟩⟩
            obtain ⟨w, hw, hpair⟩ := hother
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz2
            have htz : target = z1 &&& w ∨ target = z1 ||| w := by
              rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            rcases ha_xy with rfl | rfl <;> rcases hw with rfl | rfl
            · exfalso
              have hza := hcomp_and_or x.tt (hsub x (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
            · rcases htz with h | h
              · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
            · rcases htz with h | h
              · right; right; right; right; right; right; right; right; left; rw [Nat.and_comm]; exact (hz1_eq ▸ h).symm
              · right; right; right; right; right; right; right; right; right; rw [Nat.or_comm]; exact (hz1_eq ▸ h).symm
            · exfalso
              have hza := hcomp_and_or y.tt (hsub y (by simp))
              rcases htz with h | h
              · exact ht0 (h.trans (hz1_eq ▸ hza.1))
              · exact ht1 (h.trans (hz1_eq ▸ hza.2))
          · rcases hok2 with ⟨u, rfl, hz2⟩
            have hu_eq : z1 = u := Finset.mem_singleton.mp (hs1' ▸ Finset.mem_insert_self z1 rest1)
            have hz2_eq : target = M ^^^ z1 := by
              have h1 := Finset.mem_singleton.mp (Finset.mem_filter.mp hz2).1
              rwa [← hu_eq] at h1
            have hat : a = target := by rw [hz2_eq, hz1_eq, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
            rcases ha_xy with rfl | rfl
            · left; exact hat
            · right; left; exact hat
      | [x, y, w], _, _ =>
        have hnd3 : x.tt ≠ y.tt ∧ x.tt ≠ w.tt ∧ y.tt ≠ w.tt := by
          have h1 := List.nodup_cons.mp hnd
          have h2 := List.nodup_cons.mp h1.2
          exact ⟨fun he => h1.1 (by simp [he]), fun he => h1.1 (by simp [he]), fun he => h2.1 (by simp [he])⟩
        have h3fs : ({x.tt, y.tt, w.tt} : Finset ℕ) = A1 ∪ rest1 := by simpa using hs0
        have hcard3 : (A1 ∪ rest1).card = 3 := by
          rw [← h3fs, Finset.card_insert_of_notMem (by simp [hnd3.1, hnd3.2.1]),
              Finset.card_insert_of_notMem (by simp [hnd3.2.2]), Finset.card_singleton]
        cases u1
        · rcases hok1 with ⟨a, b, hab, rfl, hz1⟩
          cases u2
          · rcases hok2 with ⟨u, v, huv, rfl, hz2⟩
            have hrcard : rest1.card = 1 := by
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hrcard
            subst hc_eq
            have huv_pair : (u = z1 ∧ v = c) ∨ (u = c ∧ v = z1) := by
              have h1 : u ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              have h2 : v ∈ ({z1, c} : Finset ℕ) := hs1' ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
              rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
                first | exact absurd rfl huv | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
            have habc : ({a, b, c} : Finset ℕ) = {x.tt, y.tt, w.tt} := by
              rw [h3fs]; ext q; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
            have ha_nc : a ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {a} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hb_nc : b ≠ c := by
              intro he; subst he
              have : ({a, b} : Finset ℕ) ∪ {b} = {a, b} := by ext q; simp
              rw [this] at hcard3; have := Finset.card_insert_le a {b}; simp at this; omega
            have hperm3 : (c = w.tt ∧ ((a = x.tt ∧ b = y.tt) ∨ (a = y.tt ∧ b = x.tt))) ∨
                          (c = y.tt ∧ ((a = x.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = x.tt))) ∨
                          (c = x.tt ∧ ((a = y.tt ∧ b = w.tt) ∨ (a = w.tt ∧ b = y.tt))) := by
              have ha : a ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hb : b ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              have hc' : c ∈ ({x.tt, y.tt, w.tt} : Finset ℕ) := habc ▸ by simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc'
              rcases hc' with rfl | rfl | rfl <;> rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
                first
                | exact absurd rfl hab
                | exact absurd rfl ha_nc
                | exact absurd rfl hb_nc
                | exact Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
                | exact Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
                | exact Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
                | exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
            simp only [bopM, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
            have htz : target = z1 &&& c ∨ target = z1 ||| c := by
              rcases huv_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hz2.1
              · rcases hz2.1 with h | h
                · left; rw [h, Nat.and_comm]
                · right; rw [h, Nat.or_comm]
            simp only [reach2W, st_eq, orB_eq, Bool.or_eq_true, Nat.beq_eq, land_eq, lor_eq]
            have hl3 : ∀ p q r : ℕ, (p &&& q) &&& r = (q &&& p) &&& r ∧ (p ||| q) ||| r = (q ||| p) ||| r ∧
                (p &&& r) &&& q = (p &&& q) &&& r ∧ (q &&& r) &&& p = (p &&& q) &&& r ∧
                (p ||| r) ||| q = (p ||| q) ||| r ∧ (q ||| r) ||| p = (p ||| q) ||| r := fun p q r => by
              refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                (apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_land, Nat.testBit_lor];
                 cases p.testBit k <;> cases q.testBit k <;> cases r.testBit k <;> rfl)
            rcases hperm3 with ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
              rcases hz1.1 with rfl | rfl <;> rcases htz with h | h
            all_goals
              try (rw [Nat.and_comm y.tt x.tt] at h)
              try (rw [Nat.or_comm y.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt x.tt] at h)
              try (rw [Nat.or_comm w.tt x.tt] at h)
              try (rw [Nat.and_comm w.tt y.tt] at h)
              try (rw [Nat.or_comm w.tt y.tt] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
              try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
              simp [← h]
          · exfalso
            rcases hok2 with ⟨u, rfl, _⟩
            have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
            rw [Finset.card_insert_of_notMem hzr1] at hc1
            have hr0 : rest1.card = 0 := by omega
            have hu := Finset.card_union_le ({a, b} : Finset ℕ) rest1
            have h2 := Finset.card_insert_le a {b}; simp at h2; omega
        · exfalso
          rcases hok1 with ⟨a, rfl, _⟩
          have hrcard : rest1.card ≤ 1 := by
            cases u2
            · rcases hok2 with ⟨u, v, huv, rfl, _⟩
              have hc2 : (insert z1 rest1).card = 2 := by rw [hs1', Finset.card_pair huv]
              rw [Finset.card_insert_of_notMem hzr1] at hc2; omega
            · rcases hok2 with ⟨u, rfl, _⟩
              have hc1 : (insert z1 rest1).card = 1 := by rw [hs1', Finset.card_singleton]
              rw [Finset.card_insert_of_notMem hzr1] at hc1; omega
          have hu := Finset.card_union_le ({a} : Finset ℕ) rest1; rw [Finset.card_singleton] at hu; omega
      | _ :: _ :: _ :: _ :: _, hc, _ => simp only [List.length_cons] at hc; omega
end Soundness
section LaneSoundness
def sumLaneC (ws : List W) (l : ℕ) : ℕ := (ws.map fun w => laneVal w.c l).sum
lemma sumLaneC_le_filter {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    {l : ℕ} (hl : l < lanes.length) :
    sumLaneC ws l ≤ ((ws.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true)).card := by
  induction ws with
  | nil => simp [sumLaneC]
  | cons w rest ih =>
    have hnd' := List.nodup_cons.mp hnd
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have iht := ih hnd'.2 hwf_r
    have ⟨hc1, hcP⟩ := (WWF_c_bitLane hwf_w).2 l hl
    simp only [sumLaneC, List.map_cons, List.sum_cons, List.toFinset_cons, Finset.filter_insert]
    have hnm : w.tt ∉ (rest.map W.tt).toFinset.filter (fun t => isFlatOn (lanes.getD l (0, 0)).1 t = true) :=
      fun hm => hnd'.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1)
    by_cases hf : isFlatOn (lanes.getD l (0, 0)).1 w.tt = true
    · simp only [hf, ↓reduceIte, Finset.card_insert_of_notMem hnm]; unfold sumLaneC at iht; omega
    · have hc0 : laneVal w.c l = 0 := by
        by_contra hne; exact hf (hcP (by omega))
      simp only [hf, hc0, Nat.zero_add]; exact iht
lemma sumLaneC_perm {l1 l2 : List W} (hp : l1.Perm l2) (l : ℕ) : sumLaneC l1 l = sumLaneC l2 l :=
  (hp.map _).sum_eq
def tRem (unres nt : Bool) (k : ℕ) : ℕ :=
  if nt then (if unres then k else 1) else 0
def tuCap (unres nt : Bool) (u : ℕ) : ℕ :=
  if unres then u else (if nt then 0 else 1)
def laneT (unres : Bool) (lb : ℕ) : ℕ :=
  if unres then lb - 1 else 1
def LaneInvT (unres : Bool) (avM_fn : ℕ → Finset ℕ) (lanes : List (ℕ × ℕ))
    (k : ℕ) (nt : Bool) (pz : ℕ) (ws : List W) : Prop :=
  pz < 64 ^ lanes.length ∧
  ∀ l < lanes.length,
    let M_l := (lanes.getD l (0, 0)).1
    let lb_l := (lanes.getD l (0, 0)).2
    laneVal pz l ≤ 62 ∧
    ∃ u tu : ℕ, ∃ av : Finset ℕ,
      tu ≤ tuCap unres nt u ∧
      reachAvT (bopM M_l) (uopM M_l) u tu (avM_fn M_l) av ∧
      (∀ w ∈ ws, inAvailM M_l av (w.tt &&& M_l)) ∧
      laneVal pz l + lb_l + sumLaneC ws l = 32 + u + k
lemma laneInvT_guard {unres : Bool} {M target : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildT (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (laneT unres p.2) (avM_fn p.1))
    {k t pz : ℕ} {nt : Bool} {zs : List (Bool × ℕ)} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvT unres avM_fn lanes k nt pz ws)
    (htr : liveTraceT (bopM M) (uopM M) target zs t (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k) (ht_le : t ≤ tRem unres nt k) :
    pz &&& packedGuard lanes.length = packedGuard lanes.length := by
  rw [laneVal_guard_iff lanes.length pz hinv.1]
  intro l hl
  have hmem : lanes.getD l (0, 0) ∈ lanes := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
  obtain ⟨hsub_l, ht0_l, ht1_l, hlb1, hno⟩ := hL_ok _ hmem
  obtain ⟨_, u, tu, av, htu, hr_av, hav_ws, heq⟩ := hinv.2 l hl
  have hav_fs : ∀ x ∈ (ws.map W.tt).toFinset, inAvailM (lanes.getD l (0, 0)).1 av (x &&& (lanes.getD l (0, 0)).1) := by
    intro x hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx); exact hav_ws w hw
  obtain ⟨m, hm_le, hb_m⟩ := liveTraceT_proj_submat hsub_l ht0_l ht1_l zs t (ws.map W.tt).toFinset av htr hav_fs
  have hb_trim := buildT_trim_t hb_m
  have hb_all := reachAvT_buildT hr_av hb_trim
  have hge_lb : (lanes.getD l (0, 0)).2 ≤ u + m := by
    by_contra hlt
    have hk_le : u + m ≤ (lanes.getD l (0, 0)).2 - 1 := by omega
    have ht_bnd : tu + min t m ≤ laneT unres (lanes.getD l (0, 0)).2 := by
      cases unres <;> cases nt <;> simp only [tuCap, tRem, laneT, ↓reduceIte, Bool.false_eq_true] at htu ht_le ⊢ <;> omega
    exact hno (buildT_mono_t (buildT_mono_k hb_all hk_le) ht_bnd)
  have hfc := sumLaneC_le_filter hnd hwf hl
  omega
lemma mem_kidsBInner_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls : ℕ} {nt : Bool} {pz : ℕ} {ws pre : List W} {a b : W} :
    ∀ (l1 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b (wsep d a) (wsep d b)
            (Nat.lor accCut (ncuts d l1)) (rOfW pre (l1.reverse ++ acc) post) post true) →
      c ∈ kidsBInner cell m60 guard d maxNext sz ls nt pz ws a (wsep d a) pre (l1 ++ (b :: post)) acc accCut := by
  intro l1; induction l1 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsBInner, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    rcases hc with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsBInner, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsBOuter_app {cell m60 guard : ℕ} {d : Bool} {maxNext sz ls : ℕ} {nt : Bool} {pz : ℕ} {ws : List W} {a b : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (l1 post : List W) (c : St),
      (c ∈ kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post false ∨
       c ∈ kidsBOne cell m60 guard d maxNext sz ls nt pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor accCut (ncuts d l0)) (ncuts d l1)) (rOfW (l0.reverse ++ acc) l1.reverse post) post true) →
      c ∈ kidsBOuter cell m60 guard d maxNext sz ls nt pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut l1 post c hc
    simp only [List.nil_append, kidsBOuter, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact mem_kidsBInner_app l1 [] accCut post c (by simpa using hc)
  | cons y ys ih =>
    intro acc accCut l1 post c hc
    simp only [List.cons_append, kidsBOuter, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut (wsep d y)) l1 post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, lor_eq, Nat.or_assoc] using hc
lemma mem_kidsU_app {unres : Bool} {cell m60 guard : ℕ} {maxNext sz ls pz : ℕ} {ws : List W} {a : W} :
    ∀ (l0 acc : List W) (accCut : ℕ) (post : List W) (c : St),
      c ∈ kidsUOne unres cell m60 guard maxNext sz ls pz ws a (Nat.lor accCut (ncuts true l0)) ((l0.reverse ++ acc).reverse ++ post) post →
      c ∈ kidsU unres cell m60 guard maxNext sz ls pz ws (l0 ++ (a :: post)) acc accCut := by
  intro l0; induction l0 with
  | nil =>
    intro acc accCut post c hc
    simp only [List.nil_append, kidsU, List.mem_append, List.reverse_nil, ncuts_nil, lor_eq, Nat.or_zero] at hc ⊢
    left; exact hc
  | cons y ys ih =>
    intro acc accCut post c hc
    simp only [List.cons_append, kidsU, List.mem_append]; right
    apply ih (y :: acc) (Nat.lor accCut y.s1) post c
    simpa [List.reverse_cons, List.append_assoc, ncuts_cons, wsep, lor_eq, Nat.or_assoc] using hc
lemma laneInvT_binary_step {unres : Bool} {M : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {k : ℕ} {nt : Bool} {pz : ℕ} {ws r : List W} {a b nw : W} (isOr : Bool)
    (hwf_a : WWF M pairs lanes a) (hwf_b : WWF M pairs lanes b)
    (hnw_tt : nw.tt = if isOr then a.tt ||| b.tt else a.tt &&& b.tt)
    (hnw_c : nw.c = (if isOr then a.a &&& b.a else a.a ||| b.a) ||| (if isOr then a.b ||| b.b else a.b &&& b.b))
    (hz_bop : nw.tt ∈ bopM M a.tt b.tt)
    (hperm : ws.Perm (a :: b :: r))
    (hinv : LaneInvT unres avM_fn lanes (k + 1) nt pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA keepB : Bool) :
    let pz0 := (pz + (a.c &&& b.c)) - nw.c
    let pz' := match keepA, keepB with
      | false, false => pz0
      | true, false => pz0 - a.c
      | false, true => pz0 - b.c
      | true, true => (pz0 - a.c) - b.c
    let cws := match keepA, keepB with
      | false, false => nw :: r
      | true, false => nw :: a :: r
      | false, true => nw :: b :: r
      | true, true => nw :: a :: b :: r
    LaneInvT unres avM_fn lanes k nt pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧
      laneVal pz0 l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hbc_bl := WWF_c_bitLane hwf_b
  have habc_lt : a.c &&& b.c < 64 ^ lanes.length := lt_64_pow_land_left hac_bl.1
  have hzc_lt : nw.c < 64 ^ lanes.length := by
    rw [hnw_c]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact lt_64_pow_lor (lt_64_pow_lor hwf_a.ha.1 hwf_b.ha.1) (lt_64_pow_land_left hwf_a.hb.1)
    · exact lt_64_pow_lor (lt_64_pow_land_left hwf_a.ha.1) (lt_64_pow_lor hwf_a.hb.1 hwf_b.hb.1)
  have hzc_le1 : ∀ l < lanes.length, laneVal nw.c l ≤ 1 := by
    intro l hl; rw [hnw_c]
    have h1 := (hwf_a.ha.2 l hl).1; have h2 := (hwf_a.hb.2 l hl).1
    have h3 := (hwf_b.ha.2 l hl).1; have h4 := (hwf_b.hb.2 l hl).1
    cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true, laneVal_land, laneVal_lor]
    · exact bit01_le1_and h1 h2 h3 h4
    · exact bit01_le1_or h1 h2 h3 h4
  have habc_le1 : ∀ l < lanes.length, laneVal (a.c &&& b.c) l ≤ 1 := by
    intro l hl; rw [laneVal_land]
    exact (bit01_and (hac_bl.2 l hl).1 (hbc_bl.2 l hl).1).1
  have hadd := laneVal_add_packed lanes.length pz (a.c &&& b.c) hinv.1 habc_lt (fun l hl => by
    have := (hinv.2 l hl).1; have := habc_le1 l hl; omega)
  have hsub0 := laneVal_sub_packed lanes.length (pz + (a.c &&& b.c)) nw.c hadd.1 hzc_lt (fun l hl => by
    rw [hadd.2 l hl]; have := hge32 l hl; have := hzc_le1 l hl; omega)
  have hcl := flat_binary_closed hwf_a hwf_b isOr
  have hpz0_props : ∀ l < lanes.length, laneVal ((pz + (a.c &&& b.c)) - nw.c) l ≤ 62 ∧
      31 ≤ laneVal ((pz + (a.c &&& b.c)) - nw.c) l ∧
      laneVal ((pz + (a.c &&& b.c)) - nw.c) l + laneVal nw.c l = laneVal pz l + laneVal (a.c &&& b.c) l := by
    intro l hl
    rw [hsub0.2 l hl, hadd.2 l hl]
    have h62 := (hinv.2 l hl).1
    have h32 := hge32 l hl
    have hcz := hzc_le1 l hl
    have hle_cz : laneVal (a.c &&& b.c) l ≤ laneVal nw.c l := by rw [hnw_c]; exact hcl l hl
    omega
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' tu' : ℕ, ∃ av' : Finset ℕ,
        tu' ≤ tuCap unres nt u' ∧
        reachAvT (bopM M_l) (uopM M_l) u' tu' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: b :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal ((pz + (a.c &&& b.c)) - nw.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    obtain ⟨_, u, tu, av, htu, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hb_in : b ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + laneVal b.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal nw.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]
    have ⟨_, _, hpz0_eq⟩ := hpz0_props l hl
    have hca1 := (hac_bl.2 l hl).1; have hcb1 := (hbc_bl.2 l hl).1
    have htu_up : tu ≤ tuCap unres nt (u + 1) := by
      cases unres <;> cases nt <;> simp only [tuCap, ↓reduceIte, Bool.false_eq_true] at htu ⊢ <;> omega
    by_cases hboth0 : laneVal a.c l = 0 ∧ laneVal b.c l = 0
    · rcases restrict_step_bop av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a', ha', b', hb', hab', hz'⟩
      · refine ⟨u + 1, tu, av, htu_up, reachAvT_snoc_noop hr_av, ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact hz_in
          · rw [hwa]; exact hav_ws a ha_in
          · rw [hwb]; exact hav_ws b hb_in
          · exact hav_ws w (hr_in w hrw)
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
      · refine ⟨u + 1, tu, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, htu_up, reachAvT_snoc_bop hr_av ha' hb' hab' hz', ?_, ?_⟩
        · intro w hw; simp only [List.mem_cons] at hw
          rcases hw with rfl | hwa | hwb | hrw
          · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
          · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
          · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · have hab0 : laneVal (a.c &&& b.c) l = 0 := by rw [laneVal_land, hboth0.1, hboth0.2]; rfl
          omega
    · have hone : laneVal a.c l = 1 ∨ laneVal b.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rcases hone with hca | hcb
        · rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.zero_or]; exact hav_ws b hb_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_comm, Nat.and_assoc, Nat.and_self]; exact hav_ws b hb_in
            · rw [restrict_or, h1, Nat.or_comm, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
        · rcases (isFlatOn_iff _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h0]; left; simp
            · rw [restrict_or, h0, Nat.or_zero]; exact hav_ws a ha_in
          · rw [hnw_tt]; cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true]
            · rw [restrict_and, h1, Nat.and_assoc, Nat.and_self]; exact hav_ws a ha_in
            · rw [restrict_or, h1, lor_M_of_sub (by rw [Nat.and_assoc, Nat.and_self])]; right; left; rfl
      refine ⟨u, tu, av, htu, hr_av, ?_, ?_⟩
      · intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hwb | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · rw [hwb]; exact hav_ws b hb_in
        · exact hav_ws w (hr_in w hrw)
      · have hrel := (bit01_and_add hca1 hcb1).2 hone
        rw [laneVal_land] at hpz0_eq
        omega
  refine ⟨?_, hsub0.1, fun l hl => ⟨(hpz0_props l hl).1, (hpz0_props l hl).2.2⟩⟩
  cases keepA <;> cases keepB
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨(hpz0_props l hl).1, u', tu', av', htu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsb := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsb.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hcb := (hbc_bl.2 l hl).1
    rw [hsb.2 l hl]
    refine ⟨by omega, u', tu', av', htu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: b :: r) l = laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl]
    refine ⟨by omega, u', tu', av', htu', hr', fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
  · have hsa := laneVal_sub_packed lanes.length ((pz + (a.c &&& b.c)) - nw.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; omega)
    have hsab := laneVal_sub_packed lanes.length (((pz + (a.c &&& b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
      (fun l hl => by rw [hsa.2 l hl]; have := (hpz0_props l hl).2.1; have := (hac_bl.2 l hl).1; have := (hbc_bl.2 l hl).1; omega)
    refine ⟨hsab.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hpz0_props l hl).1; have h31 := (hpz0_props l hl).2.1
    have hca := (hac_bl.2 l hl).1; have hcb := (hbc_bl.2 l hl).1
    rw [hsab.2 l hl, hsa.2 l hl]
    refine ⟨by omega, u', tu', av', htu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: b :: r) l = laneVal a.c l + laneVal b.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    dsimp only at heq' ⊢; rw [hsc]; omega
lemma laneInvT_unary_step {unres : Bool} {M : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hL_sub : ∀ p ∈ lanes, p.1 &&& M = p.1)
    {k pz : ℕ} {ws r : List W} {a nw : W}
    (hwf_a : WWF M pairs lanes a)
    (hnw_tt : nw.tt = M ^^^ a.tt) (hnw_c : nw.c = a.c)
    (hz_uop : nw.tt ∈ uopM M a.tt)
    (hperm : ws.Perm (a :: r))
    (hinv : LaneInvT unres avM_fn lanes (k + 1) true pz ws)
    (hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l)
    (keepA : Bool) :
    let pz0 := pz - a.c
    let pz' := if keepA then pz0 - a.c else pz0
    let cws := if keepA then nw :: a :: r else nw :: r
    LaneInvT unres avM_fn lanes k unres pz' cws ∧
    (pz0 < 64 ^ lanes.length ∧ ∀ l < lanes.length, laneVal pz0 l ≤ 62 ∧ laneVal pz0 l = laneVal pz l - laneVal a.c l) := by
  have hac_bl := WWF_c_bitLane hwf_a
  have hsub0 := laneVal_sub_packed lanes.length pz a.c hinv.1 hac_bl.1 (fun l hl => by
    have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
  have hstep_lane : ∀ l (hl : l < lanes.length),
      let M_l := (lanes.getD l (0, 0)).1
      let lb_l := (lanes.getD l (0, 0)).2
      ∃ u' tu' : ℕ, ∃ av' : Finset ℕ,
        tu' ≤ tuCap unres unres u' ∧
        reachAvT (bopM M_l) (uopM M_l) u' tu' (avM_fn M_l) av' ∧
        (∀ w ∈ (nw :: a :: r), inAvailM M_l av' (w.tt &&& M_l)) ∧
        laneVal (pz - a.c) l + lb_l + sumLaneC (nw :: r) l = 32 + u' + k := by
    intro l hl
    have hmem : lanes.getD l (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; exact List.getElem_mem hl
    obtain ⟨_, u, tu, av, htu, hr_av, hav_ws, heq⟩ := hinv.2 l hl
    have ha_in : a ∈ ws := hperm.mem_iff.mpr (by simp)
    have hr_in : ∀ x ∈ r, x ∈ ws := fun x hx => hperm.mem_iff.mpr (by simp [hx])
    have hsum_ws : sumLaneC ws l = laneVal a.c l + sumLaneC r l := by
      rw [sumLaneC_perm hperm l]; simp only [sumLaneC, List.map_cons, List.sum_cons]
    have hsum_nwr : sumLaneC (nw :: r) l = laneVal a.c l + sumLaneC r l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons, hnw_c]
    have hca1 := (hac_bl.2 l hl).1; have h32 := hge32 l hl
    rw [hsub0.2 l hl]
    have htu_stay : tu ≤ tuCap unres unres u := by
      cases unres <;> simp only [tuCap, ↓reduceIte, Bool.false_eq_true] at htu ⊢ <;> omega
    have htu_noop : tu ≤ tuCap unres unres (u + 1) := by
      cases unres <;> simp only [tuCap, ↓reduceIte, Bool.false_eq_true] at htu ⊢ <;> omega
    have htu_inc : tu + 1 ≤ tuCap unres unres (u + 1) := by
      cases unres <;> simp only [tuCap, ↓reduceIte, Bool.false_eq_true] at htu ⊢ <;> omega
    by_cases hca0 : laneVal a.c l = 0
    · rcases restrict_step_uop (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a', ha', hz'⟩
      · refine ⟨u + 1, tu, av, htu_noop, reachAvT_snoc_noop hr_av, ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact hz_in
        · rw [hwa]; exact hav_ws a ha_in
        · exact hav_ws w (hr_in w hrw)
      · refine ⟨u + 1, tu + 1, insert (nw.tt &&& (lanes.getD l (0, 0)).1) av, htu_inc, reachAvT_snoc_uop hr_av ha' hz', ?_, by omega⟩
        intro w hw; simp only [List.mem_cons] at hw
        rcases hw with rfl | hwa | hrw
        · exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
        · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
    · have hca1' : laneVal a.c l = 1 := by omega
      have hz_in : inAvailM (lanes.getD l (0, 0)).1 av (nw.tt &&& (lanes.getD l (0, 0)).1) := by
        rw [hnw_tt, restrict_xor (hL_sub _ hmem)]
        rcases (isFlatOn_iff _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
        · right; left; rw [h0, Nat.xor_zero]
        · left; rw [h1, Nat.xor_self]
      refine ⟨u, tu, av, htu_stay, hr_av, ?_, by omega⟩
      intro w hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | hwa | hrw
      · exact hz_in
      · rw [hwa]; exact hav_ws a ha_in
      · exact hav_ws w (hr_in w hrw)
  refine ⟨?_, hsub0.1, fun l hl => ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, hsub0.2 l hl⟩⟩
  cases keepA <;> simp only [↓reduceIte, Bool.false_eq_true]
  · refine ⟨hsub0.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    exact ⟨by rw [hsub0.2 l hl]; have := (hinv.2 l hl).1; omega, u', tu', av', htu', hr',
      fun w hw => hav' w (by simp only [List.mem_cons] at hw ⊢; tauto), heq'⟩
  · have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hsub0.1 hac_bl.1
      (fun l hl => by rw [hsub0.2 l hl]; have := hge32 l hl; have := (hac_bl.2 l hl).1; omega)
    refine ⟨hsa.1, fun l hl => ?_⟩
    obtain ⟨u', tu', av', htu', hr', hav', heq'⟩ := hstep_lane l hl
    have h62 := (hinv.2 l hl).1; have h32 := hge32 l hl; have hca := (hac_bl.2 l hl).1
    rw [hsa.2 l hl, hsub0.2 l hl]
    refine ⟨by omega, u', tu', av', htu', hr', hav', ?_⟩
    have hsc : sumLaneC (nw :: a :: r) l = laneVal a.c l + sumLaneC (nw :: r) l := by
      simp only [sumLaneC, List.map_cons, List.sum_cons]; omega
    rw [hsub0.2 l hl] at heq'
    omega
lemma step_kidsL {unres : Bool} {M target : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildT (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (laneT unres p.2) (avM_fn p.1))
    {k ls t pz : ℕ} {nt : Bool} {zs : List (Bool × ℕ)} {ws : List W}
    (hnd : (ws.map W.tt).Nodup) (hwf : ∀ w ∈ ws, WWF M pairs lanes w)
    (hinv : LaneInvT unres avM_fn lanes (k + 3) nt pz ws)
    (hpor : livePorT (bopM M) (uopM M) target ls zs t (ws.map W.tt).toFinset)
    (hle : zs.length ≤ k + 3) (ht_le : t ≤ tRem unres nt (k + 3)) (hng : ws.map W.tt ≠ [target]) :
    ∃ c ∈ kidsL unres M (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2) ⟨ls, nt, pz, ws⟩,
      ∃ zs' t', zs'.length ≤ k + 2 ∧ t' ≤ tRem unres c.nt (k + 2) ∧
        (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
        LaneInvT unres avM_fn lanes (k + 2) c.nt c.pz c.ws ∧
        livePorT (bopM M) (uopM M) target c.ls zs' t' (c.ws.map W.tt).toFinset := by
  have htr := livePorT_to_traceT hpor
  cases zs with
  | nil =>
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    exact absurd (by simp [hx]) hng
  | cons p zs' =>
    rcases p with ⟨isUop, z⟩
    have hle' : zs'.length ≤ k + 2 := by simp only [List.length_cons] at hle; omega
    have hge32 : ∀ l < lanes.length, 32 ≤ laneVal pz l :=
      (laneVal_guard_iff lanes.length pz hinv.1).mp (laneInvT_guard hL_ok hnd hwf hinv htr hle ht_le)
    let m60 := 2 ^ pairs.length - 1
    let gd := packedGuard lanes.length
    cases isUop with
    | false =>
      rcases hpor with ⟨s', ⟨A, rest, ⟨a_tt, b_tt, hab_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩
      have htl_por_trim := livePorT_trim_t htl_por
      let t' := min t zs'.length
      have ht'_le : t' ≤ tRem unres nt (k + 2) := by
        cases unres <;> cases nt <;> simp only [tRem, ↓reduceIte, Bool.false_eq_true] at ht_le ⊢ <;> omega
      have htl_tr := livePorT_to_traceT htl_por_trim
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htr_card := liveTraceT_card htl_tr
      rw [Finset.card_insert_of_notMem hzr] at htr_card
      have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
          (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
          (cws.map W.tt).toFinset = insert z rest →
          (chkT = true → t' = 0 ∨ cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
          ⟨cls, nt, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls nt cpz cws := by
        intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
        unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
            simp [hd, m60]
        · have h0 := ncuts0_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
          simp [h0, m60]
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      have hb_mem : b_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨wa, hwa_in, rfl⟩ := List.mem_map.mp ha_mem
      obtain ⟨wb, hwb_in, rfl⟩ := List.mem_map.mp hb_mem
      have hwab : wa ≠ wb := fun he => hab_tt (congrArg W.tt he)
      have go : ∀ {d : Bool} {a b : W} {l0 l1 post : List W},
          ws = l0 ++ (a :: (l1 ++ (b :: post))) →
          (ws.map W.tt).toFinset = ({a.tt, b.tt} : Finset ℕ) ∪ rest →
          z ∈ bopM M a.tt b.tt →
          (ls = 0 ∨ ls = a.tt ∨ ls = b.tt ∨ ls < z) →
          (∀ cws : List W, (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts d cws = m60) →
          ∃ c ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls nt pz ws ws [] 0,
            ∃ zs1 t1, zs1.length ≤ k + 2 ∧ t1 ≤ tRem unres c.nt (k + 2) ∧
              (c.ws.map W.tt).Nodup ∧ (∀ w ∈ c.ws, WWF M pairs lanes w) ∧
              LaneInvT unres avM_fn lanes (k + 2) c.nt c.pz c.ws ∧
              livePorT (bopM M) (uopM M) target c.ls zs1 t1 (c.ws.map W.tt).toFinset := by
        intro d a b l0 l1 post hws hset hz' hpor_ab hcut_c
        let r := l0 ++ l1 ++ post
        have hperm : ws.Perm (a :: b :: r) := by
          rw [hws]
          have p1 : (l0 ++ (a :: (l1 ++ (b :: post)))).Perm (a :: (l0 ++ (l1 ++ (b :: post)))) := List.perm_middle
          have p2 : (l0 ++ (l1 ++ (b :: post))).Perm (b :: (l0 ++ l1 ++ post)) := by
            simpa [List.append_assoc] using (List.perm_middle (l₁ := l0 ++ l1) (a := b) (l₂ := post))
          exact p1.trans (p2.cons a)
        have hnd_abr : ((a :: b :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
        have ha_nr : a.tt ∉ r.map W.tt := fun hm => (List.nodup_cons.mp hnd_abr).1 (List.mem_cons_of_mem _ hm)
        have hb_nr : b.tt ∉ r.map W.tt := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).1
        have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hnd_abr).2).2
        have hab' : a.tt ≠ b.tt := fun he => (List.nodup_cons.mp hnd_abr).1 (by simp [he])
        have hr_len : ws.length = r.length + 2 := by simpa using hperm.length_eq
        have hwf_a : WWF M pairs lanes a := hwf a (hperm.mem_iff.mpr (by simp))
        have hwf_b : WWF M pairs lanes b := hwf b (hperm.mem_iff.mpr (by simp))
        have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
        have hz_props := Finset.mem_filter.mp hz'
        have hfr : isFreshW M z ws = true :=
          isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
        have hpor_b : porOk ls a.tt b.tt z = true := porOk_of ls a.tt b.tt z hpor_ab
        have hz_op : ∃ isOr : Bool, z = if isOr then a.tt ||| b.tt else a.tt &&& b.tt := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_props
          rcases hz_props.1 with h | h
          · exact ⟨false, h⟩
          · exact ⟨true, h⟩
        obtain ⟨isOr, hz_eq⟩ := hz_op
        let zlo := if isOr then a.lo ||| b.lo else a.lo &&& b.lo
        let zhi := if isOr then a.hi ||| b.hi else a.hi &&& b.hi
        let zs1 := zlo ^^^ zhi
        let zs0 := zlo &&& zs1
        let za := if isOr then a.a &&& b.a else a.a ||| b.a
        let zb := if isOr then a.b ||| b.b else a.b &&& b.b
        let zc := za ||| zb
        let nw : W := ⟨z, zlo, zhi, zs0, zs1, za, zb, zc⟩
        have hwf_nw : WWF M pairs lanes nw := by
          cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
          · subst hz_eq; exact WWF_and hwf_a hwf_b
          · subst hz_eq; exact WWF_or hwf_a hwf_b
        have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt ∧ v ≠ b.tt := by
          intro v
          have hbase : (ws.map W.tt).toFinset = insert a.tt (insert b.tt (r.map W.tt).toFinset) := by
            ext x; simp [(hperm.map W.tt).mem_iff]
          have he : v ∈ insert a.tt (insert b.tt (r.map W.tt).toFinset) ↔ v ∈ ({a.tt, b.tt} : Finset ℕ) ∪ rest := by
            rw [← hbase, ← hset]
          simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
          constructor
          · intro hv
            have h1 : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
            have h2 : v ≠ b.tt := fun h => hb_nr (h ▸ hv)
            rcases he.mp (Or.inr (Or.inr hv)) with (h | h) | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact ⟨hr, h1, h2⟩
          · rintro ⟨hv, h1, h2⟩
            rcases he.mpr (Or.inr hv) with h | h | hr
            · exact absurd h h1
            · exact absurd h h2
            · exact hr
        let keepA : Bool := decide (a.tt ∈ rest)
        let keepB : Bool := decide (b.tt ∈ rest)
        let pz0 := (pz + (a.c &&& b.c)) - nw.c
        have hli := laneInvT_binary_step (nw := nw) isOr hwf_a hwf_b hz_eq rfl hz' hperm hinv hge32 keepA keepB
        have hstep_inv := hli.1
        have hpz0_lt := hli.2.1
        have h_cws_def : ∃ cws cpz,
            cws = (match keepA, keepB with | false, false => nw :: r | true, false => nw :: a :: r | false, true => nw :: b :: r | true, true => nw :: a :: b :: r) ∧
            cpz = (match keepA, keepB with | false, false => pz0 | true, false => pz0 - a.c | false, true => pz0 - b.c | true, true => (pz0 - a.c) - b.c) ∧
            (cws.map W.tt).Nodup ∧ (∀ w ∈ cws, WWF M pairs lanes w) ∧
            (cws.map W.tt).toFinset = insert z rest ∧ cws.length ≤ k + 3 := by
          have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
          have hz_na : z ≠ a.tt := fun he => hout (hset ▸ by simp [he])
          have hz_nb : z ≠ b.tt := fun he => hout (hset ▸ by simp [he])
          cases hka : keepA <;> cases hkb : keepB
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: r).map W.tt).Nodup := List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
            have hfs_c : ((nw :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                exact Or.inr ⟨hv, fun h => ha' (h ▸ hv), fun h => hb' (h ▸ hv)⟩
            have hlen_c : (nw :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: r, pz0, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_nb, hz_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h2 : v = b.tt
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr ⟨hv, fun h => ha' (h ▸ hv), h2⟩)
            have hlen_c : (nw :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: b :: r, pz0 - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∉ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
            have hfs_c : ((nw :: a :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · exact Or.inr (Or.inr ⟨hv, h1, fun h => hb' (h ▸ hv)⟩)
            have hlen_c : (nw :: a :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: r, pz0 - a.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw, hfs_c, hlen_c⟩
          · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
            have hb' : b.tt ∈ rest := by simpa [keepB] using hkb
            have hnd_c : ((nw :: a :: b :: r).map W.tt).Nodup :=
              List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nb, hz_nr], List.nodup_cons.mpr ⟨by simp [hab', ha_nr], List.nodup_cons.mpr ⟨hb_nr, hr_nd⟩⟩⟩
            have hfs_c : ((nw :: a :: b :: r).map W.tt).toFinset = insert z rest := by
              ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
              constructor
              · rintro (rfl | rfl | rfl | ⟨hv, _, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hb'; exact Or.inr hv
              · rintro (rfl | hv); exact Or.inl rfl
                by_cases h1 : v = a.tt
                · exact Or.inr (Or.inl h1)
                · by_cases h2 : v = b.tt
                  · exact Or.inr (Or.inr (Or.inl h2))
                  · exact Or.inr (Or.inr (Or.inr ⟨hv, h1, h2⟩))
            have hlen_c : (nw :: a :: b :: r).length ≤ k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfs_c, Finset.card_insert_of_notMem hzr]; omega
            exact ⟨nw :: a :: b :: r, (pz0 - a.c) - b.c, rfl, rfl, hnd_c, fun w hw => by rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw, hfs_c, hlen_c⟩
        obtain ⟨cws, cpz, hcws_eq, hcpz_eq, hnc, hwfc, hfc, hlen_c⟩ := h_cws_def
        have hstep_inv' : LaneInvT unres avM_fn lanes (k + 2) nt cpz cws := by rw [hcws_eq, hcpz_eq]; exact hstep_inv
        have hcpz_gd : cpz &&& gd = gd := laneInvT_guard hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle' ht'_le
        have hpz0_gd : pz0 &&& gd = gd := by
          rw [laneVal_guard_iff lanes.length pz0 hpz0_lt]
          intro l hl
          have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv'.1).mp hcpz_gd l hl
          have hsub_le : laneVal cpz l ≤ laneVal pz0 l := by
            rw [hcpz_eq]
            have hac_bl := WWF_c_bitLane hwf_a; have hbc_bl := WWF_c_bitLane hwf_b
            have h31 : ∀ j < lanes.length, 31 ≤ laneVal pz0 j := by
              intro j hj
              have hq : laneVal pz0 j + laneVal nw.c j = laneVal pz j + laneVal (a.c &&& b.c) j := (hli.2.2 j hj).2
              have := hge32 j hj; have := (WWF_c_bitLane hwf_nw).2 j hj |>.1; omega
            cases keepA <;> cases keepB
            · exact le_refl _
            · rw [(laneVal_sub_packed lanes.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj => by
                have := h31 j hj; have := (hbc_bl.2 j hj).1; omega)).2 l hl]; omega
            · rw [(laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)).2 l hl]; omega
            · have hsa := laneVal_sub_packed lanes.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj => by
                have := h31 j hj; have := (hac_bl.2 j hj).1; omega)
              have hsab := laneVal_sub_packed lanes.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj => by
                rw [hsa.2 j hj]; have := h31 j hj; have := (hac_bl.2 j hj).1; have := (hbc_bl.2 j hj).1; omega)
              rw [hsab.2 l hl, hsa.2 l hl]; omega
          omega
        have hcut : ncuts d cws = m60 := hcut_c cws hnc hwfc hfc
        have hbase_cut : Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post) = ncuts d r := by
          simp [r, ncuts_append, Nat.or_assoc]
        have hbin : ⟨z, nt, cpz, cws⟩ ∈ kidsBOne M m60 gd d (k + 3) ws.length ls nt pz ws a b (wsep d a) (wsep d b)
            (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) r post isOr := by
          unfold kidsBOne
          have hpor' : porOk ls a.tt b.tt (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hpor_b
          have hfr' : isFreshW M (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) ws = true := by
            cases isOr <;> simp only [↓reduceIte, Bool.false_eq_true] at hz_eq ⊢ <;> simpa [land_eq, lor_eq, ← hz_eq] using hfr
          simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hfr']
          have hcond_pz0 : Nat.beq (Nat.land pz0 gd) gd = true := Nat.beq_eq.mpr hpz0_gd
          have hbase_eq : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post)) (if d then zs1 else zs0) =
              wsep d nw ||| ncuts d r := by
            rw [hbase_cut, lor_eq, Nat.or_comm]; cases d <;> rfl
          have hnw_eq : (⟨if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt,
              if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo,
              if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi,
              Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)),
              Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi),
              if isOr then Nat.land a.a b.a else Nat.lor a.a b.a,
              if isOr then Nat.lor a.b b.b else Nat.land a.b b.b,
              Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)⟩ : W) = nw := by
            cases isOr <;> simp [nw, hz_eq, zlo, zhi, zs1, zs0, za, zb, zc]
          have hz_if : (if isOr then Nat.lor a.tt b.tt else Nat.land a.tt b.tt) = z := by
            cases isOr <;> simp [hz_eq]
          have hpz0_if : Nat.sub (Nat.add pz (Nat.land a.c b.c)) (Nat.lor (if isOr then Nat.land a.a b.a else Nat.lor a.a b.a) (if isOr then Nat.lor a.b b.b else Nat.land a.b b.b)) = pz0 := by
            cases isOr <;> rfl
          simp only [hpz0_if, hcond_pz0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hbase_if : Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (ncuts d l0)) (ncuts d l1)) (ncuts d post))
              (if d then Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi)
               else Nat.land (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (Nat.xor (if isOr then Nat.lor a.lo b.lo else Nat.land a.lo b.lo) (if isOr then Nat.lor a.hi b.hi else Nat.land a.hi b.hi))) =
              wsep d nw ||| ncuts d r := by
            cases isOr <;> simpa [zlo, zhi, zs1, zs0, land_eq, lor_eq, xor_eq] using hbase_eq
          rw [hnw_eq, hz_if, hbase_if]
          simp only [List.mem_append]
          cases hka : keepA <;> cases hkb : keepB <;> simp only [hka, hkb] at hcws_eq hcpz_eq
          · subst hcws_eq; subst hcpz_eq
            left; left; left
            have hle_b : Nat.ble (Nat.sub ws.length 1) (k + 3) = true := Nat.ble_eq.mpr (by change ws.length - 1 ≤ k + 3; simp at hlen_c; omega)
            have hcut_b : Nat.beq (wsep d nw ||| ncuts d r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
            simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk false (d && Nat.beq ws.length (k + 3)) z pz0 (nw :: r) hnc hwfc hfc (by simp)
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d b)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d b).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - b.c) (nw :: b :: r) hnc hwfc hfc
              (fun h => Or.inr (by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega))
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            left; left; right
            have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub pz0 a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            have hcut_b : Nat.beq (Nat.lor (wsep d nw ||| ncuts d r) (wsep d a)) m60 = true := by
              rw [Nat.beq_eq, lor_eq, ← hcut, ncuts_cons, ncuts_cons]
              apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_lor]
              cases (wsep d nw).testBit i <;> cases (ncuts d r).testBit i <;> cases (wsep d a).testBit i <;> rfl
            simp only [hle_b, hgd_b, hcut_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq ws.length (k + 3)) (d && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz0 - a.c) (nw :: a :: r) hnc hwfc hfc
              (fun h => Or.inr (by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega))
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
          · subst hcws_eq; subst hcpz_eq
            right
            have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
            have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz0 a.c) b.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
            simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
            exact hmem_chk (d && Nat.beq (Nat.succ ws.length) (k + 3)) (d && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz0 - a.c) - b.c) (nw :: a :: b :: r) hnc hwfc hfc
              (fun h => Or.inr (by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega))
              (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        have hmem_out : ⟨z, nt, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls nt pz ws ws [] 0 := by
          have htmp : ⟨z, nt, cpz, cws⟩ ∈ kidsBOuter M m60 gd d (k + 3) ws.length ls nt pz ws (l0 ++ (a :: (l1 ++ (b :: post)))) [] 0 := by
            apply mem_kidsBOuter_app l0 [] 0 l1 post ⟨z, nt, cpz, cws⟩
            have hrEq : rOfW (l0.reverse ++ []) l1.reverse post = r := by simp [rOfW, r]
            rw [hrEq]
            cases isOr
            · exact Or.inl hbin
            · exact Or.inr hbin
          rwa [← hws] at htmp
        exact ⟨⟨z, nt, cpz, cws⟩, hmem_out, zs', t', hle', ht'_le, hnc, hwfc, hstep_inv', hfc ▸ htl_por_trim⟩
      have hpor_pair : ls = 0 ∨ ls = wa.tt ∨ ls = wb.tt ∨ ls < z := by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr hlt))
      unfold kidsL; simp only [lenW_eq]
      cases hnt : nt
      · simp only [Bool.not_false, ↓reduceIte]
        have ht0 : t = 0 := by simp [tRem, hnt] at ht_le; omega
        have ht'0 : t' = 0 := by simp [t', ht0]
        have hcut0 : Nat.beq (ncuts false ws) (2 ^ pairs.length - 1) = true :=
          Nat.beq_eq.mpr (ncuts0_of_liveT hp hnd hwf htr hle (Or.inl ht0))
        simp only [hcut0, ↓reduceIte]
        have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
            (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 :=
          fun cws hnc hwfc hfc => ncuts0_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (Or.inl ht'0)
        obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
        · simpa only [m60, gd, hnt] using go hws hs hz hpor_pair hcut_child
        · simpa only [m60, gd, hnt] using go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        split_ifs with htight hcut0
        · have hlen_t : ws.length = k + 4 := Nat.beq_eq.mp htight
          have hcut_child : ∀ (cws : List W), (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
              (cws.map W.tt).toFinset = insert z rest → ncuts false cws = m60 := by
            intro cws hnc hwfc hfc
            have hwr : ws.length ≤ rest.card + 2 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
              have h1 := Finset.card_union_le ({wa.tt, wb.tt} : Finset ℕ) rest
              have h2 := Finset.card_insert_le wa.tt {wb.tt}; simp at h2; omega
            have hclen : cws.length = k + 3 := by
              rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnc, hfc, Finset.card_insert_of_notMem hzr]; omega
            exact ncuts0_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (Or.inr hclen)
          obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · simpa only [m60, gd, hnt] using go hws hs hz hpor_pair hcut_child
          · simpa only [m60, gd, hnt] using go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
        · exfalso
          have h0 := ncuts0_of_liveT hp hnd hwf htr hle (Or.inr (Nat.beq_eq.mp htight))
          simp [h0] at hcut0
        · obtain ⟨l0, l1, post, hws | hws⟩ := split_two hwa_in hwb_in hwab
          · obtain ⟨c, hc, rest_ex⟩ := go hws hs hz hpor_pair (fun _ _ hwfc hfc => ncuts1_of_liveT hp hwfc (hfc ▸ htl_tr))
            exact ⟨c, List.mem_append_left _ (by simpa only [m60, gd, hnt] using hc), rest_ex⟩
          · obtain ⟨c, hc, rest_ex⟩ := go hws (by rw [hs, Finset.pair_comm]) (bopM_comm M wa.tt wb.tt ▸ hz) (by tauto)
              (fun _ _ hwfc hfc => ncuts1_of_liveT hp hwfc (hfc ▸ htl_tr))
            exact ⟨c, List.mem_append_left _ (by simpa only [m60, gd, hnt] using hc), rest_ex⟩
    | true =>
      rcases hpor with ⟨ht1, s', ⟨A, rest, ⟨a_tt, rfl, hz⟩, hpor_c, hout, hs, rfl⟩, htl_por⟩
      have hnt_t : nt = true := by
        cases nt
        · simp [tRem] at ht_le; omega
        · rfl
      subst hnt_t
      have htl_por_trim := livePorT_trim_t htl_por
      let t' := min (t - 1) zs'.length
      have ht'_le : t' ≤ tRem unres unres (k + 2) := by
        cases unres <;> simp only [tRem, ↓reduceIte, Bool.false_eq_true] at ht_le ⊢ <;> omega
      have htl_tr := livePorT_to_traceT htl_por_trim
      have hzr : z ∉ rest := fun hm => hout (hs ▸ Finset.mem_union_right _ hm)
      have htr_card := liveTraceT_card htl_tr
      rw [Finset.card_insert_of_notMem hzr] at htr_card
      have hmem_chk : ∀ (chkT chkS : Bool) (cls cpz : ℕ) (cws : List W),
          (cws.map W.tt).Nodup → (∀ w ∈ cws, WWF M pairs lanes w) →
          (cws.map W.tt).toFinset = insert z rest →
          (chkT = true → t' = 0 ∨ cws.length = k + 3) → (chkS = true → cws.length = k + 2) →
          ⟨cls, unres, cpz, cws⟩ ∈ keepChk m60 chkT chkS cls unres cpz cws := by
        intro chkT chkS cls cpz cws hnc hwfc hfc hT hS
        unfold keepChk; cases chkT
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases chkS
          · simp
          · have hd := disjPair_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
            simp [hd, m60]
        · have h0 := ncuts0_of_liveT hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
          simp [h0, m60]
      have ha_mem : a_tt ∈ ws.map W.tt := List.mem_toFinset.mp (hs ▸ Finset.mem_union_left _ (by simp))
      obtain ⟨a, ha_in, rfl⟩ := List.mem_map.mp ha_mem
      have hz_props := Finset.mem_filter.mp hz
      have hzeq : z = M ^^^ a.tt := Finset.mem_singleton.mp hz_props.1
      have hws_le : ws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd, hs]
        have := Finset.card_union_le ({a.tt} : Finset ℕ) rest; rw [Finset.card_singleton] at this; omega
      have hfr : isFreshW M z ws = true :=
        isFreshW_true hz_props.2.1 hz_props.2.2 (fun hm => hout (List.mem_toFinset.mpr hm))
      have hpor_u : porOk1 ls a.tt z = true := porOk1_of ls a.tt z (by
        rcases hpor_c with h0 | hm | hlt
        · exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_singleton.mp hm))
        · exact Or.inr (Or.inr hlt))
      obtain ⟨l0, post, hws⟩ := List.append_of_mem ha_in
      let r := l0 ++ post
      have hperm : ws.Perm (a :: r) := by rw [hws]; exact List.perm_middle
      have hnd_ar : ((a :: r).map W.tt).Nodup := (hperm.map W.tt).nodup_iff.mp hnd
      have ha_nr : a.tt ∉ r.map W.tt := (List.nodup_cons.mp hnd_ar).1
      have hr_nd : (r.map W.tt).Nodup := (List.nodup_cons.mp hnd_ar).2
      have hr_len : ws.length = r.length + 1 := by simpa using hperm.length_eq
      have hwf_a : WWF M pairs lanes a := hwf a ha_in
      have hwf_r : ∀ w ∈ r, WWF M pairs lanes w := fun w hw => hwf w (hperm.mem_iff.mpr (by simp [hw]))
      let nw : W := ⟨z, m60 ^^^ a.lo, m60 ^^^ a.hi, a.hi &&& a.s1, a.s1, a.b, a.a, a.c⟩
      have hwf_nw : WWF M pairs lanes nw := by
        subst hzeq
        exact WWF_not (fun pq h => ⟨(hp pq h).1, (hp pq h).2.2.1⟩) (fun p h => (hL_ok p h).1) hwf_a
      have henne : ∀ v, v ∈ r.map W.tt ↔ v ∈ rest ∧ v ≠ a.tt := by
        intro v
        have hbase : (ws.map W.tt).toFinset = insert a.tt (r.map W.tt).toFinset := by
          ext x; simp [(hperm.map W.tt).mem_iff]
        have he : v ∈ insert a.tt (r.map W.tt).toFinset ↔ v ∈ ({a.tt} : Finset ℕ) ∪ rest := by rw [← hbase, ← hs]
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton, List.mem_toFinset] at he
        constructor
        · intro hv; have hne : v ≠ a.tt := fun h => ha_nr (h ▸ hv)
          rcases he.mp (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact ⟨hr, hne⟩
        · rintro ⟨hv, hne⟩
          rcases he.mpr (Or.inr hv) with h1 | hr
          · exact absurd h1 hne
          · exact hr
      let keepA : Bool := decide (a.tt ∈ rest)
      have hli := laneInvT_unary_step (nw := nw) (fun p h => (hL_ok p h).1) hwf_a hzeq rfl hz hperm hinv hge32 keepA
      have hstep_inv := hli.1
      have hpz0_lt := hli.2.1
      have hz_nr : z ∉ r.map W.tt := fun hm => hzr (henne z |>.mp hm).1
      have hz_na : z ≠ a.tt := fun he => hout (hs ▸ by simp [he])
      let cws := if keepA then nw :: a :: r else nw :: r
      let cpz := if keepA then (pz - a.c) - a.c else pz - a.c
      have hnd_c : (cws.map W.tt).Nodup := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · exact List.nodup_cons.mpr ⟨hz_nr, hr_nd⟩
        · exact List.nodup_cons.mpr ⟨by simp [nw, hz_na, hz_nr], List.nodup_cons.mpr ⟨ha_nr, hr_nd⟩⟩
      have hwfc : ∀ w ∈ cws, WWF M pairs lanes w := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_nw; rcases List.mem_cons.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
      have hfc : (cws.map W.tt).toFinset = insert z rest := by
        cases hka : keepA <;> simp only [cws, hka, ↓reduceIte, Bool.false_eq_true]
        · have ha' : a.tt ∉ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl; exact Or.inr ⟨hv, fun h => ha' (h ▸ hv)⟩
        · have ha' : a.tt ∈ rest := by simpa [keepA] using hka
          ext v; simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, henne, nw]
          constructor
          · rintro (rfl | rfl | ⟨hv, _⟩); exact Or.inl rfl; exact Or.inr ha'; exact Or.inr hv
          · rintro (rfl | hv); exact Or.inl rfl
            by_cases h1 : v = a.tt
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr ⟨hv, h1⟩)
      have hlen_c : cws.length ≤ k + 3 := by
        rw [← List.length_map W.tt, ← List.toFinset_card_of_nodup hnd_c, hfc, Finset.card_insert_of_notMem hzr]; omega
      have hcpz_gd : cpz &&& gd = gd := laneInvT_guard hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle' ht'_le
      have hpz0_gd : (pz - a.c) &&& gd = gd := by
        rw [laneVal_guard_iff lanes.length (pz - a.c) hpz0_lt]
        intro l hl
        have h32c := (laneVal_guard_iff lanes.length cpz hstep_inv.1).mp hcpz_gd l hl
        cases hka : keepA <;> simp only [cpz, hka, ↓reduceIte, Bool.false_eq_true] at h32c
        · exact h32c
        · have hac_bl := WWF_c_bitLane hwf_a
          have hsa := laneVal_sub_packed lanes.length (pz - a.c) a.c hpz0_lt hac_bl.1
            (fun j hj => by rw [(hli.2.2 j hj).2]; have := hge32 j hj; have := (hac_bl.2 j hj).1; omega)
          rw [hsa.2 l hl] at h32c; omega
      have hcut : ncuts true cws = m60 := ncuts1_of_liveT hp hwfc (hfc ▸ htl_tr)
      have hbase_cut : Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post) = ncuts true r := by
        simp [r, ncuts_append]
      have hun : ⟨z, unres, cpz, cws⟩ ∈ kidsUOne unres M m60 gd (k + 3) ws.length ls pz ws a (Nat.lor 0 (ncuts true l0)) r post := by
        unfold kidsUOne
        have hpor' : porOk1 ls a.tt (Nat.xor M a.tt) = true := by simpa [xor_eq, ← hzeq] using hpor_u
        have hpz0' : Nat.beq (Nat.land (Nat.sub pz a.c) gd) gd = true := Nat.beq_eq.mpr hpz0_gd
        have hfr' : isFreshW M (Nat.xor M a.tt) ws = true := by simpa [xor_eq, ← hzeq] using hfr
        simp only [hpor', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpz0', hfr', List.mem_append]
        have hnw_eq : (⟨Nat.xor M a.tt, Nat.xor m60 a.lo, Nat.xor m60 a.hi, Nat.land a.hi a.s1, a.s1, a.b, a.a, a.c⟩ : W) = nw := by
          simp [nw, hzeq]
        have hbase_eq : Nat.lor (Nat.lor (Nat.lor 0 (ncuts true l0)) (ncuts true post)) a.s1 = wsep true nw ||| ncuts true r := by
          rw [hbase_cut, lor_eq, Nat.or_comm]; rfl
        rw [hnw_eq, hbase_eq, show Nat.xor M a.tt = z from hzeq.symm]
        cases hka : keepA <;> simp only [cws, cpz, hka, ↓reduceIte, Bool.false_eq_true] at hnd_c hwfc hfc hlen_c hcpz_gd hcut ⊢
        · left
          have hle_b : Nat.ble ws.length (k + 3) = true := Nat.ble_eq.mpr hws_le
          have hcut_b : Nat.beq (wsep true nw ||| ncuts true r) m60 = true := by simpa [Nat.beq_eq, ncuts_cons] using hcut
          simp only [hle_b, hcut_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (!unres || Nat.beq ws.length (k + 3)) (unres && Nat.beq (Nat.succ ws.length) (k + 3)) z (pz - a.c) (nw :: r) hnd_c hwfc hfc
            (fun h => by cases unres <;> simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or, tRem, ↓reduceIte, Bool.false_eq_true] at h ht_le ht'_le ⊢
                         · left; omega
                         · right; have heq := Nat.beq_eq.mp h; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
        · right
          have hle_b : Nat.ble (Nat.succ ws.length) (k + 3) = true := Nat.ble_eq.mpr (by simp at hlen_c; omega)
          have hgd_b : Nat.beq (Nat.land (Nat.sub (Nat.sub pz a.c) a.c) gd) gd = true := Nat.beq_eq.mpr hcpz_gd
          simp only [hle_b, hgd_b, Bool.and_self, ↓reduceIte]
          exact hmem_chk (!unres || Nat.beq (Nat.succ ws.length) (k + 3)) (unres && Nat.beq (Nat.succ (Nat.succ ws.length)) (k + 3)) z ((pz - a.c) - a.c) (nw :: a :: r) hnd_c hwfc hfc
            (fun h => by cases unres <;> simp only [Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or, tRem, ↓reduceIte, Bool.false_eq_true] at h ht_le ht'_le ⊢
                         · left; omega
                         · right; have heq := Nat.beq_eq.mp h; simp; omega)
            (fun h => by have heq := Nat.beq_eq.mp (Bool.and_eq_true_iff.mp h).2; simp; omega)
      have hmem_un : ⟨z, unres, cpz, cws⟩ ∈ kidsU unres M m60 gd (k + 3) ws.length ls pz ws ws [] 0 := by
        have htmp : ⟨z, unres, cpz, cws⟩ ∈ kidsU unres M m60 gd (k + 3) ws.length ls pz ws (l0 ++ (a :: post)) [] 0 := by
          apply mem_kidsU_app l0 [] 0 post ⟨z, unres, cpz, cws⟩
          simpa [r] using hun
        rwa [← hws] at htmp
      unfold kidsL; simp only [lenW_eq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hne_cap : Nat.beq ws.length (k + 4) = false := by
        cases hb : Nat.beq ws.length (k + 4)
        · rfl
        · have := Nat.beq_eq.mp hb; omega
      simp only [hne_cap, Bool.false_eq_true, ↓reduceIte]
      exact ⟨⟨z, unres, cpz, cws⟩, List.mem_append_right _ hmem_un, zs', t', hle', ht'_le, hnd_c, hwfc, hstep_inv, hfc ▸ htl_por_trim⟩
theorem noptF_complete {unres : Bool} {M target : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildT (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (laneT unres p.2) (avM_fn p.1)) :
    ∀ (k ls : ℕ) (nt : Bool) (pz t : ℕ) (zs : List (Bool × ℕ)) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvT unres avM_fn lanes k nt pz ws →
      livePorT (bopM M) (uopM M) target ls zs t (ws.map W.tt).toFinset →
      zs.length ≤ k → t ≤ tRem unres nt k →
      noptF unres M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) k ls nt pz ws = true := by
  intro k; induction k with
  | zero =>
    intro ls nt pz t zs ws hnd _ _ hpor hle _
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptF, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro ls nt pz t zs ws hnd _ _ hpor hle ht_le
      have hnt0 : nt = false → t = 0 := fun h => by simp [tRem, h] at ht_le; omega
      exact reach1W_complete hnd hnt0 (livePorT_to_traceT hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro ls nt pz t zs ws hnd hwf _ hpor hle ht_le
        have hnt0 : nt = false → t = 0 := fun h => by simp [tRem, h] at ht_le; omega
        exact reach2W_complete hnd (fun w hw => (hwf w hw).sub) ht0 ht1 hnt0 (livePorT_to_traceT hpor) hle
      | succ k =>
        intro ls nt pz t zs ws hnd hwf hinv hpor hle ht_le
        change stepF unres M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF unres M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ls nt pz ws = true
        have hst := stepF_eq unres M target (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)
          (noptF unres M target (M ^^^ target) (2 ^ pairs.length - 1) (packedGuard lanes.length) (k + 2)) ⟨ls, nt, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', t', hle', ht'_le, hnc, hwfc, hinvc, hporc⟩ :=
            step_kidsL hp hL_ok hnd hwf hinv hpor hle ht_le hg
          exact ⟨c, hc, ih c.ls c.nt c.pz t' zs' c.ws hnc hwfc hinvc hporc hle' ht'_le⟩
lemma packFlatA_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatA tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = 0) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatA], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatA
    have hbit : (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) 0 then 1 else 0) + 64 * packFlatA tt rest) / 64 =
            packFlatA tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma packFlatB_bitLane (tt : ℕ) (lanes : List (ℕ × ℕ)) :
    bitLane (packFlatB tt lanes) lanes.length (fun l => tt &&& (lanes.getD l (0, 0)).1 = (lanes.getD l (0, 0)).1) := by
  induction lanes with
  | nil => exact ⟨by simp [packFlatB], fun l hl => by simp at hl⟩
  | cons p rest ih =>
    unfold packFlatB
    have hbit : (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) ≤ 1 := by split_ifs <;> decide
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [List.length_cons, Nat.pow_succ, Nat.mul_comm]; have := ih.1; omega
    · cases l with
      | zero =>
        rw [laneVal_zero]; simp only [List.getD_cons_zero]
        have hm : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) % 64 =
            (if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) := by omega
        rw [hm]; refine ⟨hbit, fun he => ?_⟩
        simpa [Nat.beq_eq, land_eq] using he
      | succ l =>
        rw [laneVal_succ]
        have hd : ((if Nat.beq (Nat.land tt p.1) p.1 then 1 else 0) + 64 * packFlatB tt rest) / 64 =
            packFlatB tt rest := by omega
        rw [hd]; simpa [List.getD_cons_succ] using ih.2 l (Nat.lt_of_succ_lt_succ hl)
lemma sumC_props {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    {ws : List W} (hwf : ∀ w ∈ ws, WWF M pairs lanes w) (hlen : ws.length ≤ 63) :
    sumC ws < 64 ^ lanes.length ∧
    ∀ l < lanes.length, laneVal (sumC ws) l = sumLaneC ws l ∧ sumLaneC ws l ≤ ws.length := by
  induction ws with
  | nil =>
    exact ⟨Nat.pos_of_ne_zero (by positivity), fun l _ => ⟨by simp [sumC, sumLaneC, laneVal_eq], by simp [sumLaneC]⟩⟩
  | cons w rest ih =>
    have hwf_w := hwf w (by simp)
    have hwf_r : ∀ x ∈ rest, WWF M pairs lanes x := fun x hx => hwf x (List.mem_cons_of_mem _ hx)
    have ⟨hlt_r, hl_r⟩ := ih hwf_r (by simp only [List.length_cons] at hlen; omega)
    have hc_bl := WWF_c_bitLane hwf_w
    have hadd := laneVal_add_packed lanes.length w.c (sumC rest) hc_bl.1 hlt_r (fun l hl => by
      have := (hc_bl.2 l hl).1; have := (hl_r l hl).1; have := (hl_r l hl).2
      simp only [List.length_cons] at hlen; omega)
    refine ⟨hadd.1, fun l hl => ?_⟩
    change laneVal (w.c + sumC rest) l = laneVal w.c l + sumLaneC rest l ∧
      laneVal w.c l + sumLaneC rest l ≤ rest.length + 1
    rw [hadd.2 l hl, (hl_r l hl).1]
    have := (hc_bl.2 l hl).1; have := (hl_r l hl).2
    exact ⟨rfl, by omega⟩
lemma checkW_WWF {M : ℕ} {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)} {w : W}
    (h : checkW M pairs lanes w = true) : WWF M pairs lanes w := by
  unfold checkW at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, land_eq, lor_eq, xor_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub, _⟩, _⟩, hlo⟩, hhi⟩, hs1⟩, hs0⟩, ha⟩, hb⟩, hc⟩ := h
  refine ⟨hsub, hlo, hhi, hs1, hs0, ?_, ?_, hc⟩
  · rw [ha]; exact packFlatA_bitLane w.tt lanes
  · rw [hb]; exact packFlatB_bitLane w.tt lanes
def avMOf (INP_ALL : List ℕ) (M : ℕ) : Finset ℕ :=
  (INP_ALL.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)
theorem prove_submat_core (unres : Bool) {NM CELL_FULL TARGET_FULL : ℕ} {INP_ALL : List ℕ}
    (hCELL : CELL_FULL = 2 ^ NM - 1)
    {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode NM CELL_FULL TARGET_FULL INP_ALL M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, ¬ buildT (bopM p.1) (uopM p.1) (TARGET_FULL &&& p.1) (p.2 - 1) (laneT unres p.2) (avMOf INP_ALL p.1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, true, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF unres M target ngoal m60 guard K s.ls s.nt s.pz s.ws) = true) :
    ¬ buildT (bopM M) (uopM M) (TARGET_FULL &&& M) K (tRem unres true K) (avMOf INP_ALL M) := by
  have testBit_CELL : ∀ r : ℕ, CELL_FULL.testBit r = decide (r < NM) := fun r => by
    rw [hCELL, Nat.testBit_two_pow_sub_one]
  unfold checkNode at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, Nat.ble_eq, land_eq, xor_eq,
    decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, List.contains_iff_mem, m60Of_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub, ht_eq⟩, ht0_b⟩, ht1_b⟩, hngoal⟩, hm60⟩, hguard⟩, hbinit⟩, hK15⟩, hL_chk⟩, hnd_inpw⟩, hwf_inpw⟩, hcov_inpw⟩, hsub_inpw⟩ := hchk
  have ht0 : target ≠ 0 := fun he => by simp [he] at ht0_b
  have ht1 : target ≠ M := fun he => by simp [he] at ht1_b
  let pairs := mkPairs M target (List.range NM)
  have hpairs : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
      M.testBit pq.2 = true ∧ target.testBit pq.2 = false := valid_mkPairs M target (List.range NM)
  have hL_props : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildT (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (laneT unres p.2) (avMOf INP_ALL p.1) := by
    intro p hp
    obtain ⟨⟨⟨⟨hp_sub, htp0⟩, htp1⟩, hp1⟩, _⟩ := hL_chk p hp
    have htp_eq : target &&& p.1 = TARGET_FULL &&& p.1 := by
      rw [ht_eq, Nat.and_assoc, Nat.and_comm M p.1, hp_sub]
    refine ⟨hp_sub, ?_, ?_, hp1, ?_⟩
    · rw [htp_eq]; intro he; simp [he] at htp0
    · rw [htp_eq]; intro he; simp [he] at htp1
    · rw [htp_eq]; exact hL p hp
  have hL_bnd : ∀ p ∈ lanes, 1 ≤ p.2 ∧ p.2 ≤ 31 := by
    intro p hp; have hc := hL_chk p hp; exact ⟨hc.1.2, hc.2⟩
  intro hb
  rw [← ht_eq] at hb
  obtain ⟨zs, hzs_le, S, hS_sub, hpor⟩ := exists_min_porT hb
  let l := inpw.filter (fun w => decide (w.tt ∈ S))
  have hl_sub : l ∈ inpw.sublists := List.mem_sublists.mpr List.filter_sublist
  have hl_nd : (l.map W.tt).Nodup :=
    hnd_inpw.sublist (List.Sublist.map W.tt List.filter_sublist)
  have hwf_l : ∀ w ∈ l, WWF M pairs lanes w := fun w hw =>
    checkW_WWF (hwf_inpw w (List.mem_filter.mp hw).1)
  have hl_fs : (l.map W.tt).toFinset = S := by
    ext x; simp only [l, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨w, ⟨_, hwS⟩, rfl⟩; exact hwS
    · intro hxS
      have hx_av := hS_sub hxS
      simp only [avMOf, Finset.mem_filter, List.mem_toFinset, List.mem_map] at hx_av
      rcases hx_av with ⟨⟨u, hu_in, rfl⟩, hx0, hx1⟩
      rcases hcov_inpw u hu_in with (h0 | h1) | hmem
      · exact absurd h0 hx0
      · exact absurd h1 hx1
      · obtain ⟨w, hw_in, hw_tt⟩ := List.mem_map.mp hmem
        exact ⟨w, ⟨hw_in, hw_tt.symm ▸ hxS⟩, hw_tt⟩
  have hpor' : livePorT (bopM M) (uopM M) target 0 zs (tRem unres true K) (l.map W.tt).toFinset := hl_fs ▸ hpor
  have htr' := livePorT_to_traceT hpor'
  have hcard_l : l.length ≤ K + 1 := by
    have := liveTraceT_card htr'
    rw [List.toFinset_card_of_nodup hl_nd, List.length_map] at this; omega
  have hbi := packedBInit_props_v3 K lanes hK15 hL_bnd
  have hsc := sumC_props hwf_l (by omega)
  have hsub_bi := laneVal_sub_packed lanes.length (packedBInit K lanes) (sumC l) hbi.1 hsc.1 (fun idx hidx => by
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have := hL_bnd _ hmem
    rw [hbi.2 idx hidx, (hsc.2 idx hidx).1]; have := (hsc.2 idx hidx).2; omega)
  have hinv_l : LaneInvT unres (avMOf INP_ALL) lanes K true (binit - sumC l) l := by
    rw [hbinit]
    refine ⟨hsub_bi.1, fun idx hidx => ?_⟩
    have hmem : lanes.getD idx (0, 0) ∈ lanes := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; exact List.getElem_mem hidx
    have hlp := hL_props _ hmem
    have hlb := hL_bnd _ hmem
    rw [hsub_bi.2 idx hidx, hbi.2 idx hidx, (hsc.2 idx hidx).1]
    have hsl := (hsc.2 idx hidx).2
    refine ⟨by omega, 0, 0, avMOf INP_ALL (lanes.getD idx (0, 0)).1, by cases unres <;> simp [tuCap], Finset.Subset.refl _, ?_, by omega⟩
    intro w hw
    have hw_inpw : w ∈ inpw := (List.mem_filter.mp hw).1
    obtain ⟨u, hu_in, hu_eq⟩ := List.mem_map.mp (hsub_inpw w hw_inpw)
    have hwm : w.tt &&& (lanes.getD idx (0, 0)).1 = u &&& (lanes.getD idx (0, 0)).1 := by
      rw [← hu_eq, Nat.and_assoc, Nat.and_comm M _, hlp.1]
    rw [hwm]
    by_cases h0 : u &&& (lanes.getD idx (0, 0)).1 = 0
    · exact Or.inl h0
    · by_cases h1 : u &&& (lanes.getD idx (0, 0)).1 = (lanes.getD idx (0, 0)).1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu_in, rfl⟩), h0, h1⟩))
  have hgd_l : (binit - sumC l) &&& guard = guard := by
    rw [hguard]; exact laneInvT_guard hL_props hl_nd hwf_l hinv_l htr' hzs_le (le_refl _)
  have hne : l.isEmpty = false := by
    cases hl : l
    · exfalso
      have h1 := ncuts1_of_liveT hpairs hwf_l htr'
      rw [hl, ncuts_nil] at h1
      have hp_pos : 0 < pairs.length := by
        have hpos : ∃ b < NM, M.testBit b = true ∧ target.testBit b = true := by
          by_contra hall; push Not at hall
          apply ht0; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.zero_testBit]
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · exact Bool.eq_false_iff.mpr (hall b hb' hMb)
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        have hneg : ∃ b < NM, M.testBit b = true ∧ target.testBit b = false := by
          by_contra hall; push Not at hall
          apply ht1; apply Nat.eq_of_testBit_eq; intro b
          by_cases hb' : b < NM
          · by_cases hMb : M.testBit b = true
            · have htb : target.testBit b = true := by
                cases h : target.testBit b
                · exact absurd h (hall b hb' hMb)
                · rfl
              rw [htb, hMb]
            · have hm0 : M.testBit b = false := Bool.eq_false_iff.mpr hMb
              rw [ht_eq, Nat.testBit_land, hm0, Bool.and_false]
          · have hMb : M.testBit b = false := by
              have := congrArg (fun n => n.testBit b) hM_sub
              rw [Nat.testBit_land, testBit_CELL] at this; simp [hb'] at this; exact this
            rw [ht_eq, Nat.testBit_land, hMb, Bool.and_false]
        obtain ⟨p, hp1, hp2, hp3⟩ := hpos
        obtain ⟨q, hq1, hq2, hq3⟩ := hneg
        have hmem : (p, q) ∈ pairs := by
          simp only [pairs, mkPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
            Bool.and_eq_true, Bool.not_eq_true']
          exact ⟨p, ⟨hp1, hp2, hp3⟩, q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact List.length_pos_of_mem hmem
      have hpow : 1 < 2 ^ pairs.length := Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
      omega
    · rfl
  have hok : okRoot m60 guard binit K l = true := by
    unfold okRoot
    simp only [hne, Bool.not_false, Bool.true_and, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, land_eq]
    refine ⟨⟨⟨hcard_l, hgd_l⟩, ?_⟩, ?_⟩
    · rw [hm60]
      cases hlen : Nat.beq l.length (K + 1)
      · simp only [Bool.not_false]; exact ncuts1_of_liveT hpairs hwf_l htr'
      · simp only [Bool.not_true]; exact ncuts0_of_liveT hpairs hl_nd hwf_l htr' hzs_le (Or.inr (Nat.beq_eq.mp hlen))
    · split_ifs with h
      · rw [hm60]; exact disjPair_of_liveT hpairs hl_nd hwf_l htr' hzs_le h
      · rfl
  have hl_root : l ∈ inpw.sublists.filter (okRoot m60 guard binit K) := List.mem_filter.mpr ⟨hl_sub, hok⟩
  have h1 := noptF_complete ht0 ht1 hpairs hL_props K 0 true (binit - sumC l) (tRem unres true K) zs l hl_nd hwf_l hinv_l hpor' hzs_le (le_refl _)
  rw [← hngoal, ← hm60, ← hguard] at h1
  have h2 := List.all_eq_true.mp hRoots ⟨0, true, Nat.sub binit (sumC l), l⟩ (List.mem_map.mpr ⟨l, hl_root, rfl⟩)
  change !noptF unres M target ngoal m60 guard K 0 true (binit - sumC l) l = true at h2
  rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submat {NM CELL_FULL TARGET_FULL : ℕ} {INP_ALL : List ℕ}
    (hCELL : CELL_FULL = 2 ^ NM - 1)
    {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode NM CELL_FULL TARGET_FULL INP_ALL M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute TARGET_FULL (avMOf INP_ALL) p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, true, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF true M target ngoal m60 guard K s.ls s.nt s.pz s.ws) = true) :
    SubRefute TARGET_FULL (avMOf INP_ALL) M K :=
  prove_submat_core true hCELL hchk hL hRoots
theorem prove_submat1 {NM CELL_FULL TARGET_FULL : ℕ} {INP_ALL : List ℕ}
    (hCELL : CELL_FULL = 2 ^ NM - 1)
    {M target ngoal m60 guard binit K : ℕ} {lanes : List (ℕ × ℕ)} {inpw : List W}
    (hchk : checkNode NM CELL_FULL TARGET_FULL INP_ALL M target ngoal m60 guard binit K lanes inpw = true)
    (hL : ∀ p ∈ lanes, SubRefute1 TARGET_FULL (avMOf INP_ALL) p.1 (p.2 - 1))
    (hRoots : ((inpw.sublists.filter (okRoot m60 guard binit K)).map (fun l => (⟨0, true, Nat.sub binit (sumC l), l⟩ : St))).all
      (fun s => !noptF false M target ngoal m60 guard K s.ls s.nt s.pz s.ws) = true) :
    SubRefute1 TARGET_FULL (avMOf INP_ALL) M K :=
  prove_submat_core false hCELL hchk hL hRoots
theorem empty_submat {NM CELL_FULL TARGET_FULL : ℕ} {INP_ALL : List ℕ}
    (hCELL : CELL_FULL = 2 ^ NM - 1)
    (M t n q g b k : ℕ) (L : List (ℕ × ℕ)) (ws : List W)
    (hc : checkNode NM CELL_FULL TARGET_FULL INP_ALL M t n q g b k L ws = true)
    (hl : ∀ v ∈ L, SubRefute TARGET_FULL (avMOf INP_ALL) v.1 (v.2 - 1))
    (he : (ws.sublists.filter (okRoot q g b k)).isEmpty = true) :
    SubRefute TARGET_FULL (avMOf INP_ALL) M k := by
  apply prove_submat hCELL hc hl
  cases eq : ws.sublists.filter (okRoot q g b k) with
  | nil => rfl
  | cons _ _ => simp [eq] at he
theorem empty_submat1 {NM CELL_FULL TARGET_FULL : ℕ} {INP_ALL : List ℕ}
    (hCELL : CELL_FULL = 2 ^ NM - 1)
    (M t n q g b k : ℕ) (L : List (ℕ × ℕ)) (ws : List W)
    (hc : checkNode NM CELL_FULL TARGET_FULL INP_ALL M t n q g b k L ws = true)
    (hl : ∀ v ∈ L, SubRefute1 TARGET_FULL (avMOf INP_ALL) v.1 (v.2 - 1))
    (he : (ws.sublists.filter (okRoot q g b k)).isEmpty = true) :
    SubRefute1 TARGET_FULL (avMOf INP_ALL) M k := by
  apply prove_submat1 hCELL hc hl
  cases eq : ws.sublists.filter (okRoot q g b k) with
  | nil => rfl
  | cons _ _ => simp [eq] at he
end LaneSoundness
section CircBridge
def isNotOp : GateOp → Bool
  | .not => true
  | _ => false
def notCountG (gs : List Gate) : ℕ :=
  (gs.filter fun g => isNotOp g.op).length
lemma notCountG_nil : notCountG [] = 0 := rfl
lemma notCountG_cons (g : Gate) (gs : List Gate) :
    notCountG (g :: gs) = (isNotOp g.op).toNat + notCountG gs := by
  rcases g with ⟨op, ins⟩
  unfold notCountG
  cases op <;> simp [isNotOp]
  omega
lemma notCountG_eq_notCount (C : Circuit) :
    notCountG C.gates = PEqualNP.NotBracket.notCount C := by
  unfold notCountG PEqualNP.NotBracket.notCount
  congr 1
  apply List.filter_congr
  intro g _
  cases g.op <;> rfl
lemma notCountG_le_length (gs : List Gate) : notCountG gs ≤ gs.length :=
  List.length_filter_le _ gs
def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]
def beh (W : List (List Bool)) (i : ℕ) : ℕ := enc (W.map fun w => w.getD i false)
theorem getD_map_row (W : List (List Bool)) (i r : ℕ) :
    (W.map fun w => w.getD i false).getD r false = (W.getD r []).getD i false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases W[r]? <;> simp
theorem beh_testBit (W : List (List Bool)) (i r : ℕ) :
    (beh W i).testBit r = (W.getD r []).getD i false := by
  rw [beh, testBit_enc, getD_map_row]
theorem row_of_lt {W : List (List Bool)} {r : ℕ} (h : r < W.length) : W.getD r [] ∈ W := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h
theorem row_of_ge {W : List (List Bool)} {r : ℕ} (h : W.length ≤ r) : W.getD r [] = [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
theorem getD_step_ne {w : List Bool} {g : Gate} {i : ℕ} (hi : i ≠ w.length) :
    (step w g).getD i false = w.getD i false := by
  simp only [step, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_gt_of_ne hi with h | h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
theorem getD_step_eq {w : List Bool} {g : Gate} :
    (step w g).getD w.length false = g.op.eval (g.inputs.map fun i => w.getD i false) := by
  simp [step, List.getD_eq_getElem?_getD]
theorem mapstep_row (W : List (List Bool)) (g : Gate) (r : ℕ) :
    (W.map (fun w => step w g)).getD r [] = if r < W.length then step (W.getD r []) g else [] := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases h : r < W.length
  · simp [h]
  · simp [h]
theorem beh_old {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) (g : Gate) {i : ℕ}
    (hi : i ≠ L) : beh (W.map (fun w => step w g)) i = beh W i := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]; rw [getD_step_ne (by rw [hl _ (row_of_lt h)]; exact hi)]
  · simp only [h, ↓reduceIte]; rw [row_of_ge (Nat.le_of_not_lt h)]
theorem beh_beyond {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L) {i : ℕ}
    (hi : L ≤ i) : beh W i = 0 := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, Nat.zero_testBit]
  by_cases h : r < W.length
  · exact List.getD_eq_default _ _ (by rw [hl _ (row_of_lt h)]; exact hi)
  · rw [row_of_ge (Nat.le_of_not_lt h)]; rfl
theorem beh_ltNM {NM : ℕ} {W : List (List Bool)} (hN : W.length = NM) (i r : ℕ) (hr : NM ≤ r) :
    (beh W i).testBit r = false := by
  rw [beh_testBit, row_of_ge (by omega)]; rfl
lemma land_CELL {NM CELL_FULL : ℕ} (hCELL : CELL_FULL = 2 ^ NM - 1)
    {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x &&& CELL_FULL = x := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_land, hCELL, Nat.testBit_two_pow_sub_one]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
lemma lor_CELL {NM CELL_FULL : ℕ} (hCELL : CELL_FULL = 2 ^ NM - 1)
    {x : ℕ} (hx : ∀ r, NM ≤ r → x.testBit r = false) : x ||| CELL_FULL = CELL_FULL := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [Nat.testBit_lor, hCELL, Nat.testBit_two_pow_sub_one]
  by_cases h : r < NM <;> simp [h]; exact hx r (Nat.le_of_not_lt h)
def okGateN (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2
theorem beh_new {NM : ℕ} {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (g : Gate) (z : ℕ)
    (hz : ∀ r, (r < NM → z.testBit r =
        g.op.eval (g.inputs.map fun i => (W.getD r []).getD i false)) ∧
      (NM ≤ r → z.testBit r = false)) :
    beh (W.map (fun w => step w g)) L = z := by
  apply Nat.eq_of_testBit_eq; intro r
  rw [beh_testBit, mapstep_row]
  by_cases h : r < W.length
  · simp only [h, ↓reduceIte]
    have := getD_step_eq (w := W.getD r []) (g := g)
    rw [hl _ (row_of_lt h)] at this
    rw [this, (hz r).1 (hN ▸ h)]
  · simp only [h, ↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem gate_stepM {NM CELL_FULL : ℕ} (hCELL : CELL_FULL = 2 ^ NM - 1)
    {W : List (List Bool)} {L : ℕ} (hl : ∀ w ∈ W, w.length = L)
    (hN : W.length = NM) (av : Finset ℕ) (hinv : ∀ i, inAvailM CELL_FULL av (beh W i))
    (g : Gate) (hg : okGateN g) :
    ∃ z, (inAvailM CELL_FULL av z ∨ (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ z ∈ bopM CELL_FULL a b) ∨
        (g.op = GateOp.not ∧ ∃ a ∈ av, z ∈ uopM CELL_FULL a)) ∧
      beh (W.map (fun w => step w g)) L = z := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  simp only at hlen
  have hi := beh_ltNM hN
  have hmk : ∀ r, NM ≤ r → CELL_FULL.testBit r = false := fun r hr => by
    rw [hCELL, Nat.testBit_two_pow_sub_one]; simp; omega
  have hmk' : ∀ r, r < NM → CELL_FULL.testBit r = true := fun r hr => by
    rw [hCELL, Nat.testBit_two_pow_sub_one]; simp; omega
  match inputs, hlen with
  | [], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
    · refine ⟨0, Or.inl (Or.inl rfl), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [GateOp.eval], fun _ => by simp⟩
    · refine ⟨CELL_FULL, Or.inl (Or.inr (Or.inl rfl)), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun hr => by simp [hmk' r hr, GateOp.eval], hmk r⟩
  | [i], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨beh W i, Or.inl (hinv i), beh_new hl hN _ _ ?_⟩
      intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], hi i r⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | [i, j], _ =>
    rcases hop with rfl | rfl | rfl
    · refine ⟨beh W i &&& beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i &&& beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i &&& beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · simp [hi0] at hz0
            · left; rw [hi1, Nat.and_comm, land_CELL hCELL (hi j)]; exact hinv j
            · rcases hinv j with hj0 | hj1 | hjm
              · simp [hj0] at hz0
              · left; rw [hj1, land_CELL hCELL (hi i)]; exact hinv i
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.and_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr]⟩
    · refine ⟨beh W i ||| beh W j, ?_, beh_new hl hN _ _ ?_⟩
      · by_cases hz0 : beh W i ||| beh W j = 0
        · exact Or.inl (Or.inl hz0)
        · by_cases hz1 : beh W i ||| beh W j = CELL_FULL
          · exact Or.inl (Or.inr (Or.inl hz1))
          · rcases hinv i with hi0 | hi1 | him
            · left; rw [hi0, Nat.zero_or]; exact hinv j
            · rw [hi1, Nat.or_comm, lor_CELL hCELL (hi j)] at hz1; exact absurd rfl hz1
            · rcases hinv j with hj0 | hj1 | hjm
              · left; rw [hj0, Nat.or_zero]; exact hinv i
              · rw [hj1, lor_CELL hCELL (hi i)] at hz1; exact absurd rfl hz1
              · by_cases he : beh W i = beh W j
                · left; rw [he, Nat.or_self]; exact hinv j
                · exact Or.inr (Or.inl ⟨_, him, _, hjm, he, Finset.mem_filter.mpr ⟨by simp, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun _ => by simp [beh_testBit, GateOp.eval], fun hr => by simp [hi i r hr, hi j r hr]⟩
    · refine ⟨CELL_FULL ^^^ beh W i, ?_, beh_new hl hN _ _ ?_⟩
      · rcases hinv i with h0 | h1 | hmem
        · left; right; left; simp [h0]
        · left; left; simp [h1]
        · by_cases hz0 : CELL_FULL ^^^ beh W i = 0
          · exact Or.inl (Or.inl hz0)
          · by_cases hz1 : CELL_FULL ^^^ beh W i = CELL_FULL
            · exact Or.inl (Or.inr (Or.inl hz1))
            · exact Or.inr (Or.inr ⟨rfl, beh W i, hmem, Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _, hz0, hz1⟩⟩)
      · intro r; exact ⟨fun hr => by simp [Nat.testBit_xor, hmk' r hr, beh_testBit, GateOp.eval],
          fun hr => by simp [Nat.testBit_xor, hmk r hr, hi i r hr]⟩
  | _ :: _ :: _ :: _, h => simp at h
def stepAll (gs : List Gate) (W : List (List Bool)) : List (List Bool) :=
  gs.foldl (fun W g => W.map (fun w => step w g)) W
theorem stepAll_eq (gs : List Gate) :
    ∀ W, stepAll gs W = W.map (fun w => gs.foldl step w) := by
  induction gs with
  | nil => intro W; simp [stepAll]
  | cons g gs ih => intro W; show stepAll gs (W.map (fun w => step w g)) = _; rw [ih, List.map_map]; rfl
theorem to_buildM1 {NM CELL_FULL TARGET_FULL : ℕ} (hCELL : CELL_FULL = 2 ^ NM - 1)
    (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      buildT (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length (notCountG gs) av := by
  induction gs with
  | nil =>
    intro L W av _ _ hinv o ho
    rcases (ho ▸ hinv o) with h0 | h1 | hmem
    · exact absurd h0 ht0
    · exact absurd h1 ht1
    · exact hmem
  | cons g gs ih =>
    intro L W av hl hN hinv o ho
    obtain ⟨z, hz, hbz⟩ := gate_stepM hCELL hl hN av hinv g (hg g (by simp))
    have hl' : ∀ w ∈ W.map (fun w => step w g), w.length = L + 1 := by
      intro w hw; obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw; simp [step, hl w0 hw0]
    have hN' : (W.map (fun w => step w g)).length = NM := by simp [hN]
    rw [List.length_cons, notCountG_cons]
    rcases hz with hin | ⟨a, ha, b, hb, hab, hz⟩ | ⟨hnot, a, ha, hz⟩
    · have hinv' : ∀ i, inAvailM CELL_FULL av (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact hin
        · rw [beh_old hl g hi]; exact hinv i
      exact Or.inl (buildT_mono_t (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ av hl' hN' hinv' o ho) (Nat.le_add_left _ _))
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz,
        buildT_mono_t (ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho) (Nat.le_add_left _ _)⟩)
    · have hinv' : ∀ i, inAvailM CELL_FULL (insert z av) (beh (W.map (fun w => step w g)) i) := by
        intro i; by_cases hi : i = L
        · subst hi; rw [hbz]; exact Or.inr (Or.inr (Finset.mem_insert_self _ _))
        · rw [beh_old hl g hi]
          rcases hinv i with h0 | h1 | hm
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Finset.mem_insert_of_mem hm))
      simp only [hnot, isNotOp, Bool.toNat_true]
      exact Or.inr (Or.inr ⟨by omega, a, ha, z, hz,
        by simpa only [Nat.add_sub_cancel_left] using ih (fun g hg' => hg g (List.mem_cons_of_mem _ hg')) (L + 1) _ (insert z av) hl' hN' hinv' o ho⟩)
theorem to_buildM {NM CELL_FULL TARGET_FULL : ℕ} (hCELL : CELL_FULL = 2 ^ NM - 1)
    (gs : List Gate) (hg : ∀ g ∈ gs, okGateN g)
    (ht0 : TARGET_FULL ≠ 0) (ht1 : TARGET_FULL ≠ CELL_FULL) :
    ∀ (L : ℕ) (W : List (List Bool)) (av : Finset ℕ), (∀ w ∈ W, w.length = L) → W.length = NM →
      (∀ i, inAvailM CELL_FULL av (beh W i)) → ∀ o, beh (stepAll gs W) o = TARGET_FULL →
      buildT (bopM CELL_FULL) (uopM CELL_FULL) TARGET_FULL gs.length gs.length av :=
  fun L W av hl hN hinv o ho =>
    buildT_mono_t (to_buildM1 hCELL gs hg ht0 ht1 L W av hl hN hinv o ho) (notCountG_le_length gs)
end CircBridge
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 2042206655
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def X_FULL : List (List Bool) := allCells.map (fun p => PEqualNP.Represents.oneEach p.1 p.2)
lemma hCELL : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i => let x := beh X_FULL i; Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (2042206655 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
abbrev SubR := SubRefute1 TARGET_FULL (avMOf INP_ALL)
abbrev mkIw := mkInpw NM INP_ALL
abbrev chkN := checkNode NM CELL_FULL TARGET_FULL INP_ALL
abbrev pSub := @prove_submat1 NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev eSub := @empty_submat1 NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev fnN (u : Bool) (M t ng m60 g k : ℕ) (s : St) : Bool := !noptF u M t ng m60 g k s.ls s.nt s.pz s.ws
abbrev rsN (m60 g bi k : ℕ) (iw : List W) : List St := (iw.sublists.filter (okRoot m60 g bi k)).map (fun l => ⟨0, true, Nat.sub bi (sumC l), l⟩)
section Checks
def m0 : ℕ := Nat.sub (Nat.shiftLeft 1 20) 1
def w0 : List W := mkIw 2929344 2658432 []
abbrev f0 := fnN false 2929344 2658432 270912 m0 0
abbrev r0 := rsN m0 0 0 5 w0
lemma c0 : chkN 2929344 2658432 270912 m0 0 0 5 [] w0 = true := by decide +kernel
lemma o0 : (r0).all (f0 5) = true := by decide +kernel
lemma s0 : SubR 2929344 5 := pSub c0 ball_nil o0
lemma s1 : SubR 3461952 5 :=
  permSubRefute1By [(19,20),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s2 : SubR 6923904 5 :=
  permSubRefute1By [(18,22),(12,16),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s3 : SubR 10918464 5 :=
  permSubRefute1By [(19,23),(13,17),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s4 : SubR 587348160 5 :=
  permSubRefute1By [(18,19),(21,29),(19,25),(18,24),(9,17),(9,15),(9,11),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s5 : SubR 704817792 5 :=
  permSubRefute1By [(21,29),(19,27),(18,25),(7,9),(6,9),(7,17),(6,15),(9,13),(7,12),(6,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s6 : SubR 187433664 5 :=
  permSubRefute1By [(15,27),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s7 : SubR 596520960 5 :=
  permSubRefute1By [(18,19),(15,19),(21,29),(12,19),(13,18),(9,13),(15,25),(6,13),(7,12),(9,24),(7,23),(6,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s8 : SubR 852172800 5 :=
  permSubRefute1By [(18,19),(15,19),(21,29),(12,19),(18,28),(9,13),(7,13),(15,25),(6,13),(12,23),(9,22),(7,17),(6,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
def m9 : ℕ := Nat.sub (Nat.shiftLeft 1 20) 1
def w9 : List W := mkIw 11811205824 1073778816 []
abbrev f9 := fnN false 11811205824 1073778816 10737427008 m9 0
abbrev r9 := rsN m9 0 0 5 w9
lemma c9 : chkN 11811205824 1073778816 10737427008 m9 0 0 5 [] w9 = true := by decide +kernel
lemma o9 : (r9).all (f9 5) = true := by decide +kernel
lemma s9 : SubR 11811205824 5 := pSub c9 ball_nil o9
lemma s10 : SubR 13958697792 5 :=
  permSubRefute1By [(31,32),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9
lemma s11 : SubR 20401173696 5 :=
  permSubRefute1By [(33,34),(15,16),(9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9
lemma s12 : SubR 44023585344 5 :=
  permSubRefute1By [(31,35),(13,17),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9
lemma s13 : SubR 11814044352 5 :=
  permSubRefute1By [(12,13),(15,21),(13,19),(12,18),(9,33),(7,30),(6,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9
lemma s14 : SubR 44034165312 5 :=
  permSubRefute1By [(6,35),(12,15),(12,13),(15,23),(13,21),(12,18),(7,30),(9,33),(7,11),(6,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9
lemma s15 : SubR 11814088704 5 :=
  permSubRefute1By [(6,7),(15,21),(13,18),(12,19),(9,33),(7,31),(6,30)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s16 : SubR 20406153216 5 :=
  permSubRefute1By [(33,34),(7,9),(6,7),(6,15),(15,22),(9,19),(7,18),(6,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9
lemma s17 : SubR 11995710144 5 :=
  permSubRefute1By [(15,27),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s9
lemma s18 : SubR 38168168640 5 :=
  permSubRefute1By [(6,7),(9,21),(6,18),(7,19),(21,35),(19,31),(18,30),(9,29),(6,25),(7,24),(9,15),(9,11),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s19 : SubR 11998593024 5 :=
  permSubRefute1By [(6,7),(9,21),(7,18),(6,19),(15,21),(12,19),(13,18),(15,33),(13,31),(12,30),(9,27),(7,25),(6,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s20 : SubR 38177341440 5 :=
  permSubRefute1By [(7,9),(7,21),(9,18),(7,19),(6,15),(21,35),(12,19),(13,18),(15,31),(13,30),(12,29),(9,25),(7,24),(6,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
def l21 : List (ℕ × ℕ) := [(3461952,6),(2929344,6)]
def g21 : ℕ := 0x820
def b21 : ℕ := 0x820
def m21 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w21 : List W := mkIw 3994560 3707264 l21
abbrev f21 := fnN false 3994560 3707264 287296 m21 g21
abbrev r21 := rsN m21 g21 b21 6 w21
lemma c21 : chkN 3994560 3707264 287296 m21 g21 b21 6 l21 w21 = true := by decide +kernel
lemma o21 : (r21).all (f21 6) = true := by decide +kernel
lemma s21 : SubR 3994560 6 := pSub c21 (ball_cons s1 (ball_cons s0 ball_nil)) o21
lemma s22 : SubR 7989120 6 :=
  permSubRefute1By [(18,22),(12,16),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s23 : SubR 11451072 6 :=
  permSubRefute1By [(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s24 : SubR 15445632 6 :=
  permSubRefute1By [(20,23),(18,22),(14,17),(12,16),(8,11),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
def l25 : List (ℕ × ℕ) := [(2929344,6)]
def g25 : ℕ := 0x20
def b25 : ℕ := 0x20
def m25 : ℕ := Nat.sub (Nat.shiftLeft 1 32) 1
def w25 : List W := mkIw 2929355 2658443 l25
abbrev f25 := fnN false 2929355 2658443 270912 m25 g25
abbrev r25 := rsN m25 g25 b25 6 w25
lemma c25 : chkN 2929355 2658443 270912 m25 g25 b25 6 l25 w25 = true := by decide +kernel
lemma o25 : (r25).all (f25 6) = true := by decide +kernel
lemma s25 : SubR 2929355 6 := pSub c25 (ball_cons s0 ball_nil) o25
lemma s26 : SubR 3461965 6 :=
  permSubRefute1By [(19,20),(13,14),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s27 : SubR 6923930 6 :=
  permSubRefute1By [(18,22),(12,16),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s28 : SubR 721599168 6 :=
  permSubRefute1By [(18,19),(21,29),(20,27),(19,25),(18,24),(9,17),(8,15),(9,14),(8,11),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s29 : SubR 855850176 6 :=
  permSubRefute1By [(18,19),(21,29),(20,28),(19,25),(18,24),(9,17),(8,16),(9,15),(8,14),(9,11),(8,10),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s30 : SubR 704817834 6 :=
  permSubRefute1By [(21,29),(19,27),(18,25),(7,9),(6,9),(7,17),(6,15),(9,13),(7,12),(6,11),(1,3),(0,1),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s31 : SubR 255591360 6 :=
  permSubRefute1By [(15,27),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s32 : SubR 732695232 6 :=
  permSubRefute1By [(1,19),(1,13),(1,7),(1,3),(15,19),(15,29),(13,27),(7,25),(9,18),(7,12),(3,24),(1,23),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s33 : SubR 766774080 6 :=
  permSubRefute1By [(1,19),(1,7),(3,7),(3,15),(19,29),(15,27),(13,26),(1,24),(0,1),(9,18),(0,12),(7,23),(3,20),(1,11),(0,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s34 : SubR 988286592 6 :=
  permSubRefute1By [(7,19),(7,13),(1,3),(3,9),(15,19),(9,29),(15,28),(13,27),(7,25),(0,1),(0,6),(9,18),(7,12),(6,23),(3,22),(1,11),(0,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s35 : SubR 732868608 6 :=
  permSubRefute1By [(3,21),(3,9),(3,15),(19,21),(1,21),(7,19),(13,15),(15,18),(0,15),(6,13),(9,29),(7,27),(6,25),(3,24),(1,23),(0,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s36 : SubR 869216256 6 :=
  permSubRefute1By [(18,19),(15,19),(14,18),(21,29),(20,28),(12,19),(13,18),(9,12),(8,13),(15,25),(14,24),(6,13),(7,12),(9,23),(8,22),(7,17),(6,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s37 : SubR 988520448 6 :=
  permSubRefute1By [(3,9),(3,19),(3,13),(1,21),(7,19),(1,29),(1,18),(12,15),(0,15),(6,13),(12,28),(9,27),(7,25),(6,23),(3,22),(1,17),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s38 : SubR 596520995 6 :=
  permSubRefute1By [(18,19),(15,19),(21,29),(12,19),(13,18),(9,13),(15,25),(6,13),(7,12),(9,24),(7,23),(6,17),(3,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s39 : SubR 187478720 6 :=
  permSubRefute1By [(20,27),(15,19),(14,25),(9,18),(8,24),(7,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s40 : SubR 221565760 6 :=
  permSubRefute1By [(15,20),(15,27),(15,19),(13,14),(13,26),(7,8),(9,18),(8,12),(7,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s41 : SubR 443131520 6 :=
  permSubRefute1By [(8,20),(8,9),(20,28),(9,27),(7,8),(15,19),(14,25),(7,22),(9,18),(8,16),(7,12),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s42 : SubR 596523200 6 :=
  permSubRefute1By [(9,20),(21,29),(20,25),(9,14),(9,18),(15,24),(14,23),(8,19),(9,17),(8,11),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s43 : SubR 698784320 6 :=
  permSubRefute1By [(1,3),(3,19),(19,29),(1,13),(13,27),(0,7),(7,24),(3,23),(1,17),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s44 : SubR 715827840 6 :=
  permSubRefute1By [(18,21),(1,21),(0,19),(18,29),(1,9),(0,7),(6,9),(7,27),(0,15),(9,13),(7,12),(6,25),(3,23),(1,17),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
def l45 : List (ℕ × ℕ) := [(13958697792,6),(11811205824,6)]
def g45 : ℕ := 0x820
def b45 : ℕ := 0x820
def m45 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w45 : List W := mkIw 16106189760 1073779072 l45
abbrev f45 := fnN false 16106189760 1073779072 15032410688 m45 g45
abbrev r45 := rsN m45 g45 b45 6 w45
lemma c45 : chkN 16106189760 1073779072 15032410688 m45 g45 b45 6 l45 w45 = true := by decide +kernel
lemma o45 : (r45).all (f45 6) = true := by decide +kernel
lemma s45 : SubR 16106189760 6 := pSub c45 (ball_cons s10 (ball_cons s9 ball_nil)) o45
lemma s46 : SubR 24696157632 6 :=
  permSubRefute1By [(33,34),(15,16),(9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s47 : SubR 46171077312 6 :=
  permSubRefute1By [(32,35),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
def l48 : List (ℕ × ℕ) := [(11811205824,6)]
def g48 : ℕ := 0x20
def b48 : ℕ := 0x20
def m48 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w48 : List W := mkIw 11811205835 1073778827 l48
abbrev f48 := fnN false 11811205835 1073778827 10737427008 m48 g48
abbrev r48 := rsN m48 g48 b48 6 w48
lemma c48 : chkN 11811205835 1073778827 10737427008 m48 g48 b48 6 l48 w48 = true := by decide +kernel
lemma o48 : (r48).all (f48 6) = true := by decide +kernel
lemma s48 : SubR 11811205835 6 := pSub c48 (ball_cons s9 ball_nil) o48
lemma s49 : SubR 13958697805 6 :=
  permSubRefute1By [(31,32),(13,14),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s48
lemma s50 : SubR 20401173715 6 :=
  permSubRefute1By [(33,34),(15,16),(9,10),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s48
lemma s51 : SubR 44023585385 6 :=
  permSubRefute1By [(31,35),(13,17),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s48
lemma s52 : SubR 11814044363 6 :=
  permSubRefute1By [(12,13),(15,21),(13,19),(12,18),(9,33),(7,30),(6,31),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s48
lemma s53 : SubR 44034165353 6 :=
  permSubRefute1By [(6,35),(12,15),(12,13),(15,23),(13,21),(12,18),(7,30),(9,33),(7,11),(6,31),(0,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s48
lemma s54 : SubR 24702185472 6 :=
  permSubRefute1By [(33,34),(8,9),(7,8),(6,7),(6,15),(15,22),(9,20),(8,19),(7,18),(6,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
def l55 : List (ℕ × ℕ) := [(11814088704,6),(20406153216,6)]
def g55 : ℕ := 0x820
def b55 : ℕ := 0x820
def m55 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w55 : List W := mkIw 28998217728 1076465664 l55
lemma s55 : SubR 28998217728 6 :=
  eSub 28998217728 1076465664 27921752064 m55 g55 b55 6 l55 w55 (by decide +kernel) (ball_cons s15 (ball_cons s16 ball_nil)) (by decide +kernel)
lemma s56 : SubR 31146233856 6 :=
  permSubRefute1By [(31,32),(19,20),(13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s57 : SubR 11814088715 6 :=
  permSubRefute1By [(6,7),(15,21),(13,18),(12,19),(9,33),(7,31),(6,30),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s58 : SubR 20406153235 6 :=
  permSubRefute1By [(33,34),(7,9),(6,7),(6,15),(15,22),(9,19),(7,18),(6,16),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s48
lemma s59 : SubR 44034330665 6 :=
  permSubRefute1By [(6,9),(7,9),(7,12),(12,35),(6,13),(6,18),(15,21),(13,33),(12,19),(9,30),(7,23),(6,17),(0,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
def l60 : List (ℕ × ℕ) := [(11814044352,6),(11814088704,6),(2929344,6),(11811205824,6)]
def g60 : ℕ := 0x820820
def b60 : ℕ := 0x861861
def m60 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w60 : List W := mkIw 11814089408 1076400256 l60
abbrev f60 := fnN false 11814089408 1076400256 10737689152 m60 g60
abbrev r60 := rsN m60 g60 b60 7 w60
lemma c60 : chkN 11814089408 1076400256 10737689152 m60 g60 b60 7 l60 w60 = true := by decide +kernel
lemma o60 : (r60).all (f60 7) = true := by decide +kernel
lemma s60 : SubR 11814089408 7 := pSub c60 (ball_cons s13 (ball_cons s15 (ball_cons s0 (ball_cons s9 ball_nil)))) o60
lemma s61 : SubR 13962105664 7 :=
  permSubRefute1By [(31,32),(19,20),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s60
lemma s62 : SubR 20406154432 6 :=
  permSubRefute1By [(33,34),(9,15),(22,32),(8,15),(9,30),(15,19),(14,18),(8,31),(9,16),(8,10),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s63 : SubR 22554170688 6 :=
  permSubRefute1By [(33,34),(9,22),(9,15),(22,32),(8,15),(9,30),(15,20),(6,14),(6,18),(8,31),(9,16),(7,8),(7,10),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
def l64 : List (ℕ × ℕ) := [(6923904,6)]
def g64 : ℕ := 0x20
def b64 : ℕ := 0x20
def m64 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w64 : List W := mkIw 27924211328 2719872 l64
abbrev f64 := fnN false 27924211328 2719872 27921491456 m64 g64
abbrev r64 := rsN m64 g64 b64 6 w64
lemma c64 : chkN 27924211328 2719872 27921491456 m64 g64 b64 6 l64 w64 = true := by decide +kernel
lemma o64 : (r64).all (f64 6) = true := by decide +kernel
lemma s64 : SubR 27924211328 6 := pSub c64 (ball_cons s2 ball_nil) o64
lemma s65 : SubR 30072227584 6 :=
  permSubRefute1By [(31,32),(19,20),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64
lemma s66 : SubR 44034333248 7 :=
  permSubRefute1By [(31,35),(19,23),(13,17),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s60
lemma s67 : SubR 60144455168 6 :=
  permSubRefute1By [(31,35),(19,23),(13,17),(7,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64
lemma s68 : SubR 16357786560 6 :=
  permSubRefute1By [(15,27),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s69 : SubR 46892321472 6 :=
  permSubRefute1By [(33,35),(33,34),(15,29),(16,27),(13,25),(12,24),(11,16),(9,15),(7,13),(6,12),(11,21),(9,22),(7,19),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s70 : SubR 55616474304 6 :=
  permSubRefute1By [(33,35),(15,29),(16,28),(13,25),(12,24),(11,16),(10,15),(7,13),(6,12),(11,21),(10,22),(7,19),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s71 : SubR 11995710155 6 :=
  permSubRefute1By [(15,27),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s48
lemma s72 : SubR 38168168675 6 :=
  permSubRefute1By [(6,7),(9,21),(6,18),(7,19),(21,35),(19,31),(18,30),(9,29),(6,25),(7,24),(9,15),(9,11),(7,12),(6,13),(3,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s73 : SubR 44711451200 6 :=
  permSubRefute1By [(31,35),(0,3),(1,13),(13,29),(0,7),(7,27),(3,24),(1,17),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s48
lemma s74 : SubR 45801974400 6 :=
  permSubRefute1By [(33,35),(31,33),(31,34),(19,21),(19,22),(22,29),(21,27),(19,25),(9,17),(7,9),(9,10),(10,15),(10,11),(9,13),(7,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64
lemma s75 : SubR 54526160000 6 :=
  permSubRefute1By [(33,35),(31,34),(19,21),(19,22),(22,29),(21,28),(19,25),(9,17),(9,15),(10,13),(9,11),(7,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64
lemma s76 : SubR 29451091968 6 :=
  permSubRefute1By [(16,28),(15,27),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s77 : SubR 55629840384 6 :=
  permSubRefute1By [(33,35),(13,15),(12,13),(12,21),(21,29),(16,28),(15,25),(13,24),(12,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s78 : SubR 11998593035 6 :=
  permSubRefute1By [(6,7),(9,21),(7,18),(6,19),(15,21),(12,19),(13,18),(15,33),(13,31),(12,30),(9,27),(7,25),(6,24),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s79 : SubR 38177341475 6 :=
  permSubRefute1By [(7,9),(7,21),(9,18),(7,19),(6,15),(21,35),(12,19),(13,18),(15,31),(13,30),(12,29),(9,25),(7,24),(6,23),(3,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s80 : SubR 11998593728 7 :=
  permSubRefute1By [(15,27),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s60
lemma s81 : SubR 20724843712 6 :=
  permSubRefute1By [(33,34),(15,28),(28,30),(6,15),(9,12),(6,32),(8,12),(9,14),(15,25),(14,24),(6,22),(12,19),(8,31),(9,18),(8,10),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s82 : SubR 28360312448 6 :=
  permSubRefute1By [(16,28),(15,27),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64
lemma s83 : SubR 38177343680 6 :=
  permSubRefute1By [(18,21),(6,9),(12,15),(9,20),(21,35),(20,31),(14,18),(15,30),(14,29),(6,25),(12,24),(8,19),(9,23),(8,11),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s21
lemma s84 : SubR 44722031168 6 :=
  permSubRefute1By [(6,35),(0,7),(3,7),(1,7),(7,12),(3,15),(1,13),(15,29),(13,27),(12,24),(0,30),(9,33),(7,23),(6,31),(3,21),(1,18),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s48
lemma s85 : SubR 44722196480 6 :=
  permSubRefute1By [(7,9),(0,7),(3,6),(1,3),(1,12),(12,35),(0,13),(0,18),(15,21),(13,33),(12,19),(9,30),(7,29),(6,27),(3,24),(1,23),(0,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s25
lemma s86 : SubR 54539264000 6 :=
  permSubRefute1By [(33,35),(31,34),(15,19),(13,22),(21,29),(16,19),(9,16),(7,16),(15,28),(10,13),(10,25),(9,23),(7,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s64
def l87 : List (ℕ × ℕ) := [(3461965,7),(2929355,7),(3994560,7)]
def g87 : ℕ := 0x20820
def b87 : ℕ := 0x20820
def m87 : ℕ := Nat.sub (Nat.shiftLeft 1 55) 1
def w87 : List W := mkIw 3994575 3707279 l87
abbrev f87 := fnN false 3994575 3707279 287296 m87 g87
abbrev r87 := rsN m87 g87 b87 7 w87
lemma c87 : chkN 3994575 3707279 287296 m87 g87 b87 7 l87 w87 = true := by decide +kernel
lemma o87 : (r87).all (f87 7) = true := by decide +kernel
lemma s87 : SubR 3994575 7 := pSub c87 (ball_cons s26 (ball_cons s25 (ball_cons s21 ball_nil))) o87
lemma s88 : SubR 7989150 7 :=
  permSubRefute1By [(18,22),(12,16),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s87
lemma s89 : SubR 11451115 7 :=
  permSubRefute1By [(20,23),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s87
lemma s90 : SubR 15445690 7 :=
  permSubRefute1By [(20,23),(18,22),(14,17),(12,16),(8,11),(6,10),(2,5),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s87
lemma s91 : SubR 721599211 7 :=
  permSubRefute1By [(18,19),(21,29),(20,27),(19,25),(18,24),(9,17),(8,15),(9,14),(8,11),(7,12),(6,13),(2,3),(2,5),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s87
lemma s92 : SubR 855850227 7 :=
  permSubRefute1By [(18,19),(21,29),(20,28),(19,25),(18,24),(9,17),(8,16),(9,15),(8,14),(9,11),(8,10),(7,12),(6,13),(3,5),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s87
def l93 : List (ℕ × ℕ) := [(255591360,7),(732695232,7),(766774080,7)]
def g93 : ℕ := 0x20820
def b93 : ℕ := 0x20820
def m93 : ℕ := Nat.sub (Nat.shiftLeft 1 50) 1
def w93 : List W := mkIw 800852928 699926912 l93
lemma s93 : SubR 800852928 7 :=
  eSub 800852928 699926912 100926016 m93 g93 b93 7 l93 w93 (by decide +kernel) (ball_cons s31 (ball_cons s32 (ball_cons s33 ball_nil))) (by decide +kernel)
lemma s94 : SubR 1056444288 7 :=
  permSubRefute1By [(24,28),(18,22),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s93
lemma s95 : SubR 255591375 7 :=
  permSubRefute1By [(15,27),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s87
lemma s96 : SubR 869216307 7 :=
  permSubRefute1By [(18,19),(15,19),(14,18),(21,29),(20,28),(12,19),(13,18),(9,12),(8,13),(15,25),(14,24),(6,13),(7,12),(9,23),(8,22),(7,17),(6,16),(3,5),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s87
def l97 : List (ℕ × ℕ) := [(255591360,7),(187478720,7),(221565760,7),(3994560,7)]
def g97 : ℕ := 0x820820
def b97 : ℕ := 0x820820
def m97 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w97 : List W := mkIw 255652800 154702208 l97
abbrev f97 := fnN false 255652800 154702208 100950592 m97 g97
abbrev r97 := rsN m97 g97 b97 7 w97
lemma c97 : chkN 255652800 154702208 100950592 m97 g97 b97 7 l97 w97 = true := by decide +kernel
lemma o97 : (r97).all (f97 7) = true := by decide +kernel
lemma s97 : SubR 255652800 7 := pSub c97 (ball_cons s31 (ball_cons s39 (ball_cons s40 (ball_cons s21 ball_nil)))) o97
lemma s98 : SubR 511305600 7 :=
  permSubRefute1By [(24,28),(18,22),(12,16),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s97
def l99 : List (ℕ × ℕ) := [(11451072,7),(721599168,7),(732695232,7),(732868608,7),(187478720,7),(596523200,7),(698784320,7),(715827840,7),(10918464,6),(587348160,6),(704817792,6),(187433664,6),(596520960,6),(2929344,6)]
def g99 : ℕ := 0x820820820820820820820
def b99 : ℕ := 0x8a28a28a2861861861861
def m99 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w99 : List W := mkIw 732871360 698914944 l99
abbrev f99 := fnN false 732871360 698914944 33956416 m99 g99
abbrev r99 := rsN m99 g99 b99 8 w99
lemma c99 : chkN 732871360 698914944 33956416 m99 g99 b99 8 l99 w99 = true := by decide +kernel
lemma o99 : (r99).all (f99 8) = true := by decide +kernel
lemma s99 : SubR 732871360 8 := pSub c99 (ball_cons s23 (ball_cons s28 (ball_cons s32 (ball_cons s35 (ball_cons s39 (ball_cons s42 (ball_cons s43 (ball_cons s44 (ball_cons s3 (ball_cons s4 (ball_cons s5 (ball_cons s6 (ball_cons s7 (ball_cons s0 ball_nil)))))))))))))) o99
lemma s100 : SubR 766958400 8 :=
  permSubRefute1By [(25,26),(19,20),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s99
lemma s101 : SubR 869219520 7 :=
  permSubRefute1By [(21,29),(20,28),(21,27),(20,26),(21,23),(20,22),(19,24),(18,25),(9,17),(8,16),(9,15),(8,14),(9,11),(8,10),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s97
lemma s102 : SubR 988524160 8 :=
  permSubRefute1By [(24,28),(18,22),(12,16),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s99
lemma s103 : SubR 187478731 7 :=
  permSubRefute1By [(15,20),(13,26),(8,20),(12,20),(3,20),(15,27),(15,19),(13,25),(7,12),(1,8),(9,18),(0,8),(7,24),(3,23),(1,29),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s93
lemma s104 : SubR 221565773 7 :=
  permSubRefute1By [(12,15),(20,27),(3,15),(15,19),(14,25),(7,12),(2,7),(9,18),(8,24),(0,7),(3,23),(2,29),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s93
lemma s105 : SubR 443131546 7 :=
  permSubRefute1By [(8,28),(8,20),(20,22),(20,26),(8,15),(9,22),(13,20),(15,27),(9,10),(7,16),(15,19),(13,25),(6,10),(9,18),(3,8),(7,24),(1,6),(4,11),(3,23),(1,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s93
def l106 : List (ℕ × ℕ) := [(13958697805,7),(11811205835,7),(16106189760,7)]
def g106 : ℕ := 0x20820
def b106 : ℕ := 0x20820
def m106 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w106 : List W := mkIw 16106189775 1073779087 l106
abbrev f106 := fnN false 16106189775 1073779087 15032410688 m106 g106
abbrev r106 := rsN m106 g106 b106 7 w106
lemma c106 : chkN 16106189775 1073779087 15032410688 m106 g106 b106 7 l106 w106 = true := by decide +kernel
lemma o106 : (r106).all (f106 7) = true := by decide +kernel
lemma s106 : SubR 16106189775 7 := pSub c106 (ball_cons s49 (ball_cons s48 (ball_cons s45 ball_nil))) o106
lemma s107 : SubR 24696157655 7 :=
  permSubRefute1By [(33,34),(15,16),(9,10),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s106
lemma s108 : SubR 46171077355 7 :=
  permSubRefute1By [(32,35),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s106
def l109 : List (ℕ × ℕ) := [(24702185472,7),(28998217728,7),(31146233856,7)]
def g109 : ℕ := 0x20820
def b109 : ℕ := 0x20820
def m109 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w109 : List W := mkIw 33294249984 1077514240 l109
lemma s109 : SubR 33294249984 7 :=
  eSub 33294249984 1077514240 32216735744 m109 g109 b109 7 l109 w109 (by decide +kernel) (ball_cons s54 (ball_cons s55 (ball_cons s56 ball_nil))) (by decide +kernel)
lemma s110 : SubR 63366475776 7 :=
  permSubRefute1By [(32,35),(20,23),(14,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s109
lemma s111 : SubR 24702185495 7 :=
  permSubRefute1By [(33,34),(8,9),(7,8),(6,7),(6,15),(15,22),(9,20),(8,19),(7,18),(6,16),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s106
def l112 : List (ℕ × ℕ) := [(28998217728,7),(11814088715,7),(20406153235,7)]
def g112 : ℕ := 0x20820
def b112 : ℕ := 0x20820
def m112 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w112 : List W := mkIw 28998217755 1076465691 l112
lemma s112 : SubR 28998217755 7 :=
  eSub 28998217755 1076465691 27921752064 m112 g112 b112 7 l112 w112 (by decide +kernel) (ball_cons s55 (ball_cons s57 (ball_cons s58 ball_nil))) (by decide +kernel)
lemma s113 : SubR 31146233885 7 :=
  permSubRefute1By [(31,32),(19,20),(13,14),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
lemma s114 : SubR 61218459705 7 :=
  permSubRefute1By [(31,35),(19,23),(13,17),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
def l115 : List (ℕ × ℕ) := [(24696157632,7),(24702185472,7),(20406154432,7),(22554170688,7)]
def g115 : ℕ := 0x820820
def b115 : ℕ := 0x820820
def m115 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w115 : List W := mkIw 24702186944 1075384704 l115
abbrev f115 := fnN false 24702186944 1075384704 23626802240 m115 g115
abbrev r115 := rsN m115 g115 b115 7 w115
lemma c115 : chkN 24702186944 1075384704 23626802240 m115 g115 b115 7 l115 w115 = true := by decide +kernel
lemma o115 : (r115).all (f115 7) = true := by decide +kernel
lemma s115 : SubR 24702186944 7 := pSub c115 (ball_cons s46 (ball_cons s54 (ball_cons s62 (ball_cons s63 ball_nil)))) o115
def l116 : List (ℕ × ℕ) := [(11814089408,8),(28998217728,7),(20406154432,7),(27924211328,7),(6923904,6),(20401173696,6),(11814044352,6),(20406153216,6)]
def g116 : ℕ := 0x820820820820
def b116 : ℕ := 0x8a28a2861860
def m116 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w116 : List W := mkIw 28998219456 1076465792 l116
abbrev f116 := fnN false 28998219456 1076465792 27921753664 m116 g116
abbrev r116 := rsN m116 g116 b116 8 w116
lemma c116 : chkN 28998219456 1076465792 27921753664 m116 g116 b116 8 l116 w116 = true := by decide +kernel
lemma o116 : (r116).all (f116 8) = true := by decide +kernel
lemma s116 : SubR 28998219456 8 := pSub c116 (ball_cons s60 (ball_cons s55 (ball_cons s62 (ball_cons s64 (ball_cons s2 (ball_cons s11 (ball_cons s13 (ball_cons s16 ball_nil)))))))) o116
lemma s117 : SubR 31146235712 8 :=
  permSubRefute1By [(31,32),(19,20),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
def l118 : List (ℕ × ℕ) := [(7989120,7),(30072227584,7),(27924211328,7)]
def g118 : ℕ := 0x20820
def b118 : ℕ := 0x20820
def m118 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w118 : List W := mkIw 32220243840 3768704 l118
abbrev f118 := fnN false 32220243840 3768704 32216475136 m118 g118
abbrev r118 := rsN m118 g118 b118 7 w118
lemma c118 : chkN 32220243840 3768704 32216475136 m118 g118 b118 7 l118 w118 = true := by decide +kernel
lemma o118 : (r118).all (f118 7) = true := by decide +kernel
lemma s118 : SubR 32220243840 7 := pSub c118 (ball_cons s22 (ball_cons s65 (ball_cons s64 ball_nil))) o118
lemma s119 : SubR 54774414528 7 :=
  permSubRefute1By [(32,35),(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s115
lemma s120 : SubR 62292471424 7 :=
  permSubRefute1By [(32,35),(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s118
def l121 : List (ℕ × ℕ) := [(11814089408,8),(11814044363,7),(11814088715,7),(11811205835,7),(2929355,7)]
def g121 : ℕ := 0x20820820
def b121 : ℕ := 0x21861860
def m121 : ℕ := Nat.sub (Nat.shiftLeft 1 54) 1
def w121 : List W := mkIw 11814089419 1076400267 l121
abbrev f121 := fnN false 11814089419 1076400267 10737689152 m121 g121
abbrev r121 := rsN m121 g121 b121 8 w121
lemma c121 : chkN 11814089419 1076400267 10737689152 m121 g121 b121 8 l121 w121 = true := by decide +kernel
lemma o121 : (r121).all (f121 8) = true := by decide +kernel
lemma s121 : SubR 11814089419 8 := pSub c121 (ball_cons s60 (ball_cons s52 (ball_cons s57 (ball_cons s48 (ball_cons s25 ball_nil))))) o121
lemma s122 : SubR 13962105677 8 :=
  permSubRefute1By [(31,32),(19,20),(13,14),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121
def l123 : List (ℕ × ℕ) := [(20401173715,7),(20406153235,7),(20406154432,7)]
def g123 : ℕ := 0x20820
def b123 : ℕ := 0x20820
def m123 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w123 : List W := mkIw 20406154451 1074335891 l123
lemma s123 : SubR 20406154451 7 :=
  eSub 20406154451 1074335891 19331818560 m123 g123 b123 7 l123 w123 (by decide +kernel) (ball_cons s50 (ball_cons s58 (ball_cons s62 ball_nil))) (by decide +kernel)
lemma s124 : SubR 22554170709 7 :=
  permSubRefute1By [(31,32),(19,20),(13,14),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s123
def l125 : List (ℕ × ℕ) := [(6923930,7),(27924211328,7)]
def g125 : ℕ := 0x820
def b125 : ℕ := 0x820
def m125 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w125 : List W := mkIw 27924211354 2719898 l125
lemma s125 : SubR 27924211354 7 :=
  eSub 27924211354 2719898 27921491456 m125 g125 b125 7 l125 w125 (by decide +kernel) (ball_cons s27 (ball_cons s64 ball_nil)) (by decide +kernel)
lemma s126 : SubR 30072227612 7 :=
  permSubRefute1By [(31,32),(19,20),(13,14),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s125
lemma s127 : SubR 44034333289 8 :=
  permSubRefute1By [(31,35),(19,23),(13,17),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121
lemma s128 : SubR 51254397888 7 :=
  permSubRefute1By [(33,35),(33,34),(15,29),(16,27),(14,26),(13,25),(12,24),(11,16),(9,15),(8,14),(7,13),(6,12),(11,21),(9,22),(8,20),(7,19),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s109
lemma s129 : SubR 16357786575 7 :=
  permSubRefute1By [(15,27),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s106
lemma s130 : SubR 46892321515 7 :=
  permSubRefute1By [(33,35),(33,34),(15,29),(16,27),(13,25),(12,24),(11,16),(9,15),(7,13),(6,12),(11,21),(9,22),(7,19),(6,18),(3,5),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
lemma s131 : SubR 55616474355 7 :=
  permSubRefute1By [(33,35),(15,29),(16,28),(13,25),(12,24),(11,16),(10,15),(7,13),(6,12),(11,21),(10,22),(7,19),(6,18),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
def l132 : List (ℕ × ℕ) := [(721599168,7),(46171077312,7),(46892321472,7),(44711451200,7),(45801974400,7),(587348160,6),(704817792,6),(44023585344,6),(11995710144,6),(38168168640,6),(11811205824,6)]
def g132 : ℕ := 0x20820820820820820
def b132 : ℕ := 0x228a28a28a1861861
def m132 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w132 : List W := mkIw 46892497600 1761646720 l132
abbrev f132 := fnN false 46892497600 1761646720 45130850880 m132 g132
abbrev r132 := rsN m132 g132 b132 8 w132
lemma c132 : chkN 46892497600 1761646720 45130850880 m132 g132 b132 8 l132 w132 = true := by decide +kernel
lemma o132 : (r132).all (f132 8) = true := by decide +kernel
lemma s132 : SubR 46892497600 8 := pSub c132 (ball_cons s28 (ball_cons s47 (ball_cons s69 (ball_cons s73 (ball_cons s74 (ball_cons s4 (ball_cons s5 (ball_cons s12 (ball_cons s17 (ball_cons s18 (ball_cons s9 ball_nil))))))))))) o132
lemma s133 : SubR 49073544000 8 :=
  permSubRefute1By [(31,32),(25,26),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s132
lemma s134 : SubR 55616683200 8 :=
  permSubRefute1By [(33,34),(27,28),(15,16),(9,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s132
lemma s135 : SubR 63250345600 7 :=
  permSubRefute1By [(32,33),(31,33),(32,35),(31,34),(20,21),(19,20),(19,22),(22,29),(21,28),(20,27),(19,25),(7,8),(9,17),(9,10),(8,15),(10,14),(9,13),(8,11),(7,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s118
lemma s136 : SubR 45801974442 7 :=
  permSubRefute1By [(33,35),(31,33),(31,34),(19,21),(19,22),(22,29),(21,27),(19,25),(9,17),(7,9),(9,10),(10,15),(10,11),(9,13),(7,16),(3,5),(1,3),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s125
lemma s137 : SubR 33814216704 7 :=
  permSubRefute1By [(16,28),(15,27),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s109
lemma s138 : SubR 59992965120 7 :=
  permSubRefute1By [(33,35),(14,15),(13,14),(12,13),(12,21),(21,29),(16,28),(15,26),(14,25),(13,24),(12,23)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s109
lemma s139 : SubR 29451091995 7 :=
  permSubRefute1By [(16,28),(15,27),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
lemma s140 : SubR 55629840435 7 :=
  permSubRefute1By [(33,35),(13,15),(12,13),(12,21),(21,29),(16,28),(15,25),(13,24),(12,23),(3,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
lemma s141 : SubR 29451093696 8 :=
  permSubRefute1By [(16,28),(15,27),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s116
lemma s142 : SubR 32723437440 7 :=
  permSubRefute1By [(16,28),(15,27),(14,26),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s118
def l143 : List (ℕ × ℕ) := [(11998593728,8),(732695232,7),(46892321472,7),(38177343680,7),(44722031168,7),(44034165312,6),(38168168640,6),(38177341440,6)]
def g143 : ℕ := 0x820820820820
def b143 : ℕ := 0x8a28a1861860
def m143 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w143 : List W := mkIw 46903593664 1772619904 l143
abbrev f143 := fnN false 46903593664 1772619904 45130973760 m143 g143
abbrev r143 := rsN m143 g143 b143 8 w143
lemma c143 : chkN 46903593664 1772619904 45130973760 m143 g143 b143 8 l143 w143 = true := by decide +kernel
lemma o143 : (r143).all (f143 8) = true := by decide +kernel
lemma s143 : SubR 46903593664 8 := pSub c143 (ball_cons s80 (ball_cons s32 (ball_cons s69 (ball_cons s83 (ball_cons s84 (ball_cons s14 (ball_cons s18 (ball_cons s20 ball_nil)))))))) o143
lemma s144 : SubR 49085156160 8 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s143
def l145 : List (ℕ × ℕ) := [(55616474304,7),(55629840384,7),(20724843712,7),(38177343680,7)]
def g145 : ℕ := 0x820820
def b145 : ℕ := 0x820820
def m145 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w145 : List W := mkIw 55629843648 1904740480 l145
lemma s145 : SubR 55629843648 7 :=
  eSub 55629843648 1904740480 53725103168 m145 g145 b145 7 l145 w145 (by decide +kernel) (ball_cons s70 (ball_cons s77 (ball_cons s81 (ball_cons s83 ball_nil)))) (by decide +kernel)
def l146 : List (ℕ × ℕ) := [(988286592,7),(28360312448,7)]
def g146 : ℕ := 0x820
def b146 : ℕ := 0x820
def m146 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w146 : List W := mkIw 63265312384 950536320 l146
abbrev f146 := fnN false 63265312384 950536320 62314776064 m146 g146
abbrev r146 := rsN m146 g146 b146 7 w146
lemma c146 : chkN 63265312384 950536320 62314776064 m146 g146 b146 7 l146 w146 = true := by decide +kernel
lemma o146 : (r146).all (f146 7) = true := by decide +kernel
lemma s146 : SubR 63265312384 7 := pSub c146 (ball_cons s34 (ball_cons s82 ball_nil)) o146
lemma s147 : SubR 65446874880 7 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s146
lemma s148 : SubR 11998593739 8 :=
  permSubRefute1By [(15,27),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121
lemma s149 : SubR 20724843731 7 :=
  permSubRefute1By [(16,28),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s123
lemma s150 : SubR 28360312474 7 :=
  permSubRefute1By [(16,28),(15,27),(13,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s125
lemma s151 : SubR 38177343715 7 :=
  permSubRefute1By [(6,18),(6,24),(6,21),(24,35),(18,31),(6,9),(24,27),(21,30),(5,20),(8,9),(18,26),(9,19),(1,9),(0,8),(6,25),(5,23),(1,11),(0,29)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s93
def l152 : List (ℕ × ℕ) := [(732868608,7),(44722196480,7),(11814088704,6),(11998593024,6),(38177341440,6)]
def g152 : ℕ := 0x20820820
def b152 : ℕ := 0x21861820
def m152 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w152 : List W := mkIw 46903767040 1772654592 l152
lemma s152 : SubR 46903767040 7 :=
  eSub 46903767040 1772654592 45131112448 m152 g152 b152 7 l152 w152 (by decide +kernel) (ball_cons s35 (ball_cons s85 (ball_cons s15 (ball_cons s19 (ball_cons s20 ball_nil))))) (by decide +kernel)
lemma s153 : SubR 55630049280 8 :=
  permSubRefute1By [(33,34),(27,28),(9,11),(7,9),(6,7),(6,15),(15,23),(11,22),(9,19),(7,18),(6,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s132
lemma s154 : SubR 62174760960 7 :=
  permSubRefute1By [(31,35),(3,4),(0,3),(1,19),(19,29),(0,13),(13,28),(4,27),(3,24),(1,23),(0,17)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s112
lemma s155 : SubR 63265546240 7 :=
  permSubRefute1By [(33,35),(31,34),(23,27),(22,25),(21,29),(19,28),(9,11),(7,10),(11,17),(10,16),(9,15),(7,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s146
lemma s156 : SubR 54539264050 7 :=
  permSubRefute1By [(33,35),(31,34),(15,19),(13,22),(21,29),(16,19),(9,16),(7,16),(15,28),(10,13),(10,25),(9,23),(7,17),(3,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s125
def l157 : List (ℕ × ℕ) := [(443131520,7),(28360312448,7),(27924211328,7)]
def g157 : ℕ := 0x20820
def b157 : ℕ := 0x20820
def m157 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w157 : List W := mkIw 28360418944 405373056 l157
lemma s157 : SubR 28360418944 7 :=
  eSub 28360418944 405373056 27955045888 m157 g157 b157 7 l157 w157 (by decide +kernel) (ball_cons s41 (ball_cons s82 (ball_cons s64 ball_nil))) (by decide +kernel)
lemma s158 : SubR 30541989632 7 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
lemma s159 : SubR 44722199104 8 :=
  permSubRefute1By [(31,35),(1,3),(3,19),(19,29),(1,13),(13,27),(0,7),(7,24),(3,23),(1,17),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s121
lemma s160 : SubR 45812984448 7 :=
  permSubRefute1By [(33,35),(31,33),(31,34),(19,21),(19,22),(3,19),(22,29),(1,21),(4,19),(3,9),(1,27),(1,7),(9,10),(1,15),(10,25),(9,13),(7,16),(4,23),(3,17),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s125
lemma s161 : SubR 53448481856 7 :=
  permSubRefute1By [(31,35),(1,4),(4,19),(19,29),(1,13),(13,28),(0,7),(7,24),(4,23),(1,17),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s123
lemma s162 : SubR 54539267200 7 :=
  permSubRefute1By [(33,35),(31,34),(21,29),(21,27),(22,25),(21,23),(19,28),(9,17),(9,15),(10,13),(9,11),(7,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s157
lemma s163 : SubR 61083979264 7 :=
  permSubRefute1By [(31,35),(1,4),(1,3),(4,19),(19,29),(3,13),(13,28),(1,7),(7,27),(4,23),(3,17),(1,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s125
def l164 : List (ℕ × ℕ) := [(766958400,9),(732871360,9),(800852928,8),(255652800,8),(255591360,7),(732868608,7),(596523200,7),(715827840,7),(3994560,7),(587348160,6),(704817792,6),(596520960,6)]
def g164 : ℕ := 0x820820820820820820
def b164 : ℕ := 0x8e38e28a28a2861820
def m164 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w164 : List W := mkIw 801045440 699963776 l164
abbrev f164 := fnN false 801045440 699963776 101081664 m164 g164
abbrev r164 := rsN m164 g164 b164 9 w164
lemma c164 : chkN 801045440 699963776 101081664 m164 g164 b164 9 l164 w164 = true := by decide +kernel
lemma o164_0 : ((r164).take 2).all (f164 9) = true := by decide +kernel
lemma o164_1 : ((r164).drop 2).all (f164 9) = true := by decide +kernel
lemma o164 : (r164).all (f164 9) = true :=
  all_first r164 (f164 9) 2 o164_0 o164_1
lemma s164 : SubR 801045440 9 := pSub c164 (ball_cons s100 (ball_cons s99 (ball_cons s93 (ball_cons s97 (ball_cons s31 (ball_cons s35 (ball_cons s42 (ball_cons s44 (ball_cons s21 (ball_cons s4 (ball_cons s5 (ball_cons s7 ball_nil)))))))))))) o164
lemma s165 : SubR 1005567680 9 :=
  permSubRefute1By [(20,28),(23,27),(20,26),(21,29),(20,22),(19,24),(18,25),(8,16),(11,15),(8,14),(9,17),(8,10),(7,12),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
lemma s166 : SubR 1039654720 9 :=
  permSubRefute1By [(18,20),(18,28),(19,20),(23,27),(19,26),(21,29),(20,24),(19,22),(18,25),(6,8),(6,16),(7,8),(11,15),(7,14),(9,17),(8,12),(7,10),(6,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
lemma s167 : SubR 1056698240 9 :=
  permSubRefute1By [(24,28),(18,22),(12,16),(6,10)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s164
def l168 : List (ℕ × ℕ) := [(255591375,8),(187478731,8),(221565773,8),(3994575,8),(255652800,8)]
def g168 : ℕ := 0x20820820
def b168 : ℕ := 0x20820820
def m168 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w168 : List W := mkIw 255652815 154702223 l168
lemma s168 : SubR 255652815 8 :=
  eSub 255652815 154702223 100950592 m168 g168 b168 8 l168 w168 (by decide +kernel) (ball_cons s95 (ball_cons s103 (ball_cons s104 (ball_cons s87 (ball_cons s97 ball_nil))))) (by decide +kernel)
lemma s169 : SubR 869219571 8 :=
  permSubRefute1By [(21,29),(20,28),(21,27),(20,26),(21,23),(20,22),(19,24),(18,25),(9,17),(8,16),(9,15),(8,14),(9,11),(8,10),(7,12),(6,13),(3,5),(2,4),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s168
def l170 : List (ℕ × ℕ) := [(33294249984,8),(24702185495,8),(28998217755,8),(31146233885,8)]
def g170 : ℕ := 0x820820
def b170 : ℕ := 0x820820
def m170 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w170 : List W := mkIw 33294250015 1077514271 l170
lemma s170 : SubR 33294250015 8 :=
  eSub 33294250015 1077514271 32216735744 m170 g170 b170 8 l170 w170 (by decide +kernel) (ball_cons s109 (ball_cons s111 (ball_cons s112 (ball_cons s113 ball_nil)))) (by decide +kernel)
lemma s171 : SubR 63366475835 8 :=
  permSubRefute1By [(32,35),(20,23),(14,17),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
def l172 : List (ℕ × ℕ) := [(31146235712,9),(28998219456,9),(13962105664,8),(33294249984,8),(32220243840,8),(24702186944,8),(7989120,7),(24696157632,7),(24702185472,7),(3994560,7),(11814044352,6)]
def g172 : ℕ := 0x20820820820820820
def b172 : ℕ := 0x238a28a2861861820
def m172 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w172 : List W := mkIw 33294251968 1077514624 l172
abbrev f172 := fnN false 33294251968 1077514624 32216737344 m172 g172
abbrev r172 := rsN m172 g172 b172 9 w172
lemma c172 : chkN 33294251968 1077514624 32216737344 m172 g172 b172 9 l172 w172 = true := by decide +kernel
lemma o172 : (r172).all (f172 9) = true := by decide +kernel
lemma s172 : SubR 33294251968 9 := pSub c172 (ball_cons s117 (ball_cons s116 (ball_cons s61 (ball_cons s109 (ball_cons s118 (ball_cons s115 (ball_cons s22 (ball_cons s46 (ball_cons s54 (ball_cons s21 (ball_cons s13 ball_nil))))))))))) o172
lemma s173 : SubR 63366479552 9 :=
  permSubRefute1By [(32,35),(20,23),(14,17),(8,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s172
def l174 : List (ℕ × ℕ) := [(24696157655,8),(24702185495,8),(20406154451,8),(22554170709,8),(24702186944,8)]
def g174 : ℕ := 0x20820820
def b174 : ℕ := 0x20820820
def m174 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w174 : List W := mkIw 24702186967 1075384727 l174
lemma s174 : SubR 24702186967 8 :=
  eSub 24702186967 1075384727 23626802240 m174 g174 b174 8 l174 w174 (by decide +kernel) (ball_cons s107 (ball_cons s111 (ball_cons s123 (ball_cons s124 (ball_cons s115 ball_nil))))) (by decide +kernel)
def l175 : List (ℕ × ℕ) := [(11814089419,9),(28998219456,9),(27924211354,8),(6923930,7),(20401173715,7),(11814044363,7),(20406153235,7)]
def g175 : ℕ := 0x20820820820
def b175 : ℕ := 0x228a28a1820
def m175 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w175 : List W := mkIw 28998219483 1076465819 l175
abbrev f175 := fnN false 28998219483 1076465819 27921753664 m175 g175
abbrev r175 := rsN m175 g175 b175 9 w175
lemma c175 : chkN 28998219483 1076465819 27921753664 m175 g175 b175 9 l175 w175 = true := by decide +kernel
lemma o175 : (r175).all (f175 9) = true := by decide +kernel
lemma s175 : SubR 28998219483 9 := pSub c175 (ball_cons s121 (ball_cons s116 (ball_cons s125 (ball_cons s27 (ball_cons s50 (ball_cons s52 (ball_cons s58 ball_nil))))))) o175
lemma s176 : SubR 31146235741 9 :=
  permSubRefute1By [(31,32),(19,20),(13,14),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s175
def l177 : List (ℕ × ℕ) := [(7989150,8),(27924211354,8),(30072227612,8),(32220243840,8)]
def g177 : ℕ := 0x820820
def b177 : ℕ := 0x820820
def m177 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w177 : List W := mkIw 32220243870 3768734 l177
lemma s177 : SubR 32220243870 8 :=
  eSub 32220243870 3768734 32216475136 m177 g177 b177 8 l177 w177 (by decide +kernel) (ball_cons s88 (ball_cons s125 (ball_cons s126 (ball_cons s118 ball_nil)))) (by decide +kernel)
lemma s178 : SubR 54774414579 8 :=
  permSubRefute1By [(32,35),(20,23),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s174
lemma s179 : SubR 61218463353 9 :=
  permSubRefute1By [(31,35),(19,23),(13,17),(7,11),(1,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s175
lemma s180 : SubR 62292471482 8 :=
  permSubRefute1By [(32,35),(20,23),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s177
lemma s181 : SubR 51254397935 8 :=
  permSubRefute1By [(33,35),(33,34),(15,29),(16,27),(14,26),(13,25),(12,24),(11,16),(9,15),(8,14),(7,13),(6,12),(11,21),(9,22),(8,20),(7,19),(6,18),(3,5),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
def l182 : List (ℕ × ℕ) := [(46892497600,9),(721599211,8),(46171077355,8),(46892321515,8),(45801974442,8),(704817834,7),(44023585385,7),(11995710155,7),(38168168675,7),(11811205835,7)]
def g182 : ℕ := 0x820820820820820
def b182 : ℕ := 0x8a28a28a1861860
def m182 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w182 : List W := mkIw 46892497643 1761646763 l182
abbrev f182 := fnN false 46892497643 1761646763 45130850880 m182 g182
abbrev r182 := rsN m182 g182 b182 9 w182
lemma c182 : chkN 46892497643 1761646763 45130850880 m182 g182 b182 9 l182 w182 = true := by decide +kernel
lemma o182 : (r182).all (f182 9) = true := by decide +kernel
lemma s182 : SubR 46892497643 9 := pSub c182 (ball_cons s132 (ball_cons s91 (ball_cons s108 (ball_cons s130 (ball_cons s136 (ball_cons s30 (ball_cons s51 (ball_cons s71 (ball_cons s72 (ball_cons s48 ball_nil)))))))))) o182
lemma s183 : SubR 49073544045 9 :=
  permSubRefute1By [(31,32),(25,26),(13,14),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
lemma s184 : SubR 55616683251 9 :=
  permSubRefute1By [(33,34),(27,28),(15,16),(9,10),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
lemma s185 : SubR 33814216735 8 :=
  permSubRefute1By [(16,28),(15,27),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s170
lemma s186 : SubR 33814218688 9 :=
  permSubRefute1By [(16,28),(15,27),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s172
def l187 : List (ℕ × ℕ) := [(49085156160,9),(46903593664,9),(11998593728,8),(800852928,8),(51254397888,8),(255591360,7),(16357786560,7),(38177343680,7),(11814044352,6),(38168168640,6),(11998593024,6),(38177341440,6)]
def g187 : ℕ := 0x820820820820820820
def b187 : ℕ := 0x8e38e38a28a1861820
def m187 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w187 : List W := mkIw 51266718656 1773668736 l187
abbrev f187 := fnN false 51266718656 1773668736 49493049920 m187 g187
abbrev r187 := rsN m187 g187 b187 9 w187
lemma c187 : chkN 51266718656 1773668736 49493049920 m187 g187 b187 9 l187 w187 = true := by decide +kernel
lemma o187_0 : ((r187).take 3).all (f187 9) = true := by decide +kernel
lemma o187_1 : ((r187).drop 3).all (f187 9) = true := by decide +kernel
lemma o187 : (r187).all (f187 9) = true :=
  all_first r187 (f187 9) 3 o187_0 o187_1
lemma s187 : SubR 51266718656 9 := pSub c187 (ball_cons s144 (ball_cons s143 (ball_cons s80 (ball_cons s93 (ball_cons s128 (ball_cons s31 (ball_cons s68 (ball_cons s83 (ball_cons s13 (ball_cons s18 (ball_cons s19 (ball_cons s20 ball_nil)))))))))))) o187
def l188 : List (ℕ × ℕ) := [(29451093696,9),(46903593664,9)]
def g188 : ℕ := 0x820
def b188 : ℕ := 0x820
def m188 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w188 : List W := mkIw 64356093632 2041055360 l188
lemma s188 : SubR 64356093632 9 :=
  eSub 64356093632 2041055360 62315038272 m188 g188 b188 9 l188 w188 (by decide +kernel) (ball_cons s141 (ball_cons s143 ball_nil)) (by decide +kernel)
lemma s189 : SubR 66537656128 9 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s188
def l190 : List (ℕ × ℕ) := [(1056444288,8),(32723437440,8),(65446874880,8),(63265312384,8)]
def g190 : ℕ := 0x820820
def b190 : ℕ := 0x820820
def m190 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w190 : List W := mkIw 67628437376 951585152 l190
lemma s190 : SubR 67628437376 8 :=
  eSub 67628437376 951585152 66676852224 m190 g190 b190 8 l190 w190 (by decide +kernel) (ball_cons s94 (ball_cons s142 (ball_cons s147 (ball_cons s146 ball_nil)))) (by decide +kernel)
lemma s191 : SubR 29451093723 9 :=
  permSubRefute1By [(16,28),(15,27),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s175
def l192 : List (ℕ × ℕ) := [(11998593739,9),(46903593664,9),(732695232,7),(44034165353,7),(38168168675,7),(38177341475,7)]
def g192 : ℕ := 0x820820820
def b192 : ℕ := 0x8a28a2820
def m192 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w192 : List W := mkIw 46903593707 1772619947 l192
abbrev f192 := fnN false 46903593707 1772619947 45130973760 m192 g192
abbrev r192 := rsN m192 g192 b192 9 w192
lemma c192 : chkN 46903593707 1772619947 45130973760 m192 g192 b192 9 l192 w192 = true := by decide +kernel
lemma o192 : (r192).all (f192 9) = true := by decide +kernel
lemma s192 : SubR 46903593707 9 := pSub c192 (ball_cons s148 (ball_cons s143 (ball_cons s32 (ball_cons s53 (ball_cons s72 (ball_cons s79 ball_nil)))))) o192
lemma s193 : SubR 49085156205 9 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s192
def l194 : List (ℕ × ℕ) := [(55616474355,8),(55629840435,8),(55629843648,8),(20724843731,8),(38177343715,8)]
def g194 : ℕ := 0x20820820
def b194 : ℕ := 0x20820820
def m194 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w194 : List W := mkIw 55629843699 1904740531 l194
lemma s194 : SubR 55629843699 8 :=
  eSub 55629843699 1904740531 53725103168 m194 g194 b194 8 l194 w194 (by decide +kernel) (ball_cons s131 (ball_cons s140 (ball_cons s145 (ball_cons s149 (ball_cons s151 ball_nil))))) (by decide +kernel)
def l195 : List (ℕ × ℕ) := [(55630049280,9),(63366475776,8),(46903767040,8),(62174760960,8),(63265546240,8),(732868608,7),(28998217728,7),(29451091968,7),(11814088704,6),(11998593024,6)]
def g195 : ℕ := 0x820820820820820
def b195 : ℕ := 0x8e38a28a1861860
def m195 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w195 : List W := mkIw 64356331520 2041155584 l195
abbrev f195 := fnN false 64356331520 2041155584 62315175936 m195 g195
abbrev r195 := rsN m195 g195 b195 9 w195
lemma c195 : chkN 64356331520 2041155584 62315175936 m195 g195 b195 9 l195 w195 = true := by decide +kernel
lemma o195 : (r195).all (f195 9) = true := by decide +kernel
lemma s195 : SubR 64356331520 9 := pSub c195 (ball_cons s153 (ball_cons s110 (ball_cons s152 (ball_cons s154 (ball_cons s155 (ball_cons s35 (ball_cons s55 (ball_cons s76 (ball_cons s15 (ball_cons s19 ball_nil)))))))))) o195
lemma s196 : SubR 66537902080 9 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(13,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s195
def l197 : List (ℕ × ℕ) := [(46903767040,8),(596520995,7),(11814088715,7),(44034330665,7),(11998593035,7),(38177341475,7)]
def g197 : ℕ := 0x820820820
def b197 : ℕ := 0x861861860
def m197 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w197 : List W := mkIw 46903767083 1772654635 l197
lemma s197 : SubR 46903767083 8 :=
  eSub 46903767083 1772654635 45131112448 m197 g197 b197 8 l197 w197 (by decide +kernel) (ball_cons s152 (ball_cons s38 (ball_cons s57 (ball_cons s59 (ball_cons s78 (ball_cons s79 ball_nil)))))) (by decide +kernel)
lemma s198 : SubR 55630049331 9 :=
  permSubRefute1By [(33,34),(27,28),(9,11),(7,9),(6,7),(6,15),(15,23),(11,22),(9,19),(7,18),(6,16),(3,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s182
def l199 : List (ℕ × ℕ) := [(511305600,8),(32723437440,8),(28360418944,8),(30541989632,8),(32220243840,8)]
def g199 : ℕ := 0x20820820
def b199 : ℕ := 0x20820820
def m199 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w199 : List W := mkIw 32723560320 406421888 l199
lemma s199 : SubR 32723560320 8 :=
  eSub 32723560320 406421888 32317138432 m199 g199 b199 8 l199 w199 (by decide +kernel) (ball_cons s98 (ball_cons s142 (ball_cons s157 (ball_cons s158 (ball_cons s118 ball_nil))))) (by decide +kernel)
def l200 : List (ℕ × ℕ) := [(44722199104,9),(46903593664,9),(732871360,9),(46892497600,9),(11814089408,8)]
def g200 : ℕ := 0x20820820
def b200 : ℕ := 0x21820820
def m200 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w200 : List W := mkIw 46903769792 1772656768 l200
lemma s200 : SubR 46903769792 9 :=
  eSub 46903769792 1772656768 45131113024 m200 g200 b200 9 l200 w200 (by decide +kernel) (ball_cons s159 (ball_cons s143 (ball_cons s99 (ball_cons s132 (ball_cons s60 ball_nil))))) (by decide +kernel)
lemma s201 : SubR 49085340480 9 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s200
def l202 : List (ℕ × ℕ) := [(55616683200,9),(55630049280,9),(869219520,8),(54774414528,8),(55629843648,8),(53448481856,8),(54539267200,8),(596523200,7),(20406154432,7)]
def g202 : ℕ := 0x20820820820820
def b202 : ℕ := 0x228a1861861820
def m202 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w202 : List W := mkIw 55630052544 1904810112 l202
abbrev f202 := fnN false 55630052544 1904810112 53725242432 m202 g202
abbrev r202 := rsN m202 g202 b202 9 w202
lemma c202 : chkN 55630052544 1904810112 53725242432 m202 g202 b202 9 l202 w202 = true := by decide +kernel
lemma o202 : (r202).all (f202 9) = true := by decide +kernel
lemma s202 : SubR 55630052544 9 := pSub c202 (ball_cons s134 (ball_cons s153 (ball_cons s101 (ball_cons s119 (ball_cons s145 (ball_cons s161 (ball_cons s162 (ball_cons s42 (ball_cons s62 ball_nil))))))))) o202
lemma s203 : SubR 57811623232 9 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s202
lemma s204 : SubR 62174764608 9 :=
  permSubRefute1By [(31,35),(1,4),(3,4),(0,4),(3,19),(19,29),(1,13),(13,28),(0,7),(7,27),(4,24),(3,23),(1,17),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s175
def l205 : List (ℕ × ℕ) := [(988524160,9),(62292471424,8),(63250345600,8),(63265546240,8),(28360418944,8),(45812984448,8),(54539267200,8),(61083979264,8),(63265312384,8),(60144455168,7),(45801974400,7),(28360312448,7),(54539264000,7)]
def g205 : ℕ := 0x20820820820820820820
def b205 : ℕ := 0x228a28a1861861861860
def m205 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w205 : List W := mkIw 63265549952 950634624 l205
abbrev f205 := fnN false 63265549952 950634624 62314915328 m205 g205
abbrev r205 := rsN m205 g205 b205 9 w205
lemma c205 : chkN 63265549952 950634624 62314915328 m205 g205 b205 9 l205 w205 = true := by decide +kernel
lemma o205 : (r205).all (f205 9) = true := by decide +kernel
lemma s205 : SubR 63265549952 9 := pSub c205 (ball_cons s102 (ball_cons s120 (ball_cons s135 (ball_cons s155 (ball_cons s157 (ball_cons s160 (ball_cons s162 (ball_cons s163 (ball_cons s146 (ball_cons s67 (ball_cons s74 (ball_cons s82 (ball_cons s86 ball_nil))))))))))))) o205
lemma s206 : SubR 65447120640 9 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s205
def l207 : List (ℕ × ℕ) := [(443131546,8),(27924211354,8),(28360312474,8),(28360418944,8)]
def g207 : ℕ := 0x820820
def b207 : ℕ := 0x820820
def m207 : ℕ := Nat.sub (Nat.shiftLeft 1 80) 1
def w207 : List W := mkIw 28360418970 405373082 l207
lemma s207 : SubR 28360418970 8 :=
  eSub 28360418970 405373082 27955045888 m207 g207 b207 8 l207 w207 (by decide +kernel) (ball_cons s105 (ball_cons s125 (ball_cons s150 (ball_cons s157 ball_nil)))) (by decide +kernel)
lemma s208 : SubR 54539267250 8 :=
  permSubRefute1By [(33,35),(31,34),(21,29),(21,27),(22,25),(21,23),(19,28),(9,17),(9,15),(10,13),(9,11),(7,16),(3,5),(1,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s207
def l209 : List (ℕ × ℕ) := [(1005567680,10),(1039654720,10),(1056698240,10),(801045440,10)]
def g209 : ℕ := 0x820820
def b209 : ℕ := 0x820820
def m209 : ℕ := Nat.sub (Nat.shiftLeft 1 140) 1
def w209 : List W := mkIw 1073741760 968464768 l209
lemma s209 : SubR 1073741760 10 :=
  eSub 1073741760 968464768 105276992 m209 g209 b209 10 l209 w209 (by decide +kernel) (ball_cons s165 (ball_cons s166 (ball_cons s167 (ball_cons s164 ball_nil)))) (by decide +kernel)
def l210 : List (ℕ × ℕ) := [(31146235741,10),(33294251968,10),(28998219483,10),(13962105677,9),(33294250015,9),(24702186967,9),(32220243870,9),(7989150,8),(24696157655,8),(11814044363,7)]
def g210 : ℕ := 0x820820820820820
def b210 : ℕ := 0x8e28a1861860820
def m210 : ℕ := Nat.sub (Nat.shiftLeft 1 154) 1
def w210 : List W := mkIw 33294251999 1077514655 l210
abbrev f210 := fnN false 33294251999 1077514655 32216737344 m210 g210
abbrev r210 := rsN m210 g210 b210 10 w210
lemma c210 : chkN 33294251999 1077514655 32216737344 m210 g210 b210 10 l210 w210 = true := by decide +kernel
lemma o210 : (r210).all (f210 10) = true := by decide +kernel
lemma s210 : SubR 33294251999 10 := pSub c210 (ball_cons s176 (ball_cons s172 (ball_cons s175 (ball_cons s122 (ball_cons s170 (ball_cons s174 (ball_cons s177 (ball_cons s88 (ball_cons s107 (ball_cons s52 ball_nil)))))))))) o210
lemma s211 : SubR 63366479611 10 :=
  permSubRefute1By [(32,35),(20,23),(14,17),(8,11),(2,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s210
def l212 : List (ℕ × ℕ) := [(33814218688,10),(64356093632,10),(66537656128,10),(51266718656,10)]
def g212 : ℕ := 0x820820
def b212 : ℕ := 0x820820
def m212 : ℕ := Nat.sub (Nat.shiftLeft 1 144) 1
def w212 : List W := mkIw 68719218624 2042104192 l212
lemma s212 : SubR 68719218624 10 :=
  eSub 68719218624 2042104192 66677114432 m212 g212 b212 10 l212 w212 (by decide +kernel) (ball_cons s186 (ball_cons s188 (ball_cons s189 (ball_cons s187 ball_nil)))) (by decide +kernel)
lemma s213 : SubR 33814218719 10 :=
  permSubRefute1By [(16,28),(15,27),(14,26),(13,25),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s210
def l214 : List (ℕ × ℕ) := [(49085156205,10),(46903593707,10),(51266718656,10),(51254397935,9),(255591375,8),(16357786575,8),(11814044363,7),(38168168675,7),(11998593035,7),(38177341475,7)]
def g214 : ℕ := 0x820820820820820
def b214 : ℕ := 0x8e38e38a2860820
def m214 : ℕ := Nat.sub (Nat.shiftLeft 1 144) 1
def w214 : List W := mkIw 51266718703 1773668783 l214
abbrev f214 := fnN false 51266718703 1773668783 49493049920 m214 g214
abbrev r214 := rsN m214 g214 b214 10 w214
lemma c214 : chkN 51266718703 1773668783 49493049920 m214 g214 b214 10 l214 w214 = true := by decide +kernel
def o214k : List St := (r214).flatMap (kidsL false 51266718703 m214 g214 9)
lemma o214e_0 : ((o214k).take 13).all (f214 9) = true := by decide +kernel
lemma o214e_1 : ((o214k).drop 13).all (f214 9) = true := by decide +kernel
lemma o214e : (o214k).all (f214 9) = true :=
  all_first o214k (f214 9) 13 o214e_0 o214e_1
lemma o214 : (r214).all (f214 10) = true :=
  expand_refute false 51266718703 1773668783 49493049920 m214 g214 7 (r214) (by decide +kernel) o214e
lemma s214 : SubR 51266718703 10 := pSub c214 (ball_cons s193 (ball_cons s192 (ball_cons s187 (ball_cons s181 (ball_cons s95 (ball_cons s129 (ball_cons s52 (ball_cons s72 (ball_cons s78 (ball_cons s79 ball_nil)))))))))) o214
def l215 : List (ℕ × ℕ) := [(64356093632,10),(29451093723,10),(46903593707,10)]
def g215 : ℕ := 0x20820
def b215 : ℕ := 0x20820
def m215 : ℕ := Nat.sub (Nat.shiftLeft 1 150) 1
def w215 : List W := mkIw 64356093691 2041055419 l215
lemma s215 : SubR 64356093691 10 :=
  eSub 64356093691 2041055419 62315038272 m215 g215 b215 10 l215 w215 (by decide +kernel) (ball_cons s188 (ball_cons s191 (ball_cons s192 ball_nil))) (by decide +kernel)
def l216 : List (ℕ × ℕ) := [(66537902080,10),(64356331520,10),(55630049280,9),(33294249984,8),(33814216704,8),(59992965120,8),(46903767040,8),(63265546240,8),(732868608,7),(988520448,7),(24702185472,7),(54539264000,7),(596520960,6),(852172800,6),(11814088704,6),(11998593024,6)]
def g216 : ℕ := 0x820820820820820820820820
def b216 : ℕ := 0x9249248e38e38a28a28a1820
def m216 : ℕ := Nat.sub (Nat.shiftLeft 1 144) 1
def w216 : List W := mkIw 68719472640 2042204160 l216
abbrev f216 := fnN false 68719472640 2042204160 66677268480 m216 g216
abbrev r216 := rsN m216 g216 b216 10 w216
lemma c216 : chkN 68719472640 2042204160 66677268480 m216 g216 b216 10 l216 w216 = true := by decide +kernel
lemma o216_0 : ((r216).take 1).all (f216 10) = true := by decide +kernel
def o216k1 : List St := (((r216).drop 1).take 1).flatMap (kidsL false 68719472640 m216 g216 9)
lemma o216s1_0 : ((o216k1).take 17).all (f216 9) = true := by decide +kernel
lemma o216s1_1 : ((o216k1).drop 17).all (f216 9) = true := by decide +kernel
lemma o216s1 : (o216k1).all (f216 9) = true :=
  all_first o216k1 (f216 9) 17 o216s1_0 o216s1_1
lemma o216_1 : (((r216).drop 1).take 1).all (f216 10) = true :=
  expand_refute false 68719472640 2042204160 66677268480 m216 g216 7 (((r216).drop 1).take 1) (by decide +kernel) o216s1
lemma o216_2 : (((r216).drop 2).take 1).all (f216 10) = true := by decide +kernel
def o216k3 : List St := (((r216).drop 3).take 1).flatMap (kidsL false 68719472640 m216 g216 9)
lemma o216s3_0 : ((o216k3).take 10).all (f216 9) = true := by decide +kernel
lemma o216s3_1 : (((o216k3).drop 10).take 2).all (f216 9) = true := by decide +kernel
def o216s3k2 : List St := (((o216k3).drop 12).take 1).flatMap (kidsL false 68719472640 m216 g216 8)
lemma o216s3s2_0 : ((o216s3k2).take 5).all (f216 8) = true := by decide +kernel
lemma o216s3s2_1 : (((o216s3k2).drop 5).take 8).all (f216 8) = true := by decide +kernel
lemma o216s3s2_2 : ((o216s3k2).drop 13).all (f216 8) = true := by decide +kernel
lemma o216s3s2 : (o216s3k2).all (f216 8) = true :=
  all_first o216s3k2 (f216 8) 5 o216s3s2_0 (all_next o216s3k2 (f216 8) 5 8 o216s3s2_1 o216s3s2_2)
lemma o216s3_2 : (((o216k3).drop 12).take 1).all (f216 9) = true :=
  expand_refute false 68719472640 2042204160 66677268480 m216 g216 6 (((o216k3).drop 12).take 1) (by decide +kernel) o216s3s2
lemma o216s3_3 : ((o216k3).drop 13).all (f216 9) = true := by decide +kernel
lemma o216s3 : (o216k3).all (f216 9) = true :=
  all_first o216k3 (f216 9) 10 o216s3_0 (all_next o216k3 (f216 9) 10 2 o216s3_1 (all_next o216k3 (f216 9) 12 1 o216s3_2 o216s3_3))
lemma o216_3 : (((r216).drop 3).take 1).all (f216 10) = true :=
  expand_refute false 68719472640 2042204160 66677268480 m216 g216 7 (((r216).drop 3).take 1) (by decide +kernel) o216s3
lemma o216_4 : ((r216).drop 4).all (f216 10) = true := by decide +kernel
lemma o216 : (r216).all (f216 10) = true :=
  all_first r216 (f216 10) 1 o216_0 (all_next r216 (f216 10) 1 1 o216_1 (all_next r216 (f216 10) 2 1 o216_2 (all_next r216 (f216 10) 3 1 o216_3 o216_4)))
lemma s216 : SubR 68719472640 10 := pSub c216 (ball_cons s196 (ball_cons s195 (ball_cons s153 (ball_cons s109 (ball_cons s137 (ball_cons s138 (ball_cons s152 (ball_cons s155 (ball_cons s35 (ball_cons s37 (ball_cons s54 (ball_cons s86 (ball_cons s7 (ball_cons s8 (ball_cons s15 (ball_cons s19 ball_nil)))))))))))))))) o216
def l217 : List (ℕ × ℕ) := [(55630049331,10),(64356331520,10),(63366475835,9),(46903767083,9),(869216307,8),(61218459705,8),(29451091995,8),(63265546240,8),(732868608,7),(988520448,7),(11814088715,7),(11998593035,7)]
def g217 : ℕ := 0x820820820820820820
def b217 : ℕ := 0x8e38e38a28a2861820
def m217 : ℕ := Nat.sub (Nat.shiftLeft 1 144) 1
def w217 : List W := mkIw 64356331579 2041155643 l217
abbrev f217 := fnN false 64356331579 2041155643 62315175936 m217 g217
abbrev r217 := rsN m217 g217 b217 10 w217
lemma c217 : chkN 64356331579 2041155643 62315175936 m217 g217 b217 10 l217 w217 = true := by decide +kernel
def o217k : List St := (r217).flatMap (kidsL false 64356331579 m217 g217 9)
lemma o217e_0 : ((o217k).take 14).all (f217 9) = true := by decide +kernel
lemma o217e_1 : ((o217k).drop 14).all (f217 9) = true := by decide +kernel
lemma o217e : (o217k).all (f217 9) = true :=
  all_first o217k (f217 9) 14 o217e_0 o217e_1
lemma o217 : (r217).all (f217 10) = true :=
  expand_refute false 64356331579 2041155643 62315175936 m217 g217 7 (r217) (by decide +kernel) o217e
lemma s217 : SubR 64356331579 10 := pSub c217 (ball_cons s198 (ball_cons s195 (ball_cons s171 (ball_cons s197 (ball_cons s96 (ball_cons s114 (ball_cons s139 (ball_cons s155 (ball_cons s35 (ball_cons s37 (ball_cons s57 (ball_cons s78 ball_nil)))))))))))) o217
lemma s218 : SubR 66537902141 10 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(13,14),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s217
def l219 : List (ℕ × ℕ) := [(46903769792,10),(49085340480,10),(51266718656,10),(801045440,10)]
def g219 : ℕ := 0x820820
def b219 : ℕ := 0x820820
def m219 : ℕ := Nat.sub (Nat.shiftLeft 1 156) 1
def w219 : List W := mkIw 51266911168 1773705600 l219
lemma s219 : SubR 51266911168 10 :=
  eSub 51266911168 1773705600 49493205568 m219 g219 b219 10 l219 w219 (by decide +kernel) (ball_cons s200 (ball_cons s201 (ball_cons s187 (ball_cons s164 ball_nil)))) (by decide +kernel)
def l220 : List (ℕ × ℕ) := [(1005567680,10),(63366479552,10),(64356093632,10),(46903769792,10),(62174764608,10),(55630052544,10),(63265549952,10),(64356331520,10),(988524160,9),(55616683200,9),(29451093696,9),(55630049280,9),(46903593664,9),(732871360,9),(28998219456,9),(46892497600,9),(44034333248,8),(869219520,8),(54774414528,8),(62292471424,8),(63250345600,8),(55629843648,8),(46903767040,8),(62174760960,8),(63265546240,8),(63265312384,8),(15445632,7),(855850176,7),(988286592,7),(732868608,7),(869216256,7),(187478720,7),(443131520,7),(596523200,7)]
def g220 : ℕ := 0x820820820820820820820820820820820820820820820820820
def b220 : ℕ := 0x9249249249248e38e38e38e38e38a28a28a28a2861861861861
def m220 : ℕ := Nat.sub (Nat.shiftLeft 1 156) 1
def w220 : List W := mkIw 64356335296 2041157760 l220
abbrev f220 := fnN false 64356335296 2041157760 62315177536 m220 g220
abbrev r220 := rsN m220 g220 b220 11 w220
lemma c220 : chkN 64356335296 2041157760 62315177536 m220 g220 b220 11 l220 w220 = true := by decide +kernel
lemma o220_0 : ((r220).take 10).all (f220 11) = true := by decide +kernel
lemma o220_1 : (((r220).drop 10).take 7).all (f220 11) = true := by decide +kernel
lemma o220_2 : (((r220).drop 17).take 17).all (f220 11) = true := by decide +kernel
lemma o220_3 : ((r220).drop 34).all (f220 11) = true := by decide +kernel
lemma o220 : (r220).all (f220 11) = true :=
  all_first r220 (f220 11) 10 o220_0 (all_next r220 (f220 11) 10 7 o220_1 (all_next r220 (f220 11) 17 17 o220_2 o220_3))
lemma s220 : SubR 64356335296 11 := pSub c220 (ball_cons s165 (ball_cons s173 (ball_cons s188 (ball_cons s200 (ball_cons s204 (ball_cons s202 (ball_cons s205 (ball_cons s195 (ball_cons s102 (ball_cons s134 (ball_cons s141 (ball_cons s153 (ball_cons s143 (ball_cons s99 (ball_cons s116 (ball_cons s132 (ball_cons s66 (ball_cons s101 (ball_cons s119 (ball_cons s120 (ball_cons s135 (ball_cons s145 (ball_cons s152 (ball_cons s154 (ball_cons s155 (ball_cons s146 (ball_cons s24 (ball_cons s29 (ball_cons s34 (ball_cons s35 (ball_cons s36 (ball_cons s39 (ball_cons s41 (ball_cons s42 ball_nil)))))))))))))))))))))))))))))))))) o220
lemma s221 : SubR 66537905984 11 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(13,14),(7,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s220
def l222 : List (ℕ × ℕ) := [(1056698240,10),(65447120640,10),(63265549952,10),(67628437376,9),(32723560320,9),(63250345600,8),(32723437440,8),(63265546240,8),(45812984448,8),(54539267200,8),(32220243840,8),(45801974400,7),(54526160000,7)]
def g222 : ℕ := 0x20820820820820820820
def b222 : ℕ := 0x238e28a28a28a1860820
def m222 : ℕ := Nat.sub (Nat.shiftLeft 1 156) 1
def w222 : List W := mkIw 67628691328 951683456 l222
abbrev f222 := fnN false 67628691328 951683456 66677007872 m222 g222
abbrev r222 := rsN m222 g222 b222 10 w222
lemma c222 : chkN 67628691328 951683456 66677007872 m222 g222 b222 10 l222 w222 = true := by decide +kernel
def o222k : List St := (r222).flatMap (kidsL false 67628691328 m222 g222 9)
lemma o222e_0 : ((o222k).take 18).all (f222 9) = true := by decide +kernel
lemma o222e_1 : ((o222k).drop 18).all (f222 9) = true := by decide +kernel
lemma o222e : (o222k).all (f222 9) = true :=
  all_first o222k (f222 9) 18 o222e_0 o222e_1
lemma o222 : (r222).all (f222 10) = true :=
  expand_refute false 67628691328 951683456 66677007872 m222 g222 7 (r222) (by decide +kernel) o222e
lemma s222 : SubR 67628691328 10 := pSub c222 (ball_cons s167 (ball_cons s206 (ball_cons s205 (ball_cons s190 (ball_cons s199 (ball_cons s135 (ball_cons s142 (ball_cons s155 (ball_cons s160 (ball_cons s162 (ball_cons s118 (ball_cons s74 (ball_cons s75 ball_nil))))))))))))) o222
def l223 : List (ℕ × ℕ) := [(46903769792,10),(46892497643,10),(46903593707,10),(44034333289,9),(11814089419,9)]
def g223 : ℕ := 0x20820820
def b223 : ℕ := 0x21860820
def m223 : ℕ := Nat.sub (Nat.shiftLeft 1 135) 1
def w223 : List W := mkIw 46903769835 1772656811 l223
lemma s223 : SubR 46903769835 10 :=
  eSub 46903769835 1772656811 45131113024 m223 g223 b223 10 l223 w223 (by decide +kernel) (ball_cons s200 (ball_cons s182 (ball_cons s192 (ball_cons s127 (ball_cons s121 ball_nil))))) (by decide +kernel)
lemma s224 : SubR 49085340525 10 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(13,14),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s223
def l225 : List (ℕ × ℕ) := [(55616683251,10),(55630049331,10),(55630052544,10)]
def g225 : ℕ := 0x20820
def b225 : ℕ := 0x20820
def m225 : ℕ := Nat.sub (Nat.shiftLeft 1 140) 1
def w225 : List W := mkIw 55630052595 1904810163 l225
lemma s225 : SubR 55630052595 10 :=
  eSub 55630052595 1904810163 53725242432 m225 g225 b225 10 l225 w225 (by decide +kernel) (ball_cons s184 (ball_cons s198 (ball_cons s202 ball_nil))) (by decide +kernel)
lemma s226 : SubR 57811623285 10 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(13,14),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s225
def l227 : List (ℕ × ℕ) := [(66537902141,11),(64356331579,11),(68719472640,11),(55630049331,10),(33294250015,9),(33814216735,9),(46903767083,9),(869216307,8),(54539264050,8),(988520448,7),(596520995,7)]
def g227 : ℕ := 0x20820820820820820
def b227 : ℕ := 0x249238e28a2860820
def m227 : ℕ := Nat.sub (Nat.shiftLeft 1 216) 1
def w227 : List W := mkIw 68719472703 2042204223 l227
abbrev f227 := fnN false 68719472703 2042204223 66677268480 m227 g227
abbrev r227 := rsN m227 g227 b227 11 w227
lemma c227 : chkN 68719472703 2042204223 66677268480 m227 g227 b227 11 l227 w227 = true := by decide +kernel
def o227k : List St := (r227).flatMap (kidsL false 68719472703 m227 g227 10)
lemma o227e_0 : ((o227k).take 3).all (f227 10) = true := by decide +kernel
lemma o227e_1 : (((o227k).drop 3).take 7).all (f227 10) = true := by decide +kernel
lemma o227e_2 : (((o227k).drop 10).take 6).all (f227 10) = true := by decide +kernel
lemma o227e_3 : (((o227k).drop 16).take 7).all (f227 10) = true := by decide +kernel
lemma o227e_4 : (((o227k).drop 23).take 8).all (f227 10) = true := by decide +kernel
lemma o227e_5 : ((o227k).drop 31).all (f227 10) = true := by decide +kernel
lemma o227e : (o227k).all (f227 10) = true :=
  all_first o227k (f227 10) 3 o227e_0 (all_next o227k (f227 10) 3 7 o227e_1 (all_next o227k (f227 10) 10 6 o227e_2 (all_next o227k (f227 10) 16 7 o227e_3 (all_next o227k (f227 10) 23 8 o227e_4 o227e_5))))
lemma o227 : (r227).all (f227 11) = true :=
  expand_refute false 68719472703 2042204223 66677268480 m227 g227 8 (r227) (by decide +kernel) o227e
lemma s227 : SubR 68719472703 11 := pSub c227 (ball_cons s218 (ball_cons s217 (ball_cons s216 (ball_cons s198 (ball_cons s170 (ball_cons s185 (ball_cons s197 (ball_cons s96 (ball_cons s156 (ball_cons s37 (ball_cons s38 ball_nil))))))))))) o227
def l228 : List (ℕ × ℕ) := [(66537905984,12),(64356335296,12),(1073741760,11),(68719218624,11),(51266911168,11),(67628691328,11),(68719472640,11),(33814218688,10),(57811623232,10),(33294251968,10),(801045440,10),(49073544000,9),(55616683200,9),(55630049280,9),(13962105664,8)]
def g228 : ℕ := 0x20820820820820820820820
def b228 : ℕ := 0x248e38e28a28a1861861820
def m228 : ℕ := Nat.sub (Nat.shiftLeft 1 225) 1
def w228 : List W := mkIw 68719476672 2042206592 l228
abbrev f228 := fnN false 68719476672 2042206592 66677270080 m228 g228
abbrev r228 := rsN m228 g228 b228 12 w228
lemma c228 : chkN 68719476672 2042206592 66677270080 m228 g228 b228 12 l228 w228 = true := by decide +kernel
lemma o228_0 : ((r228).take 1).all (f228 12) = true := by decide +kernel
def o228k1 : List St := (((r228).drop 1).take 1).flatMap (kidsL false 68719476672 m228 g228 11)
lemma o228s1_0 : ((o228k1).take 3).all (f228 11) = true := by decide +kernel
def o228s1k1 : List St := (((o228k1).drop 3).take 1).flatMap (kidsL false 68719476672 m228 g228 10)
lemma o228s1s1_0 : ((o228s1k1).take 6).all (f228 10) = true := by decide +kernel
lemma o228s1s1_1 : ((o228s1k1).drop 6).all (f228 10) = true := by decide +kernel
lemma o228s1s1 : (o228s1k1).all (f228 10) = true :=
  all_first o228s1k1 (f228 10) 6 o228s1s1_0 o228s1s1_1
lemma o228s1_1 : (((o228k1).drop 3).take 1).all (f228 11) = true :=
  expand_refute false 68719476672 2042206592 66677270080 m228 g228 8 (((o228k1).drop 3).take 1) (by decide +kernel) o228s1s1
lemma o228s1_2 : (((o228k1).drop 4).take 7).all (f228 11) = true := by decide +kernel
lemma o228s1_3 : ((o228k1).drop 11).all (f228 11) = true := by decide +kernel
lemma o228s1 : (o228k1).all (f228 11) = true :=
  all_first o228k1 (f228 11) 3 o228s1_0 (all_next o228k1 (f228 11) 3 1 o228s1_1 (all_next o228k1 (f228 11) 4 7 o228s1_2 o228s1_3))
lemma o228_1 : (((r228).drop 1).take 1).all (f228 12) = true :=
  expand_refute false 68719476672 2042206592 66677270080 m228 g228 9 (((r228).drop 1).take 1) (by decide +kernel) o228s1
def o228k2 : List St := (((r228).drop 2).take 1).flatMap (kidsL false 68719476672 m228 g228 11)
lemma o228s2_0 : ((o228k2).take 2).all (f228 11) = true := by decide +kernel
def o228s2k1 : List St := (((o228k2).drop 2).take 1).flatMap (kidsL false 68719476672 m228 g228 10)
lemma o228s2s1_0 : ((o228s2k1).take 3).all (f228 10) = true := by decide +kernel
lemma o228s2s1_1 : ((o228s2k1).drop 3).all (f228 10) = true := by decide +kernel
lemma o228s2s1 : (o228s2k1).all (f228 10) = true :=
  all_first o228s2k1 (f228 10) 3 o228s2s1_0 o228s2s1_1
lemma o228s2_1 : (((o228k2).drop 2).take 1).all (f228 11) = true :=
  expand_refute false 68719476672 2042206592 66677270080 m228 g228 8 (((o228k2).drop 2).take 1) (by decide +kernel) o228s2s1
lemma o228s2_2 : ((o228k2).drop 3).all (f228 11) = true := by decide +kernel
lemma o228s2 : (o228k2).all (f228 11) = true :=
  all_first o228k2 (f228 11) 2 o228s2_0 (all_next o228k2 (f228 11) 2 1 o228s2_1 o228s2_2)
lemma o228_2 : (((r228).drop 2).take 1).all (f228 12) = true :=
  expand_refute false 68719476672 2042206592 66677270080 m228 g228 9 (((r228).drop 2).take 1) (by decide +kernel) o228s2
def o228k3 : List St := (((r228).drop 3).take 1).flatMap (kidsL false 68719476672 m228 g228 11)
def o228s3k0 : List St := ((o228k3).take 1).flatMap (kidsL false 68719476672 m228 g228 10)
lemma o228s3s0_0 : ((o228s3k0).take 7).all (f228 10) = true := by decide +kernel
lemma o228s3s0_1 : ((o228s3k0).drop 7).all (f228 10) = true := by decide +kernel
lemma o228s3s0 : (o228s3k0).all (f228 10) = true :=
  all_first o228s3k0 (f228 10) 7 o228s3s0_0 o228s3s0_1
lemma o228s3_0 : ((o228k3).take 1).all (f228 11) = true :=
  expand_refute false 68719476672 2042206592 66677270080 m228 g228 8 ((o228k3).take 1) (by decide +kernel) o228s3s0
lemma o228s3_1 : (((o228k3).drop 1).take 3).all (f228 11) = true := by decide +kernel
lemma o228s3_2 : (((o228k3).drop 4).take 4).all (f228 11) = true := by decide +kernel
def o228s3k3 : List St := (((o228k3).drop 8).take 1).flatMap (kidsL false 68719476672 m228 g228 10)
lemma o228s3s3_0 : ((o228s3k3).take 2).all (f228 10) = true := by decide +kernel
lemma o228s3s3_1 : (((o228s3k3).drop 2).take 2).all (f228 10) = true := by decide +kernel
lemma o228s3s3_2 : (((o228s3k3).drop 4).take 7).all (f228 10) = true := by decide +kernel
lemma o228s3s3_3 : ((o228s3k3).drop 11).all (f228 10) = true := by decide +kernel
lemma o228s3s3 : (o228s3k3).all (f228 10) = true :=
  all_first o228s3k3 (f228 10) 2 o228s3s3_0 (all_next o228s3k3 (f228 10) 2 2 o228s3s3_1 (all_next o228s3k3 (f228 10) 4 7 o228s3s3_2 o228s3s3_3))
lemma o228s3_3 : (((o228k3).drop 8).take 1).all (f228 11) = true :=
  expand_refute false 68719476672 2042206592 66677270080 m228 g228 8 (((o228k3).drop 8).take 1) (by decide +kernel) o228s3s3
lemma o228s3_4 : (((o228k3).drop 9).take 2).all (f228 11) = true := by decide +kernel
lemma o228s3_5 : ((o228k3).drop 11).all (f228 11) = true := by decide +kernel
lemma o228s3 : (o228k3).all (f228 11) = true :=
  all_first o228k3 (f228 11) 1 o228s3_0 (all_next o228k3 (f228 11) 1 3 o228s3_1 (all_next o228k3 (f228 11) 4 4 o228s3_2 (all_next o228k3 (f228 11) 8 1 o228s3_3 (all_next o228k3 (f228 11) 9 2 o228s3_4 o228s3_5))))
lemma o228_3 : (((r228).drop 3).take 1).all (f228 12) = true :=
  expand_refute false 68719476672 2042206592 66677270080 m228 g228 9 (((r228).drop 3).take 1) (by decide +kernel) o228s3
def o228k4 : List St := (((r228).drop 4).take 1).flatMap (kidsL false 68719476672 m228 g228 11)
lemma o228s4_0 : ((o228k4).take 1).all (f228 11) = true := by decide +kernel
lemma o228s4_1 : (((o228k4).drop 1).take 3).all (f228 11) = true := by decide +kernel
lemma o228s4_2 : (((o228k4).drop 4).take 2).all (f228 11) = true := by decide +kernel
lemma o228s4_3 : (((o228k4).drop 6).take 2).all (f228 11) = true := by decide +kernel
lemma o228s4_4 : ((o228k4).drop 8).all (f228 11) = true := by decide +kernel
lemma o228s4 : (o228k4).all (f228 11) = true :=
  all_first o228k4 (f228 11) 1 o228s4_0 (all_next o228k4 (f228 11) 1 3 o228s4_1 (all_next o228k4 (f228 11) 4 2 o228s4_2 (all_next o228k4 (f228 11) 6 2 o228s4_3 o228s4_4)))
lemma o228_4 : (((r228).drop 4).take 1).all (f228 12) = true :=
  expand_refute false 68719476672 2042206592 66677270080 m228 g228 9 (((r228).drop 4).take 1) (by decide +kernel) o228s4
def o228k5 : List St := ((r228).drop 5).flatMap (kidsL false 68719476672 m228 g228 11)
lemma o228s5_0 : ((o228k5).take 2).all (f228 11) = true := by decide +kernel
lemma o228s5_1 : (((o228k5).drop 2).take 2).all (f228 11) = true := by decide +kernel
lemma o228s5_2 : (((o228k5).drop 4).take 2).all (f228 11) = true := by decide +kernel
lemma o228s5_3 : (((o228k5).drop 6).take 3).all (f228 11) = true := by decide +kernel
lemma o228s5_4 : (((o228k5).drop 9).take 4).all (f228 11) = true := by decide +kernel
lemma o228s5_5 : (((o228k5).drop 13).take 1).all (f228 11) = true := by decide +kernel
lemma o228s5_6 : (((o228k5).drop 14).take 4).all (f228 11) = true := by decide +kernel
lemma o228s5_7 : ((o228k5).drop 18).all (f228 11) = true := by decide +kernel
lemma o228s5 : (o228k5).all (f228 11) = true :=
  all_first o228k5 (f228 11) 2 o228s5_0 (all_next o228k5 (f228 11) 2 2 o228s5_1 (all_next o228k5 (f228 11) 4 2 o228s5_2 (all_next o228k5 (f228 11) 6 3 o228s5_3 (all_next o228k5 (f228 11) 9 4 o228s5_4 (all_next o228k5 (f228 11) 13 1 o228s5_5 (all_next o228k5 (f228 11) 14 4 o228s5_6 o228s5_7))))))
lemma o228_5 : ((r228).drop 5).all (f228 12) = true :=
  expand_refute false 68719476672 2042206592 66677270080 m228 g228 9 ((r228).drop 5) (by decide +kernel) o228s5
lemma o228 : (r228).all (f228 12) = true :=
  all_first r228 (f228 12) 1 o228_0 (all_next r228 (f228 12) 1 1 o228_1 (all_next r228 (f228 12) 2 1 o228_2 (all_next r228 (f228 12) 3 1 o228_3 (all_next r228 (f228 12) 4 1 o228_4 o228_5))))
lemma s228 : SubR 68719476672 12 := pSub c228 (ball_cons s221 (ball_cons s220 (ball_cons s209 (ball_cons s212 (ball_cons s219 (ball_cons s222 (ball_cons s216 (ball_cons s186 (ball_cons s203 (ball_cons s172 (ball_cons s164 (ball_cons s133 (ball_cons s134 (ball_cons s153 (ball_cons s61 ball_nil))))))))))))))) o228
def l229 : List (ℕ × ℕ) := [(51266911168,11),(46903769835,11),(49085340525,11),(51266718703,11)]
def g229 : ℕ := 0x820820
def b229 : ℕ := 0x820820
def m229 : ℕ := Nat.sub (Nat.shiftLeft 1 216) 1
def w229 : List W := mkIw 51266911215 1773705647 l229
lemma s229 : SubR 51266911215 11 :=
  eSub 51266911215 1773705647 49493205568 m229 g229 b229 11 l229 w229 (by decide +kernel) (ball_cons s219 (ball_cons s223 (ball_cons s224 (ball_cons s214 ball_nil)))) (by decide +kernel)
def l230 : List (ℕ × ℕ) := [(64356335296,12),(63366479611,11),(64356093691,11),(46903769835,11),(64356331579,11),(1005567680,10),(61218463353,10),(55616683251,10),(29451093723,10),(55630049331,10),(28998219483,10),(46892497643,10),(988524160,9),(44034333289,9),(11998593739,9),(869219571,9),(54774414579,9),(62292471482,9),(55629843699,9),(28360418970,9),(54539267250,9),(11451115,8),(15445690,8),(721599211,8),(855850227,8)]
def g230 : ℕ := 0x20820820820820820820820820820820820820
def b230 : ℕ := 0x249249238e38e38e38e38a28a28a28a1861860
def m230 : ℕ := Nat.sub (Nat.shiftLeft 1 216) 1
def w230 : List W := mkIw 64356335355 2041157819 l230
abbrev f230 := fnN false 64356335355 2041157819 62315177536 m230 g230
abbrev r230 := rsN m230 g230 b230 12 w230
lemma c230 : chkN 64356335355 2041157819 62315177536 m230 g230 b230 12 l230 w230 = true := by decide +kernel
def o230k0 : List St := ((r230).take 1).flatMap (kidsL false 64356335355 m230 g230 11)
lemma o230s0_0 : ((o230k0).take 3).all (f230 11) = true := by decide +kernel
lemma o230s0_1 : (((o230k0).drop 3).take 5).all (f230 11) = true := by decide +kernel
lemma o230s0_2 : (((o230k0).drop 8).take 3).all (f230 11) = true := by decide +kernel
lemma o230s0_3 : ((o230k0).drop 11).all (f230 11) = true := by decide +kernel
lemma o230s0 : (o230k0).all (f230 11) = true :=
  all_first o230k0 (f230 11) 3 o230s0_0 (all_next o230k0 (f230 11) 3 5 o230s0_1 (all_next o230k0 (f230 11) 8 3 o230s0_2 o230s0_3))
lemma o230_0 : ((r230).take 1).all (f230 12) = true :=
  expand_refute false 64356335355 2041157819 62315177536 m230 g230 9 ((r230).take 1) (by decide +kernel) o230s0
def o230k1 : List St := (((r230).drop 1).take 1).flatMap (kidsL false 64356335355 m230 g230 11)
lemma o230s1_0 : ((o230k1).take 4).all (f230 11) = true := by decide +kernel
lemma o230s1_1 : (((o230k1).drop 4).take 8).all (f230 11) = true := by decide +kernel
lemma o230s1_2 : ((o230k1).drop 12).all (f230 11) = true := by decide +kernel
lemma o230s1 : (o230k1).all (f230 11) = true :=
  all_first o230k1 (f230 11) 4 o230s1_0 (all_next o230k1 (f230 11) 4 8 o230s1_1 o230s1_2)
lemma o230_1 : (((r230).drop 1).take 1).all (f230 12) = true :=
  expand_refute false 64356335355 2041157819 62315177536 m230 g230 9 (((r230).drop 1).take 1) (by decide +kernel) o230s1
def o230k2 : List St := (((r230).drop 2).take 1).flatMap (kidsL false 64356335355 m230 g230 11)
lemma o230s2_0 : ((o230k2).take 2).all (f230 11) = true := by decide +kernel
def o230s2k1 : List St := (((o230k2).drop 2).take 1).flatMap (kidsL false 64356335355 m230 g230 10)
lemma o230s2s1_0 : ((o230s2k1).take 9).all (f230 10) = true := by decide +kernel
lemma o230s2s1_1 : ((o230s2k1).drop 9).all (f230 10) = true := by decide +kernel
lemma o230s2s1 : (o230s2k1).all (f230 10) = true :=
  all_first o230s2k1 (f230 10) 9 o230s2s1_0 o230s2s1_1
lemma o230s2_1 : (((o230k2).drop 2).take 1).all (f230 11) = true :=
  expand_refute false 64356335355 2041157819 62315177536 m230 g230 8 (((o230k2).drop 2).take 1) (by decide +kernel) o230s2s1
lemma o230s2_2 : (((o230k2).drop 3).take 3).all (f230 11) = true := by decide +kernel
lemma o230s2_3 : (((o230k2).drop 6).take 1).all (f230 11) = true := by decide +kernel
lemma o230s2_4 : (((o230k2).drop 7).take 2).all (f230 11) = true := by decide +kernel
lemma o230s2_5 : (((o230k2).drop 9).take 2).all (f230 11) = true := by decide +kernel
lemma o230s2_6 : ((o230k2).drop 11).all (f230 11) = true := by decide +kernel
lemma o230s2 : (o230k2).all (f230 11) = true :=
  all_first o230k2 (f230 11) 2 o230s2_0 (all_next o230k2 (f230 11) 2 1 o230s2_1 (all_next o230k2 (f230 11) 3 3 o230s2_2 (all_next o230k2 (f230 11) 6 1 o230s2_3 (all_next o230k2 (f230 11) 7 2 o230s2_4 (all_next o230k2 (f230 11) 9 2 o230s2_5 o230s2_6)))))
lemma o230_2 : (((r230).drop 2).take 1).all (f230 12) = true :=
  expand_refute false 64356335355 2041157819 62315177536 m230 g230 9 (((r230).drop 2).take 1) (by decide +kernel) o230s2
def o230k3 : List St := (((r230).drop 3).take 1).flatMap (kidsL false 64356335355 m230 g230 11)
lemma o230s3_0 : ((o230k3).take 14).all (f230 11) = true := by decide +kernel
lemma o230s3_1 : ((o230k3).drop 14).all (f230 11) = true := by decide +kernel
lemma o230s3 : (o230k3).all (f230 11) = true :=
  all_first o230k3 (f230 11) 14 o230s3_0 o230s3_1
lemma o230_3 : (((r230).drop 3).take 1).all (f230 12) = true :=
  expand_refute false 64356335355 2041157819 62315177536 m230 g230 9 (((r230).drop 3).take 1) (by decide +kernel) o230s3
lemma o230_4 : (((r230).drop 4).take 1).all (f230 12) = true := by decide +kernel
def o230k5 : List St := ((r230).drop 5).flatMap (kidsL false 64356335355 m230 g230 11)
lemma o230s5_0 : ((o230k5).take 1).all (f230 11) = true := by decide +kernel
def o230s5k1 : List St := (((o230k5).drop 1).take 1).flatMap (kidsL false 64356335355 m230 g230 10)
lemma o230s5s1_0 : ((o230s5k1).take 7).all (f230 10) = true := by decide +kernel
lemma o230s5s1_1 : (((o230s5k1).drop 7).take 5).all (f230 10) = true := by decide +kernel
def o230s5s1k2 : List St := (((o230s5k1).drop 12).take 1).flatMap (kidsL false 64356335355 m230 g230 9)
lemma o230s5s1s2_0 : ((o230s5s1k2).take 15).all (f230 9) = true := by decide +kernel
lemma o230s5s1s2_1 : ((o230s5s1k2).drop 15).all (f230 9) = true := by decide +kernel
lemma o230s5s1s2 : (o230s5s1k2).all (f230 9) = true :=
  all_first o230s5s1k2 (f230 9) 15 o230s5s1s2_0 o230s5s1s2_1
lemma o230s5s1_2 : (((o230s5k1).drop 12).take 1).all (f230 10) = true :=
  expand_refute false 64356335355 2041157819 62315177536 m230 g230 7 (((o230s5k1).drop 12).take 1) (by decide +kernel) o230s5s1s2
lemma o230s5s1_3 : ((o230s5k1).drop 13).all (f230 10) = true := by decide +kernel
lemma o230s5s1 : (o230s5k1).all (f230 10) = true :=
  all_first o230s5k1 (f230 10) 7 o230s5s1_0 (all_next o230s5k1 (f230 10) 7 5 o230s5s1_1 (all_next o230s5k1 (f230 10) 12 1 o230s5s1_2 o230s5s1_3))
lemma o230s5_1 : (((o230k5).drop 1).take 1).all (f230 11) = true :=
  expand_refute false 64356335355 2041157819 62315177536 m230 g230 8 (((o230k5).drop 1).take 1) (by decide +kernel) o230s5s1
lemma o230s5_2 : (((o230k5).drop 2).take 2).all (f230 11) = true := by decide +kernel
def o230s5k3 : List St := (((o230k5).drop 4).take 1).flatMap (kidsL false 64356335355 m230 g230 10)
lemma o230s5s3_0 : ((o230s5k3).take 7).all (f230 10) = true := by decide +kernel
lemma o230s5s3_1 : (((o230s5k3).drop 7).take 1).all (f230 10) = true := by decide +kernel
lemma o230s5s3_2 : ((o230s5k3).drop 8).all (f230 10) = true := by decide +kernel
lemma o230s5s3 : (o230s5k3).all (f230 10) = true :=
  all_first o230s5k3 (f230 10) 7 o230s5s3_0 (all_next o230s5k3 (f230 10) 7 1 o230s5s3_1 o230s5s3_2)
lemma o230s5_3 : (((o230k5).drop 4).take 1).all (f230 11) = true :=
  expand_refute false 64356335355 2041157819 62315177536 m230 g230 8 (((o230k5).drop 4).take 1) (by decide +kernel) o230s5s3
lemma o230s5_4 : (((o230k5).drop 5).take 1).all (f230 11) = true := by decide +kernel
lemma o230s5_5 : (((o230k5).drop 6).take 3).all (f230 11) = true := by decide +kernel
lemma o230s5_6 : (((o230k5).drop 9).take 2).all (f230 11) = true := by decide +kernel
lemma o230s5_7 : (((o230k5).drop 11).take 2).all (f230 11) = true := by decide +kernel
lemma o230s5_8 : (((o230k5).drop 13).take 2).all (f230 11) = true := by decide +kernel
lemma o230s5_9 : (((o230k5).drop 15).take 12).all (f230 11) = true := by decide +kernel
lemma o230s5_10 : ((o230k5).drop 27).all (f230 11) = true := by decide +kernel
lemma o230s5 : (o230k5).all (f230 11) = true :=
  all_first o230k5 (f230 11) 1 o230s5_0 (all_next o230k5 (f230 11) 1 1 o230s5_1 (all_next o230k5 (f230 11) 2 2 o230s5_2 (all_next o230k5 (f230 11) 4 1 o230s5_3 (all_next o230k5 (f230 11) 5 1 o230s5_4 (all_next o230k5 (f230 11) 6 3 o230s5_5 (all_next o230k5 (f230 11) 9 2 o230s5_6 (all_next o230k5 (f230 11) 11 2 o230s5_7 (all_next o230k5 (f230 11) 13 2 o230s5_8 (all_next o230k5 (f230 11) 15 12 o230s5_9 o230s5_10)))))))))
lemma o230_5 : ((r230).drop 5).all (f230 12) = true :=
  expand_refute false 64356335355 2041157819 62315177536 m230 g230 9 ((r230).drop 5) (by decide +kernel) o230s5
lemma o230 : (r230).all (f230 12) = true :=
  all_first r230 (f230 12) 1 o230_0 (all_next r230 (f230 12) 1 1 o230_1 (all_next r230 (f230 12) 2 1 o230_2 (all_next r230 (f230 12) 3 1 o230_3 (all_next r230 (f230 12) 4 1 o230_4 o230_5))))
lemma s230 : SubR 64356335355 12 := pSub c230 (ball_cons s220 (ball_cons s211 (ball_cons s215 (ball_cons s223 (ball_cons s217 (ball_cons s165 (ball_cons s179 (ball_cons s184 (ball_cons s191 (ball_cons s198 (ball_cons s175 (ball_cons s182 (ball_cons s102 (ball_cons s127 (ball_cons s148 (ball_cons s169 (ball_cons s178 (ball_cons s180 (ball_cons s194 (ball_cons s207 (ball_cons s208 (ball_cons s89 (ball_cons s90 (ball_cons s91 (ball_cons s92 ball_nil))))))))))))))))))))))))) o230
lemma s231 : SubR 66537906045 12 :=
  permSubRefute1By [(31,32),(25,26),(19,20),(13,14),(7,8),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s230
def l232 : List (ℕ × ℕ) := [(1056698240,10),(33814218719,11),(51266911215,12),(55616683251,10),(68719472703,12),(33294251999,11),(1073741760,11),(49073544045,10),(57811623285,11),(67628691328,11),(66537906045,13),(64356335355,13),(68719476672,13),(801045440,10)]
def g232 : ℕ := 0x820820820820820820820
def b232 : ℕ := 0x8e08208a28e28a18e18a3
def m232 : ℕ := Nat.sub (Nat.shiftLeft 1 315) 1
def w232 : List W := mkIw 68719476735 2042206655 l232
abbrev f232 := fnN false 68719476735 2042206655 66677270080 m232 g232
abbrev r232 := rsN m232 g232 b232 13 w232
lemma c232 : chkN 68719476735 2042206655 66677270080 m232 g232 b232 13 l232 w232 = true := by decide +kernel
def o232k : List St := (r232).flatMap (kidsL false 68719476735 m232 g232 12)
def o232ek0 : List St := ((o232k).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es0_0 : ((o232ek0).take 8).all (f232 11) = true := by decide +kernel
lemma o232es0_1 : (((o232ek0).drop 8).take 1).all (f232 11) = true := by decide +kernel
lemma o232es0_2 : (((o232ek0).drop 9).take 2).all (f232 11) = true := by decide +kernel
lemma o232es0_3 : (((o232ek0).drop 11).take 4).all (f232 11) = true := by decide +kernel
lemma o232es0_4 : (((o232ek0).drop 15).take 4).all (f232 11) = true := by decide +kernel
lemma o232es0_5 : ((o232ek0).drop 19).all (f232 11) = true := by decide +kernel
lemma o232es0 : (o232ek0).all (f232 11) = true :=
  all_first o232ek0 (f232 11) 8 o232es0_0 (all_next o232ek0 (f232 11) 8 1 o232es0_1 (all_next o232ek0 (f232 11) 9 2 o232es0_2 (all_next o232ek0 (f232 11) 11 4 o232es0_3 (all_next o232ek0 (f232 11) 15 4 o232es0_4 o232es0_5))))
lemma o232e_0 : ((o232k).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 ((o232k).take 1) (by decide +kernel) o232es0
def o232ek1 : List St := (((o232k).drop 1).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es1_0 : ((o232ek1).take 7).all (f232 11) = true := by decide +kernel
lemma o232es1_1 : (((o232ek1).drop 7).take 3).all (f232 11) = true := by decide +kernel
lemma o232es1_2 : (((o232ek1).drop 10).take 3).all (f232 11) = true := by decide +kernel
lemma o232es1_3 : ((o232ek1).drop 13).all (f232 11) = true := by decide +kernel
lemma o232es1 : (o232ek1).all (f232 11) = true :=
  all_first o232ek1 (f232 11) 7 o232es1_0 (all_next o232ek1 (f232 11) 7 3 o232es1_1 (all_next o232ek1 (f232 11) 10 3 o232es1_2 o232es1_3))
lemma o232e_1 : (((o232k).drop 1).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 1).take 1) (by decide +kernel) o232es1
def o232ek2 : List St := (((o232k).drop 2).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es2_0 : ((o232ek2).take 4).all (f232 11) = true := by decide +kernel
lemma o232es2_1 : (((o232ek2).drop 4).take 5).all (f232 11) = true := by decide +kernel
lemma o232es2_2 : (((o232ek2).drop 9).take 5).all (f232 11) = true := by decide +kernel
lemma o232es2_3 : (((o232ek2).drop 14).take 4).all (f232 11) = true := by decide +kernel
lemma o232es2_4 : ((o232ek2).drop 18).all (f232 11) = true := by decide +kernel
lemma o232es2 : (o232ek2).all (f232 11) = true :=
  all_first o232ek2 (f232 11) 4 o232es2_0 (all_next o232ek2 (f232 11) 4 5 o232es2_1 (all_next o232ek2 (f232 11) 9 5 o232es2_2 (all_next o232ek2 (f232 11) 14 4 o232es2_3 o232es2_4)))
lemma o232e_2 : (((o232k).drop 2).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 2).take 1) (by decide +kernel) o232es2
def o232ek3 : List St := (((o232k).drop 3).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es3_0 : ((o232ek3).take 6).all (f232 11) = true := by decide +kernel
lemma o232es3_1 : (((o232ek3).drop 6).take 3).all (f232 11) = true := by decide +kernel
lemma o232es3_2 : (((o232ek3).drop 9).take 3).all (f232 11) = true := by decide +kernel
lemma o232es3_3 : (((o232ek3).drop 12).take 3).all (f232 11) = true := by decide +kernel
lemma o232es3_4 : ((o232ek3).drop 15).all (f232 11) = true := by decide +kernel
lemma o232es3 : (o232ek3).all (f232 11) = true :=
  all_first o232ek3 (f232 11) 6 o232es3_0 (all_next o232ek3 (f232 11) 6 3 o232es3_1 (all_next o232ek3 (f232 11) 9 3 o232es3_2 (all_next o232ek3 (f232 11) 12 3 o232es3_3 o232es3_4)))
lemma o232e_3 : (((o232k).drop 3).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 3).take 1) (by decide +kernel) o232es3
def o232ek4 : List St := (((o232k).drop 4).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es4_0 : ((o232ek4).take 8).all (f232 11) = true := by decide +kernel
lemma o232es4_1 : (((o232ek4).drop 8).take 3).all (f232 11) = true := by decide +kernel
lemma o232es4_2 : ((o232ek4).drop 11).all (f232 11) = true := by decide +kernel
lemma o232es4 : (o232ek4).all (f232 11) = true :=
  all_first o232ek4 (f232 11) 8 o232es4_0 (all_next o232ek4 (f232 11) 8 3 o232es4_1 o232es4_2)
lemma o232e_4 : (((o232k).drop 4).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 4).take 1) (by decide +kernel) o232es4
def o232ek5 : List St := (((o232k).drop 5).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es5_0 : ((o232ek5).take 4).all (f232 11) = true := by decide +kernel
lemma o232es5_1 : (((o232ek5).drop 4).take 4).all (f232 11) = true := by decide +kernel
lemma o232es5_2 : (((o232ek5).drop 8).take 2).all (f232 11) = true := by decide +kernel
lemma o232es5_3 : (((o232ek5).drop 10).take 2).all (f232 11) = true := by decide +kernel
lemma o232es5_4 : (((o232ek5).drop 12).take 1).all (f232 11) = true := by decide +kernel
lemma o232es5_5 : (((o232ek5).drop 13).take 5).all (f232 11) = true := by decide +kernel
lemma o232es5_6 : (((o232ek5).drop 18).take 3).all (f232 11) = true := by decide +kernel
lemma o232es5_7 : ((o232ek5).drop 21).all (f232 11) = true := by decide +kernel
lemma o232es5 : (o232ek5).all (f232 11) = true :=
  all_first o232ek5 (f232 11) 4 o232es5_0 (all_next o232ek5 (f232 11) 4 4 o232es5_1 (all_next o232ek5 (f232 11) 8 2 o232es5_2 (all_next o232ek5 (f232 11) 10 2 o232es5_3 (all_next o232ek5 (f232 11) 12 1 o232es5_4 (all_next o232ek5 (f232 11) 13 5 o232es5_5 (all_next o232ek5 (f232 11) 18 3 o232es5_6 o232es5_7))))))
lemma o232e_5 : (((o232k).drop 5).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 5).take 1) (by decide +kernel) o232es5
def o232ek6 : List St := (((o232k).drop 6).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es6_0 : ((o232ek6).take 4).all (f232 11) = true := by decide +kernel
lemma o232es6_1 : (((o232ek6).drop 4).take 4).all (f232 11) = true := by decide +kernel
lemma o232es6_2 : (((o232ek6).drop 8).take 2).all (f232 11) = true := by decide +kernel
lemma o232es6_3 : (((o232ek6).drop 10).take 2).all (f232 11) = true := by decide +kernel
lemma o232es6_4 : (((o232ek6).drop 12).take 1).all (f232 11) = true := by decide +kernel
lemma o232es6_5 : (((o232ek6).drop 13).take 3).all (f232 11) = true := by decide +kernel
lemma o232es6_6 : ((o232ek6).drop 16).all (f232 11) = true := by decide +kernel
lemma o232es6 : (o232ek6).all (f232 11) = true :=
  all_first o232ek6 (f232 11) 4 o232es6_0 (all_next o232ek6 (f232 11) 4 4 o232es6_1 (all_next o232ek6 (f232 11) 8 2 o232es6_2 (all_next o232ek6 (f232 11) 10 2 o232es6_3 (all_next o232ek6 (f232 11) 12 1 o232es6_4 (all_next o232ek6 (f232 11) 13 3 o232es6_5 o232es6_6)))))
lemma o232e_6 : (((o232k).drop 6).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 6).take 1) (by decide +kernel) o232es6
def o232ek7 : List St := (((o232k).drop 7).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es7_0 : ((o232ek7).take 1).all (f232 11) = true := by decide +kernel
lemma o232es7_1 : (((o232ek7).drop 1).take 5).all (f232 11) = true := by decide +kernel
lemma o232es7_2 : (((o232ek7).drop 6).take 4).all (f232 11) = true := by decide +kernel
lemma o232es7_3 : (((o232ek7).drop 10).take 1).all (f232 11) = true := by decide +kernel
lemma o232es7_4 : (((o232ek7).drop 11).take 2).all (f232 11) = true := by decide +kernel
lemma o232es7_5 : (((o232ek7).drop 13).take 6).all (f232 11) = true := by decide +kernel
lemma o232es7_6 : ((o232ek7).drop 19).all (f232 11) = true := by decide +kernel
lemma o232es7 : (o232ek7).all (f232 11) = true :=
  all_first o232ek7 (f232 11) 1 o232es7_0 (all_next o232ek7 (f232 11) 1 5 o232es7_1 (all_next o232ek7 (f232 11) 6 4 o232es7_2 (all_next o232ek7 (f232 11) 10 1 o232es7_3 (all_next o232ek7 (f232 11) 11 2 o232es7_4 (all_next o232ek7 (f232 11) 13 6 o232es7_5 o232es7_6)))))
lemma o232e_7 : (((o232k).drop 7).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 7).take 1) (by decide +kernel) o232es7
lemma o232e_8 : (((o232k).drop 8).take 1).all (f232 12) = true := by decide +kernel
def o232ek9 : List St := (((o232k).drop 9).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es9_0 : ((o232ek9).take 11).all (f232 11) = true := by decide +kernel
lemma o232es9_1 : ((o232ek9).drop 11).all (f232 11) = true := by decide +kernel
lemma o232es9 : (o232ek9).all (f232 11) = true :=
  all_first o232ek9 (f232 11) 11 o232es9_0 o232es9_1
lemma o232e_9 : (((o232k).drop 9).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 9).take 1) (by decide +kernel) o232es9
lemma o232e_10 : (((o232k).drop 10).take 1).all (f232 12) = true := by decide +kernel
lemma o232e_11 : (((o232k).drop 11).take 1).all (f232 12) = true := by decide +kernel
def o232ek12 : List St := (((o232k).drop 12).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es12_0 : ((o232ek12).take 4).all (f232 11) = true := by decide +kernel
lemma o232es12_1 : (((o232ek12).drop 4).take 4).all (f232 11) = true := by decide +kernel
lemma o232es12_2 : ((o232ek12).drop 8).all (f232 11) = true := by decide +kernel
lemma o232es12 : (o232ek12).all (f232 11) = true :=
  all_first o232ek12 (f232 11) 4 o232es12_0 (all_next o232ek12 (f232 11) 4 4 o232es12_1 o232es12_2)
lemma o232e_12 : (((o232k).drop 12).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 12).take 1) (by decide +kernel) o232es12
def o232ek13 : List St := (((o232k).drop 13).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es13_0 : ((o232ek13).take 6).all (f232 11) = true := by decide +kernel
lemma o232es13_1 : ((o232ek13).drop 6).all (f232 11) = true := by decide +kernel
lemma o232es13 : (o232ek13).all (f232 11) = true :=
  all_first o232ek13 (f232 11) 6 o232es13_0 o232es13_1
lemma o232e_13 : (((o232k).drop 13).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 13).take 1) (by decide +kernel) o232es13
def o232ek14 : List St := (((o232k).drop 14).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es14_0 : ((o232ek14).take 4).all (f232 11) = true := by decide +kernel
lemma o232es14_1 : (((o232ek14).drop 4).take 4).all (f232 11) = true := by decide +kernel
lemma o232es14_2 : ((o232ek14).drop 8).all (f232 11) = true := by decide +kernel
lemma o232es14 : (o232ek14).all (f232 11) = true :=
  all_first o232ek14 (f232 11) 4 o232es14_0 (all_next o232ek14 (f232 11) 4 4 o232es14_1 o232es14_2)
lemma o232e_14 : (((o232k).drop 14).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 14).take 1) (by decide +kernel) o232es14
def o232ek15 : List St := (((o232k).drop 15).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es15_0 : ((o232ek15).take 4).all (f232 11) = true := by decide +kernel
lemma o232es15_1 : (((o232ek15).drop 4).take 4).all (f232 11) = true := by decide +kernel
lemma o232es15_2 : (((o232ek15).drop 8).take 2).all (f232 11) = true := by decide +kernel
lemma o232es15_3 : ((o232ek15).drop 10).all (f232 11) = true := by decide +kernel
lemma o232es15 : (o232ek15).all (f232 11) = true :=
  all_first o232ek15 (f232 11) 4 o232es15_0 (all_next o232ek15 (f232 11) 4 4 o232es15_1 (all_next o232ek15 (f232 11) 8 2 o232es15_2 o232es15_3))
lemma o232e_15 : (((o232k).drop 15).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 15).take 1) (by decide +kernel) o232es15
def o232ek16 : List St := (((o232k).drop 16).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es16_0 : ((o232ek16).take 11).all (f232 11) = true := by decide +kernel
lemma o232es16_1 : ((o232ek16).drop 11).all (f232 11) = true := by decide +kernel
lemma o232es16 : (o232ek16).all (f232 11) = true :=
  all_first o232ek16 (f232 11) 11 o232es16_0 o232es16_1
lemma o232e_16 : (((o232k).drop 16).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 16).take 1) (by decide +kernel) o232es16
lemma o232e_17 : (((o232k).drop 17).take 1).all (f232 12) = true := by decide +kernel
def o232ek18 : List St := (((o232k).drop 18).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
def o232es18k0 : List St := ((o232ek18).take 1).flatMap (kidsL false 68719476735 m232 g232 10)
lemma o232es18s0_0 : ((o232es18k0).take 19).all (f232 10) = true := by decide +kernel
lemma o232es18s0_1 : ((o232es18k0).drop 19).all (f232 10) = true := by decide +kernel
lemma o232es18s0 : (o232es18k0).all (f232 10) = true :=
  all_first o232es18k0 (f232 10) 19 o232es18s0_0 o232es18s0_1
lemma o232es18_0 : ((o232ek18).take 1).all (f232 11) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 8 ((o232ek18).take 1) (by decide +kernel) o232es18s0
lemma o232es18_1 : (((o232ek18).drop 1).take 6).all (f232 11) = true := by decide +kernel
lemma o232es18_2 : (((o232ek18).drop 7).take 2).all (f232 11) = true := by decide +kernel
lemma o232es18_3 : (((o232ek18).drop 9).take 1).all (f232 11) = true := by decide +kernel
lemma o232es18_4 : (((o232ek18).drop 10).take 2).all (f232 11) = true := by decide +kernel
lemma o232es18_5 : (((o232ek18).drop 12).take 3).all (f232 11) = true := by decide +kernel
lemma o232es18_6 : (((o232ek18).drop 15).take 4).all (f232 11) = true := by decide +kernel
lemma o232es18_7 : ((o232ek18).drop 19).all (f232 11) = true := by decide +kernel
lemma o232es18 : (o232ek18).all (f232 11) = true :=
  all_first o232ek18 (f232 11) 1 o232es18_0 (all_next o232ek18 (f232 11) 1 6 o232es18_1 (all_next o232ek18 (f232 11) 7 2 o232es18_2 (all_next o232ek18 (f232 11) 9 1 o232es18_3 (all_next o232ek18 (f232 11) 10 2 o232es18_4 (all_next o232ek18 (f232 11) 12 3 o232es18_5 (all_next o232ek18 (f232 11) 15 4 o232es18_6 o232es18_7))))))
lemma o232e_18 : (((o232k).drop 18).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 18).take 1) (by decide +kernel) o232es18
def o232ek19 : List St := (((o232k).drop 19).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es19_0 : ((o232ek19).take 1).all (f232 11) = true := by decide +kernel
lemma o232es19_1 : (((o232ek19).drop 1).take 6).all (f232 11) = true := by decide +kernel
lemma o232es19_2 : (((o232ek19).drop 7).take 2).all (f232 11) = true := by decide +kernel
lemma o232es19_3 : (((o232ek19).drop 9).take 1).all (f232 11) = true := by decide +kernel
lemma o232es19_4 : (((o232ek19).drop 10).take 2).all (f232 11) = true := by decide +kernel
lemma o232es19_5 : (((o232ek19).drop 12).take 3).all (f232 11) = true := by decide +kernel
lemma o232es19_6 : (((o232ek19).drop 15).take 5).all (f232 11) = true := by decide +kernel
lemma o232es19_7 : ((o232ek19).drop 20).all (f232 11) = true := by decide +kernel
lemma o232es19 : (o232ek19).all (f232 11) = true :=
  all_first o232ek19 (f232 11) 1 o232es19_0 (all_next o232ek19 (f232 11) 1 6 o232es19_1 (all_next o232ek19 (f232 11) 7 2 o232es19_2 (all_next o232ek19 (f232 11) 9 1 o232es19_3 (all_next o232ek19 (f232 11) 10 2 o232es19_4 (all_next o232ek19 (f232 11) 12 3 o232es19_5 (all_next o232ek19 (f232 11) 15 5 o232es19_6 o232es19_7))))))
lemma o232e_19 : (((o232k).drop 19).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 19).take 1) (by decide +kernel) o232es19
lemma o232e_20 : (((o232k).drop 20).take 1).all (f232 12) = true := by decide +kernel
def o232ek21 : List St := (((o232k).drop 21).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es21_0 : ((o232ek21).take 9).all (f232 11) = true := by decide +kernel
lemma o232es21_1 : ((o232ek21).drop 9).all (f232 11) = true := by decide +kernel
lemma o232es21 : (o232ek21).all (f232 11) = true :=
  all_first o232ek21 (f232 11) 9 o232es21_0 o232es21_1
lemma o232e_21 : (((o232k).drop 21).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 21).take 1) (by decide +kernel) o232es21
lemma o232e_22 : (((o232k).drop 22).take 2).all (f232 12) = true := by decide +kernel
lemma o232e_23 : (((o232k).drop 24).take 1).all (f232 12) = true := by decide +kernel
def o232ek24 : List St := (((o232k).drop 25).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es24_0 : ((o232ek24).take 6).all (f232 11) = true := by decide +kernel
lemma o232es24_1 : ((o232ek24).drop 6).all (f232 11) = true := by decide +kernel
lemma o232es24 : (o232ek24).all (f232 11) = true :=
  all_first o232ek24 (f232 11) 6 o232es24_0 o232es24_1
lemma o232e_24 : (((o232k).drop 25).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 25).take 1) (by decide +kernel) o232es24
def o232ek25 : List St := (((o232k).drop 26).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es25_0 : ((o232ek25).take 5).all (f232 11) = true := by decide +kernel
lemma o232es25_1 : (((o232ek25).drop 5).take 1).all (f232 11) = true := by decide +kernel
lemma o232es25_2 : (((o232ek25).drop 6).take 5).all (f232 11) = true := by decide +kernel
lemma o232es25_3 : ((o232ek25).drop 11).all (f232 11) = true := by decide +kernel
lemma o232es25 : (o232ek25).all (f232 11) = true :=
  all_first o232ek25 (f232 11) 5 o232es25_0 (all_next o232ek25 (f232 11) 5 1 o232es25_1 (all_next o232ek25 (f232 11) 6 5 o232es25_2 o232es25_3))
lemma o232e_25 : (((o232k).drop 26).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 26).take 1) (by decide +kernel) o232es25
def o232ek26 : List St := (((o232k).drop 27).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es26_0 : ((o232ek26).take 11).all (f232 11) = true := by decide +kernel
lemma o232es26_1 : ((o232ek26).drop 11).all (f232 11) = true := by decide +kernel
lemma o232es26 : (o232ek26).all (f232 11) = true :=
  all_first o232ek26 (f232 11) 11 o232es26_0 o232es26_1
lemma o232e_26 : (((o232k).drop 27).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 27).take 1) (by decide +kernel) o232es26
def o232ek27 : List St := (((o232k).drop 28).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es27_0 : ((o232ek27).take 1).all (f232 11) = true := by decide +kernel
lemma o232es27_1 : (((o232ek27).drop 1).take 2).all (f232 11) = true := by decide +kernel
lemma o232es27_2 : (((o232ek27).drop 3).take 4).all (f232 11) = true := by decide +kernel
lemma o232es27_3 : ((o232ek27).drop 7).all (f232 11) = true := by decide +kernel
lemma o232es27 : (o232ek27).all (f232 11) = true :=
  all_first o232ek27 (f232 11) 1 o232es27_0 (all_next o232ek27 (f232 11) 1 2 o232es27_1 (all_next o232ek27 (f232 11) 3 4 o232es27_2 o232es27_3))
lemma o232e_27 : (((o232k).drop 28).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 28).take 1) (by decide +kernel) o232es27
lemma o232e_28 : (((o232k).drop 29).take 1).all (f232 12) = true := by decide +kernel
def o232ek29 : List St := (((o232k).drop 30).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es29_0 : ((o232ek29).take 4).all (f232 11) = true := by decide +kernel
lemma o232es29_1 : (((o232ek29).drop 4).take 6).all (f232 11) = true := by decide +kernel
lemma o232es29_2 : (((o232ek29).drop 10).take 2).all (f232 11) = true := by decide +kernel
lemma o232es29_3 : ((o232ek29).drop 12).all (f232 11) = true := by decide +kernel
lemma o232es29 : (o232ek29).all (f232 11) = true :=
  all_first o232ek29 (f232 11) 4 o232es29_0 (all_next o232ek29 (f232 11) 4 6 o232es29_1 (all_next o232ek29 (f232 11) 10 2 o232es29_2 o232es29_3))
lemma o232e_29 : (((o232k).drop 30).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 30).take 1) (by decide +kernel) o232es29
def o232ek30 : List St := (((o232k).drop 31).take 1).flatMap (kidsL false 68719476735 m232 g232 11)
lemma o232es30_0 : ((o232ek30).take 16).all (f232 11) = true := by decide +kernel
lemma o232es30_1 : ((o232ek30).drop 16).all (f232 11) = true := by decide +kernel
lemma o232es30 : (o232ek30).all (f232 11) = true :=
  all_first o232ek30 (f232 11) 16 o232es30_0 o232es30_1
lemma o232e_30 : (((o232k).drop 31).take 1).all (f232 12) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 9 (((o232k).drop 31).take 1) (by decide +kernel) o232es30
lemma o232e_31 : ((o232k).drop 32).all (f232 12) = true := by decide +kernel
lemma o232e : (o232k).all (f232 12) = true :=
  all_first o232k (f232 12) 1 o232e_0 (all_next o232k (f232 12) 1 1 o232e_1 (all_next o232k (f232 12) 2 1 o232e_2 (all_next o232k (f232 12) 3 1 o232e_3 (all_next o232k (f232 12) 4 1 o232e_4 (all_next o232k (f232 12) 5 1 o232e_5 (all_next o232k (f232 12) 6 1 o232e_6 (all_next o232k (f232 12) 7 1 o232e_7 (all_next o232k (f232 12) 8 1 o232e_8 (all_next o232k (f232 12) 9 1 o232e_9 (all_next o232k (f232 12) 10 1 o232e_10 (all_next o232k (f232 12) 11 1 o232e_11 (all_next o232k (f232 12) 12 1 o232e_12 (all_next o232k (f232 12) 13 1 o232e_13 (all_next o232k (f232 12) 14 1 o232e_14 (all_next o232k (f232 12) 15 1 o232e_15 (all_next o232k (f232 12) 16 1 o232e_16 (all_next o232k (f232 12) 17 1 o232e_17 (all_next o232k (f232 12) 18 1 o232e_18 (all_next o232k (f232 12) 19 1 o232e_19 (all_next o232k (f232 12) 20 1 o232e_20 (all_next o232k (f232 12) 21 1 o232e_21 (all_next o232k (f232 12) 22 2 o232e_22 (all_next o232k (f232 12) 24 1 o232e_23 (all_next o232k (f232 12) 25 1 o232e_24 (all_next o232k (f232 12) 26 1 o232e_25 (all_next o232k (f232 12) 27 1 o232e_26 (all_next o232k (f232 12) 28 1 o232e_27 (all_next o232k (f232 12) 29 1 o232e_28 (all_next o232k (f232 12) 30 1 o232e_29 (all_next o232k (f232 12) 31 1 o232e_30 o232e_31))))))))))))))))))))))))))))))
lemma o232 : (r232).all (f232 13) = true :=
  expand_refute false 68719476735 2042206655 66677270080 m232 g232 10 (r232) (by decide +kernel) o232e
lemma main_refute : SubR CELL_FULL 13 := pSub c232 (ball_cons s167 (ball_cons s213 (ball_cons s229 (ball_cons s184 (ball_cons s227 (ball_cons s210 (ball_cons s209 (ball_cons s183 (ball_cons s226 (ball_cons s222 (ball_cons s231 (ball_cons s230 (ball_cons s228 (ball_cons s164 ball_nil)))))))))))))) o232
end Checks
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13) (hNot : PEqualNP.NotBracket.notCount C ≤ 1)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (2042206655 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avMOf INP_ALL CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have counted : notCountG C.gates ≤ 1 := (notCountG_eq_notCount C).le.trans hNot
  have hb := buildT_mono_k (buildT_mono_t (to_buildM1 hCELL C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avMOf INP_ALL CELL_FULL) hX_wlen hX_len hinv C.output hfin) counted) (show C.gates.length ≤ 13 from hs)
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end PEqualNP.Outside.V_meta_124876__k14_aux

namespace PEqualNP.Outside.V_meta_124876__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨.or, [1, 2]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [13, 0]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.or, [15, 8]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.and, [17, 12]⟩,
    ⟨.or, [18, 4]⟩,
    ⟨.or, [19, 6]⟩,
    ⟨.or, [20, 10]⟩,
    ⟨.and, [21, 16]⟩,
    ⟨.or, [20, 14]⟩,
    ⟨.not, [22]⟩,
    ⟨.and, [23, 24]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end PEqualNP.Outside.V_meta_124876__k14.Wit

open PEqualNP.Outside.V_meta_124876__k14.Wit in
theorem PEqualNP.Outside.V_meta_124876__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2042206655 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 2042206655 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hNot hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_124876__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hNot hr
