import PEqualNP.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Union
import Mathlib.Combinatorics.Hall.Finite

namespace PEqualNP.Outside.L_pcx_656_aux
-- The connected single-port word-price formula and its restriction to a root component follow King-ty, L-pcx-649.
-- Single-port costs and signed traces use King-ty, L-pcx-633 (PR 66323), L-pcx-644 (PR 66480), and L-pcx-646.
-- Port trace invariance and the monotone height path are from King-ty, L-pcx-633, PR 66323.
-- The directed distance and signed word construction is due to flixen5, L-lib-2344, PR 66044.

namespace King633
def initD (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u v : Fin n) : ℕ :=
  if u = v then 0 else if G.Adj u v then
    (if ((f u).val + 1) % 3 = (f v).val then 0 else 1) else n + 1

def fwStep {n : ℕ} (D : Fin n → Fin n → ℕ) (j : Fin n) : Fin n → Fin n → ℕ :=
  fun u v => min (D u v) (D u j + D j v)

def distD (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) : Fin n → Fin n → ℕ :=
  (List.finRange n).foldl fwStep (initD n G f)

def colF {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) (a : ℤ) : Fin 3 :=
  Fin.ofNat 3 (((((f v).val : ℤ) + 2 * a) % 3).toNat)

def offsetL (r : ℕ) (w : List (Fin r × Bool)) (t : ℕ) (v : Fin r) : ℤ :=
  ((w.take t).map (fun e => if e.1 = v then (if e.2 then (1 : ℤ) else -1) else 0)).sum

def projPort {n k : ℕ} (port : Fin (k + 1) → Fin n) (e : Fin n × Bool) :
    Option (Fin (k + 1) × Bool) :=
  ((List.finRange (k + 1)).find? (fun i => port i == e.1)).map (fun i => (i, e.2))

theorem ite_congr_inst {α : Sort*} {p : Prop} (d₁ d₂ : Decidable p) (a b : α) :
    @ite α p d₁ a b = @ite α p d₂ a b := by
  by_cases h : p <;> simp [h]

theorem colF_zero {n : ℕ} (f : Fin n → Fin 3) (v : Fin n) : colF f v 0 = f v := by
  ext
  simp only [colF, Fin.val_ofNat]
  have hv := (f v).isLt
  omega

theorem colF_eq_iff {n : ℕ} (f : Fin n → Fin 3) (u v : Fin n) (a b : ℤ) :
    colF f u a = colF f v b ↔
      (((f u).val : ℤ) + 2 * a) % 3 = (((f v).val : ℤ) + 2 * b) % 3 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    simp only [colF, Fin.val_ofNat] at hv
    omega
  · intro h
    ext
    simp only [colF, Fin.val_ofNat, h]

theorem colF_ne_of_diff {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hf : ∀ v z, G.Adj v z → f v ≠ f z)
    {u v : Fin n} (hadj : G.Adj u v) {x y : ℤ}
    (h1 : y - x ≤ (initD n G f u v : ℤ)) (h2 : x - y ≤ (initD n G f v u : ℤ)) :
    colF f u x ≠ colF f v y := by
  have huv : u ≠ v := G.ne_of_adj hadj
  have hvu : v ≠ u := huv.symm
  have hadj' : G.Adj v u := hadj.symm
  have hfu := (f u).isLt
  have hfv := (f v).isLt
  have hfne : (f u).val ≠ (f v).val := fun h => hf u v hadj (Fin.ext h)
  simp only [initD, huv, hvu, hadj, hadj', ↓reduceIte] at h1 h2
  intro heq
  rw [colF_eq_iff] at heq
  have hu3 : (f u).val = 0 ∨ (f u).val = 1 ∨ (f u).val = 2 := by omega
  have hv3 : (f v).val = 0 ∨ (f v).val = 1 ∨ (f v).val = 2 := by omega
  rcases hu3 with hu | hu | hu <;> rcases hv3 with hv | hv | hv <;>
    simp only [hu, hv, Nat.reduceAdd, Nat.reduceMod, Nat.reduceEqDiff, ↓reduceIte,
      Nat.cast_zero, Nat.cast_one] at hfne h1 h2 heq <;> omega

theorem diff_step_of_colF_ne {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hf : ∀ v z, G.Adj v z → f v ≠ f z)
    {u v : Fin n} (hadj : G.Adj u v) {x y x' y' : ℤ}
    (h1 : y - x ≤ (initD n G f u v : ℤ)) (h2 : x - y ≤ (initD n G f v u : ℤ))
    (hs1 : y' - x' ≤ y - x + 1) (hs2 : y - x ≤ y' - x' + 1)
    (hne : colF f u x' ≠ colF f v y') :
    y' - x' ≤ (initD n G f u v : ℤ) ∧ x' - y' ≤ (initD n G f v u : ℤ) := by
  have huv : u ≠ v := G.ne_of_adj hadj
  have hvu : v ≠ u := huv.symm
  have hadj' : G.Adj v u := hadj.symm
  have hfu := (f u).isLt
  have hfv := (f v).isLt
  have hfne : (f u).val ≠ (f v).val := fun h => hf u v hadj (Fin.ext h)
  rw [ne_eq, colF_eq_iff] at hne
  simp only [initD, huv, hvu, hadj, hadj', ↓reduceIte] at h1 h2 ⊢
  split_ifs at h1 h2 ⊢ <;> omega

theorem fwFold_le {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ) (u v : Fin n) :
    (L.foldl fwStep D) u v ≤ D u v := by
  induction L generalizing D with
  | nil => exact le_rfl
  | cons j rest ih =>
    simp only [List.foldl_cons]
    exact le_trans (ih (fwStep D j)) (Nat.min_le_left _ _)

theorem distD_le_init {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u v : Fin n) : distD n G f u v ≤ initD n G f u v :=
  fwFold_le _ _ _ _

theorem distD_self {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u : Fin n) : distD n G f u u = 0 := by
  have h := distD_le_init G f u u
  simp only [initD, ↓reduceIte] at h
  omega

theorem fwStep_preserves_tri {n : ℕ} {D : Fin n → Fin n → ℕ}
    (hdiag : ∀ u, D u u = 0) (j : Fin n) :
    (∀ u, fwStep D j u u = 0) ∧
    (∀ a b, fwStep D j a b ≤ fwStep D j a j + fwStep D j j b) ∧
    (∀ i, (∀ a b, D a b ≤ D a i + D i b) → ∀ a b, fwStep D j a b ≤ fwStep D j a i + fwStep D j i b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u
    have h := hdiag u
    dsimp only [fwStep]
    omega
  · intro a b
    have hjj := hdiag j
    dsimp only [fwStep]
    omega
  · intro i hi a b
    have h1 := hi a b
    have h2 := hi a j
    have h3 := hi j b
    dsimp only [fwStep]
    omega

theorem fwFold_tri {n : ℕ} (L : List (Fin n)) (D : Fin n → Fin n → ℕ)
    (S : List (Fin n)) (hdiag : ∀ u, D u u = 0)
    (hS : ∀ i ∈ S, ∀ a b, D a b ≤ D a i + D i b) :
    ∀ i ∈ S ++ L, ∀ a b, (L.foldl fwStep D) a b ≤ (L.foldl fwStep D) a i + (L.foldl fwStep D) i b := by
  induction L generalizing D S with
  | nil => simpa using hS
  | cons j rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hdiag', hj, hpres⟩ := fwStep_preserves_tri hdiag j
    have hS' : ∀ i ∈ S ++ [j], ∀ a b, fwStep D j a b ≤ fwStep D j a i + fwStep D j i b := by
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hpres i (hS i hi)
      · exact hj
    intro i hi a b
    have hi' : i ∈ (S ++ [j]) ++ rest := by
      simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hi ⊢
      tauto
    exact ih (fwStep D j) (S ++ [j]) hdiag' hS' i hi' a b

theorem distD_tri {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Fin 3) (u z v : Fin n) :
    distD n G f u v ≤ distD n G f u z + distD n G f z v := by
  have hdiag : ∀ a, initD n G f a a = 0 := fun a => by simp [initD]
  exact fwFold_tri (List.finRange n) (initD n G f) [] hdiag (by simp) z
    (by simp [List.mem_finRange]) u v

theorem walk_diff_le {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {a b : Fin n} (p : G.Walk a b) : x b - x a ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w hadj rest ih =>
    have h1 := hx u v hadj
    have huv : u ≠ v := G.ne_of_adj hadj
    have hinit : initD n G f u v ≤ 1 := by
      simp only [initD, huv, hadj, ↓reduceIte]
      split_ifs <;> omega
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem diff_le_init_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hconn : G.Connected) {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    (a b : Fin n) : x b - x a ≤ (initD n G f a b : ℤ) := by
  by_cases hab : a = b
  · subst hab; simp [initD]
  · by_cases hadj : G.Adj a b
    · exact hx a b hadj
    · simp only [initD, hab, hadj, ↓reduceIte]
      obtain ⟨p⟩ := hconn a b
      let q := p.toPath
      have hlen : q.1.length < n := by
        have hnd : q.1.support.Nodup := q.2.support_nodup
        have hle := hnd.length_le_card
        rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hle
        omega
      have hwd := walk_diff_le hx q.1
      omega

theorem diff_le_dist_of_adj {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} (hconn : G.Connected) {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    (a b : Fin n) : x b - x a ≤ (distD n G f a b : ℤ) := by
  have hfold : ∀ (L : List (Fin n)) (D : Fin n → Fin n → ℕ),
      (∀ u v, x v - x u ≤ (D u v : ℤ)) →
      ∀ u v, x v - x u ≤ ((L.foldl fwStep D) u v : ℤ) := by
    intro L
    induction L with
    | nil => intro D hD; exact hD
    | cons j rest ih =>
      intro D hD
      simp only [List.foldl_cons]
      apply ih
      intro u v
      have h1 := hD u v
      have h2 := hD u j
      have h3 := hD j v
      dsimp only [fwStep]
      have hmin : (min (D u v) (D u j + D j v) : ℤ) = min (D u v : ℤ) ((D u j : ℤ) + (D j v : ℤ)) := by
        omega
      omega
  exact hfold (List.finRange n) (initD n G f) (diff_le_init_of_adj hconn hx) a b

theorem offsetL_zero (r : ℕ) (w : List (Fin r × Bool)) (v : Fin r) :
    offsetL r w 0 v = 0 := by
  simp [offsetL]

theorem offsetL_succ {r : ℕ} (w : List (Fin r × Bool)) {t : ℕ} (ht : t < w.length) (v : Fin r) :
    offsetL r w (t + 1) v =
      offsetL r w t v + if (w[t]).1 = v then (if (w[t]).2 then (1 : ℤ) else -1) else 0 := by
  unfold offsetL
  rw [List.take_succ_eq_append_getElem ht, List.map_append, List.sum_append]
  simp

theorem offsetL_append_left {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) {t : ℕ}
    (ht : t ≤ u₁.length) (v : Fin r) :
    offsetL r (u₁ ++ u₂) t v = offsetL r u₁ t v := by
  unfold offsetL
  rw [List.take_append_of_le_length ht]

theorem offsetL_append_right {r : ℕ} (u₁ u₂ : List (Fin r × Bool)) (t : ℕ) (v : Fin r) :
    offsetL r (u₁ ++ u₂) (u₁.length + t) v = offsetL r u₁ u₁.length v + offsetL r u₂ t v := by
  unfold offsetL
  rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.map_append, List.sum_append]
  simp

theorem offsetL_sub {r : ℕ} (u : List (Fin r × Bool)) {s₁ s₂ : ℕ} (h12 : s₁ ≤ s₂) (v : Fin r) :
    offsetL r u s₂ v - offsetL r u s₁ v =
      offsetL r ((u.drop s₁).take (s₂ - s₁)) ((u.drop s₁).take (s₂ - s₁)).length v := by
  have htake : u.take s₂ = u.take s₁ ++ (u.drop s₁).take (s₂ - s₁) := by
    have := List.take_add (l := u) (i := s₁) (j := s₂ - s₁)
    rw [Nat.add_sub_of_le h12] at this
    exact this
  unfold offsetL
  rw [htake, List.map_append, List.sum_append, List.take_length]
  omega

theorem offsetL_ivt {r : ℕ} (u : List (Fin r × Bool)) (v : Fin r) :
    ∀ t ≤ u.length, ∀ j : ℤ, min 0 (offsetL r u t v) ≤ j → j ≤ max 0 (offsetL r u t v) →
      ∃ s ≤ t, offsetL r u s v = j := by
  intro t ht
  induction t with
  | zero =>
    intro j hj1 hj2
    rw [offsetL_zero] at hj1 hj2
    exact ⟨0, le_rfl, by rw [offsetL_zero]; omega⟩
  | succ t ih =>
    intro j hj1 hj2
    have hstep := offsetL_succ u (by omega : t < u.length) v
    by_cases hj : j = offsetL r u (t + 1) v
    · exact ⟨t + 1, le_rfl, hj.symm⟩
    · have h1 : min 0 (offsetL r u t v) ≤ j := by split_ifs at hstep <;> omega
      have h2 : j ≤ max 0 (offsetL r u t v) := by split_ifs at hstep <;> omega
      obtain ⟨s, hs, hval⟩ := ih (by omega) j h1 h2
      exact ⟨s, by omega, hval⟩

theorem projPort_port {n k : ℕ} {port : Fin (k + 1) → Fin n}
    (hinj : Function.Injective port) (i : Fin (k + 1)) (b : Bool) :
    projPort port (port i, b) = some (i, b) := by
  unfold projPort
  have hfind : (List.finRange (k + 1)).find? (fun j => port j == port i) = some i := by
    rw [List.find?_eq_some_iff_append]
    have hmem : i ∈ List.finRange (k + 1) := List.mem_finRange i
    obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
    refine ⟨by simp, l₁, l₂, heq, ?_⟩
    intro j hj
    have hnd : (List.finRange (k + 1)).Nodup := List.nodup_finRange (k + 1)
    rw [heq, List.nodup_append] at hnd
    have hne : j ≠ i := fun h => hnd.2.2 j hj i (by simp) h
    simp [hinj.ne hne]
  simp [hfind]

theorem projPort_eq_some_iff {n k : ℕ} {port : Fin (k + 1) → Fin n}
    (hinj : Function.Injective port) (e : Fin n × Bool) (p : Fin (k + 1) × Bool) :
    projPort port e = some p ↔ e.1 = port p.1 ∧ e.2 = p.2 := by
  constructor
  · intro h
    unfold projPort at h
    cases hf : (List.finRange (k + 1)).find? (fun j => port j == e.1) with
    | none => simp [hf] at h
    | some j =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      have hpred := List.find?_some hf
      simp only [beq_iff_eq] at hpred
      rcases p with ⟨pi, pb⟩
      cases h
      exact ⟨hpred.symm, rfl⟩
  · rintro ⟨h1, h2⟩
    rcases e with ⟨v, b⟩
    rcases p with ⟨pi, pb⟩
    dsimp only at h1 h2
    subst h1; subst h2
    exact projPort_port hinj pi b

theorem projPort_eq_none_iff {n k : ℕ} {port : Fin (k + 1) → Fin n}
    (hinj : Function.Injective port) (e : Fin n × Bool) :
    projPort port e = none ↔ ∀ i : Fin (k + 1), port i ≠ e.1 := by
  constructor
  · intro h i hi
    have hsome : projPort port e = some (i, e.2) := by
      rw [projPort_eq_some_iff hinj]; exact ⟨hi.symm, rfl⟩
    rw [h] at hsome; cases hsome
  · intro h
    cases hp : projPort port e with
    | none => rfl
    | some p =>
      have ⟨h1, _⟩ := (projPort_eq_some_iff hinj e p).mp hp
      exact (h p.1 h1.symm).elim

theorem exists_take_filterMap {α β : Type*} (g : α → Option β) (u : List α) :
    ∃ τ : ℕ → ℕ,
      τ 0 = 0 ∧
      (∀ t < (u.filterMap g).length, τ t ≤ τ (t + 1)) ∧
      τ (u.filterMap g).length ≤ u.length ∧
      ∀ t ≤ (u.filterMap g).length, (u.take (τ t)).filterMap g = (u.filterMap g).take t := by
  induction u with
  | nil =>
    exact ⟨fun _ => 0, rfl, by simp, by simp, by simp⟩
  | cons a rest ih =>
    obtain ⟨τ, h0, hmono, hlen, htake⟩ := ih
    cases hg : g a with
    | none =>
      refine ⟨fun t => if t = 0 then 0 else τ t + 1, by simp, ?_, ?_, ?_⟩
      · intro t ht
        rw [List.filterMap_cons_none hg] at ht
        by_cases ht0 : t = 0
        · subst ht0; simp
        · simp only [ht0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          have := hmono t ht; omega
      · rw [List.filterMap_cons_none hg]
        by_cases hlen0 : (rest.filterMap g).length = 0
        · simp [hlen0]
        · simp only [hlen0, ↓reduceIte, List.length_cons]; omega
      · intro t ht
        rw [List.filterMap_cons_none hg] at ht ⊢
        by_cases ht0 : t = 0
        · subst ht0; simp
        · simp only [ht0, ↓reduceIte, List.take_succ_cons, List.filterMap_cons_none hg]
          exact htake t ht
    | some b =>
      refine ⟨fun t => match t with | 0 => 0 | t + 1 => τ t + 1, rfl, ?_, ?_, ?_⟩
      · intro t ht
        rw [List.filterMap_cons_some hg, List.length_cons] at ht
        cases t with
        | zero => simp
        | succ t =>
          dsimp only
          have := hmono t (by omega)
          omega
      · rw [List.filterMap_cons_some hg, List.length_cons, List.length_cons]
        dsimp only
        omega
      · intro t ht
        rw [List.filterMap_cons_some hg] at ht ⊢
        cases t with
        | zero => simp
        | succ t =>
          simp only [List.length_cons] at ht
          simp only [List.take_succ_cons, List.filterMap_cons_some hg]
          congr 1
          exact htake t (by omega)

theorem offsetL_filterMap_port {n k : ℕ} {port : Fin (k + 1) → Fin n}
    (hinj : Function.Injective port) (L : List (Fin n × Bool)) (i : Fin (k + 1)) :
    ((L.filterMap (projPort port)).map
      (fun e => if e.1 = i then (if e.2 then (1 : ℤ) else -1) else 0)).sum =
    (L.map (fun e => if e.1 = port i then (if e.2 then (1 : ℤ) else -1) else 0)).sum := by
  induction L with
  | nil => simp
  | cons e rest ih =>
    cases hp : projPort port e with
    | none =>
      rw [List.filterMap_cons_none hp, ih, List.map_cons, List.sum_cons]
      have hne : e.1 ≠ port i := fun h => ((projPort_eq_none_iff hinj e).mp hp i) h.symm
      simp [hne]
    | some p =>
      rw [List.filterMap_cons_some hp, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      have ⟨h1, h2⟩ := (projPort_eq_some_iff hinj e p).mp hp
      rw [h1, h2]
      have hiff : (p.1 = i) ↔ (port p.1 = port i) := ⟨fun h => by rw [h], fun h => hinj h⟩
      by_cases hpi : p.1 = i
      · simp [hpi]
      · have hpi' : port p.1 ≠ port i := fun h => hpi (hinj h)
        simp [hpi, hpi']

theorem sum_finRange_natAbs_le_length {n : ℕ} (L : List (Fin n × Bool)) :
    ((List.finRange n).map (fun v => (offsetL n L L.length v).natAbs)).sum ≤ L.length := by
  induction L with
  | nil =>
    have : ∀ v ∈ List.finRange n, (offsetL n [] 0 v).natAbs = 0 := fun v _ => by simp [offsetL]
    simp [offsetL]
  | cons e rest ih =>
    have hstep : ∀ v : Fin n,
        (offsetL n (e :: rest) (e :: rest).length v).natAbs ≤
        (offsetL n rest rest.length v).natAbs + (if e.1 = v then 1 else 0) := by
      intro v
      unfold offsetL
      simp only [List.take_length, List.map_cons, List.sum_cons]
      split_ifs <;> omega
    have hsum_le : ((List.finRange n).map (fun v => (offsetL n (e :: rest) (e :: rest).length v).natAbs)).sum ≤
        ((List.finRange n).map (fun v => (offsetL n rest rest.length v).natAbs + (if e.1 = v then 1 else 0))).sum := by
      clear ih
      induction (List.finRange n) with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.map_cons, List.sum_cons]
        have := hstep v
        omega
    have hsplit : ∀ (M : List (Fin n)) (f1 f2 : Fin n → ℕ),
        (M.map (fun v => f1 v + f2 v)).sum = (M.map f1).sum + (M.map f2).sum := by
      intro M f1 f2
      induction M with
      | nil => simp
      | cons v vs ihv => simp only [List.map_cons, List.sum_cons, ihv]; omega
    have hind : ((List.finRange n).map (fun v => if e.1 = v then (1 : ℕ) else 0)).sum = 1 := by
      have hmem : e.1 ∈ List.finRange n := List.mem_finRange e.1
      have hnd : (List.finRange n).Nodup := List.nodup_finRange n
      obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hmem
      rw [heq] at hnd ⊢
      rw [List.nodup_append] at hnd
      have h1 : ∀ v ∈ l₁, (if e.1 = v then (1 : ℕ) else 0) = 0 := fun v hv => by
        have hne : v ≠ e.1 := fun h => hnd.2.2 v hv e.1 (by simp) h
        simp [hne.symm]
      have h2 : ∀ v ∈ l₂, (if e.1 = v then (1 : ℕ) else 0) = 0 := fun v hv => by
        have hne : e.1 ≠ v := fun h => by
          have hnd2 := (List.nodup_cons.mp hnd.2.1).1
          rw [← h] at hv
          exact hnd2 hv
        simp [hne]
      have hzero : ∀ (M : List (Fin n)), (∀ v ∈ M, (if e.1 = v then (1 : ℕ) else 0) = 0) →
          (M.map (fun v => if e.1 = v then (1 : ℕ) else 0)).sum = 0 := by
        intro M hM
        induction M with
        | nil => simp
        | cons x xs ihx =>
          simp only [List.map_cons, List.sum_cons, hM x (by simp), zero_add]
          exact ihx (fun y hy => hM y (by simp [hy]))
      rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, hzero l₁ h1, hzero l₂ h2]
      simp
    rw [hsplit, hind] at hsum_le
    exact le_trans hsum_le (by simp only [List.length_cons]; omega)

theorem exists_minimal_raise {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {R : Finset (Fin n)} (hRne : R.Nonempty)
    (hnf : ∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) :
    ∃ b ∈ R, ∀ a ∈ R, G.Adj a b → x b - x a < (initD n G f a b : ℤ) := by
  by_contra hno
  push Not at hno
  have hpred : ∀ b : {v // v ∈ R}, ∃ a : {v // v ∈ R},
      G.Adj a.1 b.1 ∧ x b.1 - x a.1 = (initD n G f a.1 b.1 : ℤ) := by
    intro b
    obtain ⟨a, haR, hadj, hge⟩ := hno b.1 b.2
    have hle := hx a b.1 hadj
    exact ⟨⟨a, haR⟩, hadj, by dsimp only; omega⟩
  choose pred hpred_adj hpred_eq using hpred
  obtain ⟨v0, hv0⟩ := hRne
  let seq : ℕ → {v // v ∈ R} := fun m => pred^[m] ⟨v0, hv0⟩
  have hstep : ∀ m, G.Adj (seq (m + 1)).1 (seq m).1 ∧
      x (seq m).1 - x (seq (m + 1)).1 = (initD n G f (seq (m + 1)).1 (seq m).1 : ℤ) := by
    intro m
    have heq : seq (m + 1) = pred (seq m) := Function.iterate_succ_apply' pred m ⟨v0, hv0⟩
    rw [heq]
    exact ⟨hpred_adj (seq m), hpred_eq (seq m)⟩
  have hcard : Fintype.card {v // v ∈ R} < Fintype.card (Fin (R.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (R.card + 1) => seq t.val) hcard
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (by have := Fin.val_ne_of_ne hij_ne; omega)
  let m := j.val - i.val
  have hm_pos : 0 < m := by omega
  have hsum : ∀ len : ℕ,
      ((List.range len).map (fun r => (initD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1 : ℤ))).sum =
      x (seq i.val).1 - x (seq (i.val + len)).1 := by
    intro len
    induction len with
    | zero => simp
    | succ len ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      have h := (hstep (i.val + len)).2
      have ha : i.val + (len + 1) = i.val + len + 1 := by omega
      rw [ha]
      omega
  have hsum_zero : ((List.range m).map (fun r => (initD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1 : ℤ))).sum = 0 := by
    rw [hsum m]
    have hjm : i.val + m = j.val := by omega
    rw [hjm, hij_eq]
    omega
  have hall_zero : ∀ r < m, distD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1 = 0 := by
    have hnonneg : ∀ (L : List ℕ) (g : ℕ → ℕ),
        (L.map (fun r => (g r : ℤ))).sum = 0 → ∀ r ∈ L, g r = 0 := by
      intro L g
      induction L with
      | nil => simp
      | cons a rest ih =>
        intro hs r hr
        simp only [List.map_cons, List.sum_cons] at hs
        have hrest_nn : ∀ M : List ℕ, 0 ≤ (M.map (fun r => (g r : ℤ))).sum := by
          intro M; induction M with | nil => simp | cons c cs ihc => simp; omega
        have hnn := hrest_nn rest
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · omega
        · exact ih (by omega) r hr
    intro r hr
    have hi0 := hnonneg (List.range m) (fun r => initD n G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1)
      hsum_zero r (List.mem_range.mpr hr)
    have hle := distD_le_init G f (seq (i.val + r + 1)).1 (seq (i.val + r)).1
    omega
  have hchain : ∀ len, 1 ≤ len → len ≤ m →
      distD n G f (seq (i.val + len)).1 (seq (i.val + 1)).1 = 0 := by
    intro len hge hle
    induction len with
    | zero => omega
    | succ len ih =>
      by_cases h0 : len = 0
      · subst h0; exact distD_self G f _
      · have h1 := ih (by omega) (by omega)
        have h2 := hall_zero len (by omega)
        have htri := distD_tri G f (seq (i.val + len + 1)).1 (seq (i.val + len)).1 (seq (i.val + 1)).1
        have ha : i.val + (len + 1) = i.val + len + 1 := by omega
        rw [ha]
        omega
  have hd1 : distD n G f (seq (i.val + 1)).1 (seq i.val).1 = 0 := hall_zero 0 hm_pos
  have hd2 : distD n G f (seq i.val).1 (seq (i.val + 1)).1 = 0 := by
    have h := hchain m hm_pos le_rfl
    have hjm : i.val + m = j.val := by omega
    rw [hjm, ← hij_eq] at h
    exact h
  have hne : (seq (i.val + 1)).1 ≠ (seq i.val).1 := G.ne_of_adj (hstep i.val).1
  exact hnf (seq i.val).1 (seq i.val).2 ⟨(seq (i.val + 1)).1, hne, hd2, hd1⟩

theorem exists_minimal_drop {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {x : Fin n → ℤ}
    (hx : ∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ))
    {R : Finset (Fin n)} (hRne : R.Nonempty)
    (hnf : ∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) :
    ∃ a ∈ R, ∀ b ∈ R, G.Adj a b → x b - x a < (initD n G f a b : ℤ) := by
  by_contra hno
  push Not at hno
  have hsucc : ∀ a : {v // v ∈ R}, ∃ b : {v // v ∈ R},
      G.Adj a.1 b.1 ∧ x b.1 - x a.1 = (initD n G f a.1 b.1 : ℤ) := by
    intro a
    obtain ⟨b, hbR, hadj, hge⟩ := hno a.1 a.2
    have hle := hx a.1 b hadj
    exact ⟨⟨b, hbR⟩, hadj, by dsimp only; omega⟩
  choose succ hsucc_adj hsucc_eq using hsucc
  obtain ⟨v0, hv0⟩ := hRne
  let seq : ℕ → {v // v ∈ R} := fun m => succ^[m] ⟨v0, hv0⟩
  have hstep : ∀ m, G.Adj (seq m).1 (seq (m + 1)).1 ∧
      x (seq (m + 1)).1 - x (seq m).1 = (initD n G f (seq m).1 (seq (m + 1)).1 : ℤ) := by
    intro m
    have heq : seq (m + 1) = succ (seq m) := Function.iterate_succ_apply' succ m ⟨v0, hv0⟩
    rw [heq]
    exact ⟨hsucc_adj (seq m), hsucc_eq (seq m)⟩
  have hcard : Fintype.card {v // v ∈ R} < Fintype.card (Fin (R.card + 1)) := by
    simp [Fintype.card_coe]
  obtain ⟨i, j, hij_ne, hij_eq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (R.card + 1) => seq t.val) hcard
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hij_ne.symm hij_eq.symm (by have := Fin.val_ne_of_ne hij_ne; omega)
  let m := j.val - i.val
  have hm_pos : 0 < m := by omega
  have hsum : ∀ len : ℕ,
      ((List.range len).map (fun r => (initD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1 : ℤ))).sum =
      x (seq (i.val + len)).1 - x (seq i.val).1 := by
    intro len
    induction len with
    | zero => simp
    | succ len ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_singleton, List.sum_singleton]
      have h := (hstep (i.val + len)).2
      have ha : i.val + (len + 1) = i.val + len + 1 := by omega
      rw [ha]
      omega
  have hsum_zero : ((List.range m).map (fun r => (initD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1 : ℤ))).sum = 0 := by
    rw [hsum m]
    have hjm : i.val + m = j.val := by omega
    rw [hjm, hij_eq]
    omega
  have hall_zero : ∀ r < m, distD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1 = 0 := by
    have hnonneg : ∀ (L : List ℕ) (g : ℕ → ℕ),
        (L.map (fun r => (g r : ℤ))).sum = 0 → ∀ r ∈ L, g r = 0 := by
      intro L g
      induction L with
      | nil => simp
      | cons a rest ih =>
        intro hs r hr
        simp only [List.map_cons, List.sum_cons] at hs
        have hrest_nn : ∀ M : List ℕ, 0 ≤ (M.map (fun r => (g r : ℤ))).sum := by
          intro M; induction M with | nil => simp | cons c cs ihc => simp; omega
        have hnn := hrest_nn rest
        simp only [List.mem_cons] at hr
        rcases hr with rfl | hr
        · omega
        · exact ih (by omega) r hr
    intro r hr
    have hi0 := hnonneg (List.range m) (fun r => initD n G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1)
      hsum_zero r (List.mem_range.mpr hr)
    have hle := distD_le_init G f (seq (i.val + r)).1 (seq (i.val + r + 1)).1
    omega
  have hchain : ∀ len, 1 ≤ len → len ≤ m →
      distD n G f (seq (i.val + 1)).1 (seq (i.val + len)).1 = 0 := by
    intro len hge hle
    induction len with
    | zero => omega
    | succ len ih =>
      by_cases h0 : len = 0
      · subst h0; exact distD_self G f _
      · have h1 := ih (by omega) (by omega)
        have h2 := hall_zero len (by omega)
        have htri := distD_tri G f (seq (i.val + 1)).1 (seq (i.val + len)).1 (seq (i.val + len + 1)).1
        have ha : i.val + (len + 1) = i.val + len + 1 := by omega
        rw [ha]
        omega
  have hd1 : distD n G f (seq i.val).1 (seq (i.val + 1)).1 = 0 := hall_zero 0 hm_pos
  have hd2 : distD n G f (seq (i.val + 1)).1 (seq i.val).1 = 0 := by
    have h := hchain m hm_pos le_rfl
    have hjm : i.val + m = j.val := by omega
    rw [hjm, ← hij_eq] at h
    exact h
  have hne : (seq (i.val + 1)).1 ≠ (seq i.val).1 := (G.ne_of_adj (hstep i.val).1).symm
  exact hnf (seq i.val).1 (seq i.val).2 ⟨(seq (i.val + 1)).1, hne, hd1, hd2⟩

theorem build_raise {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ v z, G.Adj v z → f v ≠ f z) :
    ∀ (m : ℕ) (R : Finset (Fin n)), R.card = m →
    ∀ (x y' : Fin n → ℤ),
      (∀ v, y' v = if v ∈ R then x v + 1 else x v) →
      (∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ)) →
      (∀ a b, G.Adj a b → y' b - y' a ≤ (initD n G f a b : ℤ)) →
      (∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) →
      (∀ v, base v (colF f v (x v)) = true ∧ base v (colF f v (y' v)) = true) →
      ∃ seg : List (Fin n × Bool),
        seg.length = R.card ∧
        (∀ e ∈ seg, e.2 = true) ∧
        (seg.map Prod.fst).Nodup ∧
        (∀ v, v ∈ seg.map Prod.fst ↔ v ∈ R) ∧
        (∀ v, offsetL n seg seg.length v = if v ∈ R then 1 else 0) ∧
        (∀ s ≤ seg.length,
          let xv := fun v => x v + offsetL n seg s v
          (∀ v, base v (colF f v (xv v)) = true) ∧
          ∀ a b, G.Adj a b → colF f a (xv a) ≠ colF f b (xv b)) := by
  intro m
  induction m with
  | zero =>
    intro R hcard x y' hy hx _ _ hbase
    have hR : R = ∅ := Finset.card_eq_zero.mp hcard
    subst hR
    refine ⟨[], by simp, by simp, by simp, by simp, fun v => by simp [offsetL], ?_⟩
    intro s hs
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    refine ⟨fun v => by simpa [offsetL] using (hbase v).1, ?_⟩
    intro a b hadj
    simp only [offsetL_zero, add_zero]
    exact colF_ne_of_diff hf hadj (hx a b hadj) (hx b a hadj.symm)
  | succ m ih =>
    intro R hcard x y' hy hx hy_diff hnf hbase
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b, hbR, hbmin⟩ := exists_minimal_raise hx hRne hnf
    let x₁ : Fin n → ℤ := fun v => if v = b then x v + 1 else x v
    let R₁ : Finset (Fin n) := R.erase b
    have hcard₁ : R₁.card = m := by rw [Finset.card_erase_of_mem hbR, hcard]; omega
    have hy₁ : ∀ v, y' v = if v ∈ R₁ then x₁ v + 1 else x₁ v := by
      intro v
      rw [hy v]
      dsimp only [x₁, R₁]
      by_cases hvb : v = b
      · subst hvb; simp [hbR]
      · simp [hvb]
    have hx₁_diff : ∀ a c, G.Adj a c → x₁ c - x₁ a ≤ (initD n G f a c : ℤ) := by
      intro a c hadj
      dsimp only [x₁]
      by_cases hcb : c = b
      · subst hcb
        have hab : a ≠ c := G.ne_of_adj hadj
        simp only [↓reduceIte, hab]
        by_cases haR : a ∈ R
        · have hlt := hbmin a haR hadj; omega
        · have h1 := hy_diff a c hadj
          rw [hy c, hy a, if_pos hbR, if_neg haR] at h1
          exact h1
      · have h1 := hx a c hadj
        split_ifs <;> omega
    have hnf₁ : ∀ v ∈ R₁, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0 :=
      fun v hv => hnf v (Finset.mem_of_mem_erase hv)
    have hbase₁ : ∀ v, base v (colF f v (x₁ v)) = true ∧ base v (colF f v (y' v)) = true := by
      intro v
      refine ⟨?_, (hbase v).2⟩
      dsimp only [x₁]
      by_cases hvb : v = b
      · subst hvb
        have hyeq : y' v = x v + 1 := by rw [hy v, if_pos hbR]
        simp only [↓reduceIte, ← hyeq]
        exact (hbase v).2
      · simp only [hvb, ↓reduceIte]
        exact (hbase v).1
    obtain ⟨seg₁, hlen₁, htrue₁, hnd₁, hmem₁, hoff₁, hval₁⟩ :=
      ih R₁ hcard₁ x₁ y' hy₁ hx₁_diff hy_diff hnf₁ hbase₁
    refine ⟨(b, true) :: seg₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen₁, hcard₁, hcard]
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact htrue₁ e he
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hbm => ?_, hnd₁⟩
      have := (hmem₁ b).mp hbm
      exact (Finset.notMem_erase b R) this
    · intro v
      simp only [List.map_cons, List.mem_cons, hmem₁]
      dsimp only [R₁]
      rw [Finset.mem_erase]
      by_cases hvb : v = b
      · subst hvb; simp [hbR]
      · simp [hvb]
    · intro v
      have h1 : offsetL n ((b, true) :: seg₁) ((b, true) :: seg₁).length v =
          (if b = v then (1 : ℤ) else 0) + offsetL n seg₁ seg₁.length v := by
        unfold offsetL
        simp [List.take_length]
      rw [h1, hoff₁ v]
      dsimp only [R₁]
      by_cases hvb : v = b
      · subst hvb; simp [hbR]
      · have hbv : b ≠ v := Ne.symm hvb
        simp [hvb, hbv]
    · intro s hs
      cases s with
      | zero =>
        simp only [offsetL_zero, add_zero]
        refine ⟨fun v => (hbase v).1, fun a c hadj => colF_ne_of_diff hf hadj (hx a c hadj) (hx c a hadj.symm)⟩
      | succ s =>
        simp only [List.length_cons] at hs
        have heq : ∀ v, x v + offsetL n ((b, true) :: seg₁) (s + 1) v = x₁ v + offsetL n seg₁ s v := by
          intro v
          have h1 : offsetL n ((b, true) :: seg₁) (s + 1) v =
              (if b = v then (1 : ℤ) else 0) + offsetL n seg₁ s v := by
            unfold offsetL
            simp [List.take_succ_cons]
          rw [h1]
          dsimp only [x₁]
          by_cases hvb : v = b
          · subst hvb; simp; omega
          · have hbv : b ≠ v := Ne.symm hvb
            simp [hvb, hbv]
        simp_rw [heq]
        exact hval₁ s (by omega)

theorem build_drop {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {f : Fin n → Fin 3} {base : Fin n → Fin 3 → Bool}
    (hf : ∀ v z, G.Adj v z → f v ≠ f z) :
    ∀ (m : ℕ) (R : Finset (Fin n)), R.card = m →
    ∀ (x y' : Fin n → ℤ),
      (∀ v, y' v = if v ∈ R then x v - 1 else x v) →
      (∀ a b, G.Adj a b → x b - x a ≤ (initD n G f a b : ℤ)) →
      (∀ a b, G.Adj a b → y' b - y' a ≤ (initD n G f a b : ℤ)) →
      (∀ v ∈ R, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0) →
      (∀ v, base v (colF f v (x v)) = true ∧ base v (colF f v (y' v)) = true) →
      ∃ seg : List (Fin n × Bool),
        seg.length = R.card ∧
        (∀ e ∈ seg, e.2 = false) ∧
        (seg.map Prod.fst).Nodup ∧
        (∀ v, v ∈ seg.map Prod.fst ↔ v ∈ R) ∧
        (∀ v, offsetL n seg seg.length v = if v ∈ R then -1 else 0) ∧
        (∀ s ≤ seg.length,
          let xv := fun v => x v + offsetL n seg s v
          (∀ v, base v (colF f v (xv v)) = true) ∧
          ∀ a b, G.Adj a b → colF f a (xv a) ≠ colF f b (xv b)) := by
  intro m
  induction m with
  | zero =>
    intro R hcard x y' hy hx _ _ hbase
    have hR : R = ∅ := Finset.card_eq_zero.mp hcard
    subst hR
    refine ⟨[], by simp, by simp, by simp, by simp, fun v => by simp [offsetL], ?_⟩
    intro s hs
    have hs0 : s = 0 := by simpa using hs
    subst hs0
    refine ⟨fun v => by simpa [offsetL] using (hbase v).1, ?_⟩
    intro a b hadj
    simp only [offsetL_zero, add_zero]
    exact colF_ne_of_diff hf hadj (hx a b hadj) (hx b a hadj.symm)
  | succ m ih =>
    intro R hcard x y' hy hx hy_diff hnf hbase
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a0, ha0R, ha0min⟩ := exists_minimal_drop hx hRne hnf
    let x₁ : Fin n → ℤ := fun v => if v = a0 then x v - 1 else x v
    let R₁ : Finset (Fin n) := R.erase a0
    have hcard₁ : R₁.card = m := by rw [Finset.card_erase_of_mem ha0R, hcard]; omega
    have hy₁ : ∀ v, y' v = if v ∈ R₁ then x₁ v - 1 else x₁ v := by
      intro v
      rw [hy v]
      dsimp only [x₁, R₁]
      by_cases hva : v = a0
      · subst hva; simp [ha0R]
      · simp [hva]
    have hx₁_diff : ∀ a c, G.Adj a c → x₁ c - x₁ a ≤ (initD n G f a c : ℤ) := by
      intro a c hadj
      dsimp only [x₁]
      by_cases haa : a = a0
      · subst haa
        have hca : c ≠ a := (G.ne_of_adj hadj).symm
        simp only [↓reduceIte, hca]
        by_cases hcR : c ∈ R
        · have hlt := ha0min c hcR hadj; omega
        · have h1 := hy_diff a c hadj
          rw [hy c, hy a, if_pos ha0R, if_neg hcR] at h1
          exact h1
      · have h1 := hx a c hadj
        split_ifs <;> omega
    have hnf₁ : ∀ v ∈ R₁, ¬ ∃ z, z ≠ v ∧ distD n G f v z = 0 ∧ distD n G f z v = 0 :=
      fun v hv => hnf v (Finset.mem_of_mem_erase hv)
    have hbase₁ : ∀ v, base v (colF f v (x₁ v)) = true ∧ base v (colF f v (y' v)) = true := by
      intro v
      refine ⟨?_, (hbase v).2⟩
      dsimp only [x₁]
      by_cases hva : v = a0
      · subst hva
        have hyeq : y' v = x v - 1 := by rw [hy v, if_pos ha0R]
        simp only [↓reduceIte, ← hyeq]
        exact (hbase v).2
      · simp only [hva, ↓reduceIte]
        exact (hbase v).1
    obtain ⟨seg₁, hlen₁, hfalse₁, hnd₁, hmem₁, hoff₁, hval₁⟩ :=
      ih R₁ hcard₁ x₁ y' hy₁ hx₁_diff hy_diff hnf₁ hbase₁
    refine ⟨(a0, false) :: seg₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hlen₁, hcard₁, hcard]
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · rfl
      · exact hfalse₁ e he
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun ham => ?_, hnd₁⟩
      have := (hmem₁ a0).mp ham
      exact (Finset.notMem_erase a0 R) this
    · intro v
      simp only [List.map_cons, List.mem_cons, hmem₁]
      dsimp only [R₁]
      rw [Finset.mem_erase]
      by_cases hva : v = a0
      · subst hva; simp [ha0R]
      · simp [hva]
    · intro v
      have h1 : offsetL n ((a0, false) :: seg₁) ((a0, false) :: seg₁).length v =
          (if a0 = v then (-1 : ℤ) else 0) + offsetL n seg₁ seg₁.length v := by
        unfold offsetL
        simp [List.take_length]
      rw [h1, hoff₁ v]
      dsimp only [R₁]
      by_cases hva : v = a0
      · subst hva; simp [ha0R]
      · have hav : a0 ≠ v := Ne.symm hva
        simp [hva, hav]
    · intro s hs
      cases s with
      | zero =>
        simp only [offsetL_zero, add_zero]
        refine ⟨fun v => (hbase v).1, fun a c hadj => colF_ne_of_diff hf hadj (hx a c hadj) (hx c a hadj.symm)⟩
      | succ s =>
        simp only [List.length_cons] at hs
        have heq : ∀ v, x v + offsetL n ((a0, false) :: seg₁) (s + 1) v = x₁ v + offsetL n seg₁ s v := by
          intro v
          have h1 : offsetL n ((a0, false) :: seg₁) (s + 1) v =
              (if a0 = v then (-1 : ℤ) else 0) + offsetL n seg₁ s v := by
            unfold offsetL
            simp [List.take_succ_cons]
          rw [h1]
          dsimp only [x₁]
          by_cases hva : v = a0
          · subst hva; simp; omega
          · have hav : a0 ≠ v := Ne.symm hva
            simp [hva, hav]
        simp_rw [heq]
        exact hval₁ s (by omega)

theorem filterMap_seg_single {n k : ℕ} {port : Fin (k + 1) → Fin n}
    (hinj : Function.Injective port) {dir : Bool} {p0 : Fin (k + 1)}
    (seg : List (Fin n × Bool))
    (hdir : ∀ e ∈ seg, e.2 = dir)
    (hnd : (seg.map Prod.fst).Nodup)
    (hports : ∀ i : Fin (k + 1), port i ∈ seg.map Prod.fst ↔ i = p0) :
    seg.filterMap (projPort port) = [(p0, dir)] := by
  have hmem : port p0 ∈ seg.map Prod.fst := (hports p0).mpr rfl
  obtain ⟨e, he_mem, he_fst⟩ := List.mem_map.mp hmem
  have he_snd : e.2 = dir := hdir e he_mem
  have he_eq : e = (port p0, dir) := Prod.ext he_fst he_snd
  subst he_eq
  obtain ⟨l₁, l₂, hseg⟩ := List.append_of_mem he_mem
  rw [hseg] at hnd hports ⊢
  rw [List.filterMap_append, List.filterMap_cons_some (projPort_port hinj p0 dir)]
  have hnone₁ : l₁.filterMap (projPort port) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    rw [projPort_eq_none_iff hinj]
    intro i hi
    have hxin : port i ∈ (l₁ ++ (port p0, dir) :: l₂).map Prod.fst := by
      rw [hi]; exact List.mem_map_of_mem (List.mem_append_left _ hx)
    have hi0 : i = p0 := (hports i).mp hxin
    subst hi0
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    have := hnd.2.2 (port i) (by rw [hi]; exact List.mem_map_of_mem hx) (port i) (by simp)
    exact this rfl
  have hnone₂ : l₂.filterMap (projPort port) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    rw [projPort_eq_none_iff hinj]
    intro i hi
    have hxin : port i ∈ (l₁ ++ (port p0, dir) :: l₂).map Prod.fst := by
      rw [hi]; exact List.mem_map_of_mem (List.mem_append_right _ (List.mem_cons_of_mem _ hx))
    have hi0 : i = p0 := (hports i).mp hxin
    subst hi0
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    have hnd2 := (List.nodup_cons.mp hnd.2.1).1
    exact hnd2 (List.mem_map.mpr ⟨x, hx, hi.symm⟩)
  rw [hnone₁, hnone₂]
  simp

theorem main_proof (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (port : Fin (k + 1) → Fin n) (f : Fin n → Fin 3) (base : Fin n → Fin 3 → Bool)
    (hconn : G.Connected) (hinj : Function.Injective port)
    (hbase0 : ∀ v, base v (f v) = true) (hf : ∀ v z, G.Adj v z → f v ≠ f z)
    (w : List (Fin (k + 1) × Bool)) (budget : ℕ) :
    let d := distD n G f
    let frozen := fun v => ∃ z, z ≠ v ∧ d v z = 0 ∧ d z v = 0
    let ok := fun v (a : ℤ) => (frozen v → a = 0) ∧
      ∀ j : ℤ, min 0 a ≤ j → j ≤ max 0 a → base v (colF f v j) = true
    let h := offsetL (k + 1) w
    let lo := fun t v => (Finset.univ : Finset (Fin (k + 1))).sup' Finset.univ_nonempty
      (fun i => h t i - (d v (port i) : ℤ))
    let hi := fun t v => (Finset.univ : Finset (Fin (k + 1))).inf' Finset.univ_nonempty
      (fun i => h t i + (d (port i) v : ℤ))
    let y := fun t v => (List.range t).foldl
      (fun a j => min (hi (j + 1) v) (max (lo (j + 1) v) a)) (0 : ℤ)
    let fit := ∀ t ≤ w.length, (∀ i j, h t j - h t i ≤ (d (port i) (port j) : ℤ)) ∧
      ∀ v, ∃ a : ℤ, lo t v ≤ a ∧ a ≤ hi t v ∧ ok v a
    let cost := ((List.range w.length).map (fun t =>
      ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum)).sum
    (∃ u : List (Fin n × Bool), u.length ≤ budget ∧
      u.filterMap (projPort port) = w ∧
      ∀ t ≤ u.length,
        let c := fun v => colF f v (offsetL n u t v)
        (∀ v, base v (c v) = true) ∧ ∀ v z, G.Adj v z → c v ≠ c z) ↔
      fit ∧ cost ≤ budget := by
  intro d frozen ok h lo hi y fit cost
  have hy_zero : ∀ v, y 0 v = 0 := fun v => by simp [y]
  have hy_succ : ∀ t v, y (t + 1) v = min (hi (t + 1) v) (max (lo (t + 1) v) (y t v)) := by
    intro t v
    dsimp only [y]
    rw [List.range_succ, List.foldl_append]
    simp
  constructor
  ·
    rintro ⟨u, hulen, hufm, huval⟩
    have hu_adj : ∀ t ≤ u.length, ∀ a b, G.Adj a b →
        offsetL n u t b - offsetL n u t a ≤ (initD n G f a b : ℤ) := by
      intro t ht
      induction t with
      | zero =>
        intro a b _
        simp only [offsetL_zero, sub_self, Nat.cast_nonneg]
      | succ t ih =>
        intro a b hadj
        have h1 := ih (by omega) a b hadj
        have h2 := ih (by omega) b a hadj.symm
        have hsa := offsetL_succ u (by omega : t < u.length) a
        have hsb := offsetL_succ u (by omega : t < u.length) b
        have hab : a ≠ b := G.ne_of_adj hadj
        have hs1 : offsetL n u (t + 1) b - offsetL n u (t + 1) a ≤
            offsetL n u t b - offsetL n u t a + 1 := by
          rw [hsa, hsb]
          by_cases hta : (u[t]).1 = a
          · have htb : (u[t]).1 ≠ b := by rw [hta]; exact hab
            simp only [hta, htb, ↓reduceIte]; split_ifs <;> omega
          · simp only [hta, ↓reduceIte]; split_ifs <;> omega
        have hs2 : offsetL n u t b - offsetL n u t a ≤
            offsetL n u (t + 1) b - offsetL n u (t + 1) a + 1 := by
          rw [hsa, hsb]
          by_cases hta : (u[t]).1 = a
          · have htb : (u[t]).1 ≠ b := by rw [hta]; exact hab
            simp only [hta, htb, ↓reduceIte]; split_ifs <;> omega
          · simp only [hta, ↓reduceIte]; split_ifs <;> omega
        have hne := (huval (t + 1) ht).2 a b hadj
        exact (diff_step_of_colF_ne hf hadj h1 h2 hs1 hs2 hne).1
    have hu_dist : ∀ t ≤ u.length, ∀ a b, offsetL n u t b - offsetL n u t a ≤ (d a b : ℤ) :=
      fun t ht => diff_le_dist_of_adj hconn (hu_adj t ht)
    have hu_frozen : ∀ v, frozen v → ∀ t ≤ u.length, offsetL n u t v = 0 := by
      intro v ⟨z, hzv, hdvz, hdzv⟩ t ht
      induction t with
      | zero => exact offsetL_zero n u v
      | succ t ih =>
        have h0 := ih (by omega)
        have h1 := hu_dist t (by omega) v z
        have h2 := hu_dist t (by omega) z v
        have h3 := hu_dist (t + 1) ht v z
        have h4 := hu_dist (t + 1) ht z v
        have hsv := offsetL_succ u (by omega : t < u.length) v
        have hsz := offsetL_succ u (by omega : t < u.length) z
        by_cases htv : (u[t]).1 = v
        · have htz : (u[t]).1 ≠ z := by rw [htv]; exact hzv.symm
          simp only [htv, htz, ↓reduceIte] at hsv hsz
          split_ifs at hsv <;> omega
        · simp only [htv, ↓reduceIte, add_zero] at hsv
          omega
    have hu_ok : ∀ t ≤ u.length, ∀ v, ok v (offsetL n u t v) := by
      intro t ht v
      refine ⟨fun hfr => hu_frozen v hfr t ht, ?_⟩
      intro j hj1 hj2
      obtain ⟨s, hst, hsval⟩ := offsetL_ivt u v t ht j hj1 hj2
      rw [← hsval]
      exact (huval s (by omega)).1 v
    obtain ⟨τ, hτ0, hτmono, hτlen, hτtake⟩ := exists_take_filterMap (projPort port) u
    rw [hufm] at hτmono hτlen hτtake
    let z : ℕ → Fin n → ℤ := fun t v => offsetL n u (τ t) v
    have hτle : ∀ t ≤ w.length, τ t ≤ u.length := by
      intro t ht
      have hmono_le : ∀ a b, a ≤ b → b ≤ w.length → τ a ≤ τ b := by
        intro a b hab hb
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0
          exact le_rfl
        | succ b ih =>
          by_cases heq : a = b + 1
          · subst heq; exact le_rfl
          · exact le_trans (ih (by omega) (by omega)) (hτmono b (by omega))
      exact le_trans (hmono_le t w.length ht le_rfl) hτlen
    have hz_port : ∀ t ≤ w.length, ∀ i : Fin (k + 1), z t (port i) = h t i := by
      intro t ht i
      dsimp only [z, h, offsetL]
      rw [← offsetL_filterMap_port hinj (u.take (τ t)) i, hτtake t ht]
    have hz_lo : ∀ t ≤ w.length, ∀ v, lo t v ≤ z t v := by
      intro t ht v
      apply Finset.sup'_le
      intro i _
      have h1 := hu_dist (τ t) (hτle t ht) v (port i)
      rw [← hz_port t ht i]
      dsimp only [z]
      omega
    have hz_hi : ∀ t ≤ w.length, ∀ v, z t v ≤ hi t v := by
      intro t ht v
      apply Finset.le_inf'
      intro i _
      have h1 := hu_dist (τ t) (hτle t ht) (port i) v
      rw [← hz_port t ht i]
      dsimp only [z]
      omega
    have hfit : fit := by
      intro t ht
      refine ⟨?_, ?_⟩
      · intro i j
        rw [← hz_port t ht i, ← hz_port t ht j]
        exact hu_dist (τ t) (hτle t ht) (port i) (port j)
      · intro v
        exact ⟨z t v, hz_lo t ht v, hz_hi t ht v, hu_ok (τ t) (hτle t ht) v⟩
    refine ⟨hfit, ?_⟩

    have hpot : ∀ T ≤ w.length,
        ((List.range T).map (fun t =>
          ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum)).sum +
        ((List.finRange n).map (fun v => (y T v - z T v).natAbs)).sum ≤
        τ T := by
      intro T hT
      induction T with
      | zero =>
        have hz0 : ∀ v, y 0 v - z 0 v = 0 := fun v => by simp [y, z, hτ0, offsetL]
        have hzero : ((List.finRange n).map (fun v => (y 0 v - z 0 v).natAbs)).sum = 0 := by
          have : ∀ L : List (Fin n), (L.map (fun v => (y 0 v - z 0 v).natAbs)).sum = 0 := by
            intro L; induction L with | nil => simp | cons a as iha => simp [hz0 a, iha]
          exact this _
        simp [hzero]
      | succ T ih =>
        have hih := ih (by omega)
        rw [List.range_succ, List.map_append, List.sum_append]
        simp only [List.map_singleton, List.sum_singleton]
        have hstep_v : ∀ v : Fin n,
            (y (T + 1) v - y T v).natAbs + (y (T + 1) v - z (T + 1) v).natAbs ≤
            (y T v - z T v).natAbs + (z (T + 1) v - z T v).natAbs := by
          intro v
          have hlo := hz_lo (T + 1) hT v
          have hhi := hz_hi (T + 1) hT v
          rw [hy_succ T v]
          omega
        have hsum_v :
            ((List.finRange n).map (fun v => (y (T + 1) v - y T v).natAbs)).sum +
            ((List.finRange n).map (fun v => (y (T + 1) v - z (T + 1) v).natAbs)).sum ≤
            ((List.finRange n).map (fun v => (y T v - z T v).natAbs)).sum +
            ((List.finRange n).map (fun v => (z (T + 1) v - z T v).natAbs)).sum := by
          have hgen : ∀ (M : List (Fin n)) (a b c e : Fin n → ℕ),
              (∀ v, a v + b v ≤ c v + e v) →
              (M.map a).sum + (M.map b).sum ≤ (M.map c).sum + (M.map e).sum := by
            intro M a b c e hle
            induction M with
            | nil => simp
            | cons v vs ihv =>
              simp only [List.map_cons, List.sum_cons]
              have := hle v
              omega
          exact hgen _ _ _ _ _ hstep_v
        have hz_diff :
            ((List.finRange n).map (fun v => (z (T + 1) v - z T v).natAbs)).sum ≤ τ (T + 1) - τ T := by
          have hmonoT := hτmono T (by omega)
          let L := (u.drop (τ T)).take (τ (T + 1) - τ T)
          have hsub : ∀ v, z (T + 1) v - z T v = offsetL n L L.length v := fun v =>
            offsetL_sub u hmonoT v
          simp_rw [hsub]
          have hle1 := sum_finRange_natAbs_le_length L
          have hle2 : L.length ≤ τ (T + 1) - τ T := List.length_take_le _ _
          omega
        have hmonoT := hτmono T (by omega)
        omega
    have hfin := hpot w.length le_rfl
    omega
  ·
    rintro ⟨hfit, hcost⟩
    have hlo_le_hi : ∀ t ≤ w.length, ∀ v, lo t v ≤ hi t v := by
      intro t ht v
      obtain ⟨a, h1, h2, _⟩ := (hfit t ht).2 v
      omega
    have hlo_le_y_le_hi : ∀ t ≤ w.length, ∀ v, lo t v ≤ y t v ∧ y t v ≤ hi t v := by
      intro t ht v
      cases t with
      | zero =>
        rw [hy_zero]
        refine ⟨?_, ?_⟩
        · apply Finset.sup'_le; intro i _
          simp only [h, offsetL_zero, zero_sub]
          omega
        · apply Finset.le_inf'; intro i _
          simp only [h, offsetL_zero, zero_add]
          omega
      | succ t =>
        rw [hy_succ]
        have hlh := hlo_le_hi (t + 1) ht v
        omega
    have hlo_port : ∀ t ≤ w.length, ∀ i : Fin (k + 1), lo t (port i) = h t i := by
      intro t ht i
      apply le_antisymm
      · apply Finset.sup'_le; intro j _
        have h1 := (hfit t ht).1 i j
        omega
      · have h1 := Finset.le_sup' (fun j => h t j - (d (port i) (port j) : ℤ)) (Finset.mem_univ i)
        have h0 : d (port i) (port i) = 0 := distD_self G f (port i)
        change h t i - (d (port i) (port i) : ℤ) ≤ lo t (port i) at h1
        omega
    have hhi_port : ∀ t ≤ w.length, ∀ i : Fin (k + 1), hi t (port i) = h t i := by
      intro t ht i
      apply le_antisymm
      · have h1 := Finset.inf'_le (fun j => h t j + (d (port j) (port i) : ℤ)) (Finset.mem_univ i)
        have h0 : d (port i) (port i) = 0 := distD_self G f (port i)
        change hi t (port i) ≤ h t i + (d (port i) (port i) : ℤ) at h1
        omega
      · apply Finset.le_inf'; intro j _
        have h1 := (hfit t ht).1 j i
        omega
    have hy_port : ∀ t ≤ w.length, ∀ i : Fin (k + 1), y t (port i) = h t i := by
      intro t ht i
      have ⟨h1, h2⟩ := hlo_le_y_le_hi t ht (port i)
      rw [hlo_port t ht i] at h1
      rw [hhi_port t ht i] at h2
      omega
    have hlo_diff : ∀ t a b, lo t b - lo t a ≤ (d a b : ℤ) := by
      intro t a b
      have hle : lo t b ≤ lo t a + (d a b : ℤ) := by
        apply Finset.sup'_le; intro i _
        have h1 : h t i - (d a (port i) : ℤ) ≤ lo t a :=
          Finset.le_sup' (fun j => h t j - (d a (port j) : ℤ)) (Finset.mem_univ i)
        have htri : d a (port i) ≤ d a b + d b (port i) := distD_tri G f a b (port i)
        omega
      omega
    have hhi_diff : ∀ t a b, hi t b - hi t a ≤ (d a b : ℤ) := by
      intro t a b
      have hle : hi t b - (d a b : ℤ) ≤ hi t a := by
        apply Finset.le_inf'; intro i _
        have h1 : hi t b ≤ h t i + (d (port i) b : ℤ) :=
          Finset.inf'_le (fun j => h t j + (d (port j) b : ℤ)) (Finset.mem_univ i)
        have htri : d (port i) b ≤ d (port i) a + d a b := distD_tri G f (port i) a b
        omega
      omega
    have hy_diff : ∀ t a b, y t b - y t a ≤ (d a b : ℤ) := by
      intro t
      induction t with
      | zero => intro a b; simp [hy_zero]
      | succ t ih =>
        intro a b
        rw [hy_succ, hy_succ]
        have h1 := ih a b
        have h2 := hlo_diff (t + 1) a b
        have h3 := hhi_diff (t + 1) a b
        omega
    have hy_adj : ∀ t a b, G.Adj a b → y t b - y t a ≤ (initD n G f a b : ℤ) := by
      intro t a b _
      have h1 := hy_diff t a b
      have h2 : d a b ≤ initD n G f a b := distD_le_init G f a b
      omega
    have hy_ok : ∀ t ≤ w.length, ∀ v, ok v (y t v) := by
      intro t ht v
      induction t with
      | zero =>
        rw [hy_zero]
        refine ⟨fun _ => rfl, fun j h1 h2 => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        rw [colF_zero]
        exact hbase0 v
      | succ t ih =>
        have hih := ih (by omega)
        obtain ⟨a, h1, h2, ha_ok⟩ := (hfit (t + 1) ht).2 v
        rw [hy_succ]
        have hbetw1 : min (y t v) a ≤ min (hi (t + 1) v) (max (lo (t + 1) v) (y t v)) := by omega
        have hbetw2 : min (hi (t + 1) v) (max (lo (t + 1) v) (y t v)) ≤ max (y t v) a := by omega
        refine ⟨fun hfr => ?_, fun j hj1 hj2 => ?_⟩
        · have hy0 := hih.1 hfr
          have ha0 := ha_ok.1 hfr
          omega
        · by_cases hcase : min 0 (y t v) ≤ j ∧ j ≤ max 0 (y t v)
          · exact hih.2 j hcase.1 hcase.2
          · exact ha_ok.2 j (by omega) (by omega)
    have hbuild : ∀ T ≤ w.length,
        ∃ u : List (Fin n × Bool),
          u.length = ((List.range T).map (fun t =>
            ((List.finRange n).map (fun v => (y (t + 1) v - y t v).natAbs)).sum)).sum ∧
          u.filterMap (projPort port) = w.take T ∧
          (∀ v, offsetL n u u.length v = y T v) ∧
          ∀ s ≤ u.length,
            let c := fun v => colF f v (offsetL n u s v)
            (∀ v, base v (c v) = true) ∧ ∀ a b, G.Adj a b → c a ≠ c b := by
      intro T hT
      induction T with
      | zero =>
        refine ⟨[], by simp, by simp, fun v => by simp [offsetL, hy_zero], ?_⟩
        intro s hs
        have hs0 : s = 0 := by simpa using hs
        subst hs0
        refine ⟨fun v => by simp [offsetL, colF_zero, hbase0], ?_⟩
        intro a b hadj
        simp only [offsetL_zero, colF_zero]
        exact hf a b hadj
      | succ T ih =>
        obtain ⟨u₁, hlen₁, hfm₁, hoff₁, hval₁⟩ := ih (by omega)
        have hTlt : T < w.length := by omega
        let p0 := (w[T]).1
        let dir := (w[T]).2
        have hh_step : ∀ i : Fin (k + 1),
            h (T + 1) i = h T i + if p0 = i then (if dir then (1 : ℤ) else -1) else 0 :=
          fun i => offsetL_succ w hTlt i
        have hbase_step : ∀ v, base v (colF f v (y T v)) = true ∧ base v (colF f v (y (T + 1) v)) = true := by
          intro v
          exact ⟨(hy_ok T (by omega) v).2 (y T v) (by omega) (by omega),
                 (hy_ok (T + 1) hT v).2 (y (T + 1) v) (by omega) (by omega)⟩
        let R : Finset (Fin n) := Finset.univ.filter (fun v => y (T + 1) v ≠ y T v)
        have hR_nf : ∀ v ∈ R, ¬ frozen v := by
          intro v hv hfr
          have hne : y (T + 1) v ≠ y T v := (Finset.mem_filter.mp hv).2
          have h1 := (hy_ok T (by omega) v).1 hfr
          have h2 := (hy_ok (T + 1) hT v).1 hfr
          omega
        have hR_ports : ∀ i : Fin (k + 1), port i ∈ R ↔ i = p0 := by
          intro i
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hy_port (T + 1) hT i, hy_port T (by omega) i, hh_step i]
          by_cases hip : i = p0
          · subst hip; simp; cases dir <;> omega
          · have hpi : p0 ≠ i := Ne.symm hip
            simp [hip, hpi]
        have hseg_exists : ∃ seg : List (Fin n × Bool),
            seg.length = ((List.finRange n).map (fun v => (y (T + 1) v - y T v).natAbs)).sum ∧
            seg.filterMap (projPort port) = [w[T]] ∧
            (∀ v, y T v + offsetL n seg seg.length v = y (T + 1) v) ∧
            ∀ s ≤ seg.length,
              let xv := fun v => y T v + offsetL n seg s v
              (∀ v, base v (colF f v (xv v)) = true) ∧
              ∀ a b, G.Adj a b → colF f a (xv a) ≠ colF f b (xv b) := by
          cases hdir : dir with
          | true =>
            have hlo_step : ∀ v, lo T v ≤ lo (T + 1) v ∧ lo (T + 1) v ≤ lo T v + 1 := by
              intro v
              refine ⟨?_, ?_⟩
              · apply Finset.sup'_le; intro i _
                have h1 : h (T + 1) i - (d v (port i) : ℤ) ≤ lo (T + 1) v :=
                  Finset.le_sup' (fun j => h (T + 1) j - (d v (port j) : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
              · apply Finset.sup'_le; intro i _
                have h1 : h T i - (d v (port i) : ℤ) ≤ lo T v :=
                  Finset.le_sup' (fun j => h T j - (d v (port j) : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
            have hhi_step : ∀ v, hi T v ≤ hi (T + 1) v ∧ hi (T + 1) v ≤ hi T v + 1 := by
              intro v
              refine ⟨?_, ?_⟩
              · apply Finset.le_inf'; intro i _
                have h1 : hi T v ≤ h T i + (d (port i) v : ℤ) :=
                  Finset.inf'_le (fun j => h T j + (d (port j) v : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
              · have hsub : hi (T + 1) v - 1 ≤ hi T v := by
                  apply Finset.le_inf'; intro i _
                  have h1 : hi (T + 1) v ≤ h (T + 1) i + (d (port i) v : ℤ) :=
                    Finset.inf'_le (fun j => h (T + 1) j + (d (port j) v : ℤ)) (Finset.mem_univ i)
                  have h2 := hh_step i
                  simp only [hdir, ↓reduceIte] at h2
                  split_ifs at h2 <;> omega
                omega
            have hy_step : ∀ v, y (T + 1) v = if v ∈ R then y T v + 1 else y T v := by
              intro v
              have ⟨h1, h2⟩ := hlo_le_y_le_hi T (by omega) v
              have hlh := hlo_le_hi (T + 1) hT v
              have ⟨hlo1, hlo2⟩ := hlo_step v
              have ⟨hhi1, hhi2⟩ := hhi_step v
              have hys := hy_succ T v
              simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs <;> omega
            obtain ⟨seg, hslen, hst, hsnd, hsmem, hsoff, hsval⟩ :=
              build_raise hf R.card R rfl (y T) (y (T + 1)) hy_step (hy_adj T) (hy_adj (T + 1)) hR_nf hbase_step
            have hsum_card : ((List.finRange n).map (fun v => (y (T + 1) v - y T v).natAbs)).sum = R.card := by
              have h1 : ∀ v, (y (T + 1) v - y T v).natAbs = if v ∈ R then 1 else 0 := by
                intro v; rw [hy_step v]; split_ifs <;> omega
              simp_rw [h1]
              have hgen : ∀ (M : List (Fin n)), M.Nodup →
                  (M.map (fun v => if v ∈ R then (1 : ℕ) else 0)).sum = (M.toFinset ∩ R).card := by
                intro M hnd
                induction M with
                | nil => simp
                | cons a rest ih =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, List.sum_cons, ih hnd.2, List.toFinset_cons]
                  by_cases haR : a ∈ R
                  · have hnot : a ∉ rest.toFinset ∩ R := by simp [hnd.1]
                    have hins : insert a rest.toFinset ∩ R = insert a (rest.toFinset ∩ R) := by
                      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hx, hxR⟩
                        · exact Or.inl rfl
                        · exact Or.inr ⟨hx, hxR⟩
                      · rintro (rfl | ⟨hx, hxR⟩)
                        · exact ⟨Or.inl rfl, haR⟩
                        · exact ⟨Or.inr hx, hxR⟩
                    rw [if_pos haR, hins, Finset.card_insert_of_notMem hnot]
                    omega
                  · have hno : insert a rest.toFinset ∩ R = rest.toFinset ∩ R := by
                      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hx, hxR⟩
                        · exact (haR hxR).elim
                        · exact ⟨hx, hxR⟩
                      · rintro ⟨hx, hxR⟩; exact ⟨Or.inr hx, hxR⟩
                    rw [if_neg haR, hno]
                    omega
              rw [hgen (List.finRange n) (List.nodup_finRange n)]
              congr 1; ext v; simp [List.mem_finRange]
            refine ⟨seg, by rw [hslen, hsum_card], ?_, ?_, hsval⟩
            · have hfm := filterMap_seg_single hinj seg hst hsnd (fun i => by rw [hsmem, hR_ports])
              rw [hfm]
              congr 1
              exact Prod.ext rfl hdir.symm
            · intro v; rw [hsoff v, hy_step v]; split_ifs <;> omega
          | false =>
            have hlo_step : ∀ v, lo T v - 1 ≤ lo (T + 1) v ∧ lo (T + 1) v ≤ lo T v := by
              intro v
              refine ⟨?_, ?_⟩
              · have hadd : lo T v ≤ lo (T + 1) v + 1 := by
                  apply Finset.sup'_le; intro i _
                  have h1 : h (T + 1) i - (d v (port i) : ℤ) ≤ lo (T + 1) v :=
                    Finset.le_sup' (fun j => h (T + 1) j - (d v (port j) : ℤ)) (Finset.mem_univ i)
                  have h2 := hh_step i
                  simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h2
                  split_ifs at h2 <;> omega
                omega
              · apply Finset.sup'_le; intro i _
                have h1 : h T i - (d v (port i) : ℤ) ≤ lo T v :=
                  Finset.le_sup' (fun j => h T j - (d v (port j) : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
            have hhi_step : ∀ v, hi T v - 1 ≤ hi (T + 1) v ∧ hi (T + 1) v ≤ hi T v := by
              intro v
              refine ⟨?_, ?_⟩
              · apply Finset.le_inf'; intro i _
                have h1 : hi T v ≤ h T i + (d (port i) v : ℤ) :=
                  Finset.inf'_le (fun j => h T j + (d (port j) v : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
              · apply Finset.le_inf'; intro i _
                have h1 : hi (T + 1) v ≤ h (T + 1) i + (d (port i) v : ℤ) :=
                  Finset.inf'_le (fun j => h (T + 1) j + (d (port j) v : ℤ)) (Finset.mem_univ i)
                have h2 := hh_step i
                simp only [hdir, Bool.false_eq_true, ↓reduceIte] at h2
                split_ifs at h2 <;> omega
            have hy_step : ∀ v, y (T + 1) v = if v ∈ R then y T v - 1 else y T v := by
              intro v
              have ⟨h1, h2⟩ := hlo_le_y_le_hi T (by omega) v
              have hlh := hlo_le_hi (T + 1) hT v
              have ⟨hlo1, hlo2⟩ := hlo_step v
              have ⟨hhi1, hhi2⟩ := hhi_step v
              have hys := hy_succ T v
              simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
              split_ifs <;> omega
            obtain ⟨seg, hslen, hsf, hsnd, hsmem, hsoff, hsval⟩ :=
              build_drop hf R.card R rfl (y T) (y (T + 1)) hy_step (hy_adj T) (hy_adj (T + 1)) hR_nf hbase_step
            have hsum_card : ((List.finRange n).map (fun v => (y (T + 1) v - y T v).natAbs)).sum = R.card := by
              have h1 : ∀ v, (y (T + 1) v - y T v).natAbs = if v ∈ R then 1 else 0 := by
                intro v; rw [hy_step v]; split_ifs <;> omega
              simp_rw [h1]
              have hgen : ∀ (M : List (Fin n)), M.Nodup →
                  (M.map (fun v => if v ∈ R then (1 : ℕ) else 0)).sum = (M.toFinset ∩ R).card := by
                intro M hnd
                induction M with
                | nil => simp
                | cons a rest ih =>
                  rw [List.nodup_cons] at hnd
                  simp only [List.map_cons, List.sum_cons, ih hnd.2, List.toFinset_cons]
                  by_cases haR : a ∈ R
                  · have hnot : a ∉ rest.toFinset ∩ R := by simp [hnd.1]
                    have hins : insert a rest.toFinset ∩ R = insert a (rest.toFinset ∩ R) := by
                      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hx, hxR⟩
                        · exact Or.inl rfl
                        · exact Or.inr ⟨hx, hxR⟩
                      · rintro (rfl | ⟨hx, hxR⟩)
                        · exact ⟨Or.inl rfl, haR⟩
                        · exact ⟨Or.inr hx, hxR⟩
                    rw [if_pos haR, hins, Finset.card_insert_of_notMem hnot]
                    omega
                  · have hno : insert a rest.toFinset ∩ R = rest.toFinset ∩ R := by
                      ext x; simp only [Finset.mem_inter, Finset.mem_insert]
                      constructor
                      · rintro ⟨rfl | hx, hxR⟩
                        · exact (haR hxR).elim
                        · exact ⟨hx, hxR⟩
                      · rintro ⟨hx, hxR⟩; exact ⟨Or.inr hx, hxR⟩
                    rw [if_neg haR, hno]
                    omega
              rw [hgen (List.finRange n) (List.nodup_finRange n)]
              congr 1; ext v; simp [List.mem_finRange]
            refine ⟨seg, by rw [hslen, hsum_card], ?_, ?_, hsval⟩
            · have hfm := filterMap_seg_single hinj seg hsf hsnd (fun i => by rw [hsmem, hR_ports])
              rw [hfm]
              congr 1
              exact Prod.ext rfl hdir.symm
            · intro v; rw [hsoff v, hy_step v]; split_ifs <;> omega
        obtain ⟨seg, hslen, hsfm, hsoff, hsval⟩ := hseg_exists
        refine ⟨u₁ ++ seg, ?_, ?_, ?_, ?_⟩
        · rw [List.length_append, hlen₁, hslen, List.range_succ, List.map_append, List.sum_append]
          simp
        · rw [List.filterMap_append, hfm₁, hsfm, List.take_succ_eq_append_getElem hTlt]
        · intro v
          rw [List.length_append, offsetL_append_right, hoff₁ v, hsoff v]
        · intro s hs
          rw [List.length_append] at hs
          by_cases hs1 : s ≤ u₁.length
          · have heq : ∀ v, offsetL n (u₁ ++ seg) s v = offsetL n u₁ s v :=
              fun v => offsetL_append_left u₁ seg hs1 v
            simp_rw [heq]
            exact hval₁ s hs1
          · let s' := s - u₁.length
            have hs_eq : s = u₁.length + s' := by omega
            have heq : ∀ v, offsetL n (u₁ ++ seg) s v = y T v + offsetL n seg s' v := by
              intro v
              rw [hs_eq, offsetL_append_right, hoff₁ v]
            simp_rw [heq]
            exact hsval s' (by omega)
    obtain ⟨u, hulen, hufm, _, huval⟩ := hbuild w.length le_rfl
    rw [List.take_length] at hufm
    exact ⟨u, by omega, hufm, huval⟩

def heightColor {n : ℕ} (H : Fin n → ℤ) (v : Fin n) : Fin 3 :=
  ⟨((H v) % 3).toNat, by omega⟩

theorem edgeInitHeight {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {H : Fin n → ℤ} (hH : ∀ v z, G.Adj v z → |H v - H z| = 1)
    {a b : Fin n} (he : G.Adj a b) :
    2 * (initD n G (heightColor H) a b : ℤ) = 1 + H a - H b := by
  have h := hH a b he
  rw [abs_eq (by omega)] at h
  have hn := G.ne_of_adj he
  simp only [initD, hn, he, ↓reduceIte]
  split <;> rename_i hh <;> change _ at hh
  all_goals dsimp [heightColor] at hh
  all_goals rcases h with h | h <;> omega

theorem heightDiffWalk {n : ℕ} {G : SimpleGraph (Fin n)} {H : Fin n → ℤ}
    (hH : ∀ v z, G.Adj v z → |H v - H z| = 1) {a b : Fin n}
    (p : G.Walk a b) : H a - H b ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons u v w he p ih =>
    have h := hH u v he
    have := le_abs_self (H u - H v)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem heightDistance {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (cg : G.Connected) {H : Fin n → ℤ} (hH : ∀ v z, G.Adj v z → |H v - H z| = 1)
    (a b : Fin n) :
    2 * (distD n G (heightColor H) a b : ℤ) = (G.dist a b : ℤ) + H a - H b := by
  let f := heightColor H
  have hinit : ∀ i j, (G.dist i j : ℤ) + H i - H j ≤ 2 * (initD n G f i j : ℤ) := by
    intro i j
    by_cases hij : i = j
    · subst j; simp [initD]
    by_cases he : G.Adj i j
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr he]
      exact le_of_eq (edgeInitHeight hH he).symm
    obtain ⟨p, hp, hl⟩ := cg.exists_path_of_dist i j
    have hlen := hp.support_nodup.length_le_card
    rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at hlen
    have hsign := heightDiffWalk hH p
    simp only [initD, hij, he, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    omega
  have hfold : ∀ (L : List (Fin n)) (D : Fin n → Fin n → ℕ),
      (∀ i j, (G.dist i j : ℤ) + H i - H j ≤ 2 * (D i j : ℤ)) →
      ∀ i j, (G.dist i j : ℤ) + H i - H j ≤ 2 * ((L.foldl fwStep D) i j : ℤ) := by
    intro L
    induction L with
    | nil => intro D h; exact h
    | cons t r ih =>
      intro D h
      apply ih
      intro i j
      have h1 := h i j
      have h2 := h i t
      have h3 := h t j
      have ht : G.dist i j ≤ G.dist i t + G.dist t j := cg.dist_triangle
      simp only [fwStep]
      omega
  have lower := hfold (List.finRange n) (initD n G f) hinit a b
  have hw : ∀ {i j} (p : G.Walk i j), 2 * (distD n G f i j : ℤ) ≤ (p.length : ℤ) + H i - H j := by
    intro i j p
    induction p with
    | nil => simp [distD_self]
    | @cons x y z he rest ih =>
      have htri := distD_tri G f x y z
      have hnear := distD_le_init G f x y
      have heq : 2 * (initD n G f x y : ℤ) = 1 + H x - H y := edgeInitHeight hH he
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  obtain ⟨pp, hlen⟩ := cg.exists_walk_length_eq_dist a b
  have upper := hw pp
  rw [hlen] at upper
  change (G.dist a b : ℤ) + H a - H b ≤ 2 * (distD n G f a b : ℤ) at lower
  exact le_antisymm upper lower
def legal {n : ℕ} (G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (u : List (Fin n × Bool)) : Prop :=
  ∀ j ≤ u.length, ∀ v z, G.Adj v z →
    (H v + 2 * offsetL n u j v) % 3 ≠ (H z + 2 * offsetL n u j z) % 3

def checkpoint {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (H : Fin n → ℤ)
    (s t : Fin (k+1) → ℤ) (B : ℕ) : Prop :=
  ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal G H u ∧
    ∃ j ≤ u.length, ∀ i, s i ≤ offsetL n u j (p i) ∧ offsetL n u u.length (p i) ≤ -(t i)

def trace {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n) (H : Fin n → ℤ)
    (w : List (Fin (k+1) × Bool)) (B : ℕ) : Prop :=
  ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal G H u ∧ u.filterMap (projPort p) = w

theorem checkpoint_of_trace {k n₁ n₂ : ℕ} {G₁ : SimpleGraph (Fin n₁)} {G₂ : SimpleGraph (Fin n₂)}
    {p₁ : Fin (k+1) → Fin n₁} {p₂ : Fin (k+1) → Fin n₂}
    (hp₁ : Function.Injective p₁) (hp₂ : Function.Injective p₂)
    {H₁ : Fin n₁ → ℤ} {H₂ : Fin n₂ → ℤ}
    (htr : ∀ w B, trace G₁ p₁ H₁ w B → trace G₂ p₂ H₂ w B)
    (s t : Fin (k+1) → ℤ) (B : ℕ) :
    checkpoint G₁ p₁ H₁ s t B → checkpoint G₂ p₂ H₂ s t B := by
  rintro ⟨u, huB, huL, j, hj, hs⟩
  let w := u.filterMap (projPort p₁)
  let v := (u.take j).filterMap (projPort p₁)
  let rest := (u.drop j).filterMap (projPort p₁)
  have hwr : w = v ++ rest := by
    dsimp [w, v, rest]
    rw [← List.filterMap_append, List.take_append_drop]
  obtain ⟨z, hzB, hzL, hzw⟩ := htr w B ⟨u, huB, huL, rfl⟩
  obtain ⟨τ, _, _, _, hτ⟩ := exists_take_filterMap (projPort p₂) z
  have hvt : v.length ≤ (z.filterMap (projPort p₂)).length := by
    rw [hzw, hwr, List.length_append]
    omega
  have hτv := hτ v.length hvt
  rw [hzw, hwr, List.take_left] at hτv
  let j' := min (τ v.length) z.length
  have htake : z.take j' = z.take (τ v.length) := by
    dsimp [j']
    by_cases h : τ v.length ≤ z.length
    · rw [min_eq_left h]
    · rw [min_eq_right (by omega), List.take_length, List.take_of_length_le (by omega)]
  refine ⟨z, hzB, hzL, j', Nat.min_le_right _ _, ?_⟩
  intro i
  have h1 := offsetL_filterMap_port hp₁ (u.take j) i
  have h2 := offsetL_filterMap_port hp₂ (z.take j') i
  rw [htake, hτv] at h2
  have he : offsetL n₂ z j' (p₂ i) = offsetL n₁ u j (p₁ i) := by
    dsimp [offsetL]
    rw [htake]
    exact h2.symm.trans h1
  have f1 := offsetL_filterMap_port hp₁ u i
  have f2 := offsetL_filterMap_port hp₂ z i
  rw [hzw] at f2
  have hend : offsetL n₂ z z.length (p₂ i) = offsetL n₁ u u.length (p₁ i) := by
    simp only [offsetL, List.take_length]
    exact f2.symm.trans f1
  rw [he, hend]
  exact hs i

end King633

namespace King633

abbrev Sig (k : ℕ) := (Fin (k+1) → ℕ) × (Fin (k+1) → ℕ)

noncomputable def label {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n)
    (H : Fin n → ℤ) (v : Fin n) : Sig k :=
  (fun i => (((G.dist (p i) v : ℤ) + H v - H (p i)) / 2).toNat,
   fun i => (((G.dist (p i) v : ℤ) - H v + H (p i)) / 2).toNat)

theorem label_eq_dir {k n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (p : Fin (k+1) → Fin n) (cg : G.Connected) {H : Fin n → ℤ}
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1) (v : Fin n) (i : Fin (k+1)) :
    (label G p H v).1 i = distD n G (heightColor H) v (p i) ∧
    (label G p H v).2 i = distD n G (heightColor H) (p i) v := by
  have hl := heightDistance cg hH v (p i)
  have hr := heightDistance cg hH (p i) v
  rw [(G.dist_comm : G.dist v (p i) = G.dist (p i) v)] at hl
  dsimp [label]
  constructor <;> omega

theorem directed_zero {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (cg : G.Connected) {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    {u v : Fin n}
    (h : distD n G (heightColor H) u v = 0) (h' : distD n G (heightColor H) v u = 0) : u=v := by
  have h1 := heightDistance cg hH u v
  have h2 := heightDistance cg hH v u
  rw [(G.dist_comm : G.dist v u = G.dist u v)] at h2
  exact cg.dist_eq_zero_iff.mp (by omega)

theorem label_zero {n k : ℕ} {G : SimpleGraph (Fin n)}
    (cg : G.Connected) {H : Fin n → ℤ} (hH : ∀ u v, G.Adj u v → |H u - H v| = 1)
    (p : Fin (k+1) → Fin n) (v : Fin n) (i : Fin (k+1)) :
    ((label G p H v).1 i = 0 ∧ (label G p H v).2 i = 0) ↔ v = p i := by
  classical
  rcases label_eq_dir p cg hH v i with ⟨h,h'⟩
  rw [h,h']
  constructor
  · exact fun ⟨a,b⟩ => directed_zero cg hH a b
  · rintro rfl
    simp [distD_self]

def lowW {k : ℕ} (w : List (Fin (k+1) × Bool)) (t : ℕ) (sig : Sig k) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => offsetL (k+1) w t i - (sig.1 i : ℤ))
def highW {k : ℕ} (w : List (Fin (k+1) × Bool)) (t : ℕ) (sig : Sig k) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => offsetL (k+1) w t i + (sig.2 i : ℤ))
def stateW {k : ℕ} (w : List (Fin (k+1) × Bool)) (t : ℕ) (sig : Sig k) : ℤ :=
  (List.range t).foldl (fun a j => min (highW w (j+1) sig) (max (lowW w (j+1) sig) a)) 0
def stepW {k : ℕ} (w : List (Fin (k+1) × Bool)) (t : ℕ) (sig : Sig k) : ℕ :=
  (stateW w (t+1) sig - stateW w t sig).natAbs

noncomputable def fitW {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n)
    (H : Fin n → ℤ) (w : List (Fin (k+1) × Bool)) : Prop :=
  ∀ t ≤ w.length, ∀ i j,
    offsetL (k+1) w t j - offsetL (k+1) w t i ≤ ((label G p H (p i)).1 j : ℤ)
noncomputable def costW {k n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin (k+1) → Fin n)
    (H : Fin n → ℤ) (w : List (Fin (k+1) × Bool)) : ℕ :=
  ((List.range w.length).map (fun t =>
    ((List.finRange n).map (fun v => stepW w t (label G p H v))).sum)).sum

theorem trace_shape {k n : ℕ} {G : SimpleGraph (Fin n)} (p : Fin (k+1) → Fin n)
    (cg : G.Connected) (hp : Function.Injective p) {H : Fin n → ℤ}
    (hH : ∀ u v, G.Adj u v → |H u - H v| = 1) (w : List (Fin (k+1) × Bool)) (B : ℕ) :
    trace G p H w B ↔ fitW G p H w ∧ costW G p H w ≤ B := by
  classical
  let f := heightColor H
  let d := distD n G f
  have hpi (v : Fin n) (i : Fin (k+1)) :
      (label G p H v).1 i = d v (p i) ∧ (label G p H v).2 i = d (p i) v := label_eq_dir p cg hH v i
  have hf : ∀ u v, G.Adj u v → f u ≠ f v := by
    intro u v he h
    have hr := congrArg Fin.val h
    change (H u % 3).toNat = (H v % 3).toNat at hr
    have ha := hH u v he
    rw [abs_eq (by omega)] at ha
    rcases ha with h|h <;> omega
  have hcol (v z : Fin n) (a b : ℤ) :
      colF f v a ≠ colF f z b ↔ (H v + 2*a)%3 ≠ (H z + 2*b)%3 := by
    apply not_congr
    rw [Fin.ext_iff]
    change ((((H v % 3).toNat : ℤ) + 2*a)%3).toNat % 3 =
      ((((H z % 3).toNat : ℤ) + 2*b)%3).toNat % 3 ↔ _
    omega
  have htrace : trace G p H w B ↔ ∃ u : List (Fin n × Bool), u.length ≤ B ∧
      u.filterMap (projPort p) = w ∧
      ∀ t ≤ u.length, (∀ _ : Fin n, true = true) ∧
      ∀ v z, G.Adj v z → colF f v (offsetL n u t v) ≠ colF f z (offsetL n u t z) := by
    constructor
    · rintro ⟨u,hu,hl,hm⟩
      exact ⟨u,hu,hm,fun t ht => ⟨fun _ => rfl,fun v z he => (hcol ..).2 (hl t ht v z he)⟩⟩
    · rintro ⟨u,hu,hm,hl⟩
      exact ⟨u,hu,fun t ht v z he => (hcol ..).1 ((hl t ht).2 v z he),hm⟩
  apply htrace.trans
  apply (main_proof n k G p f (fun _ _ => true) cg hp (fun _ => rfl) hf w B).trans
  dsimp only
  let X : Fin n → Sig k := label G p H
  have hlabel (v : Fin n) : X v = (fun i => d v (p i), fun i => d (p i) v) :=
    Prod.ext (funext fun i => (hpi v i).1) (funext fun i => (hpi v i).2)
  let lb := fun t v => lowW w t (X v)
  let ub := fun t v => highW w t (X v)
  have hlo (t v) : lb t v = Finset.univ.sup' Finset.univ_nonempty
      (fun i => offsetL (k+1) w t i - (d v (p i) : ℤ)) := by simp [lb,lowW,hlabel]
  have hhi (t v) : ub t v = Finset.univ.inf' Finset.univ_nonempty
      (fun i => offsetL (k+1) w t i + (d (p i) v : ℤ)) := by simp [ub,highW,hlabel]
  let S : Fin n → Sig k := fun v => (fun i => d v (p i), fun i => d (p i) v)
  have hXS : X = S := funext hlabel
  have hc : ((List.range w.length).map (fun t =>
      ((List.finRange n).map (fun v => stepW w t (S v))).sum)).sum = costW G p H w := by
    change _ = ((List.range w.length).map (fun t =>
      ((List.finRange n).map (fun v => stepW w t (X v))).sum)).sum
    rw [hXS]
  apply and_congr _ (by rw [← hc]; rfl)
  constructor
  · intro h t ht i j
    rw [(hpi (p i) j).1]
    exact (h t ht).1 i j
  · intro h t ht
    have hport (i j : Fin (k+1)) :
        offsetL (k+1) w t j - offsetL (k+1) w t i ≤ (d (p i) (p j) : ℤ) := by
      rw [← (hpi (p i) j).1]
      exact h t ht i j
    refine ⟨hport, ?_⟩
    intro v
    refine ⟨lb t v, (hlo t v).ge, ?_, ?_, fun _ _ _ => rfl⟩
    · rw [hlo]
      apply Finset.sup'_le
      intro i _
      apply Finset.le_inf'
      intro j _
      change offsetL (k+1) w t i - (d v (p i) : ℤ) ≤ offsetL (k+1) w t j + (d (p j) v : ℤ)
      have hpij := hport j i
      have hTriangle : d (p j) (p i) ≤ d (p j) v + d v (p i) := distD_tri G f _ _ _
      omega
    · rintro ⟨z,hz,ha,hb⟩
      exact (hz (directed_zero cg hH hb ha)).elim

end King633


namespace K644P

theorem walkParity {n : Nat} {F : SimpleGraph (Fin n)} {H : Fin n → Int}
    (hH : ∀ x y, F.Adj x y → |H x-H y|=1) {p q : Fin n} (w : F.Walk p q) :
    ((w.length : Int) + H q - H p)%2=0 := by
  induction w with
  | nil => simp
  | @cons x y z he w ih =>
    have h := (abs_eq (by decide : (0:Int)≤1)).mp (hH x y he)
    simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
    omega

theorem geo {n : Nat} {F : SimpleGraph (Fin n)} {H : Fin n → Int}
    (hH : ∀ x y, F.Adj x y → |H x-H y|=1) {o v} (h : F.Reachable o v) :
    F.dist o v < n ∧ H v - H o ≤ F.dist o v ∧ H o - H v ≤ F.dist o v ∧
      ((F.dist o v : Int) + H v-H o)%2=0 := by
  obtain ⟨w,hp,hd⟩ := h.exists_path_of_dist
  have hn := hp.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support,Fintype.card_fin,hd] at hn
  have h1 := King633.heightDiffWalk hH w
  have h2 := King633.heightDiffWalk hH w.reverse
  rw [SimpleGraph.Walk.length_reverse] at h2
  have parity := walkParity hH w
  omega
end K644P


namespace K646
open King633
def oneTrace {n} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (root : Fin n)
    (w : List Bool) (B : Nat) : Prop := ∃ u : List (Fin n × Bool), u.length ≤ B ∧ legal G H u ∧
      (u.filter (fun a => a.1 == root)).map Prod.snd = w

private theorem proj_one {n} (root : Fin n) (u : List (Fin n × Bool)) :
    (u.filterMap (projPort (fun _ : Fin 1 => root))).map Prod.snd =
    (u.filter (fun a => a.1 == root)).map Prod.snd := by
  induction u with
  | nil => rfl
  | cons e u ih =>
    have hr : List.finRange 1 = [0] := rfl
    by_cases he : root = e.1
    · subst root
      simpa [projPort,hr] using ih
    · simp [List.filterMap_cons,projPort,hr,he,Ne.symm he,ih,List.filter_cons]

theorem one_trace {n} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (root : Fin n)
    (w : List (Fin 1 × Bool)) (B : Nat) :
    trace G (fun _ : Fin 1 => root) H w B ↔ oneTrace G H root (w.map Prod.snd) B := by
  have inj : Function.Injective (Prod.snd : Fin 1 × Bool → Bool) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (Subsingleton.elim _ _) h
  constructor
  · rintro ⟨u,hu,hl,hp⟩
    exact ⟨u,hu,hl,(proj_one root u).symm.trans (congrArg (List.map Prod.snd) hp)⟩
  · rintro ⟨u,hu,hl,hp⟩
    exact ⟨u,hu,hl,List.map_injective_iff.mpr inj ((proj_one root u).trans hp)⟩


end K646


namespace K649C
open scoped Classical
open King633

variable {q n : ℕ} (F : SimpleGraph (Fin n)) (o : Fin n)
    (e : Fin q ≃ {v : Fin n // F.Reachable o v})
abbrev ins (x : Fin q) : Fin n := (e x).val
abbrev subgr := F.comap (ins F o e)
abbrev origin : Fin q := e.symm ⟨o,.refl _⟩
theorem ins_o : ins F o e (origin F o e) = o := by simp [ins,origin]

theorem lifted {u v : Fin n} (walk : F.Walk u v) (ru : F.Reachable o u) (rv : F.Reachable o v) :
    ∃ z : (subgr F o e).Walk (e.symm ⟨u,ru⟩) (e.symm ⟨v,rv⟩), z.length=walk.length := by
  induction walk with
  | nil => exact ⟨.nil,rfl⟩
  | @cons u x v h w ih =>
    obtain ⟨z,hz⟩ := ih (ru.trans h.reachable) rv
    have ha : (subgr F o e).Adj (e.symm ⟨u,ru⟩) (e.symm ⟨x,ru.trans h.reachable⟩) := by
      simpa [subgr,SimpleGraph.comap,ins] using h
    exact ⟨.cons ha z,by simp [hz]⟩

theorem comp_geo (i : Fin q) :
    (subgr F o e).Reachable (origin F o e) i ∧ (subgr F o e).dist (origin F o e) i=F.dist o (ins F o e i) := by
  obtain ⟨w,hw⟩ := (e i).2.exists_walk_length_eq_dist
  obtain ⟨z,hz⟩ := lifted F o e w (.refl _) (e i).2
  have endeq : e.symm ⟨ins F o e i,(e i).2⟩ = i := e.symm_apply_apply i
  have z0 : (subgr F o e).Reachable (origin F o e) i := by simpa [origin] using z.reachable
  refine ⟨z0,le_antisymm ?_ ?_⟩
  · have hbound := ((subgr F o e).dist_le z).trans_eq (hz.trans hw)
    simpa only [endeq] using hbound
  · let f : (subgr F o e) →g F := ⟨ins F o e,fun h=>h⟩
    have hh := f.dist_le z0
    change F.dist (ins F o e (origin F o e)) (ins F o e i) ≤ _ at hh
    rwa [ins_o] at hh

private theorem listsum (d : ℕ) (f : ℕ→ℕ) : ((List.range d).map f).sum = ∑t ∈ Finset.range d,f t := by
  induction d with
  | zero => simp
  | succ d ih => simp [List.range_succ,Finset.sum_range_succ,ih]

noncomputable def unitCost {n : Nat} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (o : Fin n)
    (w : List Bool) (v : Fin n) : Nat :=
  let word := w.map (fun s => ((0 : Fin 1),s))
  ∑ t ∈ Finset.range w.length, stepW word t (label G (fun _ : Fin 1 => o) H v)

theorem trace_connected {n} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (o : Fin n)
    (cg : G.Connected) (hg : ∀ x y, G.Adj x y → |H x-H y|=1) (w : List Bool) (b : Nat) :
    K646.oneTrace G H o w b ↔ (∑ v, unitCost G H o w v)≤b := by
  classical
  let p := fun _ : Fin 1 => o
  let word := w.map (fun s => ((0 : Fin 1),s))
  have hp : Function.Injective p := fun _ _ _ => Subsingleton.elim _ _
  have fe : fitW G p H word := by
    intro t ht i j
    obtain rfl : i=j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
    simp
  have mapw : word.map Prod.snd=w := by simp [word,List.map_map,Function.comp_def]
  have shape := ((K646.one_trace G H o word b).symm.trans (trace_shape p cg hp hg word b))
  rw [mapw,and_iff_right fe] at shape
  apply shape.trans
  have cd : costW G p H word = ∑ v,unitCost G H o w v := by
    unfold costW
    rw [← List.ofFn_id]
    simp only [List.map_ofFn,List.sum_ofFn,listsum, Function.comp_apply,id_eq,List.length_map,word,unitCost,p]
    rw [Finset.sum_comm]
  rw [cd]
end K649C

namespace K649C
open scoped Classical
open King633

theorem filtered_cost {n q : Nat} (F G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n)
    (e : Fin q ≃ {v : Fin n // F.Reachable o v})
    (hg : ∀x y,F.Adj x y → |H x-H y|=1) (same : ∀v,F.Reachable o v → F.dist o v=G.dist o v)
    (w : List Bool) (b : Nat) :
    K646.oneTrace (subgr F o e) (H ∘ ins F o e) (origin F o e) w b ↔
    (∑v ∈ Finset.univ.filter (fun v => F.Reachable o v), unitCost G H o w v) ≤ b := by
  classical
  have cc : (subgr F o e).Connected := by
    letI : Nonempty (Fin q) := ⟨origin F o e⟩
    exact ⟨fun x y => (comp_geo F o e x).1.symm.trans (comp_geo F o e y).1⟩
  apply (trace_connected (subgr F o e) (H ∘ ins F o e) (origin F o e) cc (fun x y h => hg _ _ h) w b).trans
  suffices eq : (∑ v, unitCost (subgr F o e) (H ∘ ins F o e) (origin F o e) w v) =
      ∑v ∈ Finset.univ.filter (fun v => F.Reachable o v),unitCost G H o w v by rw [eq]
  have label_eq (v : Fin q) :
      label (subgr F o e) (fun _ : Fin 1 => origin F o e) (H ∘ ins F o e) v =
      label G (fun _ : Fin 1 => o) H (ins F o e v) := by
    simp only [label,Function.comp_apply,ins_o,(comp_geo F o e v).2,same _ (e v).2]
  have cod (v : Fin q) : unitCost (subgr F o e) (H ∘ ins F o e) (origin F o e) w v =
      unitCost G H o w (ins F o e v) := by simp only [unitCost,label_eq]
  rw [Finset.sum_congr rfl (fun v _ => cod v), Finset.sum_subtype _
    (show ∀v, v∈Finset.univ.filter (fun v => F.Reachable o v) ↔ F.Reachable o v by simp)]
  exact Equiv.sum_comp e (fun v => unitCost G H o w v.val)
end K649C


namespace K649C
open King633
private def observed {n} (u : List (Fin n×Bool)) (o : Fin n) := (u.filter (fun x=>x.1==o)).map Prod.snd
private theorem observe_proj {n k} {p : Fin (k+1) → Fin n} (hp : Function.Injective p)
    (u : List (Fin n×Bool)) (i : Fin (k+1)) :
    observed (u.filterMap (projPort p)) i = observed u (p i) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases h : projPort p a with
    | none =>
      have ha : a.1 ≠ p i := fun z => (projPort_eq_none_iff hp a).mp h i z.symm
      rw [List.filterMap_cons_none h]
      simpa [observed,ha] using ih
    | some b =>
      obtain ⟨h1,h2⟩ := (projPort_eq_some_iff hp a b).mp h
      rw [List.filterMap_cons_some h]
      by_cases hh : b.1=i
      · simp [observed,h1,h2,hh] at *; exact ih
      · have nh := hp.ne hh
        simpa [observed,h1,h2,hh,nh] using ih

theorem restrict_word {n q : Nat} (F : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n)
    (e : Fin q ≃ {v : Fin n // F.Reachable o v}) (hH : ∀ x y,F.Adj x y → |H x-H y|=1)
    (w : List Bool) (b : Nat) :
    K646.oneTrace F H o w b ↔ K646.oneTrace (F.comap (fun j => (e j).1)) (fun j => H (e j).1)
      (e.symm ⟨o,SimpleGraph.Reachable.refl o⟩) w b := by
  classical
  cases q with
  | zero => exact Fin.elim0 (e.symm ⟨o,SimpleGraph.Reachable.refl o⟩)
  | succ k =>
    let p := fun j : Fin (k+1) => (e j).val
    let i := e.symm ⟨o,SimpleGraph.Reachable.refl o⟩
    have hp : Function.Injective p := Subtype.val_injective.comp e.injective
    have hi : p i=o := by simp [p,i]
    constructor
    · rintro ⟨u,ub,ul,uw⟩
      let v := u.filterMap (projPort p)
      refine ⟨v,(List.length_filterMap_le _ _).trans ub,?_,?_⟩
      · obtain ⟨τ,_,mono,hlen,htake⟩ := exists_take_filterMap (projPort p) u
        intro t h x y adj
        have ht (j z) (h1 : j ≤ z) (h2 : z ≤ v.length) : τ j ≤ τ z := by
          induction z with
          | zero =>
            have he : j=0 := by omega
            rw [he]
          | succ z ih =>
            by_cases heq : j=z+1
            · subst j; rfl
            · exact (ih (by omega) (by omega)).trans (mono _ (by change _ < v.length; omega))
        have off (j : Fin (k+1)) : offsetL (k+1) v t j = offsetL n u (τ t) (p j) := by
          unfold offsetL; rw [← offsetL_filterMap_port hp,htake t h]
        change (H (p x)+2*offsetL _ v t x)%3 ≠ (H (p y)+2*offsetL _ v t y)%3
        rw [off,off]; exact ul _ ((ht t v.length h le_rfl).trans hlen) _ _ adj
      · change observed v i=w
        exact (observe_proj hp u i).trans (hi ▸ uw)
    · rintro ⟨v,vb,vl,vw⟩
      let embed := fun a : Fin (k+1) × Bool => (p a.1,a.2)
      let u := v.map embed
      have inv (v : List (Fin (k+1) × Bool)) : (v.map embed).filterMap (projPort p) = v := by
        induction v with
        | nil => rfl
        | cons a vs ih =>
          obtain ⟨j,b'⟩ := a
          rw [List.map_cons,List.filterMap_cons_some (projPort_port hp j b'),ih]
      have back : u.filterMap (projPort p) = v := inv v
      refine ⟨u,by simpa [u] using vb,?_,?_⟩
      · intro t ht x y adj
        have off (j : Fin (k+1)) : offsetL n u t (p j)=offsetL (k+1) v t j := by
          simp [offsetL,u,embed,← List.map_take,List.map_map,Function.comp_def,hp.eq_iff]
        by_cases hr : F.Reachable o x
        · have hs := hr.trans adj.reachable
          let j := e.symm ⟨x,hr⟩; let j' := e.symm ⟨y,hs⟩
          have hj : p j=x := by simp [j,p]
          have hj' : p j'=y := by simp [j',p]
          have adj' : (F.comap p).Adj j j' := by change F.Adj (p j) (p j'); simpa [hj,hj'] using adj
          rw [←hj,←hj',off,off]
          exact vl _ (by simpa [u] using ht) _ _ adj'
        · have hs : ¬ F.Reachable o y := fun h => hr (h.trans adj.symm.reachable)
          have outside (z : Fin n) (hz : ¬F.Reachable o z) : offsetL n u t z=0 := by
            have neq (j : Fin (k+1)) : p j≠z := fun he => hz (he ▸ (e j).property)
            simp [offsetL,u,embed,←List.map_take,List.map_map,Function.comp_def,neq]
          rw [outside x hr,outside y hs]
          have ha := (abs_eq (by decide : (0:Int)≤1)).mp (hH x y adj)
          omega
      · change observed u o=w
        rw [←hi,←observe_proj hp,back]
        exact vw
end K649C

namespace K649C
open scoped Classical
theorem word_price {n} (F G : SimpleGraph (Fin n)) (H : Fin n → ℤ) (o : Fin n)
    (hF : ∀x y,F.Adj x y → |H x-H y|=1) (same : ∀v,F.Reachable o v → F.dist o v=G.dist o v)
    (w : List Bool) (b : Nat) :
    K646.oneTrace F H o w b ↔ (∑v ∈ Finset.univ.filter (fun v => F.Reachable o v),unitCost G H o w v)≤b := by
  classical
  let e := (Fintype.equivFin {v : Fin n // F.Reachable o v}).symm
  exact (restrict_word F H o e hF w b).trans (filtered_cost F G H o e hF same w b)
end K649C


namespace K656
open scoped Classical
open SimpleGraph
noncomputable section

def rootPath {n} {G : SimpleGraph (Fin n)} (cg : G.IsTree) (o v : Fin n) : G.Walk o v :=
  (cg.connected.exists_path_of_dist o v).choose
theorem rootPath_path {n} {G : SimpleGraph (Fin n)} (cg : G.IsTree) (o v : Fin n) :
    (rootPath cg o v).IsPath := (cg.connected.exists_path_of_dist o v).choose_spec.1
theorem rootPath_length {n} {G : SimpleGraph (Fin n)} (cg : G.IsTree) (o v : Fin n) :
    (rootPath cg o v).length = G.dist o v := (cg.connected.exists_path_of_dist o v).choose_spec.2
def sig {n m} {G : SimpleGraph (Fin n)} (cg : G.IsTree) (o : Fin n)
    (bundle : Fin m → Finset (Sym2 (Fin n))) (v : Fin n) : Finset (Fin m) :=
  Finset.univ.filter (fun i => ∃ a ∈ (rootPath cg o v).edges, a ∈ bundle i)
def active {n} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (o : Fin n) :=
  Finset.univ.filter (fun v => (G.dist o v : Int)+H v-H o=0)
def cut {n m} (G : SimpleGraph (Fin n)) (bundle : Fin m → Finset (Sym2 (Fin n)))
    (A : Finset (Fin m)) := G.deleteEdges {a | ∃ i : Fin m, i ∉ A ∧ a ∈ bundle i}

theorem tree_avoids {n} {G : SimpleGraph (Fin n)} (cg : G.IsTree) (D : Set (Sym2 (Fin n)))
    (o v : Fin n) (hr : (G.deleteEdges D).Reachable o v) :
    (∀ a ∈ (rootPath cg o v).edges, a ∉ D) ∧ (G.deleteEdges D).dist o v = G.dist o v := by
  classical
  obtain ⟨p,hp,hl⟩ := hr.exists_path_of_dist
  have eq : p.mapLe (G.deleteEdges_le D) = rootPath cg o v := by
    apply (cg.existsUnique_path o v).unique _ (rootPath_path cg o v)
    exact (Walk.isPath_mapLe _).mpr hp
  have erep := Walk.edges_mapLe_eq_edges (G.deleteEdges_le D) p
  have lrep := Walk.length_mapLe (G.deleteEdges_le D) p
  rw [eq] at erep lrep
  refine ⟨?_,hl.symm.trans (lrep.symm.trans (rootPath_length cg o v))⟩
  rw [erep]
  intro a ha
  have h := p.edges_subset_edgeSet ha
  rw [SimpleGraph.edgeSet_deleteEdges] at h
  exact h.2

theorem reach_iff_sig {n m} {G : SimpleGraph (Fin n)} (cg : G.IsTree) (o v : Fin n)
    (bundle : Fin m → Finset (Sym2 (Fin n))) (A : Finset (Fin m)) :
    (cut G bundle A).Reachable o v ↔ sig cg o bundle v ⊆ A := by
  classical
  constructor
  · intro h i hi
    obtain ⟨a,ha,hb⟩ := (Finset.mem_filter.mp hi).2
    by_contra miss
    exact (tree_avoids cg _ o v h).1 a ha ⟨i,miss,hb⟩
  · intro hs
    apply Walk.reachable ((rootPath cg o v).toDeleteEdges _ ?_)
    intro a ha
    rintro ⟨i,hi,hb⟩
    exact hi (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,hb⟩))

theorem one_cost {n} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (o v : Fin n)
    (cg : G.Connected) (hG : ∀ x y,G.Adj x y → |H x-H y|=1) :
    K649C.unitCost G H o [true] v = if (G.dist o v : Int)+H v-H o=0 then 1 else 0 := by
  classical
  have bounds := K644P.geo hG (cg o v)
  simp [K649C.unitCost, King633.stepW,King633.stateW,King633.lowW,King633.highW,
    King633.offsetL,King633.label,List.range_succ]
  split <;> omega

theorem single_price {n} (F G : SimpleGraph (Fin n)) (H : Fin n → Int) (o : Fin n)
    (cg : G.Connected) (hG : ∀ x y,G.Adj x y → |H x-H y|=1) (sub : F ≤ G)
    (same : ∀v,F.Reachable o v → F.dist o v=G.dist o v) (b : Nat) :
    K646.oneTrace F H o [true] b ↔ (Finset.univ.filter (fun v =>
      F.Reachable o v ∧ (G.dist o v : Int)+H v-H o=0)).card ≤ b := by
  classical
  rw [K649C.word_price F G H o (fun x y a => hG x y (sub a)) same [true] b]
  simp_rw [one_cost G H o _ cg hG]
  rw [← Finset.sum_filter]
  simp [Finset.filter_filter]

theorem price {n m} (G : SimpleGraph (Fin n)) (H : Fin n → Int) (o : Fin n)
    (cg : G.IsTree) (hG : ∀ x y,G.Adj x y → |H x-H y|=1)
    (bundle : Fin m → Finset (Sym2 (Fin n))) (A : Finset (Fin m)) (b : Nat) :
    K646.oneTrace (cut G bundle A) H o [true] b ↔
    ((active G H o).filter (fun v => sig cg o bundle v ⊆ A)).card ≤ b := by
  classical
  rw [single_price (cut G bundle A) G H o cg.connected hG (G.deleteEdges_le _)
    (fun v h => (tree_avoids cg _ o v h).2) b]
  simp only [active,Finset.filter_filter,reach_iff_sig cg o _ bundle A,and_comm]

end
end K656

namespace K656
open SimpleGraph
open scoped Classical
noncomputable section

theorem lastMark {m n} {G : SimpleGraph (Fin n)} (cg : G.IsTree)
    (bundle : Fin m → Finset (Sym2 (Fin n))) {o v} (w : G.Walk o v) (hp : w.IsPath)
    (hn : (sig cg o bundle v).Nonempty) :
    ∃ x y i, s(x,y) ∈ bundle i ∧ G.dist o x < G.dist o y ∧
      i ∈ sig cg o bundle v ∧ sig cg o bundle y = sig cg o bundle v := by
  classical
  induction w using Walk.concatRec with
  | Hnil =>
    rename_i o
    have eq := (cg.existsUnique_path o o).unique (rootPath_path cg o o) hp
    obtain ⟨i,hi⟩ := hn
    rcases (Finset.mem_filter.mp hi).2 with ⟨a,ha,_⟩
    rw [eq] at ha
    simp at ha
  | @Hconcat o u v p h ih =>
    have hp' := ((Walk.isPath_concat h).mp hp).1
    have eq₁ := (cg.existsUnique_path o u).unique (rootPath_path cg o u) hp'
    have eq₂ := (cg.existsUnique_path o v).unique (rootPath_path cg o v) hp
    by_cases hit : ∃i, s(u,v)∈bundle i
    · obtain ⟨i,hi⟩ := hit
      refine ⟨u,v,i,hi,?_,?_,rfl⟩
      · rw [← rootPath_length cg o u, ← rootPath_length cg o v,eq₁,eq₂,Walk.length_concat]
        omega
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,s(u,v),?_,hi⟩
        rw [eq₂,Walk.edges_concat]
        simp
    · have same : sig cg o bundle v = sig cg o bundle u := by
        ext i
        simp only [sig,Finset.mem_filter,Finset.mem_univ,true_and,eq₁,eq₂,
          Walk.edges_concat,List.concat_eq_append,List.mem_append,List.mem_singleton]
        constructor
        · rintro ⟨a,ha,hai⟩
          rcases ha with ha|rfl
          · exact ⟨a,ha,hai⟩
          · exact (hit ⟨i,hai⟩).elim
        · rintro ⟨a,ha,hai⟩
          exact ⟨a,Or.inl ha,hai⟩
      rw [same] at hn ⊢
      exact ih hp' hn

def edgeRead {m n} {G : SimpleGraph (Fin n)} (cg : G.IsTree) (o : Fin n)
    (bundle : Fin m → Finset (Sym2 (Fin n))) (e : Sym2 (Fin n)) : Finset (Fin m) :=
  if h : ∃ y, ∃ x, e=s(x,y) ∧ G.dist o x < G.dist o y then sig cg o bundle h.choose else ∅

theorem edgeRead_spec {m n} {G : SimpleGraph (Fin n)} (cg : G.IsTree) (o : Fin n)
    (bundle : Fin m → Finset (Sym2 (Fin n))) {x y : Fin n} (lt : G.dist o x < G.dist o y) :
    edgeRead cg o bundle s(x,y) = sig cg o bundle y := by
  classical
  have h : ∃ y', ∃ x', s(x,y)=s(x',y') ∧ G.dist o x' < G.dist o y' := ⟨y,x,rfl,lt⟩
  rw [edgeRead,dite_eq_left h]
  obtain ⟨x',eq,lt'⟩ := h.choose_spec
  have hy : h.choose=y := by
    rcases Sym2.eq_iff.mp eq with ⟨_,hy⟩|⟨hx,hy⟩
    · exact hy.symm
    · rw [← hx,← hy] at lt'
      omega
  rw [hy]

theorem edgeCover {m n} {G : SimpleGraph (Fin n)} (cg : G.IsTree) (o : Fin n)
    (bundle : Fin m → Finset (Sym2 (Fin n))) (v : Fin n) (ne : (sig cg o bundle v).Nonempty) :
    ∃ i ∈ sig cg o bundle v, ∃ e∈bundle i, edgeRead cg o bundle e = sig cg o bundle v := by
  obtain ⟨x,y,i,hi,lt,hs,eq⟩ := lastMark cg bundle (rootPath cg o v) (rootPath_path cg o v) ne
  exact ⟨i,hs,s(x,y),hi,(edgeRead_spec cg o bundle lt).trans eq⟩

end
end K656

namespace K656N
open scoped Classical
noncomputable section
variable {X V B : Type*} [Fintype X] [DecidableEq X] [Fintype V] [DecidableEq V] [DecidableEq B]
abbrev seg (P : Finset V) (f : V → Finset X) (U : Finset X) :=
  P.filter (fun v => f v ⊆ U)


theorem realized (E : Finset (Finset X)) (hE : ∀ e∈E, e.card=2)
    (P : Finset V) (f : V → Finset X)
    (count : ∀ U : Finset X, (seg P f U).card=1+U.card+(E.filter (fun e=>e⊆U)).card) :
    (∀ i, ∃v, f v={i}) ∧ (∀ e∈E, ∃v, f v=e) := by
  classical
  have small (U : Finset X) (hu : U.card < 2) : E.filter (fun e => e⊆U) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨aE,aU⟩ := Finset.mem_filter.mp ha
    have hc := Finset.card_le_card aU
    rw [hE a aE] at hc
    omega
  have c0 : (seg P f ∅).card=1 := by rw [count, small ∅ (by simp)]; simp
  have c1 (x : X) : (seg P f {x}).card=2 := by rw [count, small {x} (by simp)]; simp
  constructor
  · intro i
    by_contra! hn
    have le : seg P f {i} ⊆ seg P f ∅ := by
      intro v hv
      obtain ⟨hP,hi⟩ := Finset.mem_filter.mp hv
      have he := Finset.subset_singleton_iff.mp hi
      apply Finset.mem_filter.mpr ⟨hP,?_⟩
      rcases he with he|he <;> simp_all
    have h := Finset.card_le_card le
    rw [c1,c0] at h
    omega
  · intro e he
    obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp (hE e he)
    by_contra! hn
    have hu : seg P f {a,b} ⊆ seg P f {a} ∪ seg P f {b} := by
      intro z hz
      obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hz
      rw [Finset.mem_union]
      by_cases ha : a∈f z
      · left
        apply Finset.mem_filter.mpr ⟨hp,?_⟩
        have hb : b ∉ f z := by
          intro hb
          exact hn z (Finset.Subset.antisymm hz (by simpa using Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)))
        intro k hk
        have : k=a ∨ k=b := by simpa using hz hk
        rcases this with rfl|rfl <;> simp_all
      · right
        apply Finset.mem_filter.mpr ⟨hp,?_⟩
        intro k hk
        have : k=a ∨ k=b := by simpa using hz hk
        rcases this with rfl|rfl <;> simp_all
    have hI : seg P f ∅ ⊆ seg P f {a} ∩ seg P f {b} := by
      intro z hz
      obtain ⟨hp,hz⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hp,hz.trans (Finset.empty_subset _)⟩,
         Finset.mem_filter.mpr ⟨hp,hz.trans (Finset.empty_subset _)⟩⟩
    have hN := Finset.card_le_card hI
    have hU := Finset.card_le_card hu
    have eq := Finset.card_union_add_card_inter (seg P f {a}) (seg P f {b})
    rw [c1,c1] at eq
    rw [c0] at hN
    have hT : 0 < (E.filter (fun e => e ⊆ {a,b})).card :=
        Finset.card_pos.mpr ⟨{a,b},Finset.mem_filter.mpr ⟨he,Finset.Subset.rfl⟩⟩
    rw [count,Finset.card_pair hab] at hU
    omega
theorem capacity (E : Finset (Finset X)) (hE : ∀ e∈E, e.card=2)
    (cap : X → ℕ) (bundle : X → Finset B) (hb : ∀ i, (bundle i).card ≤ cap i)
    (P : Finset V) (f : V → Finset X)
    (count : ∀ U : Finset X, (seg P f U).card=1+U.card+(E.filter (fun e=>e⊆U)).card)
    (decode : B → Finset X)
    (cover : ∀ v, (f v).Nonempty → ∃ i∈f v, ∃ e∈bundle i, decode e=f v) :
    (∀ i, 1≤cap i) ∧ ∀ U : Finset X, (E.filter (fun e=>e⊆U)).card≤U.sum (fun i=>cap i-1) := by
  classical
  obtain ⟨h1,h2⟩ := realized E hE P f count
  have hc (i : X) : 1≤cap i := by
    obtain ⟨v,hv⟩ := h1 i
    obtain ⟨j,hj,a,ha,_⟩ := cover v (by rw [hv]; simp)
    have ji : j=i := by simpa [hv] using hj
    subst j
    exact (Finset.card_pos.mpr ⟨a,ha⟩).trans_le (hb i)
  refine ⟨hc,?_⟩
  intro U
  let one := U.image (fun i => ({i} : Finset X))
  let two := E.filter (fun e=> e⊆U)
  have hdis : Disjoint one two := by
    rw [Finset.disjoint_left]
    intro e he het
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have hh := hE _ (Finset.mem_filter.mp het).1
    simp at hh
  have sub : one ∪ two ⊆ (U.biUnion bundle).image decode := by
    intro S hS
    obtain ⟨sv,ne,sub⟩ : (∃ v,f v=S) ∧ S.Nonempty ∧ S⊆U := by
      rcases Finset.mem_union.mp hS with h|h
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
        exact ⟨h1 i,Finset.singleton_nonempty _,Finset.singleton_subset_iff.mpr hi⟩
      · obtain ⟨he,eU⟩ := Finset.mem_filter.mp h
        exact ⟨h2 S he, Finset.card_pos.mp (by rw [hE _ he]; decide),eU⟩
    obtain ⟨v,rfl⟩ := sv
    obtain ⟨i,hi,a,ha,hd⟩ := cover v ne
    exact Finset.mem_image.mpr ⟨a,Finset.mem_biUnion.mpr ⟨i,sub hi,ha⟩,hd⟩
  have u := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_union_of_disjoint hdis] at u
  have onecard : one.card=U.card := Finset.card_image_of_injective _ (fun a b h => by simpa using h)
  rw [onecard] at u
  have w := (u.trans Finset.card_biUnion_le).trans (Finset.sum_le_sum (fun i _ => hb i))
  have eq : U.sum cap=U.card+U.sum (fun i=>cap i-1) := by
    calc U.sum cap = U.sum (fun i=>1+(cap i-1)) := Finset.sum_congr rfl fun i _=>by have := hc i; omega
         _ = _ := by rw [Finset.sum_add_distrib]; simp
  rw [eq] at w
  exact Nat.le_of_add_le_add_left w

end
end K656N

namespace K656
open scoped Classical
theorem necessary {m N : Nat} (E : Finset (Finset (Fin m))) (cap : Fin m → Nat)
    (he : ∀ e∈E,e.card=2) (G : SimpleGraph (Fin N)) (H : Fin N → Int) (o : Fin N)
    (bundle : Fin m → Finset (Sym2 (Fin N))) (cg : G.IsTree)
    (hH : ∀ x y,G.Adj x y → |H x-H y|=1) (hb : ∀ i, (bundle i).card ≤ cap i)
    (ob : ∀ A : Finset (Fin m), ∀ b : Nat, K646.oneTrace (cut G bundle A) H o [true] b ↔
        1 + A.card + (E.filter (fun e=>e⊆A)).card ≤ b) :
    ((∀ i,1≤cap i) ∧ ∀ U : Finset (Fin m),
      (E.filter (fun e=>e⊆U)).card≤U.sum (fun i=>cap i-1)) ∧ 1+m+E.card≤N := by
  classical
  have c (A : Finset (Fin m)) : ((active G H o).filter (fun v=>sig cg o bundle v ⊆ A)).card =
      1+A.card+(E.filter (fun e=>e⊆A)).card := by
    apply le_antisymm
    · exact (price G H o cg hH bundle A _).mp ((ob A _).mpr (le_refl _))
    · exact (ob A _).mp ((price G H o cg hH bundle A _).mpr (le_refl _))
  refine ⟨K656N.capacity E he cap bundle hb (active G H o) (sig cg o bundle) c
      (edgeRead cg o bundle) (edgeCover cg o bundle),?_⟩
  have a := Finset.card_le_univ ((active G H o).filter (fun v=>sig cg o bundle v ⊆ Finset.univ))
  rw [c] at a
  simpa using a
end K656

namespace K656
open SimpleGraph
open scoped Classical
noncomputable section
def treeModel {m : Nat} (V : Type*) [Fintype V] (E : Finset (Finset (Fin m))) (cap : Fin m → Nat) (r : Nat) : Prop :=
  ∃ (G : SimpleGraph V) (H : V → Int) (o : V) (bundle : Fin m → Finset (Sym2 V)),
    G.IsTree ∧ H o=0 ∧ (∀ v,G.dist o v ≤ r) ∧
    (∀ v z,G.Adj v z → |H v-H z|=1) ∧
    (∀ i,bundle i ⊆ G.edgeFinset ∧ (bundle i).card ≤ cap i) ∧
    (∀ i j,i≠j → Disjoint (bundle i) (bundle j)) ∧
    ∀ A : Finset (Fin m),
      let J := G.deleteEdges {a | ∃ i : Fin m, i∉A ∧ a∈bundle i}
      (∀ v,J.Reachable o v → J.dist o v=G.dist o v) ∧
      (Finset.univ.filter (fun v => J.Reachable o v ∧ (G.dist o v : Int)+H v-H o=0)).card =
        1+A.card+(E.filter (fun e => e ⊆ A)).card
def fits {m : Nat} (E : Finset (Finset (Fin m))) (cap : Fin m → Nat) (n r : Nat) : Prop :=
  ∃ (G : SimpleGraph (Fin n)) (H : Fin n → Int) (o : Fin n) (bundle : Fin m → Finset (Sym2 (Fin n))),
    G.IsTree ∧ H o=0 ∧ (∀ v,G.dist o v ≤ r) ∧
    (∀ v z,G.Adj v z → |H v-H z|=1) ∧
    (∀ i,bundle i ⊆ G.edgeFinset ∧ (bundle i).card ≤ cap i) ∧
    (∀ i j,i≠j → Disjoint (bundle i) (bundle j)) ∧
      ∀ (A : Finset (Fin m)) (b : Nat), K646.oneTrace (cut G bundle A) H o [true] b ↔
        1+A.card+(E.filter (fun e => e ⊆ A)).card ≤ b

theorem transport {m n r : Nat} {V : Type*} [Fintype V] (e : V ≃ Fin n)
    {E : Finset (Finset (Fin m))} {cap : Fin m → Nat} (h : treeModel V E cap r) : fits E cap n r := by
  classical
  obtain ⟨G,H,o,B,ht,ho,hd,hu,hb,hdis,prices⟩ := h
  let G' := G.map e
  let _ : DecidableRel G'.Adj := fun x y => Classical.propDecidable _
  let f : G ≃g G' := SimpleGraph.Iso.map e G
  let H' := fun x => H (e.symm x)
  let edge := e.toEmbedding.sym2Map
  let B' := fun i => (B i).map edge
  have hd' (x : V) : G'.dist (e o) (e x) = G.dist o x := f.dist_eq o x
  have heq (x y : V) : G'.Adj (e x) (e y) ↔ G.Adj x y := f.map_rel_iff
  have hue (x y : Fin n) (ha:G'.Adj x y) : |H' x-H' y|=1 := by
    rcases e.surjective x with ⟨x,rfl⟩
    rcases e.surjective y with ⟨y,rfl⟩
    simpa [H'] using hu x y ((heq x y).mp ha)
  refine ⟨G',H',e o,B',f.isTree_iff.mp ht,by simpa [H'] using ho,?_,hue,?_,?_,?_⟩
  · intro x
    obtain ⟨v,rfl⟩ := e.surjective x
    rw [hd']
    exact hd v
  · intro i
    refine ⟨?_,by simpa [B'] using (hb i).2⟩
    intro a ha
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp ha
    apply SimpleGraph.mem_edgeFinset.mpr
    change edge z ∈ (G.map e.toEmbedding).edgeSet
    rw [SimpleGraph.edgeSet_map]
    exact ⟨z,SimpleGraph.mem_edgeFinset.mp ((hb i).1 hz),rfl⟩
  · intro i j ij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
    exact Finset.disjoint_left.mp (hdis i j ij) ha ((Finset.mem_map' edge).mp hy)
  · intro A b
    let J := G.deleteEdges {a | ∃ i : Fin m,i∉A ∧ a∈B i}
    let J' := cut G' B' A
    let cutiso : J ≃g J' := {
      __ := e
      map_rel_iff' := by
        intro x y
        simp only [J',J,cut,SimpleGraph.deleteEdges_adj,Set.mem_ofPred_eq]
        have key (i) : s(e x,e y) ∈ B' i ↔ s(x,y) ∈ B i := by
          simpa [B',edge,Function.Embedding.sym2Map_apply] using
            (Finset.mem_map' edge (s:=B i) (a:=s(x,y)))
        simp only [heq,key] }
    have jr (x : V) : J'.Reachable (e o) (e x) ↔ J.Reachable o x :=
      SimpleGraph.Iso.reachable_iff (φ:=cutiso) (u:=o) (v:=x)
    have same (x : Fin n) (hx : J'.Reachable (e o) x) : J'.dist (e o) x = G'.dist (e o) x := by
      obtain ⟨v,rfl⟩ := e.surjective x
      exact (cutiso.dist_eq o v).trans (((prices A).1 v ((jr v).mp hx)).trans (hd' v).symm)
    rw [single_price J' G' H' (e o) (f.isTree_iff.mp ht).connected hue (G'.deleteEdges_le _) same b]
    have sets :
        (Finset.univ.filter (fun x => J'.Reachable (e o) x ∧ (G'.dist (e o) x : Int)+H' x-H' (e o)=0)) =
        (Finset.univ.filter (fun x => J.Reachable o x ∧ (G.dist o x : Int)+H x-H o=0)).map e.toEmbedding := by
      ext v
      obtain ⟨x,rfl⟩ := e.surjective v
      simp [jr,hd',H']
    rw [sets,Finset.card_map,(prices A).2]
theorem concretize {m : Nat} {E : Finset (Finset (Fin m))} {cap : Fin m → Nat}
    (h : treeModel (Option (Fin m ⊕ ↥E)) E cap 2) :
    fits E cap (1+m+E.card) 2 := by
  classical
  apply transport (Fintype.equivFinOfCardEq ?_) h
  simp [Fintype.card_option,Fintype.card_sum]
  omega
end
end K656

namespace K29D656

theorem orient {m : Nat} (E : Finset (Finset (Fin m))) (cap : Fin m → Nat)
    (hHall : ∀ U : Finset (Fin m), (E.filter (fun e => e ⊆ U)).card ≤ ∑ i ∈ U, (cap i - 1)) :
    ∃ charge : (e : ↑E) → Fin m, (∀ e, charge e ∈ e.val) ∧
      ∀ i, (Finset.univ.filter (fun e : ↑E => charge e = i)).card ≤ cap i - 1 := by
  classical
  let slots (U : Finset (Fin m)) : Finset (Σ _ : Fin m, Nat) :=
    U.sigma (fun i => Finset.range (cap i - 1))
  have hall (T : Finset (↑E)) : T.card ≤ (T.biUnion (fun e => slots e.val)).card := by
    let U := T.biUnion (fun e => e.val)
    have h1 : T.card ≤ (E.filter (fun e => e ⊆ U)).card := by
      apply Finset.card_le_card_of_injOn Subtype.val
      · intro e he
        exact Finset.mem_filter.mpr ⟨e.property, fun i hi => Finset.mem_biUnion.mpr ⟨e, he, hi⟩⟩
      · exact Subtype.val_injective.injOn
    have h2 : T.biUnion (fun e => slots e.val) = slots U := by
      ext p
      simp only [Finset.mem_biUnion, slots, U, Finset.mem_sigma]
      constructor
      · rintro ⟨e, hT, hp, hslot⟩
        exact ⟨⟨e, hT, hp⟩, hslot⟩
      · rintro ⟨⟨e, hT, hp⟩, hslot⟩
        exact ⟨e, hT, hp, hslot⟩
    rw [h2]
    simpa [slots, Finset.card_sigma] using h1.trans (hHall U)
  obtain ⟨sel, hinj, hsel⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' (fun e : ↑E => slots e.val)).mp hall
  have hs (e : ↑E) := Finset.mem_sigma.mp (hsel e)
  refine ⟨fun e => (sel e).1, fun e => (hs e).1, ?_⟩
  intro i
  apply Finset.card_range (cap i - 1) ▸ Finset.card_le_card_of_injOn (fun e => (sel e).2) ?_ ?_
  · intro e he
    have heq := (Finset.mem_filter.mp he).2
    simpa [← heq] using (hs e).2
  · intro e he f hf h
    apply hinj
    exact Sigma.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hf).2.symm) (heq_of_eq h)

end K29D656

namespace K656S
open scoped Classical
variable {m : Nat}
abbrev Y (E : Finset (Finset (Fin m))) := Fin m ⊕ ↑E
abbrev W (E : Finset (Finset (Fin m))) := Option (Y E)
variable {E : Finset (Finset (Fin m))}
def par (p : ↑E → Fin m) : Y E → W E
  | .inl _ => none
  | .inr e => some (.inl (p e))
def lab (c : ↑E → Fin m) : Y E → Fin m
  | .inl i => i
  | .inr e => c e
def ed (p : ↑E → Fin m) (y : Y E) : Sym2 (W E) := s(par p y, some y)
theorem par_ne (p : ↑E → Fin m) (y : Y E) : par p y ≠ some y := by
  cases y <;> simp [par]
theorem inj_ed (p : ↑E → Fin m) : Function.Injective (ed p) := by
  intro x y h
  rcases Sym2.eq_iff.mp h with hh | hh
  · exact Option.some.inj hh.2
  · cases x <;> cases y <;> simp [par] at hh
def net (p c : ↑E → Fin m) (A : Finset (Fin m)) : SimpleGraph (W E) :=
  SimpleGraph.fromEdgeSet {a | ∃ y, lab c y ∈ A ∧ ed p y = a}
theorem adj {p c : ↑E → Fin m} {A : Finset (Fin m)} {v w : W E} :
    (net p c A).Adj v w ↔ ∃ y, lab c y ∈ A ∧
      ((par p y = v ∧ some y = w) ∨ (par p y = w ∧ some y = v)) := by
  rw [net, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨y, hy, he⟩, _⟩
    exact ⟨y,hy,Sym2.eq_iff.mp he⟩
  · rintro ⟨y,hy,h | h⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨y,hy,rfl⟩,par_ne p y⟩
    · obtain ⟨rfl,rfl⟩ := h
      exact ⟨⟨y,hy,Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)⟩,Ne.symm (par_ne p y)⟩
theorem link {p c : ↑E → Fin m} {A : Finset (Fin m)} {y : Y E} (h : lab c y ∈ A) :
    (net p c A).Adj (par p y) (some y) := adj.mpr ⟨y,h,Or.inl ⟨rfl,rfl⟩⟩
def dep : W E → Nat
  | none => 0
  | some (.inl _) => 1
  | some (.inr _) => 2
def ok (p c : ↑E → Fin m) (A : Finset (Fin m)) : W E → Prop
  | none => True
  | some (.inl i) => i ∈ A
  | some (.inr e) => p e ∈ A ∧ c e ∈ A
theorem ok_link {p c : ↑E → Fin m} {A : Finset (Fin m)} {v w : W E}
    (h : (net p c A).Adj v w) : ok p c A v ↔ ok p c A w := by
  rcases adj.mp h with ⟨y,hy,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;>
    cases y <;> simp_all [ok,lab,par]
theorem reach {p c : ↑E → Fin m} {A : Finset (Fin m)} {v : W E} :
    (net p c A).Reachable none v ↔ ok p c A v := by
  constructor
  · intro h
    have hh := (SimpleGraph.reachable_iff_reflTransGen _ _).mp h
    clear h
    induction hh with
    | refl => trivial
    | tail _ he ih => exact (ok_link he).mp ih
  · intro h
    cases v with
    | none => exact .refl _
    | some y =>
      cases y with
      | inl i => exact (link (p:=p) (c:=c) (y:=Sum.inl i) h).reachable
      | inr e =>
        exact ((link (p:=p) (c:=c) (y:=Sum.inl (p e)) h.1).reachable).trans
          (link (p:=p) (c:=c) (y:=Sum.inr e) h.2).reachable
theorem height_adj {p c : ↑E → Fin m} {A : Finset (Fin m)} {v w : W E}
    (h : (net p c A).Adj v w) : |(-(dep v : Int))-(-(dep w : Int))|=1 := by
  rcases adj.mp h with ⟨y,_,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> cases y <;> norm_num [par,dep]
theorem dist_dep {p c : ↑E → Fin m} {A : Finset (Fin m)} {v : W E}
    (h : (net p c A).Reachable none v) : (net p c A).dist none v = dep v := by
  have hv := reach.mp h
  cases v with
  | none => simp [dep]
  | some y =>
    cases y with
    | inl i => exact SimpleGraph.dist_eq_one_iff_adj.mpr (link (p:=p) (c:=c) (y:=Sum.inl i) hv)
    | inr e =>
      have h1 := link (p:=p) (c:=c) (y:=Sum.inl (p e)) hv.1
      have h2 := link (p:=p) (c:=c) (y:=Sum.inr e) hv.2
      simp only [par] at h1 h2
      have t := h2.reachable.dist_triangle_right (none : W E)
      rw [SimpleGraph.dist_eq_one_iff_adj.mpr h1,SimpleGraph.dist_eq_one_iff_adj.mpr h2] at t
      have lower := h.one_lt_dist_of_ne_of_not_adj (by simp) (by
        intro hbad
        rcases adj.mp hbad with ⟨y,_,h'|h'⟩ <;> cases y <;> simp [par] at h')
      change _ = 2
      omega
theorem full_ok (p c : ↑E → Fin m) (v : W E) : ok p c Finset.univ v := by
  cases v with
  | none => trivial
  | some y => cases y <;> simp [ok]
theorem fulltree (p c : ↑E → Fin m) : (net p c Finset.univ).IsTree := by
  classical
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨⟨fun u v => (reach.mpr (full_ok p c u)).symm.trans (reach.mpr (full_ok p c v))⟩,?_⟩
  have hs : (net p c Finset.univ).edgeFinset = Finset.univ.image (ed p) := by
    ext a
    induction a using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeSet,adj]
      simp only [Finset.mem_univ,true_and,Finset.mem_image]
      exact exists_congr fun y => Sym2.eq_iff.symm
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card,hs,
    Finset.card_image_of_injective _ (inj_ed _),Finset.card_univ,Nat.card_eq_fintype_card]
  exact Fintype.card_option.symm
end K656S

namespace K656S
open scoped Classical
variable {m : Nat} {E : Finset (Finset (Fin m))}
noncomputable def bundle (p c : ↑E → Fin m) (i : Fin m) :=
  (Finset.univ.filter (fun y : Y E => lab c y = i)).image (ed p)
theorem edge_in_bundle {p c : ↑E → Fin m} {y : Y E} {i : Fin m} :
    ed p y ∈ bundle p c i ↔ lab c y = i := by
  classical
  constructor
  · intro h
    rcases Finset.mem_image.mp h with ⟨z, hz, he⟩
    obtain rfl := inj_ed p he
    exact (Finset.mem_filter.mp hz).2
  · intro h
    exact Finset.mem_image.mpr ⟨y, by simp [h], rfl⟩
theorem bundle_subset (p c : ↑E → Fin m) (i : Fin m) :
    bundle p c i ⊆ (net p c Finset.univ).edgeFinset := by
  intro a ha
  rcases Finset.mem_image.mp ha with ⟨y, _, rfl⟩
  apply SimpleGraph.mem_edgeFinset.mpr
  apply (SimpleGraph.mem_edgeSet _).mpr
  exact link (by simp)
theorem bundle_disjoint (p c : ↑E → Fin m) (i j : Fin m) (h : i ≠ j) :
    Disjoint (bundle p c i) (bundle p c j) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  rcases Finset.mem_image.mp ha with ⟨y,hy,rfl⟩
  exact h ((Finset.mem_filter.mp hy).2.symm.trans (edge_in_bundle.mp hb))
theorem erase_eq (p c : ↑E → Fin m) (A : Finset (Fin m)) :
    (net p c Finset.univ).deleteEdges {a | ∃ i : Fin m, i ∉ A ∧ a ∈ bundle p c i} = net p c A := by
  ext u v
  rw [SimpleGraph.deleteEdges_adj, adj, adj]
  simp only [Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨y,hy⟩,hn⟩
    have he : ed p y = s(u,v) := Sym2.eq_iff.mpr hy
    refine ⟨y, ?_, hy⟩
    by_contra hb
    exact hn ⟨lab c y,hb,he ▸ edge_in_bundle.mpr rfl⟩
  · rintro ⟨y,hy,hxy⟩
    refine ⟨⟨y,hxy⟩,?_⟩
    rintro ⟨i,hi,hm⟩
    have he : ed p y = s(u,v) := Sym2.eq_iff.mpr hxy
    rw [← he] at hm
    exact hi ((edge_in_bundle.mp hm) ▸ hy)
end K656S

namespace K656S
open scoped Classical

theorem countOK {m : Nat} (E : Finset (Finset (Fin m))) (A : Finset (Fin m)) :
    (Finset.univ.filter (fun v : Option (Fin m ⊕ ↑E) => match v with
      | none => True | some (.inl i) => i ∈ A | some (.inr e) => e.val ⊆ A)).card =
      1 + A.card + (E.filter (fun e => e ⊆ A)).card := by
  classical
  let D := (Finset.univ : Finset (↑E)).filter (fun e => e.val ⊆ A)
  let C := (A.disjSum D).map (Function.Embedding.some)
  have hcard : D.card = (E.filter (fun e => e ⊆ A)).card := by
    rw [← Finset.card_image_of_injective D Subtype.val_injective]
    congr 1
    ext e
    simp [D, and_comm]
  have eq : (Finset.univ.filter (fun v : Option (Fin m ⊕ ↑E) => match v with
    | none => True | some (.inl i) => i ∈ A | some (.inr e) => e.val ⊆ A)) = insert none C := by
    ext v
    cases v with
    | none => simp
    | some v => cases v <;> simp [C,D]
  rw [eq, Finset.card_insert_of_notMem, show C.card = A.card + D.card by simp [C], hcard]
  · omega
  · simp [C]
end K656S

namespace K656S
open scoped Classical
variable {m : Nat} {E : Finset (Finset (Fin m))}
theorem countOKTree (p c : ↑E → Fin m) (A : Finset (Fin m)) (hp : ∀ e : ↑E, e.val = {p e,c e}) :
    (Finset.univ.filter (ok p c A)).card = 1 + A.card + (E.filter (fun e => e ⊆ A)).card := by
  rw [← countOK E A]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases v with
  | none => rfl
  | some y => cases y with
    | inl i => rfl
    | inr e => change (p e ∈ A ∧ c e ∈ A) ↔ e.val ⊆ A; rw [hp e]; exact (Finset.insert_subset_iff.trans (and_congr_right (fun _ => Finset.singleton_subset_iff))).symm

theorem countLab (c : ↑E → Fin m) (i : Fin m) :
    (Finset.univ.filter (fun y : Y E => lab c y = i)).card =
      1 + (Finset.univ.filter (fun e : ↑E => c e = i)).card := by
  classical
  have eq : (Finset.univ.filter (fun y : Y E => lab c y = i)) =
      ({i} : Finset (Fin m)).disjSum (Finset.univ.filter (fun e : ↑E => c e = i)) := by
    ext y
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    cases y with
    | inl v => simp [lab]
    | inr e => simp [lab]

  simp [eq]
end K656S

namespace K656S
open scoped Classical
theorem suffNative {m : Nat} (E : Finset (Finset (Fin m))) (cap : Fin m → Nat)
    (hcard : ∀ e ∈ E, e.card = 2) (hcap : ∀ i, 1 ≤ cap i)
    (hHall : ∀ A : Finset (Fin m), (E.filter (fun e => e ⊆ A)).card ≤ ∑ i ∈ A, (cap i - 1)) :
    ∃ (G : SimpleGraph (W E)) (H : W E → ℤ) (o : W E) (b : Fin m → Finset (Sym2 (W E))),
      G.IsTree ∧ H o = 0 ∧ (∀ v, G.dist o v ≤ 2) ∧
        (∀ v z, G.Adj v z → |H v - H z| = 1) ∧
        (∀ i, b i ⊆ G.edgeFinset ∧ (b i).card ≤ cap i) ∧
        (∀ i j, i ≠ j → Disjoint (b i) (b j)) ∧
        ∀ A : Finset (Fin m),
          let J := G.deleteEdges {a | ∃ i : Fin m, i ∉ A ∧ a ∈ b i}
          (∀ v, J.Reachable o v → J.dist o v = G.dist o v) ∧
          (Finset.univ.filter (fun v => J.Reachable o v ∧ (G.dist o v : Int) + H v - H o = 0)).card =
            1 + A.card + (E.filter (fun e => e ⊆ A)).card := by
  classical
  obtain ⟨c,hc,hbound⟩ := K29D656.orient E cap hHall
  have single (e : ↑E) : ∃ x, e.val.erase (c e) = {x} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_erase_of_mem (hc e),hcard _ e.property]
  choose p hp using single
  have hpair (e : ↑E) : e.val = {p e, c e} := by
    calc
      e.val = insert (c e) (e.val.erase (c e)) := (Finset.insert_erase (hc e)).symm
      _ = {p e, c e} := by rw [hp e, Finset.pair_comm]
  have df (v : W E) : (net p c Finset.univ).dist none v = dep v :=
    dist_dep (reach.mpr (full_ok p c v))
  refine ⟨net p c Finset.univ,fun v => -(dep v : Int),none,bundle p c,fulltree p c,rfl,?_,
    fun _ _ => height_adj,?_,bundle_disjoint p c,?_⟩
  · intro v
    rw [df]
    cases v with
    | none => norm_num [dep]
    | some y => cases y <;> norm_num [dep]
  · intro i
    refine ⟨bundle_subset p c i,?_⟩
    rw [bundle, Finset.card_image_of_injective _ (inj_ed p), countLab]
    have hi := hcap i
    have hb := hbound i
    omega
  · intro A
    dsimp only
    rw [erase_eq]
    refine ⟨fun v hv => (dist_dep hv).trans (df v).symm, ?_⟩
    rw [← countOKTree p c A hpair]
    congr 1
    ext v
    simp [reach,df,dep]
end K656S

namespace K656
theorem rawOff {n} (u : List (Fin n × Bool)) (j : ℕ) (v : Fin n) :
    (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
     ((u.take j).map (fun e => if e.1 = v then (if e.2 then (1:ℤ) else -1) else 0)).sum) =
      King633.offsetL n u j v := by
  unfold King633.offsetL
  congr 1
  apply List.map_congr_left
  intro q _
  by_cases h : q.1=v <;> simp [h]
theorem rawInside {m : Nat} (E : Finset (Finset (Fin m))) (A : Finset (Fin m)) :
    (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
     E.filter (fun e => e ⊆ A)) = E.filter (fun e => e ⊆ A) := by
  ext
  simp
theorem mainClaim : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ m : ℕ, let X := Fin m
  ∀ (E : Finset (Finset X)) (cap : X → ℕ), (∀ e ∈ E, e.card = 2) →
    let inside := fun A : Finset X => (E.filter (fun e => e ⊆ A)).card
    let K := 1 + m + E.card
    let fits := fun (N r : ℕ) =>
      let V := Fin N
      ∃ (G : SimpleGraph V) (H : V → ℤ) (o : V) (bundle : X → Finset (Sym2 V)),
        G.IsTree ∧ H o = 0 ∧ (∀ v, G.dist o v ≤ r) ∧
        (∀ v z, G.Adj v z → |H v - H z| = 1) ∧
        (∀ i, bundle i ⊆ G.edgeFinset ∧ (bundle i).card ≤ cap i) ∧
        (∀ i j, i ≠ j → Disjoint (bundle i) (bundle j)) ∧
        let off := fun (u : List (V × Bool)) (t : ℕ) (v : V) =>
          ((u.take t).map (fun a => if a.1 = v then (if a.2 then (1 : ℤ) else -1) else 0)).sum
        ∀ (A : Finset X) (b : ℕ),
          let J := G.deleteEdges {a | ∃ i : X, i ∉ A ∧ a ∈ bundle i}
          (∃ u : List (V × Bool), u.length ≤ b ∧
            (∀ t ≤ u.length, ∀ v z, J.Adj v z →
              (H v + 2 * off u t v) % 3 ≠ (H z + 2 * off u t z) % 3) ∧
            (u.filter (fun a => a.1 == o)).map Prod.snd = [true]) ↔
          1 + A.card + inside A ≤ b
    let feasible := (∀ i, 1 ≤ cap i) ∧ ∀ U : Finset X,
      inside U ≤ U.sum (fun i => cap i - 1)
    ((∃ N r, fits N r) ↔ feasible) ∧ (feasible → fits K 2) ∧
      ∀ N r, fits N r → K ≤ N) := by
  classical
  intro m
  dsimp only
  intro E cap he
  simp only [rawOff, rawInside]
  let feas := (∀ i, 1 ≤ cap i) ∧ ∀ U : Finset (Fin m),
    (E.filter (fun e => e ⊆ U)).card ≤ U.sum (fun i => cap i - 1)
  change ((∃ N r, fits E cap N r) ↔ feas) ∧ (feas → fits E cap (1+m+E.card) 2) ∧
    ∀ N r, fits E cap N r → 1+m+E.card ≤ N
  have hn (N r : Nat) (h : fits E cap N r) : feas ∧ 1+m+E.card ≤ N := by
    obtain ⟨G,H,o,B,cg,_,_,hH,hB,_,ob⟩ := h
    exact necessary E cap he G H o B cg hH (fun i => (hB i).2) ob
  have hs (hf : feas) : fits E cap (1+m+E.card) 2 :=
    concretize (K656S.suffNative E cap he hf.1 hf.2)
  exact ⟨⟨fun ⟨N,r,h⟩ => (hn N r h).1, fun hf => ⟨_,_,hs hf⟩⟩,
    hs,fun N r h => (hn N r h).2⟩
end K656

end PEqualNP.Outside.L_pcx_656_aux
open PEqualNP.Outside.L_pcx_656_aux

theorem PEqualNP.Outside.L_pcx_656 : (letI : ∀ q : Prop, Decidable q := Classical.propDecidable
∀ m : ℕ, let X := Fin m
  ∀ (E : Finset (Finset X)) (cap : X → ℕ), (∀ e ∈ E, e.card = 2) →
    let inside := fun A : Finset X => (E.filter (fun e => e ⊆ A)).card
    let K := 1 + m + E.card
    let fits := fun (N r : ℕ) =>
      let V := Fin N
      ∃ (G : SimpleGraph V) (H : V → ℤ) (o : V) (bundle : X → Finset (Sym2 V)),
        G.IsTree ∧ H o = 0 ∧ (∀ v, G.dist o v ≤ r) ∧
        (∀ v z, G.Adj v z → |H v - H z| = 1) ∧
        (∀ i, bundle i ⊆ G.edgeFinset ∧ (bundle i).card ≤ cap i) ∧
        (∀ i j, i ≠ j → Disjoint (bundle i) (bundle j)) ∧
        let off := fun (u : List (V × Bool)) (t : ℕ) (v : V) =>
          ((u.take t).map (fun a => if a.1 = v then (if a.2 then (1 : ℤ) else -1) else 0)).sum
        ∀ (A : Finset X) (b : ℕ),
          let J := G.deleteEdges {a | ∃ i : X, i ∉ A ∧ a ∈ bundle i}
          (∃ u : List (V × Bool), u.length ≤ b ∧
            (∀ t ≤ u.length, ∀ v z, J.Adj v z →
              (H v + 2 * off u t v) % 3 ≠ (H z + 2 * off u t z) % 3) ∧
            (u.filter (fun a => a.1 == o)).map Prod.snd = [true]) ↔
          1 + A.card + inside A ≤ b
    let feasible := (∀ i, 1 ≤ cap i) ∧ ∀ U : Finset X,
      inside U ≤ U.sum (fun i => cap i - 1)
    ((∃ N r, fits N r) ↔ feasible) ∧ (feasible → fits K 2) ∧
      ∀ N r, fits N r → K ≤ N) := K656.mainClaim
