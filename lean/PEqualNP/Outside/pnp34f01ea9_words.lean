import Mathlib

namespace OG.Words

/- 词层引理：含 NF 字母 (none,false) 的词在所有色被 reject。无 sorry。 -/

abbrev L := Option (Fin 3) × Bool

def NF : L := (none, false)

def Acc (w : List L) (c : Fin 3) : Prop :=
  ∀ e ∈ w, e.2 = true ∨ e.1 = some c

theorem nf_rej (w : List L) (h : NF ∈ w) (c : Fin 3) : ¬ Acc w c := by
  intro hacc
  have h1 : NF.2 = false := rfl
  have h2 : NF.1 = none := rfl
  rcases hacc NF h with h0 | h0
  · rw [h1] at h0; simp at h0
  · rw [h2] at h0; simp at h0

theorem nf_mem_append_left (v : List L) (w : List L) (h : NF ∈ v) : NF ∈ v ++ w := by
  exact List.mem_append.mpr (Or.inl h)

theorem nf_mem_append_right (v : List L) (w : List L) (h : NF ∈ w) : NF ∈ v ++ w := by
  exact List.mem_append.mpr (Or.inr h)

/-- 任一含 NF 的词在全部三色被 reject（封装成三色合取）。 -/
theorem nf_rej_all (w : List L) (h : NF ∈ w) : ∀ c : Fin 3, ¬ Acc w c :=
  fun c => nf_rej w h c


def NT : L := (none, true)

theorem nt_acc (c : Fin 3) : Acc [NT] c := by
  intro e he
  rcases List.mem_cons.mp he with rfl | hnil
  · left; rfl
  · cases hnil


theorem single_rej (e : L) (c : Fin 3) (h : ¬ (e.2 = true ∨ e.1 = some c)) :
    ¬ Acc [e] c := fun hacc => h (hacc e List.mem_cons_self)

theorem acc_append_right (w v : List L) (c : Fin 3) (hacc : Acc (w ++ v) c) : Acc v c :=
  fun e he => hacc e (List.mem_append.mpr (Or.inr he))

end OG.Words
