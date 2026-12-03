import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7571 : ∃ L : Fin 5 → Fin 3 → Bool,
  (∀ i : Fin 5, ∃ c : Fin 3, L i c = false) ∧
  (∀ f : Fin 5 → Fin 3, (∀ i : Fin 5, L i (f i) = true) → ∃ i : Fin 5, f i = f (i + 1)) ∧
  (∀ g : Fin 5 → Fin 3 → Bool,
    ∃ (i : Fin 5) (c1 c2 : Fin 3),
      L i c1 = true ∧ L (i + 1) c2 = true ∧ c1 ≠ c2 ∧ g i c1 = g (i + 1) c2) := by
  let L : Fin 5 → Fin 3 → Bool := fun i c =>
    if i = 0 then decide (c = 0) else if i = 1 then decide (c = 1)
    else if i = 2 then decide (c = 2) else if i = 3 then decide (c ≠ 0)
    else decide (c ≠ 2)
  refine ⟨L, ?_, ?_, ?_⟩
  · unfold L
    decide
  · intro f hf
    by_contra h
    have hn (i : Fin 5) : f i ≠ f (i + 1) := fun e => h ⟨i, e⟩
    have key : ∀ a b c d e : Fin 3, L 0 a = true → L 1 b = true →
        L 2 c = true → L 3 d = true → L 4 e = true →
        c ≠ d → d ≠ e → e ≠ a → False := by
      unfold L
      decide +kernel
    exact key (f 0) (f 1) (f 2) (f 3) (f 4) (hf 0) (hf 1) (hf 2) (hf 3) (hf 4)
      (hn 2) (hn 3) (hn 4)
  · intro g
    by_contra h
    have sep (i : Fin 5) (x y : Fin 3) (a : L i x = true)
        (b : L (i + 1) y = true) (c : x ≠ y) : g i x ≠ g (i + 1) y :=
      fun e => h ⟨i, x, y, a, b, c, e⟩
    have odd : ∀ a b c d e f z : Bool, a ≠ b → b ≠ c → c ≠ d → d ≠ e →
        f ≠ e → f ≠ z → z ≠ a → False := by decide +kernel
    exact odd (g 0 0) (g 1 1) (g 2 2) (g 3 1) (g 4 0) (g 3 2) (g 4 1)
      (sep 0 0 1 rfl rfl (by decide)) (sep 1 1 2 rfl rfl (by decide))
      (sep 2 2 1 rfl rfl (by decide)) (sep 3 1 0 rfl rfl (by decide))
      (sep 3 2 0 rfl rfl (by decide)) (sep 3 2 1 rfl rfl (by decide))
      (sep 4 1 0 rfl rfl (by decide))
