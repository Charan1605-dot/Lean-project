import KnotLean.Invariance

/-!
# The trefoil is not the unknot
-/

namespace KnotLean

/-- The standard 3-coloring of the trefoil: its three arcs `{4,5}`, `{1,6}`, `{2,3}` get
the three different colors. -/
def trefoilColoring : Nat → Color
  | 1 => 1
  | 6 => 1
  | 2 => 2
  | 3 => 2
  | _ => 0

theorem trefoil_nonTriv : NonTriv trefoil := by
  refine ⟨trefoilColoring, ?_, ?_⟩
  · intro e he
    simp only [trefoil, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  · intro h
    have : trefoilColoring 1 = trefoilColoring 2 :=
      h 1 (by simp [trefoil, labels, Elem.labels]) 2 (by simp [trefoil, labels, Elem.labels])
    exact absurd this (by decide)

theorem unknot_not_nonTriv : ¬ NonTriv unknot := by
  rintro ⟨f, _, h⟩
  apply h
  intro x hx y hy
  simp [unknot, labels, Elem.labels] at hx hy
  rw [hx, hy]

/-- **The trefoil is not Reidemeister equivalent to the unknot.** -/
theorem trefoil_not_unknot : ¬ ReidEquiv trefoil unknot := fun h =>
  unknot_not_nonTriv ((h.nonTriv_iff).mp trefoil_nonTriv)


/-- Sanity check of the PD conventions: the figure-eight knot (determinant 5) is not
3-colorable, as it should be. -/
theorem figureEight_not_nonTriv : ¬ NonTriv figureEight := by
  rintro ⟨f, hf, h⟩
  apply h
  obtain ⟨a₁, a₂⟩ : f 2 = f 1 ∧ f 4 + f 5 = f 2 + f 2 := hf (.X 4 2 5 1) (by simp [figureEight])
  obtain ⟨b₁, b₂⟩ : f 6 = f 5 ∧ f 8 + f 1 = f 6 + f 6 := hf (.X 8 6 1 5) (by simp [figureEight])
  obtain ⟨c₁, c₂⟩ : f 3 = f 4 ∧ f 6 + f 7 = f 3 + f 3 := hf (.X 6 3 7 4) (by simp [figureEight])
  obtain ⟨d₁, d₂⟩ : f 7 = f 8 ∧ f 2 + f 3 = f 7 + f 7 := hf (.X 2 7 3 8) (by simp [figureEight])
  have key : ∀ v₁ v₄ v₅ v₈ : Color,
      v₄ + v₅ = v₁ + v₁ → v₈ + v₁ = v₅ + v₅ → v₅ + v₈ = v₄ + v₄ → v₁ + v₄ = v₈ + v₈ →
      v₄ = v₁ ∧ v₅ = v₁ ∧ v₈ = v₁ := by decide
  rw [a₁] at a₂ d₂; rw [b₁] at b₂ c₂; rw [c₁] at c₂ d₂; rw [d₁] at c₂ d₂
  obtain ⟨e₄, e₅, e₈⟩ := key _ _ _ _ a₂ b₂ c₂ d₂
  have all : ∀ x, (x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8) →
      f x = f 1 := by
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact a₁
    · rw [c₁, e₄]
    · exact e₄
    · exact e₅
    · rw [b₁, e₅]
    · rw [d₁, e₈]
    · exact e₈
  apply allEq_of_const (f 1)
  intro x hx
  apply all
  simp [figureEight, labels, Elem.labels] at hx
  omega

/-! ## Sanity checks: the moves really can be used -/

/-- The one-crossing "figure eight" picture of the unknot, `X[1,2,2,1]`, is equivalent to
the round unknot: one R1 move and one relabelling. -/
example : ReidEquiv [.X 1 2 2 1] unknot := by
  -- R1 inside the empty context: `[X 1 2 2 1] ⇝ [J 1 1]`
  have h₁ : ReidEquiv [.X 1 2 2 1] [.J 1 1] := by
    have := Step.move (D := []) (Move.r1 (k := .X 1 2 2 1) (p := 1) (q := 1) (z := 2)
      (Or.inl rfl) (by decide) (by decide)) (by intro x _ hx; simp [labels] at hx)
      (by intro x _ hx; simp [labels] at hx)
    exact ReidEquiv.step this
  -- swap the labels 0 and 1
  let σ : Nat → Nat := fun n => if n = 0 then 1 else if n = 1 then 0 else n
  have hσ : ∀ n, σ (σ n) = n := by
    intro n; simp only [σ]; split <;> split <;> simp_all <;> omega
  have h₂ : ReidEquiv [.J 1 1] unknot := ReidEquiv.step (Step.relabel σ σ hσ hσ)
  exact h₁.trans h₂

end KnotLean
