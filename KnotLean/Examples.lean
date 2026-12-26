import KnotLean.Trefoil
import KnotLean.FoxCount
import KnotLean.PDMoves

/-!
# Telling knots and links apart with Fox colorings

Diagrams used here:

* `unknot = [J 0 0]`, `trefoil` (3_1) and `figureEight` (4_1), from `Diagram.lean`;
* `hopf`, the Hopf link, `X[4,1,3,2], X[2,3,1,4]` (Knot Atlas L2a1);
* `unlink2`, `unlink3`: two and three separate crossingless circles.

Results:

* `figureEight_not_unknot` (5-colorings),
* `trefoil_not_figureEight` (3-colorings),
* `hopf_not_unknot` (number of 2-colorings: 4 against 2),
* `hopf_not_unlink2` (number of 3-colorings: 3 against 9),
* `unlink2_not_unlink3` (number of 3-colorings: 9 against 27; nontrivial colorability
  alone cannot see this, since both have nontrivial colorings),
* `trefoil_kink`: the trefoil with an extra kink is `PDEquiv` to the trefoil, a check
  that the PD-code moves of `PDMoves.lean` can actually be used.
-/

namespace KnotLean

/-- The Hopf link, PD code `X[4,1,3,2], X[2,3,1,4]` (Knot Atlas L2a1). -/
def hopf : Diagram := [.X 4 1 3 2, .X 2 3 1 4]

/-- Two separate crossingless circles. -/
def unlink2 : Diagram := [.J 0 0, .J 1 1]

/-- Three separate crossingless circles. -/
def unlink3 : Diagram := [.J 0 0, .J 1 1, .J 2 2]

namespace Fox

/-- The unknot has no nontrivial `n`-coloring, for any `n`. -/
theorem unknot_not_nonTriv (n : Nat) : ¬ NonTriv n unknot := by
  rintro ⟨f, _, h⟩
  apply h
  intro x hx y hy
  simp [unknot, labels, Elem.labels] at hx hy
  rw [hx, hy]

/-- The unknot has exactly `n` colorings, for every `n ≥ 1`. -/
theorem count_unknot (n : Nat) [NeZero n] : count n unknot = n := by
  simp [count, colList, unknot, labels, Elem.labels, dedup, assigns, Valid, Sat]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  simp

/-- A 5-coloring of the figure-eight knot: its four arcs `{1,2}`, `{5,6}`, `{3,4}`,
`{7,8}` get the colors `0, 1, 4, 2`. -/
def figureEightColoring : Nat → Fin 5
  | 3 => 4
  | 4 => 4
  | 5 => 1
  | 6 => 1
  | 7 => 2
  | 8 => 2
  | _ => 0

theorem figureEight_nonTriv5 : NonTriv 5 figureEight := by
  refine ⟨figureEightColoring, ?_, ?_⟩
  · intro e he
    simp only [figureEight, List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  · intro h
    have : figureEightColoring 1 = figureEightColoring 5 :=
      h 1 (by simp [figureEight, labels, Elem.labels])
        5 (by simp [figureEight, labels, Elem.labels])
    exact absurd this (by decide)

end Fox

/-- **The figure-eight knot is not the unknot** (it has a nontrivial 5-coloring). -/
theorem figureEight_not_unknot : ¬ ReidEquiv figureEight unknot := fun h =>
  Fox.unknot_not_nonTriv 5 ((Fox.ReidEquiv.nonTriv_iff h).mp Fox.figureEight_nonTriv5)

/-- **The trefoil is not the figure-eight knot** (only the trefoil is 3-colorable). -/
theorem trefoil_not_figureEight : ¬ ReidEquiv trefoil figureEight := fun h =>
  figureEight_not_nonTriv ((ReidEquiv.nonTriv_iff h).mp trefoil_nonTriv)

/-! ## Counting colorings -/

namespace Fox

theorem count_hopf_two : count 2 hopf = 4 := by decide
theorem count_unknot_two : count 2 unknot = 2 := by decide
theorem count_hopf_three : count 3 hopf = 3 := by decide
theorem count_unlink2_three : count 3 unlink2 = 9 := by decide
theorem count_unlink3_three : count 3 unlink3 = 27 := by decide
theorem count_trefoil_three : count 3 trefoil = 9 := by decide

end Fox

/-- **The Hopf link is not the unknot**: it has 4 colorings mod 2, the unknot has 2. -/
theorem hopf_not_unknot : ¬ ReidEquiv hopf unknot := fun h => by
  have := Fox.ReidEquiv.count_eq (n := 2) h
  rw [Fox.count_hopf_two, Fox.count_unknot_two] at this
  exact absurd this (by decide)

/-- **The Hopf link is not the two-component unlink**: 3 colorings mod 3 against 9. -/
theorem hopf_not_unlink2 : ¬ ReidEquiv hopf unlink2 := fun h => by
  have := Fox.ReidEquiv.count_eq (n := 3) h
  rw [Fox.count_hopf_three, Fox.count_unlink2_three] at this
  exact absurd this (by decide)

/-- **Two circles are not three circles**: 9 colorings mod 3 against 27. -/
theorem unlink2_not_unlink3 : ¬ ReidEquiv unlink2 unlink3 := fun h => by
  have := Fox.ReidEquiv.count_eq (n := 3) h
  rw [Fox.count_unlink2_three, Fox.count_unlink3_three] at this
  exact absurd this (by decide)

/-! ## The PD-code moves in use -/

/-- The trefoil with one extra kink, on the edge between its first and third crossings. -/
def trefoilKink : Diagram := [.X 1 5 2 4, .X 3 1 4 6, .X 5 3 6 7, .X 7 8 8 2]

/-- One genuine PD R1 move and one relabelling turn `trefoilKink` into the trefoil. -/
theorem trefoil_kink : PDEquiv trefoilKink trefoil := by
  have h₁ : PDEquiv trefoilKink [.X 1 5 7 4, .X 3 1 4 6, .X 5 3 6 7] := by
    have := PDStep.r1 (D := [.X 1 5 2 4, .X 3 1 4 6, .X 5 3 6 7]) (k := .X 7 8 8 2)
      (p := 7) (q := 2) (z := 8) (Or.inl rfl) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    exact PDEquiv.step this
  let σ : Nat → Nat := fun n => if n = 2 then 7 else if n = 7 then 2 else n
  have hσ : ∀ n, σ (σ n) = n := by
    intro n; simp only [σ]; split <;> split <;> simp_all <;> omega
  have h₂ : PDEquiv [.X 1 5 7 4, .X 3 1 4 6, .X 5 3 6 7] trefoil := by
    have := PDStep.relabel (D := [.X 1 5 7 4, .X 3 1 4 6, .X 5 3 6 7]) σ σ hσ hσ
    exact PDEquiv.step this
  exact h₁.trans h₂

/-- So the trefoil with a kink is still not the unknot. -/
example : ¬ ReidEquiv trefoilKink unknot := fun h =>
  trefoil_not_unknot (trefoil_kink.reidEquiv.symm.trans h)

end KnotLean
