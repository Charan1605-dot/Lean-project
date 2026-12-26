import KnotLean.Fox

/-!
# Counting Fox colorings

`count n D` is the number of `n`-colorings of `D`, computed by brute-force enumeration of
all assignments of colors to the edges of `D`.  Because the colorings of equivalent
diagrams are in bijection (`Fox.ReidEquiv.colEquiv`), this number is a Reidemeister
invariant (`ReidEquiv.count_eq`).  Small values can be checked by `decide`.
-/

set_option linter.unusedSectionVars false

namespace KnotLean
namespace Fox

/-! ## A list without repetitions -/

/-- Remove repeated entries. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: l => if x ∈ l then dedup l else x :: dedup l

theorem mem_dedup {x : Nat} {l : List Nat} : x ∈ dedup l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedup]
  | cons y l ih =>
    by_cases hy : y ∈ l
    · simp only [dedup, hy, ite_true, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (rfl | h)
        · exact hy
        · exact h
    · simp [dedup, hy, ih]

theorem nodup_dedup (l : List Nat) : (dedup l).Nodup := by
  induction l with
  | nil => simp [dedup]
  | cons y l ih =>
    by_cases hy : y ∈ l
    · simp only [dedup, hy, ite_true]; exact ih
    · simp only [dedup, hy, ite_false]
      exact List.nodup_cons.mpr ⟨fun h => hy (mem_dedup.mp h), ih⟩

/-! ## Enumerating assignments -/

section
variable {n : Nat} [NeZero n]

/-- All functions `ℕ → Fin n` that vanish outside `L`. -/
def assigns (n : Nat) [NeZero n] : List Nat → List (Nat → Fin n)
  | [] => [fun _ => 0]
  | x :: L => (assigns n L).flatMap (fun f => (List.finRange n).map (fun v => upd f x v))

theorem assigns_zero {L : List Nat} {f : Nat → Fin n} (hf : f ∈ assigns n L) :
    ∀ y, y ∉ L → f y = 0 := by
  induction L generalizing f with
  | nil => simp only [assigns, List.mem_cons, List.mem_nil_iff, or_false] at hf; subst hf; simp
  | cons x L ih =>
    intro y hy
    simp only [assigns, List.mem_flatMap, List.mem_map] at hf
    obtain ⟨g, hg, v, _, rfl⟩ := hf
    rw [List.mem_cons, not_or] at hy
    rw [upd_ne _ _ hy.1]
    exact ih hg y hy.2

theorem mem_assigns {L : List Nat} {f : Nat → Fin n} (hf : ∀ y, y ∉ L → f y = 0) :
    f ∈ assigns n L := by
  induction L generalizing f with
  | nil =>
    simp only [assigns, List.mem_cons, List.mem_nil_iff, or_false]
    funext y; exact hf y (by simp)
  | cons x L ih =>
    simp only [assigns, List.mem_flatMap, List.mem_map]
    refine ⟨upd f x 0, ih ?_, f x, List.mem_finRange _, ?_⟩
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [upd_ne _ _ hyx]; exact hf y (by simp [hyx, hy])
    · funext y
      by_cases hyx : y = x
      · subst hyx; simp
      · rw [upd_ne _ _ hyx, upd_ne _ _ hyx]

theorem nodup_assigns {L : List Nat} (hL : L.Nodup) : (assigns n L).Nodup := by
  induction L with
  | nil => simp [assigns]
  | cons x L ih =>
    rw [List.nodup_cons] at hL
    have ih := ih hL.2
    simp only [assigns]
    rw [List.nodup_iff_pairwise_ne, List.pairwise_flatMap]
    refine ⟨fun f _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine (List.nodup_iff_pairwise_ne.mp (List.nodup_finRange n)).imp ?_
      intro v w hvw he
      apply hvw
      have := congrFun he x
      simpa using this
    · refine (List.nodup_iff_pairwise_ne.mp ih).imp_of_mem ?_
      intro f g hf hg hfg a ha b hb hab
      apply hfg
      simp only [List.mem_map] at ha hb
      obtain ⟨v, _, rfl⟩ := ha
      obtain ⟨w, _, rfl⟩ := hb
      funext y
      by_cases hyx : y = x
      · subst hyx
        rw [assigns_zero hf y hL.1, assigns_zero hg y hL.1]
      · have := congrFun hab y
        rwa [upd_ne _ _ hyx, upd_ne _ _ hyx] at this

/-- The list of all `n`-colorings of `D` (normalised to vanish off `D`). -/
def colList (n : Nat) [NeZero n] (D : Diagram) : List (Nat → Fin n) :=
  (assigns n (dedup (labels D))).filter (fun f => decide (Valid f D))

/-- **The number of Fox `n`-colorings of `D`.** -/
def count (n : Nat) [NeZero n] (D : Diagram) : Nat := (colList n D).length

theorem mem_colList {D : Diagram} {f : Nat → Fin n} :
    f ∈ colList n D ↔ Valid f D ∧ ∀ x, x ∉ labels D → f x = 0 := by
  simp only [colList, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hf, hv⟩
    exact ⟨hv, fun x hx => assigns_zero hf x (fun h => hx (mem_dedup.mp h))⟩
  · rintro ⟨hv, hz⟩
    exact ⟨mem_assigns fun x hx => hz x (fun h => hx (mem_dedup.mpr h)), hv⟩

theorem nodup_colList (D : Diagram) : (colList n D).Nodup := by
  rw [List.nodup_iff_pairwise_ne]
  exact (List.nodup_iff_pairwise_ne.mp (nodup_assigns (nodup_dedup _))).filter _

end

/-! ## Bijections give equal counts -/

/-- A list without repetitions that is contained in another is no longer than it. -/
theorem length_le_of_nodup {α : Type} {l₁ l₂ : List α} (h : l₁.Nodup)
    (hs : ∀ x, x ∈ l₁ → x ∈ l₂) : l₁.length ≤ l₂.length := by
  classical
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    have ha : a ∈ l₂ := hs a (by simp)
    have := ih h.2 (l₂ := l₂.erase a) (fun x hx => (List.mem_erase_of_ne
      (fun e => h.1 (by subst e; exact hx))).mpr (hs x (by simp [hx])))
    rw [List.length_erase_of_mem ha] at this
    have := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

section
variable {n : Nat} [NeZero n]

theorem count_le_of_bij {D D' : Diagram} (b : Bij (Col n D) (Col n D')) :
    count n D ≤ count n D' := by
  classical
  let φ : (Nat → Fin n) → (Nat → Fin n) := fun f =>
    if h : Valid f D ∧ ∀ x, x ∉ labels D → f x = 0 then (b.toFun ⟨f, h⟩).1 else f
  have hφ : ∀ f (h : f ∈ colList n D), φ f = (b.toFun ⟨f, mem_colList.mp h⟩).1 := by
    intro f h
    simp only [φ]
    split
    · rfl
    · exact absurd (mem_colList.mp h) ‹_›
  have hnd : ((colList n D).map φ).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine (List.nodup_iff_pairwise_ne.mp (nodup_colList D)).imp_of_mem ?_
    intro f g hf hg hfg he
    apply hfg
    rw [hφ f hf, hφ g hg] at he
    have := congrArg b.invFun (Subtype.ext he)
    have h' : (⟨f, mem_colList.mp hf⟩ : Col n D) = ⟨g, mem_colList.mp hg⟩ :=
      (b.left_inv _).symm.trans (this.trans (b.left_inv _))
    exact congrArg Subtype.val h'
  have := length_le_of_nodup hnd (by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hy
    rw [hφ f hf]
    exact mem_colList.mpr (b.toFun ⟨f, mem_colList.mp hf⟩).2)
  simpa [count] using this

/-- **The number of `n`-colorings is a Reidemeister invariant, for every `n ≥ 1`.** -/
theorem ReidEquiv.count_eq {D D' : Diagram} (h : ReidEquiv D D') : count n D = count n D' := by
  obtain ⟨b⟩ := ReidEquiv.colEquiv (n := n) h
  exact Nat.le_antisymm (count_le_of_bij b) (count_le_of_bij b.symm)

end

end Fox
end KnotLean
