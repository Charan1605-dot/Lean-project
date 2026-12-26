import KnotLean.Diagram

/-!
# Fox 3-colorings

A 3-coloring of a diagram assigns a color in `Fin 3` (that is, `ℤ/3`) to every edge so that

* at a crossing, both ends of the over-strand get the same color `o`, and the two ends
  `u₁, u₂` of the under-strand satisfy `u₁ + u₂ = 2 o` (equivalently: the three colors
  meeting at the crossing are all equal or all different);
* at a join, both edges get the same color.

A diagram is *nontrivially 3-colorable* (`NonTriv`) if some valid coloring uses at least
two colors on the edges that occur in it.  For a knot this is the classical
tricolorability.  (For links it is the same notion; a split two-component unlink, for
example, is nontrivially colorable.)
-/

namespace KnotLean

/-- Colors are elements of `ℤ/3`. -/
abbrev Color := Fin 3

/-- Every statement `∀ x : Fin 3, p x` can be decided by trying the three values. -/
instance decForallColor {p : Color → Prop} [DecidablePred p] : Decidable (∀ x, p x) :=
  decidable_of_iff (p 0 ∧ p 1 ∧ p 2) (by
    constructor
    · rintro ⟨h0, h1, h2⟩ ⟨x, hx⟩
      match x, hx with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
    · intro h; exact ⟨h 0, h 1, h 2⟩)

/-- The coloring condition at one element. -/
def Elem.Sat (f : Nat → Color) : Elem → Prop
  | .X a b c d => f b = f d ∧ f a + f c = f b + f b
  | .J a b => f a = f b

/-- `f` is a valid 3-coloring of `D`. -/
def Valid (f : Nat → Color) (D : Diagram) : Prop := ∀ e, e ∈ D → e.Sat f

/-- `f` takes a single value on all labels in `L`. -/
def AllEq (f : Nat → Color) (L : List Nat) : Prop := ∀ x, x ∈ L → ∀ y, y ∈ L → f x = f y

/-- Nontrivial 3-colorability. -/
def NonTriv (D : Diagram) : Prop := ∃ f, Valid f D ∧ ¬ AllEq f (labels D)

/-! ## Basic lemmas -/

theorem mem_labels_cons {x : Nat} {e : Elem} {D : Diagram} :
    x ∈ labels (e :: D) ↔ x ∈ e.labels ∨ x ∈ labels D := by
  simp [labels]

theorem mem_labels {x : Nat} {D : Diagram} : x ∈ labels D ↔ ∃ e, e ∈ D ∧ x ∈ e.labels := by
  induction D with
  | nil => simp [labels]
  | cons e D ih =>
    rw [mem_labels_cons, ih]
    constructor
    · rintro (h | ⟨e', he', hx⟩)
      · exact ⟨e, List.mem_cons_self, h⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', hx⟩
    · rintro ⟨e', he', hx⟩
      rcases List.mem_cons.mp he' with rfl | h
      · exact Or.inl hx
      · exact Or.inr ⟨e', h, hx⟩

theorem mem_labels_append {x : Nat} {D T : Diagram} :
    x ∈ labels (D ++ T) ↔ x ∈ labels D ∨ x ∈ labels T := by
  simp only [mem_labels, List.mem_append]
  constructor
  · rintro ⟨e, he | he, hx⟩
    · exact Or.inl ⟨e, he, hx⟩
    · exact Or.inr ⟨e, he, hx⟩
  · rintro (⟨e, he, hx⟩ | ⟨e, he, hx⟩)
    · exact ⟨e, Or.inl he, hx⟩
    · exact ⟨e, Or.inr he, hx⟩

theorem valid_append {f : Nat → Color} {D T : Diagram} :
    Valid f (D ++ T) ↔ Valid f D ∧ Valid f T := by
  simp only [Valid, List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he

theorem valid_cons {f : Nat → Color} {e : Elem} {D : Diagram} :
    Valid f (e :: D) ↔ e.Sat f ∧ Valid f D := by
  simp only [Valid, List.mem_cons]
  constructor
  · intro h; exact ⟨h e (Or.inl rfl), fun e' he' => h e' (Or.inr he')⟩
  · rintro ⟨h1, h2⟩ e' (rfl | he')
    · exact h1
    · exact h2 e' he'

theorem valid_nil {f : Nat → Color} : Valid f [] := fun _ h => nomatch h

/-- The coloring condition only looks at the labels of the element. -/
theorem sat_congr {f g : Nat → Color} {e : Elem} (h : ∀ x, x ∈ e.labels → f x = g x) :
    e.Sat f ↔ e.Sat g := by
  cases e with
  | X a b c d =>
    simp only [Elem.labels, List.mem_cons, List.mem_nil_iff, or_false] at h
    simp only [Elem.Sat, h a (by simp), h b (by simp), h c (by simp), h d (by simp)]
  | J a b =>
    simp only [Elem.labels, List.mem_cons, List.mem_nil_iff, or_false] at h
    simp only [Elem.Sat, h a (by simp), h b (by simp)]

theorem valid_congr {f g : Nat → Color} {D : Diagram}
    (h : ∀ x, x ∈ labels D → f x = g x) : Valid f D ↔ Valid g D := by
  constructor
  · intro hv e he
    exact (sat_congr fun x hx => h x (mem_labels.mpr ⟨e, he, hx⟩)).mp (hv e he)
  · intro hv e he
    exact (sat_congr fun x hx => h x (mem_labels.mpr ⟨e, he, hx⟩)).mpr (hv e he)

theorem sat_isX {f : Nat → Color} {e : Elem} {u₁ u₂ o₁ o₂ : Nat} (h : IsX e u₁ u₂ o₁ o₂) :
    e.Sat f ↔ (f o₁ = f o₂ ∧ f u₁ + f u₂ = f o₁ + f o₁) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp only [Elem.Sat] <;>
  · generalize f u₁ = A; generalize f u₂ = B; generalize f o₁ = C; generalize f o₂ = D
    revert A B C D; decide

theorem mem_labels_isX {e : Elem} {u₁ u₂ o₁ o₂ x : Nat} (h : IsX e u₁ u₂ o₁ o₂) :
    x ∈ e.labels ↔ (x = u₁ ∨ x = u₂ ∨ x = o₁ ∨ x = o₂) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [Elem.labels] <;> omega

theorem allEq_of_const {f : Nat → Color} {L : List Nat} (c : Color)
    (h : ∀ x, x ∈ L → f x = c) : AllEq f L :=
  fun x hx y hy => (h x hx).trans (h y hy).symm

/-- Update a coloring at one label. -/
def upd (f : Nat → Color) (x : Nat) (v : Color) : Nat → Color :=
  fun y => if y = x then v else f y

@[simp] theorem upd_same (f : Nat → Color) (x : Nat) (v : Color) : upd f x v x = v := by
  simp [upd]

theorem upd_ne (f : Nat → Color) {x y : Nat} (v : Color) (h : y ≠ x) : upd f x v y = f y := by
  simp [upd, h]

/-! ## Local moves preserve nontrivial colorability -/

/-- What a local replacement `T₁ ⇝ T₂` with boundary `bd` has to satisfy for nontrivial
3-colorability to be preserved, in both directions. -/
structure LocalOK (T₁ T₂ : Diagram) (bd : List Nat) : Prop where
  bd_ne : bd ≠ []
  bd₁ : ∀ x, x ∈ bd → x ∈ labels T₁
  bd₂ : ∀ x, x ∈ bd → x ∈ labels T₂
  /-- Every coloring of `T₁` gives a coloring of `T₂` with the same boundary colors. -/
  ext₁₂ : ∀ f, Valid f T₁ → ∃ g, Valid g T₂ ∧ ∀ x, x ∈ bd → g x = f x
  /-- Every coloring of `T₂` gives a coloring of `T₁` with the same boundary colors. -/
  ext₂₁ : ∀ f, Valid f T₂ → ∃ g, Valid g T₁ ∧ ∀ x, x ∈ bd → g x = f x
  /-- A coloring of `T₁` that is constant on the boundary is constant. -/
  const₁ : ∀ f, Valid f T₁ → AllEq f bd → AllEq f (labels T₁)
  /-- A coloring of `T₂` that is constant on the boundary is constant. -/
  const₂ : ∀ f, Valid f T₂ → AllEq f bd → AllEq f (labels T₂)

theorem LocalOK.symm {T₁ T₂ : Diagram} {bd : List Nat} (h : LocalOK T₁ T₂ bd) :
    LocalOK T₂ T₁ bd :=
  ⟨h.bd_ne, h.bd₂, h.bd₁, h.ext₂₁, h.ext₁₂, h.const₂, h.const₁⟩

/-- One direction of the transfer: a nontrivial coloring of `D ++ T₁` gives one of
`D ++ T₂`. -/
theorem LocalOK.transfer {D T₁ T₂ : Diagram} {bd : List Nat} (h : LocalOK T₁ T₂ bd)
    (fr₂ : Fresh D T₂ bd) : NonTriv (D ++ T₁) → NonTriv (D ++ T₂) := by
  rintro ⟨f, hf, hnc⟩
  have ⟨hfD, hfT⟩ := valid_append.mp hf
  obtain ⟨g, hg, hgbd⟩ := h.ext₁₂ f hfT
  let G : Nat → Color := fun x => if x ∈ labels D then f x else g x
  have hGD : ∀ x, x ∈ labels D → G x = f x := fun x hx => by simp [G, hx]
  have hGT : ∀ x, x ∈ labels T₂ → G x = g x := by
    intro x hx
    by_cases hxD : x ∈ labels D
    · simp only [G, hxD, ite_true]; exact (hgbd x (fr₂ x hx hxD)).symm
    · simp [G, hxD]
  have hGbd : ∀ x, x ∈ bd → G x = f x := fun x hx => by
    rw [hGT x (h.bd₂ x hx)]; exact hgbd x hx
  refine ⟨G, valid_append.mpr ⟨(valid_congr hGD).mpr hfD, (valid_congr hGT).mpr hg⟩, ?_⟩
  intro hG
  apply hnc
  obtain ⟨b, hb⟩ : ∃ b, b ∈ bd := by
    cases hbd : bd with
    | nil => exact absurd hbd h.bd_ne
    | cons b _ => exact ⟨b, List.mem_cons_self⟩
  have hb₂ : b ∈ labels (D ++ T₂) := mem_labels_append.mpr (Or.inr (h.bd₂ b hb))
  have hfbd : AllEq f bd := by
    intro x hx y hy
    rw [← hGbd x hx, ← hGbd y hy]
    exact hG x (mem_labels_append.mpr (Or.inr (h.bd₂ x hx)))
      y (mem_labels_append.mpr (Or.inr (h.bd₂ y hy)))
  have hT₁ := h.const₁ f hfT hfbd
  apply allEq_of_const (f b)
  intro x hx
  rcases mem_labels_append.mp hx with hxD | hxT
  · rw [← hGD x hxD, ← hGbd b hb]
    exact hG x (mem_labels_append.mpr (Or.inl hxD)) b hb₂
  · exact hT₁ x hxT b (h.bd₁ b hb)

theorem LocalOK.nonTriv_iff {D T₁ T₂ : Diagram} {bd : List Nat} (h : LocalOK T₁ T₂ bd)
    (fr₁ : Fresh D T₁ bd) (fr₂ : Fresh D T₂ bd) :
    NonTriv (D ++ T₁) ↔ NonTriv (D ++ T₂) :=
  ⟨h.transfer fr₂, h.symm.transfer fr₁⟩

end KnotLean
