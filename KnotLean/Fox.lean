import KnotLean.Invariance

/-!
# Fox `n`-colorings

A Fox `n`-coloring of a diagram assigns a color in `Fin n` (that is, `ℤ/n`) to every
edge so that

* at a crossing, both ends of the over-strand get the same color `o`, and the two ends
  `u₁, u₂` of the under-strand satisfy `u₁ + u₂ = 2 o`;
* at a join, both edges get the same color.

For `n = 3` this is exactly the 3-coloring of `KnotLean.Coloring` (`nonTriv_three_iff`).

This file proves, for **every** `n ≥ 1`, two Reidemeister invariants:

* `ReidEquiv.nonTriv_iff`: having a nontrivial `n`-coloring;
* `ReidEquiv.colEquiv`: the set of `n`-colorings itself, up to a bijection.  From it,
  `ReidEquiv.count_eq`: the **number** of `n`-colorings (`count n D`, computed by
  enumeration) is an invariant.

The proof uses a stronger local condition than `KnotLean.LocalOK`: besides extending
colorings across a move in both directions, the colors of a tangle's interior edges
must be *determined* by its boundary colors (`LocalOK.uniq₁`, `uniq₂`).  That is what
turns "a coloring exists on both sides" into "the colorings on both sides are in
bijection".  The arithmetic is general `ℤ/n` arithmetic, discharged by `grind`.
-/

set_option linter.unusedSectionVars false

namespace KnotLean
namespace Fox

/-! ## Definitions -/

section
variable {n : Nat}

/-- The coloring condition at one element, with colors in `Fin n`. -/
def Sat (f : Nat → Fin n) : Elem → Prop
  | .X a b c d => f b = f d ∧ f a + f c = f b + f b
  | .J a b => f a = f b

instance (f : Nat → Fin n) (e : Elem) : Decidable (Sat f e) := by
  cases e <;> unfold Sat <;> infer_instance

/-- `f` is a valid `n`-coloring of `D`. -/
def Valid (f : Nat → Fin n) (D : Diagram) : Prop := ∀ e, e ∈ D → Sat f e

instance (f : Nat → Fin n) (D : Diagram) : Decidable (Valid f D) :=
  inferInstanceAs (Decidable (∀ e, e ∈ D → Sat f e))

/-- `f` takes a single value on all labels in `L`. -/
def AllEq (f : Nat → Fin n) (L : List Nat) : Prop := ∀ x, x ∈ L → ∀ y, y ∈ L → f x = f y

end

/-- `D` has a nontrivial `n`-coloring: a valid one using at least two colors on the
edges of `D`. -/
def NonTriv (n : Nat) (D : Diagram) : Prop :=
  ∃ f : Nat → Fin n, Valid f D ∧ ¬ AllEq f (labels D)

/-- For `n = 3` this is the 3-colorability of `KnotLean.Coloring`. -/
theorem nonTriv_three_iff {D : Diagram} : NonTriv 3 D ↔ KnotLean.NonTriv D := by
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨f, fun e he => ?_, h⟩
    have := hf e he
    cases e <;> exact this
  · rintro ⟨f, hf, h⟩
    refine ⟨f, fun e he => ?_, h⟩
    have := hf e he
    cases e <;> exact this

/-! ## Basic lemmas -/

section
variable {n : Nat} [NeZero n]

theorem valid_append {f : Nat → Fin n} {D T : Diagram} :
    Valid f (D ++ T) ↔ Valid f D ∧ Valid f T := by
  simp only [Valid, List.mem_append]
  constructor
  · intro h; exact ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩
  · rintro ⟨h1, h2⟩ e (he | he)
    · exact h1 e he
    · exact h2 e he

theorem valid_one {f : Nat → Fin n} {e : Elem} : Valid f [e] ↔ Sat f e := by
  simp [Valid]

theorem valid_two {f : Nat → Fin n} {e₁ e₂ : Elem} :
    Valid f [e₁, e₂] ↔ Sat f e₁ ∧ Sat f e₂ := by
  simp [Valid]

theorem valid_three {f : Nat → Fin n} {e₁ e₂ e₃ : Elem} :
    Valid f [e₁, e₂, e₃] ↔ Sat f e₁ ∧ Sat f e₂ ∧ Sat f e₃ := by
  simp [Valid]

theorem sat_congr {f g : Nat → Fin n} {e : Elem} (h : ∀ x, x ∈ e.labels → f x = g x) :
    Sat f e ↔ Sat g e := by
  cases e with
  | X a b c d =>
    simp only [Elem.labels, List.mem_cons, List.mem_nil_iff, or_false] at h
    simp only [Sat, h a (by simp), h b (by simp), h c (by simp), h d (by simp)]
  | J a b =>
    simp only [Elem.labels, List.mem_cons, List.mem_nil_iff, or_false] at h
    simp only [Sat, h a (by simp), h b (by simp)]

theorem valid_congr {f g : Nat → Fin n} {D : Diagram}
    (h : ∀ x, x ∈ labels D → f x = g x) : Valid f D ↔ Valid g D := by
  constructor
  · intro hv e he
    exact (sat_congr fun x hx => h x (mem_labels.mpr ⟨e, he, hx⟩)).mp (hv e he)
  · intro hv e he
    exact (sat_congr fun x hx => h x (mem_labels.mpr ⟨e, he, hx⟩)).mpr (hv e he)

theorem sat_isX {f : Nat → Fin n} {e : Elem} {u₁ u₂ o₁ o₂ : Nat} (h : IsX e u₁ u₂ o₁ o₂) :
    Sat f e ↔ (f o₁ = f o₂ ∧ f u₁ + f u₂ = f o₁ + f o₁) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp only [Sat] <;> grind

theorem sat_J {f : Nat → Fin n} {a b : Nat} : Sat f (.J a b) ↔ f a = f b := Iff.rfl

/-- Constant colorings are valid on every diagram. -/
theorem valid_const (c : Fin n) (D : Diagram) : Valid (fun _ => c) D := by
  intro e _
  cases e <;> simp [Sat]

theorem allEq_of_const {f : Nat → Fin n} {L : List Nat} (c : Fin n)
    (h : ∀ x, x ∈ L → f x = c) : AllEq f L :=
  fun x hx y hy => (h x hx).trans (h y hy).symm

theorem allEq_mono {f : Nat → Fin n} {L L' : List Nat} (h : ∀ x, x ∈ L' → x ∈ L)
    (hL : AllEq f L) : AllEq f L' :=
  fun x hx y hy => hL x (h x hx) y (h y hy)

/-- Update a coloring at one label. -/
def upd (f : Nat → Fin n) (x : Nat) (v : Fin n) : Nat → Fin n :=
  fun y => if y = x then v else f y

@[simp] theorem upd_same (f : Nat → Fin n) (x : Nat) (v : Fin n) : upd f x v x = v := by
  simp [upd]

theorem upd_ne (f : Nat → Fin n) {x y : Nat} (v : Fin n) (h : y ≠ x) :
    upd f x v y = f y := by
  simp [upd, h]

end

/-! ## The local condition -/

/-- What a local replacement `T₁ ⇝ T₂` with boundary `bd` has to satisfy for the
`n`-colorings to correspond.  Compared with `KnotLean.LocalOK`, the "constant on the
boundary implies constant" conditions are replaced by the stronger *uniqueness*
conditions `uniq₁`, `uniq₂`. -/
structure LocalOK (n : Nat) (T₁ T₂ : Diagram) (bd : List Nat) : Prop where
  bd_ne : bd ≠ []
  bd₁ : ∀ x, x ∈ bd → x ∈ labels T₁
  bd₂ : ∀ x, x ∈ bd → x ∈ labels T₂
  /-- Every coloring of `T₁` gives a coloring of `T₂` with the same boundary colors. -/
  ext₁₂ : ∀ f : Nat → Fin n, Valid f T₁ →
    ∃ g : Nat → Fin n, Valid g T₂ ∧ ∀ x, x ∈ bd → g x = f x
  /-- Every coloring of `T₂` gives a coloring of `T₁` with the same boundary colors. -/
  ext₂₁ : ∀ f : Nat → Fin n, Valid f T₂ →
    ∃ g : Nat → Fin n, Valid g T₁ ∧ ∀ x, x ∈ bd → g x = f x
  /-- A coloring of `T₁` is determined by its boundary colors. -/
  uniq₁ : ∀ f g : Nat → Fin n, Valid f T₁ → Valid g T₁ →
    (∀ x, x ∈ bd → f x = g x) → ∀ x, x ∈ labels T₁ → f x = g x
  /-- A coloring of `T₂` is determined by its boundary colors. -/
  uniq₂ : ∀ f g : Nat → Fin n, Valid f T₂ → Valid g T₂ →
    (∀ x, x ∈ bd → f x = g x) → ∀ x, x ∈ labels T₂ → f x = g x

section
variable {n : Nat} [NeZero n]

theorem LocalOK.symm {T₁ T₂ : Diagram} {bd : List Nat} (h : LocalOK n T₁ T₂ bd) :
    LocalOK n T₂ T₁ bd :=
  ⟨h.bd_ne, h.bd₂, h.bd₁, h.ext₂₁, h.ext₁₂, h.uniq₂, h.uniq₁⟩

/-- Uniqueness implies: a coloring that is constant on the boundary is constant. -/
theorem LocalOK.const₁ {T₁ T₂ : Diagram} {bd : List Nat} (h : LocalOK n T₁ T₂ bd)
    (f : Nat → Fin n) (hf : Valid f T₁) (hbd : AllEq f bd) : AllEq f (labels T₁) := by
  obtain ⟨b, hb⟩ : ∃ b, b ∈ bd := by
    cases hbd' : bd with
    | nil => exact absurd hbd' h.bd_ne
    | cons b _ => exact ⟨b, List.mem_cons_self⟩
  apply allEq_of_const (f b)
  intro x hx
  exact h.uniq₁ f (fun _ => f b) hf (valid_const _ _) (fun y hy => hbd y hy b hb) x hx

/-! ## Each move satisfies `LocalOK` (for every `n`) -/

theorem localOK_r1 {k : Elem} {p q z : Nat} (hk : IsX k p z z q) (hzp : z ≠ p)
    (hzq : z ≠ q) : LocalOK n [k] [.J p q] [p, q] where
  bd_ne := by simp
  bd₁ := by
    intro x hx
    rw [mem_labels_one, mem_labels_isX hk]
    simp at hx; omega
  bd₂ := by intro x hx; rw [mem_labels_one, mem_labels_J]; simpa using hx
  ext₁₂ := by
    intro f hf
    rw [valid_one, sat_isX hk] at hf
    refine ⟨f, valid_one.mpr ?_, fun _ _ => rfl⟩
    show f p = f q
    grind
  ext₂₁ := by
    intro g hg
    rw [valid_one, sat_J] at hg
    have hp : upd g z (g p) p = g p := upd_ne _ _ (Ne.symm hzp)
    have hq : upd g z (g p) q = g q := upd_ne _ _ (Ne.symm hzq)
    refine ⟨upd g z (g p), valid_one.mpr ?_, ?_⟩
    · rw [sat_isX hk, hp, hq, upd_same]
      exact ⟨hg, rfl⟩
    · intro x hx
      simp at hx
      rcases hx with rfl | rfl
      · exact hp
      · exact hq
  uniq₁ := by
    intro f g hf hg hbd x hx
    rw [valid_one, sat_isX hk] at hf hg
    have e₁ := hbd p (by simp); have e₂ := hbd q (by simp)
    rw [mem_labels_one, mem_labels_isX hk] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> grind
  uniq₂ := by
    intro f g _ _ hbd x hx
    rw [mem_labels_one, mem_labels_J] at hx
    exact hbd x (by simpa using hx)

theorem localOK_r2 {c₁ c₂ : Elem} {a₁ a₂ b₁ b₂ m k : Nat}
    (h₁ : IsX c₁ b₁ m a₁ k) (h₂ : IsX c₂ m b₂ k a₂) (hmk : m ≠ k)
    (hm : m ∉ [a₁, a₂, b₁, b₂]) (hk : k ∉ [a₁, a₂, b₁, b₂]) :
    LocalOK n [c₁, c₂] [.J a₁ a₂, .J b₁ b₂] [a₁, a₂, b₁, b₂] where
  bd_ne := by simp
  bd₁ := by
    intro x hx
    rw [mem_labels_two, mem_labels_isX h₁, mem_labels_isX h₂]
    simp at hx; omega
  bd₂ := by
    intro x hx
    rw [mem_labels_two, mem_labels_J, mem_labels_J]
    simp at hx; omega
  ext₁₂ := by
    intro f hf
    rw [valid_two, sat_isX h₁, sat_isX h₂] at hf
    refine ⟨f, valid_two.mpr ⟨?_, ?_⟩, fun _ _ => rfl⟩
    · show f a₁ = f a₂; grind
    · show f b₁ = f b₂; grind
  ext₂₁ := by
    intro g hg
    rw [valid_two, sat_J, sat_J] at hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hm hk
    obtain ⟨hm1, hm2, hm3, hm4⟩ := hm
    obtain ⟨hk1, hk2, hk3, hk4⟩ := hk
    let F := upd (upd g k (g a₁)) m (g a₁ + g a₁ - g b₁)
    have keep : ∀ x, x ≠ m → x ≠ k → F x = g x := by
      intro x h1 h2; simp only [F]; rw [upd_ne _ _ h1, upd_ne _ _ h2]
    have ek : F k = g a₁ := by
      simp only [F]; rw [upd_ne _ _ (Ne.symm hmk), upd_same]
    have em : F m = g a₁ + g a₁ - g b₁ := by simp only [F]; rw [upd_same]
    have ea₁ := keep a₁ (Ne.symm hm1) (Ne.symm hk1)
    have ea₂ := keep a₂ (Ne.symm hm2) (Ne.symm hk2)
    have eb₁ := keep b₁ (Ne.symm hm3) (Ne.symm hk3)
    have eb₂ := keep b₂ (Ne.symm hm4) (Ne.symm hk4)
    refine ⟨F, valid_two.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [sat_isX h₁, ea₁, ek, eb₁, em]; grind
    · rw [sat_isX h₂, ek, ea₂, em, eb₂]; grind
    · intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ea₁
      · exact ea₂
      · exact eb₁
      · exact eb₂
  uniq₁ := by
    intro f g hf hg hbd x hx
    rw [valid_two, sat_isX h₁, sat_isX h₂] at hf hg
    have e₁ := hbd a₁ (by simp); have e₂ := hbd a₂ (by simp)
    have e₃ := hbd b₁ (by simp); have e₄ := hbd b₂ (by simp)
    rw [mem_labels_two, mem_labels_isX h₁, mem_labels_isX h₂] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) <;> grind
  uniq₂ := by
    intro f g _ _ hbd x hx
    rw [mem_labels_two, mem_labels_J, mem_labels_J] at hx
    exact hbd x (by simp; omega)


theorem localOK_r3 {A B C A' B' C' : Elem} {t₁ t₃ m₁ m₃ b₁ b₃ t m b t' m' b' : Nat}
    (hA : IsX A m₁ m t₁ t) (hB : IsX B b₁ b t t₃) (hC : IsX C b b₃ m m₃)
    (hA' : IsX A' m' m₃ t' t₃) (hB' : IsX B' b' b₃ t₁ t') (hC' : IsX C' b₁ b' m₁ m')
    (htm : t ≠ m) (htb : t ≠ b) (hmb : m ≠ b)
    (htm' : t' ≠ m') (htb' : t' ≠ b') (hmb' : m' ≠ b')
    (ht : t ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) (hm : m ∉ [t₁, t₃, m₁, m₃, b₁, b₃])
    (hb : b ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) (ht' : t' ∉ [t₁, t₃, m₁, m₃, b₁, b₃])
    (hm' : m' ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) (hb' : b' ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) :
    LocalOK n [A, B, C] [A', B', C'] [t₁, t₃, m₁, m₃, b₁, b₃] where
  bd_ne := by simp
  bd₁ := by
    intro x hx
    rw [mem_labels_three, mem_labels_isX hA, mem_labels_isX hB, mem_labels_isX hC]
    simp at hx; omega
  bd₂ := by
    intro x hx
    rw [mem_labels_three, mem_labels_isX hA', mem_labels_isX hB', mem_labels_isX hC']
    simp at hx; omega
  ext₁₂ := by
    intro f hf
    rw [valid_three, sat_isX hA, sat_isX hB, sat_isX hC] at hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at ht' hm' hb'
    obtain ⟨ht'1, ht'2, ht'3, ht'4, ht'5, ht'6⟩ := ht'
    obtain ⟨hm'1, hm'2, hm'3, hm'4, hm'5, hm'6⟩ := hm'
    obtain ⟨hb'1, hb'2, hb'3, hb'4, hb'5, hb'6⟩ := hb'
    let F := upd (upd (upd f t' (f t₁)) m' (f m₁)) b' (f m₁ + f m₁ - f b₁)
    have keep : ∀ x, x ≠ t' → x ≠ m' → x ≠ b' → F x = f x := by
      intro x h1 h2 h3
      simp only [F]; rw [upd_ne _ _ h3, upd_ne _ _ h2, upd_ne _ _ h1]
    have et' : F t' = f t₁ := by
      simp only [F]; rw [upd_ne _ _ htb', upd_ne _ _ htm', upd_same]
    have em' : F m' = f m₁ := by
      simp only [F]; rw [upd_ne _ _ hmb', upd_same]
    have eb' : F b' = f m₁ + f m₁ - f b₁ := by simp only [F]; rw [upd_same]
    have e₁ := keep t₁ (Ne.symm ht'1) (Ne.symm hm'1) (Ne.symm hb'1)
    have e₃ := keep t₃ (Ne.symm ht'2) (Ne.symm hm'2) (Ne.symm hb'2)
    have e₄ := keep m₁ (Ne.symm ht'3) (Ne.symm hm'3) (Ne.symm hb'3)
    have e₅ := keep m₃ (Ne.symm ht'4) (Ne.symm hm'4) (Ne.symm hb'4)
    have e₆ := keep b₁ (Ne.symm ht'5) (Ne.symm hm'5) (Ne.symm hb'5)
    have e₇ := keep b₃ (Ne.symm ht'6) (Ne.symm hm'6) (Ne.symm hb'6)
    refine ⟨F, valid_three.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [sat_isX hA', et', em', e₃, e₅]; grind
    · rw [sat_isX hB', et', eb', e₁, e₇]; grind
    · rw [sat_isX hC', e₆, eb', e₄, em']; grind
    · intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact e₁
      · exact e₃
      · exact e₄
      · exact e₅
      · exact e₆
      · exact e₇
  ext₂₁ := by
    intro f hf
    rw [valid_three, sat_isX hA', sat_isX hB', sat_isX hC'] at hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at ht hm hb
    obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩ := ht
    obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := hm
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hb
    let F := upd (upd (upd f t (f t₁)) m (f t₁ + f t₁ - f m₁)) b (f t₁ + f t₁ - f b₁)
    have keep : ∀ x, x ≠ t → x ≠ m → x ≠ b → F x = f x := by
      intro x h1 h2 h3
      simp only [F]; rw [upd_ne _ _ h3, upd_ne _ _ h2, upd_ne _ _ h1]
    have et : F t = f t₁ := by
      simp only [F]; rw [upd_ne _ _ htb, upd_ne _ _ htm, upd_same]
    have em : F m = f t₁ + f t₁ - f m₁ := by
      simp only [F]; rw [upd_ne _ _ hmb, upd_same]
    have eb : F b = f t₁ + f t₁ - f b₁ := by simp only [F]; rw [upd_same]
    have e₁ := keep t₁ (Ne.symm ht1) (Ne.symm hm1) (Ne.symm hb1)
    have e₃ := keep t₃ (Ne.symm ht2) (Ne.symm hm2) (Ne.symm hb2)
    have e₄ := keep m₁ (Ne.symm ht3) (Ne.symm hm3) (Ne.symm hb3)
    have e₅ := keep m₃ (Ne.symm ht4) (Ne.symm hm4) (Ne.symm hb4)
    have e₆ := keep b₁ (Ne.symm ht5) (Ne.symm hm5) (Ne.symm hb5)
    have e₇ := keep b₃ (Ne.symm ht6) (Ne.symm hm6) (Ne.symm hb6)
    refine ⟨F, valid_three.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [sat_isX hA, e₄, em, e₁, et]; grind
    · rw [sat_isX hB, e₆, eb, et, e₃]; grind
    · rw [sat_isX hC, eb, e₇, em, e₅]; grind
    · intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact e₁
      · exact e₃
      · exact e₄
      · exact e₅
      · exact e₆
      · exact e₇
  uniq₁ := by
    intro f g hf hg hbd x hx
    rw [valid_three, sat_isX hA, sat_isX hB, sat_isX hC] at hf hg
    have e₁ := hbd t₁ (by simp); have e₂ := hbd t₃ (by simp)
    have e₃ := hbd m₁ (by simp); have e₄ := hbd m₃ (by simp)
    have e₅ := hbd b₁ (by simp); have e₆ := hbd b₃ (by simp)
    rw [mem_labels_three, mem_labels_isX hA, mem_labels_isX hB, mem_labels_isX hC] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      <;> grind
  uniq₂ := by
    intro f g hf hg hbd x hx
    rw [valid_three, sat_isX hA', sat_isX hB', sat_isX hC'] at hf hg
    have e₁ := hbd t₁ (by simp); have e₂ := hbd t₃ (by simp)
    have e₃ := hbd m₁ (by simp); have e₄ := hbd m₃ (by simp)
    have e₅ := hbd b₁ (by simp); have e₆ := hbd b₃ (by simp)
    rw [mem_labels_three, mem_labels_isX hA', mem_labels_isX hB', mem_labels_isX hC'] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
      <;> grind

theorem localOK_joinJoin {p q r : Nat} (hqp : q ≠ p) (hqr : q ≠ r) :
    LocalOK n [.J p q, .J q r] [.J p r] [p, r] where
  bd_ne := by simp
  bd₁ := by
    intro x hx; rw [mem_labels_two, mem_labels_J, mem_labels_J]; simp at hx; omega
  bd₂ := by intro x hx; rw [mem_labels_one, mem_labels_J]; simpa using hx
  ext₁₂ := by
    intro f hf
    rw [valid_two, sat_J, sat_J] at hf
    exact ⟨f, valid_one.mpr (hf.1.trans hf.2), fun _ _ => rfl⟩
  ext₂₁ := by
    intro g hg
    rw [valid_one, sat_J] at hg
    have hp : upd g q (g p) p = g p := upd_ne _ _ (Ne.symm hqp)
    have hr : upd g q (g p) r = g r := upd_ne _ _ (Ne.symm hqr)
    refine ⟨upd g q (g p), valid_two.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [sat_J, hp, upd_same]
    · rw [sat_J, hr, upd_same]; exact hg
    · intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hp
      · exact hr
  uniq₁ := by
    intro f g hf hg hbd x hx
    rw [valid_two, sat_J, sat_J] at hf hg
    have e₁ := hbd p (by simp); have e₂ := hbd r (by simp)
    rw [mem_labels_two, mem_labels_J, mem_labels_J] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl) <;> grind
  uniq₂ := by
    intro f g _ _ hbd x hx
    rw [mem_labels_one, mem_labels_J] at hx
    exact hbd x (by simpa using hx)

theorem localOK_joinUnder {c c' : Elem} {p q u o₁ o₂ : Nat}
    (hc : IsX c q u o₁ o₂) (hc' : IsX c' p u o₁ o₂) (hq : q ∉ [p, u, o₁, o₂]) :
    LocalOK n [.J p q, c] [c'] [p, u, o₁, o₂] where
  bd_ne := by simp
  bd₁ := by
    intro x hx; rw [mem_labels_two, mem_labels_J, mem_labels_isX hc]; simp at hx; omega
  bd₂ := by
    intro x hx; rw [mem_labels_one, mem_labels_isX hc']; simp at hx; omega
  ext₁₂ := by
    intro f hf
    rw [valid_two, sat_J, sat_isX hc] at hf
    refine ⟨f, valid_one.mpr ?_, fun _ _ => rfl⟩
    rw [sat_isX hc']; grind
  ext₂₁ := by
    intro g hg
    rw [valid_one, sat_isX hc'] at hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hq
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
    let F := upd g q (g p)
    have e₁ : F p = g p := upd_ne _ _ (Ne.symm hq1)
    have e₂ : F u = g u := upd_ne _ _ (Ne.symm hq2)
    have e₃ : F o₁ = g o₁ := upd_ne _ _ (Ne.symm hq3)
    have e₄ : F o₂ = g o₂ := upd_ne _ _ (Ne.symm hq4)
    have eq : F q = g p := upd_same _ _ _
    refine ⟨F, valid_two.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [sat_J, e₁, eq]
    · rw [sat_isX hc, eq, e₂, e₃, e₄]; exact hg
    · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact e₁
      · exact e₂
      · exact e₃
      · exact e₄
  uniq₁ := by
    intro f g hf hg hbd x hx
    rw [valid_two, sat_J] at hf hg
    have e₁ := hbd p (by simp)
    rw [mem_labels_two, mem_labels_J, mem_labels_isX hc] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact e₁
    · grind
    · grind
    · exact hbd _ (by simp)
    · exact hbd _ (by simp)
    · exact hbd _ (by simp)
  uniq₂ := by
    intro f g _ _ hbd x hx
    rw [mem_labels_one, mem_labels_isX hc'] at hx
    exact hbd x (by simp; omega)

theorem localOK_joinOver {c c' : Elem} {p q u₁ u₂ o : Nat}
    (hc : IsX c u₁ u₂ q o) (hc' : IsX c' u₁ u₂ p o) (hq : q ∉ [p, u₁, u₂, o]) :
    LocalOK n [.J p q, c] [c'] [p, u₁, u₂, o] where
  bd_ne := by simp
  bd₁ := by
    intro x hx; rw [mem_labels_two, mem_labels_J, mem_labels_isX hc]; simp at hx; omega
  bd₂ := by
    intro x hx; rw [mem_labels_one, mem_labels_isX hc']; simp at hx; omega
  ext₁₂ := by
    intro f hf
    rw [valid_two, sat_J, sat_isX hc] at hf
    refine ⟨f, valid_one.mpr ?_, fun _ _ => rfl⟩
    rw [sat_isX hc']; grind
  ext₂₁ := by
    intro g hg
    rw [valid_one, sat_isX hc'] at hg
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hq
    obtain ⟨hq1, hq2, hq3, hq4⟩ := hq
    let F := upd g q (g p)
    have e₁ : F p = g p := upd_ne _ _ (Ne.symm hq1)
    have e₂ : F u₁ = g u₁ := upd_ne _ _ (Ne.symm hq2)
    have e₃ : F u₂ = g u₂ := upd_ne _ _ (Ne.symm hq3)
    have e₄ : F o = g o := upd_ne _ _ (Ne.symm hq4)
    have eq : F q = g p := upd_same _ _ _
    refine ⟨F, valid_two.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [sat_J, e₁, eq]
    · rw [sat_isX hc, eq, e₂, e₃, e₄]; exact hg
    · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact e₁
      · exact e₂
      · exact e₃
      · exact e₄
  uniq₁ := by
    intro f g hf hg hbd x hx
    rw [valid_two, sat_J] at hf hg
    have e₁ := hbd p (by simp)
    rw [mem_labels_two, mem_labels_J, mem_labels_isX hc] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact e₁
    · grind
    · exact hbd _ (by simp)
    · exact hbd _ (by simp)
    · grind
    · exact hbd _ (by simp)
  uniq₂ := by
    intro f g _ _ hbd x hx
    rw [mem_labels_one, mem_labels_isX hc'] at hx
    exact hbd x (by simp; omega)

theorem localOK_joinSymm {a b : Nat} : LocalOK n [.J a b] [.J b a] [a, b] where
  bd_ne := by simp
  bd₁ := by intro x hx; rw [mem_labels_one, mem_labels_J]; simpa using hx
  bd₂ := by intro x hx; rw [mem_labels_one, mem_labels_J]; simp at hx; omega
  ext₁₂ := by
    intro f hf; rw [valid_one, sat_J] at hf
    exact ⟨f, valid_one.mpr hf.symm, fun _ _ => rfl⟩
  ext₂₁ := by
    intro f hf; rw [valid_one, sat_J] at hf
    exact ⟨f, valid_one.mpr hf.symm, fun _ _ => rfl⟩
  uniq₁ := by
    intro f g _ _ hbd x hx
    rw [mem_labels_one, mem_labels_J] at hx
    exact hbd x (by simpa using hx)
  uniq₂ := by
    intro f g _ _ hbd x hx
    rw [mem_labels_one, mem_labels_J] at hx
    exact hbd x (by simp; omega)

/-- Every local move satisfies `LocalOK n`, for every `n`. -/
theorem localOK_of_move {T₁ T₂ : Diagram} {bd : List Nat} : Move T₁ T₂ bd → LocalOK n T₁ T₂ bd
  | .r1 hk hzp hzq => localOK_r1 hk hzp hzq
  | .r2 h₁ h₂ hmn hm hn => localOK_r2 h₁ h₂ hmn hm hn
  | .r3 hA hB hC hA' hB' hC' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      localOK_r3 hA hB hC hA' hB' hC' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | .joinJoin hqp hqr => localOK_joinJoin hqp hqr
  | .joinUnder hc hc' hq => localOK_joinUnder hc hc' hq
  | .joinOver hc hc' hq => localOK_joinOver hc hc' hq
  | .joinSymm => localOK_joinSymm


/-! ## Invariance of nontrivial `n`-colorability -/

theorem LocalOK.transfer {D T₁ T₂ : Diagram} {bd : List Nat} (h : LocalOK n T₁ T₂ bd)
    (fr₂ : Fresh D T₂ bd) : NonTriv n (D ++ T₁) → NonTriv n (D ++ T₂) := by
  rintro ⟨f, hf, hnc⟩
  have ⟨hfD, hfT⟩ := valid_append.mp hf
  obtain ⟨g, hg, hgbd⟩ := h.ext₁₂ f hfT
  let G : Nat → Fin n := fun x => if x ∈ labels D then f x else g x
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

theorem nonTriv_of_perm {D D' : Diagram} (h : D.Perm D') : NonTriv n D → NonTriv n D' := by
  rintro ⟨f, hf, hnc⟩
  refine ⟨f, fun e he => hf e (h.mem_iff.mpr he), fun hc => hnc ?_⟩
  have hl : ∀ x, x ∈ labels D ↔ x ∈ labels D' := by
    intro x; simp only [mem_labels]
    exact ⟨fun ⟨e, he, hx⟩ => ⟨e, h.mem_iff.mp he, hx⟩,
      fun ⟨e, he, hx⟩ => ⟨e, h.mem_iff.mpr he, hx⟩⟩
  exact fun x hx y hy => hc x ((hl x).mp hx) y ((hl y).mp hy)

theorem sat_map {f : Nat → Fin n} {σ : Nat → Nat} {e : Elem} :
    Sat f (e.map σ) ↔ Sat (fun k => f (σ k)) e := by
  cases e <;> rfl

theorem nonTriv_relabel {D : Diagram} (σ τ : Nat → Nat) (h₁ : ∀ k, τ (σ k) = k) :
    NonTriv n D → NonTriv n (D.map (Elem.map σ)) := by
  rintro ⟨f, hf, hnc⟩
  let g : Nat → Fin n := fun k => f (τ k)
  have hgσ : (fun k => g (σ k)) = f := funext fun k => by simp only [g, h₁]
  refine ⟨g, ?_, fun hc => hnc ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [sat_map, hgσ]; exact hf e₀ he₀
  · have hl : ∀ y, y ∈ labels D → σ y ∈ labels (D.map (Elem.map σ)) := by
      intro y hy
      obtain ⟨e, he, hy⟩ := mem_labels.mp hy
      exact mem_labels.mpr ⟨e.map σ, List.mem_map_of_mem he, mem_labels_map.mpr ⟨y, hy, rfl⟩⟩
    intro x hx y hy
    have := hc (σ x) (hl x hx) (σ y) (hl y hy)
    simpa only [g, h₁] using this

theorem step_nonTriv_iff {D D' : Diagram} : Step D D' → (NonTriv n D ↔ NonTriv n D')
  | .perm h => ⟨nonTriv_of_perm h, nonTriv_of_perm h.symm⟩
  | .relabel σ τ h₁ h₂ => by
      constructor
      · exact nonTriv_relabel σ τ h₁
      · intro h
        have := nonTriv_relabel τ σ h₂ h
        rwa [map_map_inv σ τ h₁] at this
  | .move hm fr₁ fr₂ =>
      ⟨(localOK_of_move hm).transfer fr₂, (localOK_of_move hm).symm.transfer fr₁⟩

/-- **Nontrivial `n`-colorability is a Reidemeister invariant, for every `n ≥ 1`.** -/
theorem ReidEquiv.nonTriv_iff {D D' : Diagram} (h : ReidEquiv D D') :
    NonTriv n D ↔ NonTriv n D' := by
  induction h with
  | refl => exact Iff.rfl
  | step hs => exact step_nonTriv_iff hs
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ## The colorings themselves are invariant, up to bijection -/

/-- A bijection, given by mutually inverse maps. -/
structure Bij (α β : Type) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b

def Bij.refl (α : Type) : Bij α α := ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def Bij.symm {α β : Type} (b : Bij α β) : Bij β α :=
  ⟨b.invFun, b.toFun, b.right_inv, b.left_inv⟩

def Bij.trans {α β γ : Type} (b : Bij α β) (c : Bij β γ) : Bij α γ :=
  ⟨c.toFun ∘ b.toFun, b.invFun ∘ c.invFun,
    fun a => by simp [Function.comp, c.left_inv, b.left_inv],
    fun a => by simp [Function.comp, b.right_inv, c.right_inv]⟩

/-- The `n`-colorings of `D`, normalised to be `0` on edges that do not occur in `D` (so
that two colorings that agree on `D` are equal). -/
def Col (n : Nat) [NeZero n] (D : Diagram) : Type :=
  {f : Nat → Fin n // Valid f D ∧ ∀ x, x ∉ labels D → f x = 0}

/-- Glue a coloring `f` of the context `D` to a coloring `g` of the new tangle `T`. -/
def glue (D T : Diagram) (f g : Nat → Fin n) : Nat → Fin n :=
  fun x => if x ∈ labels D then f x else if x ∈ labels T then g x else 0

theorem glue_col {D T₁ T₂ : Diagram} {bd : List Nat}
    (fr₂ : Fresh D T₂ bd) (f : Col n (D ++ T₁)) {g : Nat → Fin n} (hg : Valid g T₂)
    (hgbd : ∀ x, x ∈ bd → g x = f.1 x) :
    Valid (glue D T₂ f.1 g) (D ++ T₂) ∧ ∀ x, x ∉ labels (D ++ T₂) → glue D T₂ f.1 g x = 0 := by
  have hfD := (valid_append.mp f.2.1).1
  have hGD : ∀ x, x ∈ labels D → glue D T₂ f.1 g x = f.1 x := fun x hx => by simp [glue, hx]
  have hGT : ∀ x, x ∈ labels T₂ → glue D T₂ f.1 g x = g x := by
    intro x hx
    by_cases hxD : x ∈ labels D
    · simp only [glue, hxD, ite_true]; exact (hgbd x (fr₂ x hx hxD)).symm
    · simp [glue, hxD, hx]
  refine ⟨valid_append.mpr ⟨(valid_congr hGD).mpr hfD, (valid_congr hGT).mpr hg⟩, ?_⟩
  intro x hx
  rw [mem_labels_append, not_or] at hx
  simp [glue, hx.1, hx.2]

/-- Transport a coloring across one local move. -/
noncomputable def moveMap {D T₁ T₂ : Diagram} {bd : List Nat} (h : LocalOK n T₁ T₂ bd)
    (fr₂ : Fresh D T₂ bd) (f : Col n (D ++ T₁)) : Col n (D ++ T₂) :=
  have hex := h.ext₁₂ f.1 (valid_append.mp f.2.1).2
  ⟨glue D T₂ f.1 (Classical.choose hex),
    glue_col fr₂ f (Classical.choose_spec hex).1 (Classical.choose_spec hex).2⟩

theorem moveMap_spec {D T₁ T₂ : Diagram} {bd : List Nat} (h : LocalOK n T₁ T₂ bd)
    (fr₂ : Fresh D T₂ bd) (f : Col n (D ++ T₁)) :
    ∃ g, Valid g T₂ ∧ (∀ x, x ∈ bd → g x = f.1 x) ∧ (moveMap h fr₂ f).1 = glue D T₂ f.1 g :=
  have hex := h.ext₁₂ f.1 (valid_append.mp f.2.1).2
  ⟨_, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2, rfl⟩

theorem moveMap_inv {D T₁ T₂ : Diagram} {bd : List Nat} (h : LocalOK n T₁ T₂ bd)
    (fr₁ : Fresh D T₁ bd) (fr₂ : Fresh D T₂ bd) (f : Col n (D ++ T₁)) :
    moveMap h.symm fr₁ (moveMap h fr₂ f) = f := by
  obtain ⟨g, hg, hgbd, hG⟩ := moveMap_spec h fr₂ f
  obtain ⟨g', hg', hg'bd, hH⟩ := moveMap_spec h.symm fr₁ (moveMap h fr₂ f)
  apply Subtype.ext
  rw [hH]
  funext x
  -- the intermediate coloring, on the boundary, agrees with `f`
  have hGbd : ∀ y, y ∈ bd → (moveMap h fr₂ f).1 y = f.1 y := by
    intro y hy
    rw [hG]
    by_cases hyD : y ∈ labels D
    · simp [glue, hyD]
    · simp [glue, hyD, h.bd₂ y hy, hgbd y hy]
  by_cases hxD : x ∈ labels D
  · simp only [glue, hxD, ite_true]; rw [hG]; simp [glue, hxD]
  · by_cases hxT : x ∈ labels T₁
    · simp only [glue, hxD, hxT, ite_true, ite_false]
      exact h.uniq₁ g' f.1 hg' (valid_append.mp f.2.1).2
        (fun y hy => (hg'bd y hy).trans (hGbd y hy)) x hxT
    · simp only [glue, hxD, hxT, ite_false]
      exact (f.2.2 x (by rw [mem_labels_append]; exact fun h' => h'.elim hxD hxT)).symm

/-- One step gives a bijection between the colorings. -/
theorem step_colEquiv {D D' : Diagram} : Step D D' → Nonempty (Bij (Col n D) (Col n D'))
  | .perm h =>
    have hl : ∀ x, x ∈ labels D ↔ x ∈ labels D' := by
      intro x; simp only [mem_labels]
      exact ⟨fun ⟨e, he, hx⟩ => ⟨e, h.mem_iff.mp he, hx⟩,
        fun ⟨e, he, hx⟩ => ⟨e, h.mem_iff.mpr he, hx⟩⟩
    ⟨⟨fun f => ⟨f.1, fun e he => f.2.1 e (h.mem_iff.mpr he),
        fun x hx => f.2.2 x (fun h' => hx ((hl x).mp h'))⟩,
     fun f => ⟨f.1, fun e he => f.2.1 e (h.mem_iff.mp he),
        fun x hx => f.2.2 x (fun h' => hx ((hl x).mpr h'))⟩,
     fun _ => rfl, fun _ => rfl⟩⟩
  | .relabel σ τ h₁ h₂ =>
    have inj : ∀ x y, σ x = σ y → x = y := fun x y e => by rw [← h₁ x, e, h₁ y]
    ⟨⟨fun f => ⟨fun k => f.1 (τ k), by
        constructor
        · intro e he
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
          rw [sat_map]; simp only [h₁]; exact f.2.1 e₀ he₀
        · intro x hx
          apply f.2.2
          intro hτ
          apply hx
          obtain ⟨e, he, hy⟩ := mem_labels.mp hτ
          exact mem_labels.mpr ⟨e.map σ, List.mem_map_of_mem he,
            mem_labels_map.mpr ⟨τ x, hy, h₂ x⟩⟩⟩,
     fun f => ⟨fun k => f.1 (σ k), by
        constructor
        · intro e he
          have := f.2.1 (e.map σ) (List.mem_map_of_mem he)
          rwa [sat_map] at this
        · intro x hx
          apply f.2.2
          intro hσ
          apply hx
          obtain ⟨e, he, hy⟩ := mem_labels.mp hσ
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
          obtain ⟨y, hy₀, hyx⟩ := mem_labels_map.mp hy
          exact mem_labels.mpr ⟨e₀, he₀, inj _ _ hyx ▸ hy₀⟩⟩,
     fun f => Subtype.ext (funext fun k => by simp only [h₁]),
     fun f => Subtype.ext (funext fun k => by simp only [h₂])⟩⟩
  | .move hm fr₁ fr₂ =>
    ⟨⟨moveMap (localOK_of_move hm) fr₂, moveMap (localOK_of_move hm).symm fr₁,
     moveMap_inv (localOK_of_move hm) fr₁ fr₂, moveMap_inv (localOK_of_move hm).symm fr₂ fr₁⟩⟩

/-- **The `n`-colorings of Reidemeister equivalent diagrams are in bijection.** -/
theorem ReidEquiv.colEquiv {D D' : Diagram} (h : ReidEquiv D D') :
    Nonempty (Bij (Col n D) (Col n D')) := by
  induction h with
  | refl D => exact ⟨Bij.refl _⟩
  | step hs => exact step_colEquiv hs
  | symm _ ih => obtain ⟨b⟩ := ih; exact ⟨b.symm⟩
  | trans _ _ ih₁ ih₂ => obtain ⟨b⟩ := ih₁; obtain ⟨c⟩ := ih₂; exact ⟨b.trans c⟩

end

end Fox
end KnotLean
