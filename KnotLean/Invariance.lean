import KnotLean.Coloring

/-!
# Nontrivial 3-colorability is a Reidemeister invariant

For each local move in `Move` we check the conditions of `LocalOK`; `LocalOK.nonTriv_iff`
then turns that into invariance inside any bigger diagram.  Reordering and relabelling
are handled directly.  The arithmetic in `ℤ/3` is discharged by `decide`.
-/

namespace KnotLean

/-! ## Arithmetic facts in ℤ/3 -/

theorem z3_cancel_left : ∀ K X : Color, K + X = K + K → X = K := by decide
theorem z3_cancel_right : ∀ K X : Color, X + K = K + K → X = K := by decide
theorem z3_r1 : ∀ P Z Q : Color, Z = Q → P + Z = Z + Z → P = Q := by decide
theorem z3_r2 : ∀ A B₁ M B₂ : Color, B₁ + M = A + A → M + B₂ = A + A → B₁ = B₂ := by decide
theorem z3_reflect : ∀ A B : Color,
    B + (A + A + B + B) = A + A ∧ (A + A + B + B) + B = A + A := by decide
theorem z3_r3a : ∀ T M₁ M B₁ B B₃ : Color,
    M₁ + M = T + T → B₁ + B = T + T → B + B₃ = M + M →
    (M₁ + M₁ + B₁ + B₁) + B₃ = T + T ∧ B₁ + (M₁ + M₁ + B₁ + B₁) = M₁ + M₁ := by decide
theorem z3_r3b : ∀ T M₁ M₃ B₁ B' B₃ : Color,
    M₁ + M₃ = T + T → B' + B₃ = T + T → B₁ + B' = M₁ + M₁ →
    (T + T + M₁ + M₁) = M₃ ∧
    (T + T + B₁ + B₁) + B₃ = (T + T + M₁ + M₁) + (T + T + M₁ + M₁) ∧
    M₁ + (T + T + M₁ + M₁) = T + T ∧ B₁ + (T + T + B₁ + B₁) = T + T := by decide

/-! ## Small helpers -/

theorem allEq_mono {f : Nat → Color} {L L' : List Nat} (h : ∀ x, x ∈ L' → x ∈ L)
    (hL : AllEq f L) : AllEq f L' :=
  fun x hx y hy => hL x (h x hx) y (h y hy)

theorem mem_labels_one {x : Nat} {e : Elem} : x ∈ labels [e] ↔ x ∈ e.labels := by
  simp [labels]

theorem mem_labels_J {x a b : Nat} : x ∈ (Elem.J a b).labels ↔ x = a ∨ x = b := by
  simp [Elem.labels]

theorem valid_one {f : Nat → Color} {e : Elem} : Valid f [e] ↔ e.Sat f := by
  simp [valid_cons, valid_nil]

theorem valid_two {f : Nat → Color} {e₁ e₂ : Elem} :
    Valid f [e₁, e₂] ↔ e₁.Sat f ∧ e₂.Sat f := by
  simp [valid_cons, valid_nil]

theorem valid_three {f : Nat → Color} {e₁ e₂ e₃ : Elem} :
    Valid f [e₁, e₂, e₃] ↔ e₁.Sat f ∧ e₂.Sat f ∧ e₃.Sat f := by
  simp [valid_cons, valid_nil]

theorem mem_labels_two {x : Nat} {e₁ e₂ : Elem} :
    x ∈ labels [e₁, e₂] ↔ x ∈ e₁.labels ∨ x ∈ e₂.labels := by
  simp [labels]

theorem mem_labels_three {x : Nat} {e₁ e₂ e₃ : Elem} :
    x ∈ labels [e₁, e₂, e₃] ↔ x ∈ e₁.labels ∨ x ∈ e₂.labels ∨ x ∈ e₃.labels := by
  simp [labels]

/-! ## The moves one by one -/

theorem localOK_r1 {k : Elem} {p q z : Nat} (hk : IsX k p z z q) (hzp : z ≠ p)
    (hzq : z ≠ q) : LocalOK [k] [.J p q] [p, q] where
  bd_ne := by simp
  bd₁ := by
    intro x hx
    rw [mem_labels_one, mem_labels_isX hk]
    simp at hx; omega
  bd₂ := by intro x hx; rw [mem_labels_one, mem_labels_J]; simpa using hx
  ext₁₂ := by
    intro f hf
    rw [valid_one, sat_isX hk] at hf
    exact ⟨f, valid_one.mpr (z3_r1 _ _ _ hf.1 hf.2), fun _ _ => rfl⟩
  ext₂₁ := by
    intro g hg
    rw [valid_one] at hg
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
  const₁ := by
    intro f hf hbd
    rw [valid_one, sat_isX hk] at hf
    have hpq : f p = f q := hbd p (by simp) q (by simp)
    apply allEq_of_const (f p)
    intro x hx
    rw [mem_labels_one, mem_labels_isX hk] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rfl
    · rw [hf.1, hpq]
    · rw [hf.1, hpq]
    · exact hpq.symm
  const₂ := by
    intro f _ hbd
    exact allEq_mono (fun x hx => by
      rw [mem_labels_one, mem_labels_J] at hx; simpa using hx) hbd

theorem localOK_r2 {c₁ c₂ : Elem} {a₁ a₂ b₁ b₂ m n : Nat}
    (h₁ : IsX c₁ b₁ m a₁ n) (h₂ : IsX c₂ m b₂ n a₂) (hmn : m ≠ n)
    (hm : m ∉ [a₁, a₂, b₁, b₂]) (hn : n ∉ [a₁, a₂, b₁, b₂]) :
    LocalOK [c₁, c₂] [.J a₁ a₂, .J b₁ b₂] [a₁, a₂, b₁, b₂] where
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
    obtain ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩ := hf
    refine ⟨f, valid_two.mpr ⟨h1a.trans h2a, ?_⟩, fun _ _ => rfl⟩
    rw [← h1a] at h2b
    exact z3_r2 _ _ _ _ h1b h2b
  ext₂₁ := by
    intro g hg
    rw [valid_two] at hg
    obtain ⟨hA, hB⟩ := hg
    simp only [Elem.Sat] at hA hB
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hm hn
    obtain ⟨hm1, hm2, hm3, hm4⟩ := hm
    obtain ⟨hn1, hn2, hn3, hn4⟩ := hn
    let F := upd (upd g n (g a₁)) m (g a₁ + g a₁ + g b₁ + g b₁)
    have ea₁ : F a₁ = g a₁ := by
      simp only [F]; rw [upd_ne _ _ (Ne.symm hm1), upd_ne _ _ (Ne.symm hn1)]
    have ea₂ : F a₂ = g a₂ := by
      simp only [F]; rw [upd_ne _ _ (Ne.symm hm2), upd_ne _ _ (Ne.symm hn2)]
    have eb₁ : F b₁ = g b₁ := by
      simp only [F]; rw [upd_ne _ _ (Ne.symm hm3), upd_ne _ _ (Ne.symm hn3)]
    have eb₂ : F b₂ = g b₂ := by
      simp only [F]; rw [upd_ne _ _ (Ne.symm hm4), upd_ne _ _ (Ne.symm hn4)]
    have en : F n = g a₁ := by
      simp only [F]; rw [upd_ne _ _ (Ne.symm hmn), upd_same]
    have em : F m = g a₁ + g a₁ + g b₁ + g b₁ := by simp only [F]; rw [upd_same]
    refine ⟨F, valid_two.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [sat_isX h₁, ea₁, en, eb₁, em]
      exact ⟨rfl, (z3_reflect _ _).1⟩
    · rw [sat_isX h₂, en, ea₂, em, eb₂, ← hA, ← hB]
      exact ⟨rfl, (z3_reflect _ _).2⟩
    · intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ea₁
      · exact ea₂
      · exact eb₁
      · exact eb₂
  const₁ := by
    intro f hf hbd
    rw [valid_two, sat_isX h₁, sat_isX h₂] at hf
    obtain ⟨⟨h1a, h1b⟩, ⟨h2a, _⟩⟩ := hf
    have e₂ : f a₂ = f a₁ := hbd a₂ (by simp) a₁ (by simp)
    have e₃ : f b₁ = f a₁ := hbd b₁ (by simp) a₁ (by simp)
    have e₄ : f b₂ = f a₁ := hbd b₂ (by simp) a₁ (by simp)
    have eM : f m = f a₁ := by rw [e₃] at h1b; exact z3_cancel_left _ _ h1b
    apply allEq_of_const (f a₁)
    intro x hx
    rw [mem_labels_two, mem_labels_isX h₁, mem_labels_isX h₂] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    · exact e₃
    · exact eM
    · rfl
    · exact h1a.symm
    · exact eM
    · exact e₄
    · exact h1a.symm
    · exact e₂
  const₂ := by
    intro f _ hbd
    refine allEq_mono (fun x hx => ?_) hbd
    rw [mem_labels_two, mem_labels_J, mem_labels_J] at hx
    simp; omega

theorem localOK_r3 {A B C A' B' C' : Elem} {t₁ t₃ m₁ m₃ b₁ b₃ t m b t' m' b' : Nat}
    (hA : IsX A m₁ m t₁ t) (hB : IsX B b₁ b t t₃) (hC : IsX C b b₃ m m₃)
    (hA' : IsX A' m' m₃ t' t₃) (hB' : IsX B' b' b₃ t₁ t') (hC' : IsX C' b₁ b' m₁ m')
    (htm : t ≠ m) (htb : t ≠ b) (hmb : m ≠ b)
    (htm' : t' ≠ m') (htb' : t' ≠ b') (hmb' : m' ≠ b')
    (ht : t ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) (hm : m ∉ [t₁, t₃, m₁, m₃, b₁, b₃])
    (hb : b ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) (ht' : t' ∉ [t₁, t₃, m₁, m₃, b₁, b₃])
    (hm' : m' ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) (hb' : b' ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) :
    LocalOK [A, B, C] [A', B', C'] [t₁, t₃, m₁, m₃, b₁, b₃] where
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
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩, ⟨hC1, hC2⟩⟩ := hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at ht' hm' hb'
    obtain ⟨ht'1, ht'2, ht'3, ht'4, ht'5, ht'6⟩ := ht'
    obtain ⟨hm'1, hm'2, hm'3, hm'4, hm'5, hm'6⟩ := hm'
    obtain ⟨hb'1, hb'2, hb'3, hb'4, hb'5, hb'6⟩ := hb'
    let F := upd (upd (upd f t' (f t₁)) m' (f m₁)) b' (f m₁ + f m₁ + f b₁ + f b₁)
    have keep : ∀ x, x ≠ t' → x ≠ m' → x ≠ b' → F x = f x := by
      intro x h1 h2 h3
      simp only [F]; rw [upd_ne _ _ h3, upd_ne _ _ h2, upd_ne _ _ h1]
    have et' : F t' = f t₁ := by
      simp only [F]; rw [upd_ne _ _ htb', upd_ne _ _ htm', upd_same]
    have em' : F m' = f m₁ := by
      simp only [F]; rw [upd_ne _ _ hmb', upd_same]
    have eb' : F b' = f m₁ + f m₁ + f b₁ + f b₁ := by simp only [F]; rw [upd_same]
    have e₁ := keep t₁ (Ne.symm ht'1) (Ne.symm hm'1) (Ne.symm hb'1)
    have e₃ := keep t₃ (Ne.symm ht'2) (Ne.symm hm'2) (Ne.symm hb'2)
    have e₄ := keep m₁ (Ne.symm ht'3) (Ne.symm hm'3) (Ne.symm hb'3)
    have e₅ := keep m₃ (Ne.symm ht'4) (Ne.symm hm'4) (Ne.symm hb'4)
    have e₆ := keep b₁ (Ne.symm ht'5) (Ne.symm hm'5) (Ne.symm hb'5)
    have e₇ := keep b₃ (Ne.symm ht'6) (Ne.symm hm'6) (Ne.symm hb'6)
    -- everything in terms of T := f t₁
    rw [← hA1] at hB1 hB2
    rw [← hB1] at e₃
    rw [← hC1] at e₅
    have arith := z3_r3a (f t₁) (f m₁) (f m) (f b₁) (f b) (f b₃) hA2 hB2 hC2
    refine ⟨F, valid_three.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [sat_isX hA', et', em', e₃, e₅]
      exact ⟨rfl, hA2⟩
    · rw [sat_isX hB', et', eb', e₁, e₇]
      exact ⟨rfl, arith.1⟩
    · rw [sat_isX hC', e₆, eb', e₄, em']
      exact ⟨rfl, arith.2⟩
    · intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact e₁
      · exact e₃.trans hB1
      · exact e₄
      · exact e₅.trans hC1
      · exact e₆
      · exact e₇
  ext₂₁ := by
    intro f hf
    rw [valid_three, sat_isX hA', sat_isX hB', sat_isX hC'] at hf
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩, ⟨hC1, hC2⟩⟩ := hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at ht hm hb
    obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩ := ht
    obtain ⟨hm1, hm2, hm3, hm4, hm5, hm6⟩ := hm
    obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hb
    let F := upd (upd (upd f t (f t₁)) m (f t₁ + f t₁ + f m₁ + f m₁))
      b (f t₁ + f t₁ + f b₁ + f b₁)
    have keep : ∀ x, x ≠ t → x ≠ m → x ≠ b → F x = f x := by
      intro x h1 h2 h3
      simp only [F]; rw [upd_ne _ _ h3, upd_ne _ _ h2, upd_ne _ _ h1]
    have et : F t = f t₁ := by
      simp only [F]; rw [upd_ne _ _ htb, upd_ne _ _ htm, upd_same]
    have em : F m = f t₁ + f t₁ + f m₁ + f m₁ := by
      simp only [F]; rw [upd_ne _ _ hmb, upd_same]
    have eb : F b = f t₁ + f t₁ + f b₁ + f b₁ := by simp only [F]; rw [upd_same]
    have e₁ := keep t₁ (Ne.symm ht1) (Ne.symm hm1) (Ne.symm hb1)
    have e₃ := keep t₃ (Ne.symm ht2) (Ne.symm hm2) (Ne.symm hb2)
    have e₄ := keep m₁ (Ne.symm ht3) (Ne.symm hm3) (Ne.symm hb3)
    have e₅ := keep m₃ (Ne.symm ht4) (Ne.symm hm4) (Ne.symm hb4)
    have e₆ := keep b₁ (Ne.symm ht5) (Ne.symm hm5) (Ne.symm hb5)
    have e₇ := keep b₃ (Ne.symm ht6) (Ne.symm hm6) (Ne.symm hb6)
    -- normalise: f t' = f t₁ = f t₃, f m' = f m₁
    rw [← hB1] at hA1 hA2
    rw [← hC1] at hA2
    have arith := z3_r3b (f t₁) (f m₁) (f m₃) (f b₁) (f b') (f b₃) hA2 hB2 hC2
    refine ⟨F, valid_three.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [sat_isX hA, e₄, em, e₁, et]
      exact ⟨rfl, arith.2.2.1⟩
    · rw [sat_isX hB, e₆, eb, et, e₃, ← hA1]
      exact ⟨rfl, arith.2.2.2⟩
    · rw [sat_isX hC, eb, e₇, em, e₅]
      exact ⟨arith.1, arith.2.1⟩
    · intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact e₁
      · exact e₃
      · exact e₄
      · exact e₅
      · exact e₆
      · exact e₇
  const₁ := by
    intro f hf hbd
    rw [valid_three, sat_isX hA, sat_isX hB, sat_isX hC] at hf
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩, ⟨hC1, hC2⟩⟩ := hf
    have k : ∀ x, x ∈ [t₁, t₃, m₁, m₃, b₁, b₃] → f x = f t₁ :=
      fun x hx => hbd x hx t₁ (by simp)
    have k₃ := k t₃ (by simp); have k₄ := k m₁ (by simp); have k₅ := k m₃ (by simp)
    have k₆ := k b₁ (by simp); have k₇ := k b₃ (by simp)
    have et : f t = f t₁ := hA1.symm
    have em : f m = f t₁ := by rw [k₄] at hA2; exact z3_cancel_left _ _ hA2
    have eb : f b = f t₁ := by rw [k₆, et] at hB2; exact z3_cancel_left _ _ hB2
    apply allEq_of_const (f t₁)
    intro x hx
    rw [mem_labels_three, mem_labels_isX hA, mem_labels_isX hB, mem_labels_isX hC] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    all_goals first | rfl | assumption
  const₂ := by
    intro f hf hbd
    rw [valid_three, sat_isX hA', sat_isX hB', sat_isX hC'] at hf
    obtain ⟨⟨hA1, hA2⟩, ⟨hB1, hB2⟩, ⟨hC1, hC2⟩⟩ := hf
    have k : ∀ x, x ∈ [t₁, t₃, m₁, m₃, b₁, b₃] → f x = f t₁ :=
      fun x hx => hbd x hx t₁ (by simp)
    have k₃ := k t₃ (by simp); have k₄ := k m₁ (by simp); have k₅ := k m₃ (by simp)
    have k₆ := k b₁ (by simp); have k₇ := k b₃ (by simp)
    have et : f t' = f t₁ := hB1.symm
    have em : f m' = f t₁ := hC1.symm.trans k₄
    have eb : f b' = f t₁ := by rw [k₇] at hB2; exact z3_cancel_right _ _ hB2
    apply allEq_of_const (f t₁)
    intro x hx
    rw [mem_labels_three, mem_labels_isX hA', mem_labels_isX hB', mem_labels_isX hC'] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
    all_goals first | rfl | assumption

theorem localOK_joinJoin {p q r : Nat} (hqp : q ≠ p) (hqr : q ≠ r) :
    LocalOK [.J p q, .J q r] [.J p r] [p, r] where
  bd_ne := by simp
  bd₁ := by
    intro x hx; rw [mem_labels_two, mem_labels_J, mem_labels_J]; simp at hx; omega
  bd₂ := by intro x hx; rw [mem_labels_one, mem_labels_J]; simpa using hx
  ext₁₂ := by
    intro f hf
    rw [valid_two] at hf
    exact ⟨f, valid_one.mpr (hf.1.trans hf.2), fun _ _ => rfl⟩
  ext₂₁ := by
    intro g hg
    rw [valid_one] at hg
    have hp : upd g q (g p) p = g p := upd_ne _ _ (Ne.symm hqp)
    have hr : upd g q (g p) r = g r := upd_ne _ _ (Ne.symm hqr)
    refine ⟨upd g q (g p), valid_two.mpr ⟨?_, ?_⟩, ?_⟩
    · show _ = _; rw [hp, upd_same]
    · show _ = _; rw [hr, upd_same]; exact hg
    · intro x hx; simp at hx; rcases hx with rfl | rfl
      · exact hp
      · exact hr
  const₁ := by
    intro f hf hbd
    rw [valid_two] at hf
    have hpr : f p = f r := hbd p (by simp) r (by simp)
    apply allEq_of_const (f p)
    intro x hx
    rw [mem_labels_two, mem_labels_J, mem_labels_J] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl)
    · rfl
    · exact hf.1.symm
    · exact hf.1.symm
    · exact hpr.symm
  const₂ := by
    intro f _ hbd
    exact allEq_mono (fun x hx => by
      rw [mem_labels_one, mem_labels_J] at hx; simpa using hx) hbd

theorem localOK_joinUnder {c c' : Elem} {p q u o₁ o₂ : Nat}
    (hc : IsX c q u o₁ o₂) (hc' : IsX c' p u o₁ o₂) (hq : q ∉ [p, u, o₁, o₂]) :
    LocalOK [.J p q, c] [c'] [p, u, o₁, o₂] where
  bd_ne := by simp
  bd₁ := by
    intro x hx; rw [mem_labels_two, mem_labels_J, mem_labels_isX hc]; simp at hx; omega
  bd₂ := by
    intro x hx; rw [mem_labels_one, mem_labels_isX hc']; simp at hx; omega
  ext₁₂ := by
    intro f hf
    rw [valid_two, sat_isX hc] at hf
    obtain ⟨hJ : f p = f q, h1, h2⟩ := hf
    refine ⟨f, valid_one.mpr ?_, fun _ _ => rfl⟩
    rw [sat_isX hc', hJ]; exact ⟨h1, h2⟩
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
    · show F p = F q; rw [e₁, eq]
    · rw [sat_isX hc, eq, e₂, e₃, e₄]; exact hg
    · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact e₁
      · exact e₂
      · exact e₃
      · exact e₄
  const₁ := by
    intro f hf hbd
    rw [valid_two] at hf
    obtain ⟨hJ : f p = f q, _⟩ := hf
    have k : ∀ x, x ∈ [p, u, o₁, o₂] → f x = f p := fun x hx => hbd x hx p (by simp)
    apply allEq_of_const (f p)
    intro x hx
    rw [mem_labels_two, mem_labels_J, mem_labels_isX hc] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl | rfl | rfl)
    · rfl
    · exact hJ.symm
    · exact hJ.symm
    · exact k _ (by simp)
    · exact k _ (by simp)
    · exact k _ (by simp)
  const₂ := by
    intro f _ hbd
    refine allEq_mono (fun x hx => ?_) hbd
    rw [mem_labels_one, mem_labels_isX hc'] at hx
    simp; omega

theorem localOK_joinOver {c c' : Elem} {p q u₁ u₂ o : Nat}
    (hc : IsX c u₁ u₂ q o) (hc' : IsX c' u₁ u₂ p o) (hq : q ∉ [p, u₁, u₂, o]) :
    LocalOK [.J p q, c] [c'] [p, u₁, u₂, o] where
  bd_ne := by simp
  bd₁ := by
    intro x hx; rw [mem_labels_two, mem_labels_J, mem_labels_isX hc]; simp at hx; omega
  bd₂ := by
    intro x hx; rw [mem_labels_one, mem_labels_isX hc']; simp at hx; omega
  ext₁₂ := by
    intro f hf
    rw [valid_two, sat_isX hc] at hf
    obtain ⟨hJ : f p = f q, h1, h2⟩ := hf
    refine ⟨f, valid_one.mpr ?_, fun _ _ => rfl⟩
    rw [sat_isX hc', hJ]; exact ⟨h1, h2⟩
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
    · show F p = F q; rw [e₁, eq]
    · rw [sat_isX hc, eq, e₂, e₃, e₄]; exact hg
    · intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact e₁
      · exact e₂
      · exact e₃
      · exact e₄
  const₁ := by
    intro f hf hbd
    rw [valid_two] at hf
    obtain ⟨hJ : f p = f q, _⟩ := hf
    have k : ∀ x, x ∈ [p, u₁, u₂, o] → f x = f p := fun x hx => hbd x hx p (by simp)
    apply allEq_of_const (f p)
    intro x hx
    rw [mem_labels_two, mem_labels_J, mem_labels_isX hc] at hx
    rcases hx with (rfl | rfl) | (rfl | rfl | rfl | rfl)
    · rfl
    · exact hJ.symm
    · exact k _ (by simp)
    · exact k _ (by simp)
    · exact hJ.symm
    · exact k _ (by simp)
  const₂ := by
    intro f _ hbd
    refine allEq_mono (fun x hx => ?_) hbd
    rw [mem_labels_one, mem_labels_isX hc'] at hx
    simp; omega

theorem localOK_joinSymm {a b : Nat} : LocalOK [.J a b] [.J b a] [a, b] where
  bd_ne := by simp
  bd₁ := by intro x hx; rw [mem_labels_one, mem_labels_J]; simpa using hx
  bd₂ := by intro x hx; rw [mem_labels_one, mem_labels_J]; simp at hx; omega
  ext₁₂ := by
    intro f hf; rw [valid_one] at hf
    exact ⟨f, valid_one.mpr (show f b = f a from hf.symm), fun _ _ => rfl⟩
  ext₂₁ := by
    intro f hf; rw [valid_one] at hf
    exact ⟨f, valid_one.mpr (show f a = f b from hf.symm), fun _ _ => rfl⟩
  const₁ := by
    intro f _ hbd
    exact allEq_mono (fun x hx => by
      rw [mem_labels_one, mem_labels_J] at hx; simpa using hx) hbd
  const₂ := by
    intro f _ hbd
    exact allEq_mono (fun x hx => by
      rw [mem_labels_one, mem_labels_J] at hx; simp; omega) hbd

/-- Every local move satisfies the conditions of `LocalOK`. -/
theorem Move.localOK {T₁ T₂ : Diagram} {bd : List Nat} : Move T₁ T₂ bd → LocalOK T₁ T₂ bd
  | .r1 hk hzp hzq => localOK_r1 hk hzp hzq
  | .r2 h₁ h₂ hmn hm hn => localOK_r2 h₁ h₂ hmn hm hn
  | .r3 hA hB hC hA' hB' hC' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
      localOK_r3 hA hB hC hA' hB' hC' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  | .joinJoin hqp hqr => localOK_joinJoin hqp hqr
  | .joinUnder hc hc' hq => localOK_joinUnder hc hc' hq
  | .joinOver hc hc' hq => localOK_joinOver hc hc' hq
  | .joinSymm => localOK_joinSymm

/-! ## Reordering and relabelling -/

theorem nonTriv_of_perm {D D' : Diagram} (h : D.Perm D') : NonTriv D → NonTriv D' := by
  rintro ⟨f, hf, hnc⟩
  refine ⟨f, fun e he => hf e (h.mem_iff.mpr he), fun hc => hnc ?_⟩
  have hl : ∀ x, x ∈ labels D ↔ x ∈ labels D' := by
    intro x; simp only [mem_labels]
    exact ⟨fun ⟨e, he, hx⟩ => ⟨e, h.mem_iff.mp he, hx⟩,
      fun ⟨e, he, hx⟩ => ⟨e, h.mem_iff.mpr he, hx⟩⟩
  exact fun x hx y hy => hc x ((hl x).mp hx) y ((hl y).mp hy)

theorem sat_map {f : Nat → Color} {σ : Nat → Nat} {e : Elem} :
    (e.map σ).Sat f ↔ e.Sat (fun n => f (σ n)) := by
  cases e <;> rfl

theorem mem_labels_map {x : Nat} {σ : Nat → Nat} {e : Elem} :
    x ∈ (e.map σ).labels ↔ ∃ y, y ∈ e.labels ∧ σ y = x := by
  cases e <;> simp [Elem.map, Elem.labels, eq_comm]

theorem nonTriv_relabel {D : Diagram} (σ τ : Nat → Nat) (h₁ : ∀ n, τ (σ n) = n) :
    NonTriv D → NonTriv (D.map (Elem.map σ)) := by
  rintro ⟨f, hf, hnc⟩
  let g : Nat → Color := fun n => f (τ n)
  have hgσ : (fun n => g (σ n)) = f := funext fun n => by simp only [g, h₁]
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

theorem map_map_inv {D : Diagram} (σ τ : Nat → Nat) (h₁ : ∀ n, τ (σ n) = n) :
    (D.map (Elem.map σ)).map (Elem.map τ) = D := by
  rw [List.map_map]
  conv => rhs; rw [← List.map_id D]
  apply List.map_congr_left
  intro e _
  cases e <;> simp [Elem.map, h₁]

/-! ## The invariance theorem -/

theorem Step.nonTriv_iff {D D' : Diagram} : Step D D' → (NonTriv D ↔ NonTriv D')
  | .perm h => ⟨nonTriv_of_perm h, nonTriv_of_perm h.symm⟩
  | .relabel σ τ h₁ h₂ => by
      constructor
      · exact nonTriv_relabel σ τ h₁
      · intro h
        have := nonTriv_relabel τ σ h₂ h
        rwa [map_map_inv σ τ h₁] at this
  | .move hm fr₁ fr₂ => hm.localOK.nonTriv_iff fr₁ fr₂

/-- **Nontrivial 3-colorability is invariant under Reidemeister equivalence.** -/
theorem ReidEquiv.nonTriv_iff {D D' : Diagram} (h : ReidEquiv D D') :
    NonTriv D ↔ NonTriv D' := by
  induction h with
  | refl => exact Iff.rfl
  | step hs => exact hs.nonTriv_iff
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end KnotLean
