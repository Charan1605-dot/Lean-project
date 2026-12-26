import KnotLean.Invariance

/-!
# Genuine PD-code Reidemeister moves are `ReidEquiv` moves

`ReidEquiv` (in `Diagram.lean`) is built from *local* moves that use joins `J a b` as
bookkeeping.  A genuine Reidemeister move on a PD code (the kind found in KnotInfo or
the Knot Atlas) has no joins: R1 and R2 delete crossings and *merge* edge labels in the
rest of the diagram.

This file connects the two.  The key lemma is `contract`: a join `J p q` next to the rest
of a diagram `D`, in which `q` occurs exactly once, can be absorbed, giving `D` with `q`
renamed to `p`.  With it:

* `pd_r1`: deleting a kink crossing and merging its two outer edges,
* `pd_r1_circle`: deleting a kink that makes up a whole component (it becomes a circle),
* `pd_r2`: deleting a bigon and merging the two pairs of outer edges,
* `pd_r3`: the triangle move (it is already local),

are all `ReidEquiv`.  They are collected in the relation `PDEquiv`, and
`PDEquiv.reidEquiv` shows `PDEquiv ⊆ ReidEquiv`, so every invariant proved for
`ReidEquiv` (3-colorability, Fox `n`-colorings and their number) is also invariant
under the PD-code moves.

The PD moves are stated with the same generous crossing predicate `IsX` as the local
moves, so every orientation and sign is covered.  They assume the usual
well-formedness near the move: the merged labels occur exactly once elsewhere, and the
deleted interior labels occur nowhere else.
-/

namespace KnotLean

/-! ## Labels under maps and appends -/

theorem labels_append (D T : Diagram) : labels (D ++ T) = labels D ++ labels T := by
  induction D with
  | nil => rfl
  | cons e D ih => simp [labels, ih]

theorem labels_cons (e : Elem) (D : Diagram) : labels (e :: D) = e.labels ++ labels D := rfl

theorem labels_map_elem (σ : Nat → Nat) (D : Diagram) :
    labels (D.map (Elem.map σ)) = (labels D).map σ := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    cases e <;> simp [labels, Elem.map, Elem.labels, ih]

theorem mem_labels_of_mem {x : Nat} {e : Elem} {D : Diagram} (he : e ∈ D)
    (hx : x ∈ e.labels) : x ∈ labels D :=
  mem_labels.mpr ⟨e, he, hx⟩

/-- Rename `q` to `p`, leave every other label alone. -/
def subst (q p : Nat) : Nat → Nat := fun x => if x = q then p else x

theorem elem_map_eq_self {σ : Nat → Nat} {e : Elem} (h : ∀ x, x ∈ e.labels → σ x = x) :
    e.map σ = e := by
  cases e <;> simp_all [Elem.map, Elem.labels]

theorem map_subst_eq_self {q p : Nat} {L : Diagram} (h : q ∉ labels L) :
    L.map (Elem.map (subst q p)) = L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    rw [labels_cons, List.mem_append, not_or] at h
    simp only [List.map_cons, ih h.2]
    rw [elem_map_eq_self]
    intro x hx
    have : x ≠ q := fun e => h.1 (e ▸ hx)
    simp [subst, this]

theorem count_map_subst {q p y : Nat} (hyq : y ≠ q) (hyp : y ≠ p) (L : List Nat) :
    (L.map (subst q p)).count y = L.count y := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.map_cons, List.count_cons, ih]
    by_cases hx : x = q
    · subst hx; simp [subst, Ne.symm hyp, Ne.symm hyq]
    · simp [subst, hx]

theorem ReidEquiv.ofPerm {D D' : Diagram} (h : D.Perm D') : ReidEquiv D D' :=
  .step (.perm h)

/-- Freshness is automatic when the only interior label is absent from the context. -/
theorem fresh_of {D T : Diagram} {bd : List Nat} {q : Nat} (hq : q ∉ labels D)
    (h : ∀ x, x ∈ labels T → x = q ∨ x ∈ bd) : Fresh D T bd :=
  fun x hx hxD => (h x hx).resolve_left (fun e => hq (e ▸ hxD))

/-- Freshness when the tangle has no interior labels at all. -/
theorem fresh_all {D T : Diagram} {bd : List Nat} (h : ∀ x, x ∈ labels T → x ∈ bd) :
    Fresh D T bd :=
  fun x hx _ => h x hx

/-! ## Absorbing a join -/

/-- The local core of `contract`: a join `J p q` next to the one element `e` that contains
`q` is absorbed into it. -/
theorem contract_core {D₀ : Diagram} {e : Elem} {p q : Nat} (hqp : q ≠ p)
    (hce : e.labels.count q = 1) (hD₀ : q ∉ labels D₀) :
    ReidEquiv (D₀ ++ [.J p q, e]) (D₀ ++ [e.map (subst q p)]) := by
  cases e with
  | X a b c d =>
    simp only [Elem.labels] at hce
    have hq : a = q ∨ b = q ∨ c = q ∨ d = q := by
      apply Classical.byContradiction; intro h
      simp only [not_or] at h
      simp [h.1, h.2.1, h.2.2.1, h.2.2.2] at hce
    rcases hq with rfl | rfl | rfl | rfl
    · -- `q` is the first end of the under-strand
      have h' : b ≠ a ∧ c ≠ a ∧ d ≠ a := by
        simp [List.count_cons] at hce
        repeat' split at hce
        all_goals omega
      have hm : Move [.J p a, .X a b c d] [.X p b c d] [p, c, b, d] :=
        Move.joinUnder (Or.inl rfl) (Or.inl rfl) (by simp; omega)
      have hs := Step.move (D := D₀) hm
        (fresh_of hD₀ (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
        (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
      have : (Elem.X a b c d).map (subst a p) = .X p b c d := by
        simp [Elem.map, subst, h'.1, h'.2.1, h'.2.2]
      rw [this]; exact .step hs
    · -- `q` is the first end of the over-strand
      have h' : a ≠ b ∧ c ≠ b ∧ d ≠ b := by
        simp [List.count_cons] at hce
        repeat' split at hce
        all_goals omega
      have hm : Move [.J p b, .X a b c d] [.X a p c d] [p, a, c, d] :=
        Move.joinOver (Or.inl rfl) (Or.inl rfl) (by simp; omega)
      have hs := Step.move (D := D₀) hm
        (fresh_of hD₀ (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
        (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
      have : (Elem.X a b c d).map (subst b p) = .X a p c d := by
        simp [Elem.map, subst, h'.1, h'.2.1, h'.2.2]
      rw [this]; exact .step hs
    · -- `q` is the second end of the under-strand
      have h' : a ≠ c ∧ b ≠ c ∧ d ≠ c := by
        simp [List.count_cons] at hce
        repeat' split at hce
        all_goals omega
      have hm : Move [.J p c, .X a b c d] [.X a b p d] [p, a, b, d] :=
        Move.joinUnder (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inl rfl)))
          (by simp; omega)
      have hs := Step.move (D := D₀) hm
        (fresh_of hD₀ (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
        (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
      have : (Elem.X a b c d).map (subst c p) = .X a b p d := by
        simp [Elem.map, subst, h'.1, h'.2.1, h'.2.2]
      rw [this]; exact .step hs
    · -- `q` is the second end of the over-strand
      have h' : a ≠ d ∧ b ≠ d ∧ c ≠ d := by
        simp [List.count_cons] at hce
        repeat' split at hce
        all_goals omega
      have hm : Move [.J p d, .X a b c d] [.X a b c p] [p, a, c, b] :=
        Move.joinOver (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) (by simp; omega)
      have hs := Step.move (D := D₀) hm
        (fresh_of hD₀ (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
        (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
      have : (Elem.X a b c d).map (subst d p) = .X a b c p := by
        simp [Elem.map, subst, h'.1, h'.2.1, h'.2.2]
      rw [this]; exact .step hs
  | J a b =>
    simp only [Elem.labels] at hce
    have hq : a = q ∨ b = q := by
      apply Classical.byContradiction; intro h
      simp only [not_or] at h
      simp [h.1, h.2] at hce
    rcases hq with rfl | rfl
    · -- `J p q` followed by `J q b`
      have h' : b ≠ a := by
        simp [List.count_cons] at hce
        repeat' split at hce
        all_goals omega
      have hs := Step.move (D := D₀) (Move.joinJoin (p := p) (q := a) (r := b) hqp (Ne.symm h'))
        (fresh_of hD₀ (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
        (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
      have : (Elem.J a b).map (subst a p) = .J p b := by simp [Elem.map, subst, h']
      rw [this]; exact .step hs
    · -- `J p q` and `J a q`: flip the first join, then merge
      have h' : a ≠ b := by
        simp [List.count_cons] at hce
        repeat' split at hce
        all_goals omega
      have flip := Step.move (D := D₀ ++ [.J a b]) (Move.joinSymm (a := p) (b := b))
        (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
        (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
      have merge := Step.move (D := D₀)
        (Move.joinJoin (p := a) (q := b) (r := p) (Ne.symm h') hqp)
        (fresh_of hD₀ (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
        (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
      have : (Elem.J a b).map (subst b p) = .J a p := by simp [Elem.map, subst, h']
      rw [this]
      refine (ReidEquiv.ofPerm ?_).trans ((ReidEquiv.step flip).trans
        ((ReidEquiv.ofPerm ?_).trans (ReidEquiv.step merge)))
      · rw [List.perm_iff_count]; intro x; simp [List.count_append, List.count_cons] <;> omega
      · rw [List.perm_iff_count]; intro x; simp [List.count_append, List.count_cons]

/-- **Contraction.**  If `q` occurs exactly once in `D`, a join `J p q` can be absorbed
into `D`, renaming that occurrence of `q` to `p`. -/
theorem contract {D : Diagram} {p q : Nat} (hqp : q ≠ p) (hq : (labels D).count q = 1) :
    ReidEquiv (D ++ [.J p q]) (D.map (Elem.map (subst q p))) := by
  have hmem : q ∈ labels D := List.count_pos_iff.mp (by omega)
  obtain ⟨e, he, hqe⟩ := mem_labels.mp hmem
  obtain ⟨L, R, rfl⟩ := List.append_of_mem he
  have hc := hq
  simp only [labels_append, labels_cons, List.count_append] at hc
  have hce1 : 0 < e.labels.count q := List.count_pos_iff.mpr hqe
  have hL : q ∉ labels L := List.count_eq_zero.mp (by omega)
  have hR : q ∉ labels R := List.count_eq_zero.mp (by omega)
  have hce : e.labels.count q = 1 := by omega
  have hD₀ : q ∉ labels (L ++ R) := by
    rw [labels_append, List.mem_append, not_or]; exact ⟨hL, hR⟩
  have core := contract_core (p := p) hqp hce hD₀
  have hmap : (L ++ e :: R).map (Elem.map (subst q p)) = L ++ e.map (subst q p) :: R := by
    rw [List.map_append, List.map_cons, map_subst_eq_self hL, map_subst_eq_self hR]
  rw [hmap]
  refine (ReidEquiv.ofPerm ?_).trans (core.trans (ReidEquiv.ofPerm ?_))
  · rw [List.perm_iff_count]; intro x; simp [List.count_append, List.count_cons] <;> omega
  · rw [List.perm_iff_count]; intro x; simp [List.count_append, List.count_cons] <;> omega

/-! ## The PD-code moves -/

/-- **PD R1.**  Delete a kink crossing `k` (under-strand `p, z`, over-strand `z, q`, loop
edge `z`) and merge its outer edges, renaming `q` to `p` in the rest of the diagram. -/
theorem pd_r1 {D : Diagram} {k : Elem} {p q z : Nat} (hk : IsX k p z z q)
    (hzp : z ≠ p) (hzq : z ≠ q) (hz : z ∉ labels D) (hqp : q ≠ p)
    (hq : (labels D).count q = 1) :
    ReidEquiv (D ++ [k]) (D.map (Elem.map (subst q p))) := by
  have hs := Step.move (D := D) (Move.r1 hk hzp hzq)
    (fresh_of hz (by
      intro x hx
      rw [mem_labels_one, mem_labels_isX hk] at hx
      simp; omega))
    (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
  exact (ReidEquiv.step hs).trans (contract hqp hq)

/-- **PD R1 on a one-crossing component.**  If the kink's two outer ends are the same
edge `p`, the component becomes a crossingless circle `J p p`. -/
theorem pd_r1_circle {D : Diagram} {k : Elem} {p z : Nat} (hk : IsX k p z z p)
    (hzp : z ≠ p) (hz : z ∉ labels D) :
    ReidEquiv (D ++ [k]) (D ++ [.J p p]) := by
  exact .step (Step.move (D := D) (Move.r1 hk hzp hzp)
    (fresh_of hz (by
      intro x hx
      rw [mem_labels_one, mem_labels_isX hk] at hx
      simp; omega))
    (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega)))

/-- **PD R2.**  Strand `a₁ – k – a₂` passes over strand `b₁ – m – b₂` twice.  Delete the
two crossings and merge the outer edges: `a₂` becomes `a₁` and `b₂` becomes `b₁` in the
rest of the diagram.  (The four outer edges are assumed distinct, so the cases where an
outer edge leads straight back to the bigon are not covered here.) -/
theorem pd_r2 {D : Diagram} {c₁ c₂ : Elem} {a₁ a₂ b₁ b₂ m k : Nat}
    (h₁ : IsX c₁ b₁ m a₁ k) (h₂ : IsX c₂ m b₂ k a₂) (hmk : m ≠ k)
    (hm : m ∉ [a₁, a₂, b₁, b₂]) (hk : k ∉ [a₁, a₂, b₁, b₂])
    (hmD : m ∉ labels D) (hkD : k ∉ labels D) (hdist : [a₁, a₂, b₁, b₂].Nodup)
    (ha : (labels D).count a₂ = 1) (hb : (labels D).count b₂ = 1) :
    ReidEquiv (D ++ [c₁, c₂])
      ((D.map (Elem.map (subst a₂ a₁))).map (Elem.map (subst b₂ b₁))) := by
  simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false, not_or] at hdist
  simp only [List.mem_cons, List.mem_nil_iff, or_false, not_or] at hm hk
  -- R2 itself
  have hs := Step.move (D := D) (Move.r2 h₁ h₂ hmk (by simp; omega) (by simp; omega))
    (by
      intro x hx hxD
      rw [mem_labels_two, mem_labels_isX h₁, mem_labels_isX h₂] at hx
      have : x ≠ m := fun e => hmD (e ▸ hxD)
      have : x ≠ k := fun e => hkD (e ▸ hxD)
      simp; omega)
    (fresh_all (by intro x hx; simp [labels, Elem.labels] at hx ⊢; omega))
  -- absorb `J a₁ a₂`, with `J b₁ b₂` as part of the context
  have hca : (labels (D ++ [Elem.J b₁ b₂])).count a₂ = 1 := by
    simp [labels_append, labels, Elem.labels, List.count_append, List.count_cons, ha]
    omega
  have c₁' := contract (D := D ++ [Elem.J b₁ b₂]) (p := a₁) (q := a₂) (Ne.symm hdist.1.1) hca
  have hmapb : (D ++ [Elem.J b₁ b₂]).map (Elem.map (subst a₂ a₁)) =
      D.map (Elem.map (subst a₂ a₁)) ++ [Elem.J b₁ b₂] := by
    simp [Elem.map, subst]; omega
  rw [hmapb] at c₁'
  -- absorb `J b₁ b₂`
  have hcb : (labels (D.map (Elem.map (subst a₂ a₁)))).count b₂ = 1 := by
    rw [labels_map_elem, count_map_subst (by omega) (by omega), hb]
  have c₂' := contract (D := D.map (Elem.map (subst a₂ a₁))) (p := b₁) (q := b₂)
    (Ne.symm hdist.2.2.1) hcb
  refine (ReidEquiv.step hs).trans ((ReidEquiv.ofPerm ?_).trans (c₁'.trans c₂'))
  rw [List.perm_iff_count]; intro x; simp [List.count_append, List.count_cons] <;> omega

/-- **PD R3.**  The triangle move is already local: in a PD code it replaces three
crossings by three crossings, and the interior edges are not shared with the rest. -/
theorem pd_r3 {D : Diagram} {A B C A' B' C' : Elem}
    {t₁ t₃ m₁ m₃ b₁ b₃ t m b t' m' b' : Nat}
    (hA : IsX A m₁ m t₁ t) (hB : IsX B b₁ b t t₃) (hC : IsX C b b₃ m m₃)
    (hA' : IsX A' m' m₃ t' t₃) (hB' : IsX B' b' b₃ t₁ t') (hC' : IsX C' b₁ b' m₁ m')
    (htm : t ≠ m) (htb : t ≠ b) (hmb : m ≠ b)
    (htm' : t' ≠ m') (htb' : t' ≠ b') (hmb' : m' ≠ b')
    (ht : t ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) (hm : m ∉ [t₁, t₃, m₁, m₃, b₁, b₃])
    (hb : b ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) (ht' : t' ∉ [t₁, t₃, m₁, m₃, b₁, b₃])
    (hm' : m' ∉ [t₁, t₃, m₁, m₃, b₁, b₃]) (hb' : b' ∉ [t₁, t₃, m₁, m₃, b₁, b₃])
    (hint : ∀ x, x ∈ [t, m, b, t', m', b'] → x ∉ labels D) :
    ReidEquiv (D ++ [A, B, C]) (D ++ [A', B', C']) := by
  have nt := hint t (by simp); have nm := hint m (by simp); have nb := hint b (by simp)
  have nt' := hint t' (by simp); have nm' := hint m' (by simp)
  have nb' := hint b' (by simp)
  refine .step (Step.move (D := D)
    (Move.r3 hA hB hC hA' hB' hC' htm htb hmb htm' htb' hmb' ht hm hb ht' hm' hb') ?_ ?_)
  · intro x hx hxD
    rw [mem_labels_three, mem_labels_isX hA, mem_labels_isX hB, mem_labels_isX hC] at hx
    have : x ≠ t := fun e => nt (e ▸ hxD)
    have : x ≠ m := fun e => nm (e ▸ hxD)
    have : x ≠ b := fun e => nb (e ▸ hxD)
    simp; omega
  · intro x hx hxD
    rw [mem_labels_three, mem_labels_isX hA', mem_labels_isX hB', mem_labels_isX hC'] at hx
    have : x ≠ t' := fun e => nt' (e ▸ hxD)
    have : x ≠ m' := fun e => nm' (e ▸ hxD)
    have : x ≠ b' := fun e => nb' (e ▸ hxD)
    simp; omega

end KnotLean

namespace KnotLean

/-! ## The PD-code equivalence relation -/

/-- One genuine Reidemeister move on a PD code, or a reordering or relabelling. -/
inductive PDStep : Diagram → Diagram → Prop where
  | perm {D D' : Diagram} : D.Perm D' → PDStep D D'
  | relabel {D : Diagram} (σ τ : Nat → Nat) :
      (∀ n, τ (σ n) = n) → (∀ n, σ (τ n) = n) → PDStep D (D.map (Elem.map σ))
  | r1 {D : Diagram} {k : Elem} {p q z : Nat} :
      IsX k p z z q → z ≠ p → z ≠ q → z ∉ labels D → q ≠ p → (labels D).count q = 1 →
      PDStep (D ++ [k]) (D.map (Elem.map (subst q p)))
  | r1Circle {D : Diagram} {k : Elem} {p z : Nat} :
      IsX k p z z p → z ≠ p → z ∉ labels D → PDStep (D ++ [k]) (D ++ [.J p p])
  | r2 {D : Diagram} {c₁ c₂ : Elem} {a₁ a₂ b₁ b₂ m k : Nat} :
      IsX c₁ b₁ m a₁ k → IsX c₂ m b₂ k a₂ → m ≠ k →
      m ∉ [a₁, a₂, b₁, b₂] → k ∉ [a₁, a₂, b₁, b₂] → m ∉ labels D → k ∉ labels D →
      [a₁, a₂, b₁, b₂].Nodup → (labels D).count a₂ = 1 → (labels D).count b₂ = 1 →
      PDStep (D ++ [c₁, c₂])
        ((D.map (Elem.map (subst a₂ a₁))).map (Elem.map (subst b₂ b₁)))
  | r3 {D : Diagram} {A B C A' B' C' : Elem} {t₁ t₃ m₁ m₃ b₁ b₃ t m b t' m' b' : Nat} :
      IsX A m₁ m t₁ t → IsX B b₁ b t t₃ → IsX C b b₃ m m₃ →
      IsX A' m' m₃ t' t₃ → IsX B' b' b₃ t₁ t' → IsX C' b₁ b' m₁ m' →
      t ≠ m → t ≠ b → m ≠ b → t' ≠ m' → t' ≠ b' → m' ≠ b' →
      t ∉ [t₁, t₃, m₁, m₃, b₁, b₃] → m ∉ [t₁, t₃, m₁, m₃, b₁, b₃] →
      b ∉ [t₁, t₃, m₁, m₃, b₁, b₃] → t' ∉ [t₁, t₃, m₁, m₃, b₁, b₃] →
      m' ∉ [t₁, t₃, m₁, m₃, b₁, b₃] → b' ∉ [t₁, t₃, m₁, m₃, b₁, b₃] →
      (∀ x, x ∈ [t, m, b, t', m', b'] → x ∉ labels D) →
      PDStep (D ++ [A, B, C]) (D ++ [A', B', C'])

/-- Equivalence of diagrams under genuine PD-code Reidemeister moves. -/
inductive PDEquiv : Diagram → Diagram → Prop where
  | refl (D : Diagram) : PDEquiv D D
  | step {D D' : Diagram} : PDStep D D' → PDEquiv D D'
  | symm {D D' : Diagram} : PDEquiv D D' → PDEquiv D' D
  | trans {D D' D'' : Diagram} : PDEquiv D D' → PDEquiv D' D'' → PDEquiv D D''

theorem PDStep.reidEquiv {D D' : Diagram} : PDStep D D' → ReidEquiv D D'
  | .perm h => .step (.perm h)
  | .relabel σ τ h₁ h₂ => .step (.relabel σ τ h₁ h₂)
  | .r1 hk hzp hzq hz hqp hq => pd_r1 hk hzp hzq hz hqp hq
  | .r1Circle hk hzp hz => pd_r1_circle hk hzp hz
  | .r2 h₁ h₂ hmk hm hk hmD hkD hdist ha hb => pd_r2 h₁ h₂ hmk hm hk hmD hkD hdist ha hb
  | .r3 hA hB hC hA' hB' hC' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hint =>
      pd_r3 hA hB hC hA' hB' hC' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 hint

/-- **Every genuine PD-code Reidemeister equivalence is a `ReidEquiv`.**  So every
invariant of `ReidEquiv` is an invariant of `PDEquiv`. -/
theorem PDEquiv.reidEquiv {D D' : Diagram} (h : PDEquiv D D') : ReidEquiv D D' := by
  induction h with
  | refl D => exact .refl D
  | step hs => exact hs.reidEquiv
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end KnotLean
