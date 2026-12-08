import Target

/-!
The middle-factor argument follows Dvořáková and Pelantová,
*Reflection on the reflection complexity*, arXiv:2511.12358v1,
Lemmas 3 and 5 and Theorem 10. See also Allouche et al.,
arXiv:2406.09302v4, Theorems 23 and 39.
-/

open Function ReflectionComplexity

variable {A : Type*} [Fintype A]

private theorem factor_mem (x : ℕ → A) (n i : ℕ) : factor x n i ∈ factors x n := by
  classical
  simp [factors]

private theorem occurs {x : ℕ → A} {n : ℕ} {w : Fin n → A}
    (hw : w ∈ factors x n) : ∃ i, w = factor x n i := by
  classical
  simpa [factors] using hw

private abbrev Factor (x : ℕ → A) (n : ℕ) := ↥(factors x n)

private def atIndex (x : ℕ → A) (n i : ℕ) : Factor x n :=
  ⟨factor x n i, factor_mem x n i⟩

private theorem index_surj (x : ℕ → A) (n : ℕ) : Surjective (atIndex x n) := by
  intro ⟨w, hw⟩
  obtain ⟨i, hi⟩ := occurs hw
  exact ⟨i, Subtype.ext hi.symm⟩

omit [Fintype A] in
private theorem refl_equivalence (n : ℕ) : Equivalence (@reflectivelyEquivalent A n) := by
  constructor
  · intro u
    exact Or.inl rfl
  · intro u v huv
    rcases huv with rfl | h
    · exact Or.inl rfl
    · right
      funext k
      simp [h, Function.comp_apply]
  · intro u v w huv hvw
    rcases huv with rfl | h
    · exact hvw
    rcases hvw with rfl | h'
    · exact Or.inr h
    · left
      funext k
      simp [h', h, Function.comp_apply]

private abbrev reflRel (x : ℕ → A) (n : ℕ) (u v : Factor x n) :=
  reflectivelyEquivalent u.val v.val

private abbrev ReflectionClass (x : ℕ → A) (n : ℕ) := Quot (reflRel x n)

private def classAt (x : ℕ → A) (n i : ℕ) : ReflectionClass x n :=
  Quot.mk _ (atIndex x n i)

private theorem classAt_surj (x : ℕ → A) (n : ℕ) : Surjective (classAt x n) := by
  intro q
  induction q using Quot.ind with
  | mk u =>
    obtain ⟨i, rfl⟩ := index_surj x n u
    exact ⟨i, rfl⟩

private theorem class_eq {x : ℕ → A} {n i j : ℕ} :
    classAt x n i = classAt x n j ↔
      reflectivelyEquivalent (factor x n i) (factor x n j) := by
  constructor
  · intro h
    change Quot.mk (reflRel x n) (atIndex x n i) =
      Quot.mk (reflRel x n) (atIndex x n j) at h
    exact ((refl_equivalence n).comap (fun w : Factor x n => w.val)).eqvGen_iff.mp
      (Quot.eqvGen_exact h)
  · intro h
    exact Quot.sound (r := reflRel x n) h

private instance (x : ℕ → A) (n : ℕ) : Finite (ReflectionClass x n) :=
  Finite.of_surjective (Quot.mk (reflRel x n)) Quot.exists_rep

private def middle {n : ℕ} (w : Fin (n + 2) → A) : Fin n → A :=
  fun k => w ⟨k + 1, by omega⟩

omit [Fintype A] in
private theorem middle_factor (x : ℕ → A) (n i : ℕ) :
    middle (factor x (n + 2) i) = factor x n (i + 1) := by
  funext k
  change x (i + ((k : ℕ) + 1)) = x (i + 1 + (k : ℕ))
  congr 1
  omega

omit [Fintype A] in
private theorem middle_reverse {n : ℕ} (w : Fin (n + 2) → A) :
    middle (w ∘ Fin.rev) = middle w ∘ Fin.rev := by
  funext k
  unfold middle
  simp only [Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev]
  omega

private def centerFactor {x : ℕ → A} {n : ℕ} (w : Factor x (n + 2)) : Factor x n :=
  ⟨middle w.val, by
    obtain ⟨i, hi⟩ := occurs w.property
    rw [hi, middle_factor]
    exact factor_mem x n (i + 1)⟩

private def center (x : ℕ → A) (n : ℕ) : ReflectionClass x (n + 2) → ReflectionClass x n :=
  Quot.lift (fun w => Quot.mk _ (centerFactor w)) (by
    intro u v h
    apply Quot.sound
    change reflectivelyEquivalent (middle u.val) (middle v.val)
    rcases h with h | h
    · exact Or.inl (congrArg middle h)
    · exact Or.inr (by rw [h, middle_reverse]))

private theorem center_at (x : ℕ → A) (n i : ℕ) :
    center x n (classAt x (n + 2) i) = classAt x n (i + 1) := by
  apply Quot.sound
  exact Or.inl (middle_factor x n i).symm

private theorem all_but_prefix_in_range (x : ℕ → A) (n : ℕ) (q : ReflectionClass x n)
    (hq : q ≠ classAt x n 0) : ∃ e, center x n e = q := by
  obtain ⟨i, rfl⟩ := classAt_surj x n q
  cases i with
  | zero => exact (hq rfl).elim
  | succ i => exact ⟨classAt x (n + 2) i, center_at x n i⟩


/-- The two unreflected cropping maps used to detect a recurring left-special factor. -/
private def trim {n : ℕ} (offset : Fin 2) (w : Fin (n + 1) → A) : Fin n → A :=
  fun k => w ⟨(k : ℕ) + (offset : ℕ), by omega⟩

omit [Fintype A] in
private theorem trim_factor (x : ℕ → A) (n i : ℕ) (s : Fin 2) :
    trim s (factor x (n + 1) i) = factor x n (i + s) := by
  funext k
  change x (i + ((k : ℕ) + (s : ℕ))) = x (i + (s : ℕ) + (k : ℕ))
  congr 1
  omega

private def trimFactor (x : ℕ → A) (n : ℕ) (s : Fin 2) :
    Factor x (n + 1) → Factor x n := fun w =>
  ⟨trim s w.val, by
    obtain ⟨i, hi⟩ := occurs w.property
    rw [hi, trim_factor]
    exact factor_mem x n _⟩

private theorem trim_at (x : ℕ → A) (n : ℕ) (s : Fin 2) (i : ℕ) :
    trimFactor x n s (atIndex x (n + 1) i) = atIndex x n (i + s) :=
  Subtype.ext (trim_factor x n i s)

private theorem prefix_surj (x : ℕ → A) (n : ℕ) : Surjective (trimFactor x n 0) := by
  intro w
  obtain ⟨i, rfl⟩ := index_surj x n w
  exact ⟨atIndex x (n + 1) i, by simpa using trim_at x n 0 i⟩

/-- If no distinct longer factors share their suffix, then the prefix maps
are bijective and a repeated factor determines a periodic tail. -/
private theorem periodic_of_suffix_inj (x : ℕ → A) (n : ℕ)
    (hs : Injective (trimFactor x n 1)) : EventuallyPeriodicWord x := by
  classical
  have hcard : Fintype.card (Factor x (n + 1)) = Fintype.card (Factor x n) :=
    le_antisymm (Fintype.card_le_of_injective _ hs)
      (Fintype.card_le_of_surjective _ (prefix_surj x n))
  have hp := ((Fintype.bijective_iff_surjective_and_card (trimFactor x n 0)).2
    ⟨prefix_surj x n, hcard⟩).1
  have extend {i j : ℕ} (h : atIndex x n i = atIndex x n j) :
      atIndex x (n + 1) i = atIndex x (n + 1) j := by
    apply hp
    simpa only [trim_at, Fin.val_zero, add_zero] using h
  obtain ⟨i, j, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite (atIndex x n)
  wlog hij : i < j generalizing i j
  · exact this j i (Ne.symm hne) heq.symm (by omega)
  refine ⟨i, j - i, by omega, ?_⟩
  have step (t : ℕ) : atIndex x n (i + t) = atIndex x n (j + t) := by
    induction t with
    | zero => simpa using heq
    | succ t ih =>
      have h := congrArg (trimFactor x n 1) (extend ih)
      simpa only [trim_at, Fin.val_one, Nat.add_assoc] using h
  intro k hk
  have h := congrArg (fun w : Factor x (n + 1) => w.val 0) (extend (step (k - i)))
  have hi : i + (k - i) = k := by omega
  have hj : j + (k - i) = k + (j - i) := by omega
  simpa [atIndex, factor, hi, hj] using h.symm

private def Recurs (x : ℕ → A) {n : ℕ} (w : Fin n → A) : Prop :=
  ∀ b : ℕ, ∃ j ≥ b, factor x n j = w

private theorem recurring_tail (x : ℕ → A) (n : ℕ) :
    ∃ b, ∀ i ≥ b, Recurs x (factor x n i) := by
  classical
  have hb (w : Fin n → A) : ∃ b, ∀ i ≥ b, factor x n i = w → Recurs x w := by
    by_cases h : Recurs x w
    · exact ⟨0, fun _ _ _ => h⟩
    · unfold Recurs at h
      push Not at h
      obtain ⟨b, hb⟩ := h
      exact ⟨b, fun i hi hw => (hb i hi hw).elim⟩
  choose bound hbound using hb
  refine ⟨Finset.univ.sup bound, ?_⟩
  intro i hi
  exact hbound _ i ((Finset.le_sup (Finset.mem_univ (factor x n i))).trans hi) rfl

omit [Fintype A] in
private theorem shift_factor (x : ℕ → A) (n b i : ℕ) :
    factor (fun j => x (b + j)) n i = factor x n (b + i) := by
  funext k
  simp only [factor, Nat.add_assoc]

/-- The fixed-length part of Dvořáková and Pelantová's Proposition 9 is sufficient. -/
private theorem recurring_left_special (x : ℕ → A) (n : ℕ)
    (h : ¬ EventuallyPeriodicWord x) :
    ∃ i j : ℕ,
      Recurs x (factor x (n + 2) i) ∧ Recurs x (factor x (n + 2) j) ∧
      factor x (n + 1) (i + 1) = factor x (n + 1) (j + 1) ∧ x i ≠ x j := by
  obtain ⟨b, hb⟩ := recurring_tail x (n + 2)
  let y : ℕ → A := fun k => x (b + k)
  have hy : ¬ EventuallyPeriodicWord y := by
    rintro ⟨N, p, hp, H⟩
    refine h ⟨b + N, p, hp, fun i hi => ?_⟩
    have hshift : b + (i - b) = i := by omega
    simpa [y, ← Nat.add_assoc, hshift] using H (i - b) (by omega)
  have notInj : ¬ Injective (trimFactor y (n + 1) 1) :=
    fun hinj => hy (periodic_of_suffix_inj y (n + 1) hinj)
  obtain ⟨u, v, huv, hne⟩ := Function.not_injective_iff.mp notInj
  obtain ⟨i, rfl⟩ := index_surj y (n + 2) u
  obtain ⟨j, rfl⟩ := index_surj y (n + 2) v
  have hs' : atIndex y (n + 1) (i + 1) = atIndex y (n + 1) (j + 1) := by
    simpa only [trim_at, Fin.val_one] using huv
  have hs : factor x (n + 1) (b + i + 1) = factor x (n + 1) (b + j + 1) := by
    simpa only [atIndex, y, shift_factor, ← Nat.add_assoc] using congrArg Subtype.val hs'
  refine ⟨b + i, b + j, hb _ (by omega), hb _ (by omega), hs, ?_⟩
  intro he
  apply hne
  apply Subtype.ext
  simp only [atIndex, y, shift_factor]
  funext k
  by_cases hk : (k : ℕ) = 0
  · simpa [factor, hk] using he
  · let t : Fin (n + 1) := ⟨(k : ℕ) - 1, by omega⟩
    have ht := congrFun hs t
    unfold factor at ht ⊢
    change x (b + i + 1 + ((k : ℕ) - 1)) = x (b + j + 1 + ((k : ℕ) - 1)) at ht
    have hi : b + i + 1 + ((k : ℕ) - 1) = b + i + (k : ℕ) := by omega
    have hj : b + j + 1 + ((k : ℕ) - 1) = b + j + (k : ℕ) := by omega
    simpa only [hi, hj] using ht


omit [Fintype A] in
private theorem trim_reverse {n : ℕ} (w : Fin (n + 1) → A) :
    trim 1 (w ∘ Fin.rev) = trim 0 w ∘ Fin.rev := by
  funext k
  unfold trim
  simp only [Function.comp_apply]
  congr 1
  apply Fin.ext
  simp only [Fin.val_rev, Fin.val_one, Fin.val_zero, add_zero]
  omega

private theorem prefix_class_match {x : ℕ → A} {n i j : ℕ}
    (h : classAt x (n + 1) i = classAt x (n + 1) j) :
    classAt x n i = classAt x n j ∨ classAt x n i = classAt x n (j + 1) := by
  rcases class_eq.mp h with he | hr
  · left
    apply class_eq.mpr
    left
    simpa only [trim_factor, Fin.val_zero, add_zero] using congrArg (trim 0) he
  · right
    apply class_eq.mpr
    right
    simpa only [trim_reverse, trim_factor, Fin.val_one, Fin.val_zero, add_zero]
      using congrArg (trim 1) hr

private theorem distinct_same_suffix {x : ℕ → A} {n i j : ℕ}
    (hs : factor x (n + 1) (i + 1) = factor x (n + 1) (j + 1))
    (hh : x i ≠ x j) :
    classAt x (n + 2) i ≠ classAt x (n + 2) j := by
  intro he
  rcases class_eq.mp he with hd | hr
  · exact hh (by simpa [factor] using (congrFun hd 0).symm)
  · have hlast : x (i + (n + 1)) = x (j + (n + 1)) := by
      simpa [factor, Nat.add_comm n 1, ← Nat.add_assoc] using congrFun hs (Fin.last n)
    have h0 := congrFun hr 0
    have h1 := congrFun hr (Fin.last (n + 1))
    simp only [Function.comp_apply, Fin.rev_zero, Fin.rev_last,
      factor, Fin.val_last, Fin.val_zero, add_zero] at h0 h1
    exact hh (h1.symm.trans (hlast.symm.trans h0.symm))

/-- The first factor of length `n+1` that repeats up to reflection. -/
private def Repeats (x : ℕ → A) (n i : ℕ) : Prop :=
  ∃ j > i, classAt x (n + 1) i = classAt x (n + 1) j

private theorem exists_repeat (x : ℕ → A) (n : ℕ) : ∃ i, Repeats x n i := by
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite (classAt x (n + 1))
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨i, j, h, he⟩
  · exact ⟨j, i, h, he.symm⟩

/-- At a positive first repetition, the preceding extension is in the same
fiber as a later extension, but its class never appears at a later start. -/
private theorem preceding_extension (x : ℕ → A) (n i : ℕ) (hi : 0 < i)
    (hr : Repeats x n i) (hmin : ¬ Repeats x n (i - 1)) :
    (∃ j ≥ i, center x n (classAt x (n + 2) j) =
      center x n (classAt x (n + 2) (i - 1))) ∧
      ∀ j ≥ i, classAt x (n + 2) (i - 1) ≠ classAt x (n + 2) j := by
  constructor
  · obtain ⟨j, hj, he⟩ := hr
    rw [center_at, show i - 1 + 1 = i by omega]
    rcases prefix_class_match he with hd | hv
    · exact ⟨j - 1, by omega, by
        rw [center_at, show j - 1 + 1 = j by omega]
        exact hd.symm⟩
    · exact ⟨j, by omega, (center_at x n j).trans hv.symm⟩
  · intro j hj he
    rcases prefix_class_match he with hd | hv
    · exact hmin ⟨j, by omega, hd⟩
    · exact hmin ⟨j + 1, by omega, hv⟩

private theorem center_surj_of_repeat_zero (x : ℕ → A) (n : ℕ) (h : Repeats x n 0) :
    Surjective (center x n) := by
  intro q
  by_cases hq : q = classAt x n 0
  · obtain ⟨j, hj, he⟩ := h
    rcases prefix_class_match he with hd | hv
    · exact ⟨classAt x (n + 2) (j - 1), by
        rw [center_at, show j - 1 + 1 = j by omega, hq]
        exact hd.symm⟩
    · exact ⟨classAt x (n + 2) j, (center_at x n j).trans (hv.symm.trans hq.symm)⟩
  · exact all_but_prefix_in_range x n q hq


/-- Count the range after removing redundant representatives. -/
private theorem card_after_erasing {B C : Type*} [Finite B] [Finite C]
    (f : B → C) (removed : Finset B) (exceptions : Finset C)
    (h : ∀ q ∉ exceptions, ∃ e ∉ removed, f e = q) :
    Nat.card C + removed.card ≤ Nat.card B + exceptions.card := by
  classical
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  let keep : Finset B := Finset.univ \ removed
  have hcover : Finset.univ ⊆ keep.image f ∪ exceptions := by
    intro q _
    by_cases hq : q ∈ exceptions
    · exact Finset.mem_union_right _ hq
    · obtain ⟨e, hem, he⟩ := h q hq
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, by simp [keep, hem], he⟩)
  have hcard := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have himage : (keep.image f).card ≤ keep.card := Finset.card_image_le
  have hkeep : keep.card + removed.card = Fintype.card B := by
    simpa only [keep, Finset.card_univ] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ removed)
  simp only [Nat.card_eq_fintype_card]
  simp only [Finset.card_univ] at hcard
  omega

private theorem reflection_step_le (x : ℕ → A) (n : ℕ) :
    reflectionComplexity x n ≤ reflectionComplexity x (n + 2) := by
  classical
  change Nat.card (ReflectionClass x n) ≤ Nat.card (ReflectionClass x (n + 2))
  by_cases h0 : Repeats x n 0
  · have h := card_after_erasing (center x n) ∅ ∅
        (fun q _ => let ⟨e, he⟩ := center_surj_of_repeat_zero x n h0 q
                    ⟨e, Finset.notMem_empty e, he⟩)
    simpa using h
  · let i := Nat.find (exists_repeat x n)
    have hr : Repeats x n i := Nat.find_spec (exists_repeat x n)
    have hi : 0 < i := by
      by_contra! h
      exact h0 (by simpa [show i = 0 by omega] using hr)
    have hmin : ¬ Repeats x n (i - 1) := Nat.find_min (exists_repeat x n) (by omega)
    obtain ⟨⟨j, hj, hcenter⟩, hd⟩ := preceding_extension x n i hi hr hmin
    let old := classAt x (n + 2) (i - 1)
    have h := card_after_erasing (center x n) {old} {classAt x n 0} (by
      intro q hq
      obtain ⟨e, he⟩ := all_but_prefix_in_range x n q (by simpa using hq)
      by_cases h : e = old
      · exact ⟨classAt x (n + 2) j, by simpa using (hd j hj).symm, hcenter.trans (show center x n old = q from h ▸ he)⟩
      · exact ⟨e, by simpa using h, he⟩)
    simpa using h

private theorem reflection_step_lt (x : ℕ → A) (n : ℕ)
    (hnp : ¬ EventuallyPeriodicWord x) :
    reflectionComplexity x n < reflectionComplexity x (n + 2) := by
  classical
  change Nat.card (ReflectionClass x n) < Nat.card (ReflectionClass x (n + 2))
  obtain ⟨u, v, hu, hv, hs, hh⟩ := recurring_left_special x n hnp
  let a := classAt x (n + 2) u
  let b := classAt x (n + 2) v
  have hab : a ≠ b := distinct_same_suffix hs hh
  have habcenter : center x n b = center x n a := by
    rw [center_at, center_at]
    apply class_eq.mpr
    left
    have h := congrArg (trim 0) hs
    simpa only [trim_factor, Fin.val_zero, add_zero] using h
  by_cases h0 : Repeats x n 0
  · have h := card_after_erasing (center x n) {a} ∅ (by
      intro q _
      obtain ⟨e, he⟩ := center_surj_of_repeat_zero x n h0 q
      by_cases ha : e = a
      · exact ⟨b, by simpa using hab.symm, habcenter.trans (ha ▸ he)⟩
      · exact ⟨e, by simpa using ha, he⟩)
    simpa using h
  · let i := Nat.find (exists_repeat x n)
    have hr : Repeats x n i := Nat.find_spec (exists_repeat x n)
    have hi : 0 < i := by
      by_contra! h
      exact h0 (by simpa [show i = 0 by omega] using hr)
    have hmin : ¬ Repeats x n (i - 1) := Nat.find_min (exists_repeat x n) (by omega)
    obtain ⟨⟨j, hj, hcenter⟩, hd⟩ := preceding_extension x n i hi hr hmin
    let old := classAt x (n + 2) (i - 1)
    have recurs_ne {k : ℕ} (hk : Recurs x (factor x (n + 2) k)) :
        old ≠ classAt x (n + 2) k := by
      obtain ⟨l, hl, he⟩ := hk i
      have hkl : classAt x (n + 2) k = classAt x (n + 2) l :=
        class_eq.mpr (Or.inl he)
      exact fun h => hd l hl (h.trans hkl)
    have hoa : old ≠ a := recurs_ne hu
    have hob : old ≠ b := recurs_ne hv
    have replacement (q : ReflectionClass x n) (e : ReflectionClass x (n + 2)) (heo : e ≠ old)
        (he : center x n e = q) : ∃ t ∉ ({old, a} : Finset _), center x n t = q := by
      by_cases h : e = a
      · exact ⟨b, by simp [hob.symm, hab.symm], habcenter.trans (h ▸ he)⟩
      · exact ⟨e, by simp [heo, h], he⟩
    have h := card_after_erasing (center x n) {old, a} {classAt x n 0} (by
      intro q hq
      obtain ⟨e, he⟩ := all_but_prefix_in_range x n q (by simpa using hq)
      by_cases h : e = old
      · exact replacement q _ (hd j hj).symm (hcenter.trans (show center x n old = q from h ▸ he))
      · exact replacement q e h he)
    simpa [Finset.card_pair_eq_two_iff.mpr hoa] using h

private theorem periodic_reflection_bound (x : ℕ → A) (h : EventuallyPeriodicWord x) :
    ∃ B, ∀ n, reflectionComplexity x n ≤ B := by
  classical
  obtain ⟨N, p, hp, hx⟩ := h
  have reduce (i : ℕ) : ∃ j < N + p, ∀ k : ℕ, x (i + k) = x (j + k) := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < N + p
      · exact ⟨i, hi, fun _ => rfl⟩
      · obtain ⟨j, hj, he⟩ := ih (i - p) (by omega)
        refine ⟨j, hj, fun k => ?_⟩
        have halign : i - p + k + p = i + k := by omega
        rw [← halign, hx (i - p + k) (by omega)]
        exact he k
  refine ⟨N + p, fun n => ?_⟩
  change Nat.card (ReflectionClass x n) ≤ N + p
  let map : Fin (N + p) → ReflectionClass x n := fun j => classAt x n j
  have hsurj : Surjective map := by
    intro q
    obtain ⟨i, rfl⟩ := classAt_surj x n q
    obtain ⟨j, hj, he⟩ := reduce i
    exact ⟨⟨j, hj⟩, class_eq.mpr (Or.inl (funext fun k => he k))⟩
  let := Fintype.ofFinite (ReflectionClass x n)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Fintype.card_le_of_surjective map hsurj

/-- The direction proved in Allouche et al., Theorem 39. -/
private theorem flat_of_periodic (x : ℕ → A) (h : EventuallyPeriodicWord x) :
    ∃ n, reflectionComplexity x n = reflectionComplexity x (n + 2) := by
  obtain ⟨B, hB⟩ := periodic_reflection_bound x h
  by_contra hn
  push Not at hn
  have hgrow (t : ℕ) : t ≤ reflectionComplexity x (2 * t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hle := reflection_step_le x (2 * t)
      have hlt := lt_of_le_of_ne hle (hn (2 * t))
      rw [Nat.mul_succ]
      omega
  exact (Nat.not_succ_le_self B) ((hgrow (B + 1)).trans (hB _))

theorem wishpool_solution : wishpool_target_prop := by
  intro A _ x
  constructor
  · rintro ⟨n, hn⟩
    by_contra h
    exact (reflection_step_lt x n h).ne hn
  · exact flat_of_periodic x
