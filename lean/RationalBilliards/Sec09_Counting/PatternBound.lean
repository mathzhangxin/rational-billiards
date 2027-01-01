/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.AveragedCounting

/-!
# The bound for one pattern

This file completes the abstract form of the averaged counting lemma (Lemma 9.7 of the paper) by
deriving the pattern bound `w_σ ≤ C_* exp (-a h g_σ + b (j_σ - g_σ h))`, the hypothesis of
`averaged_counting`, from the three rate hypotheses of the paper (step "A bound for one
pattern").

Fix an offset `r`, a step `h` and a pattern `σ` on `L` sites; the site of index `i` is
`r + i * h`.  Let `onePos σ` be the increasing enumeration of the ones of `σ`.  The `t`-th one is
reached by a step of length `stepLen r h σ t`: *initialization* for `t = 0`, an *ordinary* step
if `t ≠ 0` and the length is `h` (adjacent ones), a *gap* otherwise.

* `card_ordinary_steps`, `sum_stepLen`: the number of ordinary steps is `adjOnes σ` and the step
  lengths add up to the last site `lastSite r h σ`.
* `prod_stepBound_le`: the product of the step bounds is at most
  `C₁ exp (rate * g h + β (j - g h))`.
-/

open MeasureTheory

namespace RationalBilliards

/-- the set of ones (hits) of a pattern -/
def ones {L : ℕ} (σ : Fin L → Bool) : Finset (Fin L) := Finset.univ.filter fun i => σ i = true

/-- the increasing enumeration of the ones of a pattern -/
def onePos {L : ℕ} (σ : Fin L → Bool) : Fin (ones σ).card ↪o Fin L :=
  (ones σ).orderEmbOfFin rfl

/-- the length of the step reaching the `t`-th one: from the origin for `t = 0` (the offset is
`r`), from the previous one otherwise -/
def stepLen (r h : ℕ) {L : ℕ} (σ : Fin L → Bool) (t : Fin (ones σ).card) : ℕ :=
  if (t : ℕ) = 0 then r + (onePos σ t : ℕ) * h
  else ((onePos σ t : ℕ) -
    (onePos σ ⟨t - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩ : ℕ)) * h

/-- the site of the last one of a pattern (`0` for the empty pattern) -/
def lastSite (r h : ℕ) {L : ℕ} (σ : Fin L → Bool) : ℕ :=
  if hne : (ones σ).Nonempty then r + ((ones σ).max' hne : ℕ) * h else 0

/-- step bounds: `Minit l` for initialization at index `l`, `Mord` for an ordinary step,
`Mgap l` across a gap of length `l` -/
noncomputable def stepBound (r h : ℕ) {L : ℕ} (σ : Fin L → Bool) (Minit Mgap : ℕ → ENNReal)
    (Mord : ENNReal) (t : Fin (ones σ).card) : ENNReal :=
  if (t : ℕ) = 0 then Minit (stepLen r h σ t)
  else if stepLen r h σ t = h then Mord else Mgap (stepLen r h σ t)

section Bookkeeping

variable {L : ℕ} (σ : Fin L → Bool)

/-- the enumerated positions are ones -/
lemma apply_onePos (t : Fin (ones σ).card) : σ (onePos σ t) = true :=
  (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem (ones σ) rfl t)).2

/-- every one is enumerated -/
lemma exists_onePos_eq {i : Fin L} (hi : σ i = true) : ∃ t, onePos σ t = i := by
  have h : i ∈ Set.range ((ones σ).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
  exact h

private lemma onePos_val_lt {t u : Fin (ones σ).card} (h : (t : ℕ) < u) :
    (onePos σ t : ℕ) < onePos σ u :=
  (onePos σ).strictMono (Fin.lt_def.2 h)

/-- a step other than the initialization is ordinary iff the two ones are adjacent -/
private lemma stepLen_eq_iff {r h : ℕ} (hh : 0 < h) (t : Fin (ones σ).card) (ht : (t : ℕ) ≠ 0) :
    stepLen r h σ t = h ↔ (onePos σ t : ℕ) =
      (onePos σ ⟨t - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩ : ℕ) + 1 := by
  have hlt : (onePos σ ⟨t - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩ : ℕ) < onePos σ t :=
    onePos_val_lt σ (by simp only; omega)
  simp only [stepLen, ht, ↓reduceIte]
  constructor
  · intro e
    have e' : ((onePos σ t : ℕ) -
        (onePos σ ⟨t - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩ : ℕ)) * h = 1 * h := by
      rw [e, one_mul]
    have := Nat.eq_of_mul_eq_mul_right hh e'
    omega
  · intro e
    rw [e, Nat.add_sub_cancel_left, one_mul]

/-- the number of ordinary steps is the number of adjacent pairs of ones -/
lemma card_ordinary_steps {r h : ℕ} (hh : 0 < h) :
    (Finset.univ.filter fun t : Fin (ones σ).card =>
      (t : ℕ) ≠ 0 ∧ stepLen r h σ t = h).card = adjOnes σ := by
  unfold adjOnes
  refine Finset.card_bij
    (fun t _ => onePos σ ⟨t - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩) ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht0, hts⟩ := (Finset.mem_filter.1 ht).2
    have e := (stepLen_eq_iff σ hh t ht0).1 hts
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, apply_onePos σ _, ?_⟩
    have hL : (onePos σ ⟨t - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩ : ℕ) + 1 < L := by
      rw [← e]; exact (onePos σ t).2
    refine ⟨hL, ?_⟩
    have e2 : (⟨(onePos σ ⟨t - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.2⟩ : ℕ) + 1, hL⟩ : Fin L) =
        onePos σ t := Fin.ext e.symm
    rw [e2]
    exact apply_onePos σ t
  · intro t ht u hu e
    have ht0 := (Finset.mem_filter.1 ht).2.1
    have hu0 := (Finset.mem_filter.1 hu).2.1
    have e' := congrArg Fin.val ((onePos σ).injective e)
    simp only at e'
    exact Fin.ext (by omega)
  · intro i hi
    obtain ⟨hi1, hiL, hi2⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨u, hu⟩ := exists_onePos_eq σ hi1
    obtain ⟨v, hv⟩ := exists_onePos_eq σ hi2
    have hu' : (onePos σ u : ℕ) = i := congrArg Fin.val hu
    have hv' : (onePos σ v : ℕ) = i + 1 := congrArg Fin.val hv
    have huv : (u : ℕ) < v := by
      by_contra hcon
      have h1 : (onePos σ v : ℕ) ≤ onePos σ u :=
        (onePos σ).monotone (Fin.le_def.2 (not_lt.1 hcon))
      omega
    have hvu : (v : ℕ) = u + 1 := by
      by_contra hcon
      have hw : (u : ℕ) + 1 < (ones σ).card := by have := v.2; omega
      have h1 := onePos_val_lt σ (t := u) (u := ⟨u + 1, hw⟩) (by simp)
      have h2 := onePos_val_lt σ (t := ⟨u + 1, hw⟩) (u := v) (by simp only; omega)
      omega
    have hv0 : (v : ℕ) ≠ 0 := by omega
    have hprev : (⟨v - 1, lt_of_le_of_lt (Nat.sub_le _ _) v.2⟩ : Fin (ones σ).card) = u :=
      Fin.ext (by simp only; omega)
    refine ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv0, ?_⟩, ?_⟩
    · rw [stepLen_eq_iff σ hh v hv0, hprev]
      omega
    · rw [hprev]
      exact hu

private lemma sum_range_telescope (r h : ℕ) (f : ℕ → ℕ) (m : ℕ)
    (hf : ∀ n < m, f n ≤ f (n + 1)) :
    ∑ n ∈ Finset.range (m + 1), (if n = 0 then r + f 0 * h else (f n - f (n - 1)) * h) =
      r + f m * h := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih fun n hn => hf n (Nat.lt_succ_of_lt hn)]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hf m (Nat.lt_succ_self m))
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [hd, Nat.add_sub_cancel_left]
    ring

/-- the step lengths add up to the last site -/
lemma sum_stepLen (r h : ℕ) (hne : (ones σ).Nonempty) :
    ∑ t, stepLen r h σ t = lastSite r h σ := by
  have hk : 0 < (ones σ).card := Finset.card_pos.2 hne
  obtain ⟨m, hm⟩ : ∃ m, (ones σ).card = m + 1 := ⟨(ones σ).card - 1, by omega⟩
  let f : ℕ → ℕ := fun n => if hn : n < (ones σ).card then (onePos σ ⟨n, hn⟩ : ℕ) else 0
  let F : ℕ → ℕ := fun n => if hn : n < (ones σ).card then stepLen r h σ ⟨n, hn⟩ else 0
  have h1 : ∑ t, stepLen r h σ t = ∑ t : Fin (ones σ).card, F t :=
    Finset.sum_congr rfl fun t _ => by simp [F]
  have hF : ∀ n ∈ Finset.range (m + 1),
      F n = if n = 0 then r + f 0 * h else (f n - f (n - 1)) * h := by
    intro n hn
    have hn' : n < (ones σ).card := by rw [hm]; exact Finset.mem_range.1 hn
    have hn1 : n - 1 < (ones σ).card := lt_of_le_of_lt (Nat.sub_le _ _) hn'
    by_cases h0 : n = 0
    · subst h0
      simp [F, f, stepLen, hk]
    · simp [F, f, stepLen, hn', hn1, h0]
  have hmono : ∀ n < m, f n ≤ f (n + 1) := by
    intro n hn
    have hn1 : n + 1 < (ones σ).card := by omega
    have hn0 : n < (ones σ).card := by omega
    simp only [f, hn1, hn0, ↓reduceDIte]
    exact (onePos_val_lt σ (t := ⟨n, hn0⟩) (u := ⟨n + 1, hn1⟩) (by simp)).le
  rw [h1, Fin.sum_univ_eq_sum_range F, hm, Finset.sum_congr rfl hF,
    sum_range_telescope r h f m hmono]
  have hlast : (ones σ).orderEmbOfFin rfl ⟨(ones σ).card - 1, Nat.sub_lt hk (Nat.succ_pos 0)⟩ =
      (ones σ).max' hne := Finset.orderEmbOfFin_last rfl hk
  have hm' : m < (ones σ).card := by omega
  have hidx : (⟨m, hm'⟩ : Fin (ones σ).card) =
      ⟨(ones σ).card - 1, Nat.sub_lt hk (Nat.succ_pos 0)⟩ := Fin.ext (by simp only; omega)
  have hfm : f m = ((ones σ).max' hne : ℕ) := by
    simp only [f, hm', ↓reduceDIte]
    rw [hidx]
    exact congrArg Fin.val hlast
  simp only [lastSite, hne, ↓reduceDIte, hfm]

/-- the ordinary steps alone have total length `g h` -/
lemma adjOnes_mul_le_lastSite (r : ℕ) {h : ℕ} (hh : 0 < h) (hne : (ones σ).Nonempty) :
    adjOnes σ * h ≤ lastSite r h σ := by
  rw [← sum_stepLen σ r h hne, ← card_ordinary_steps σ (r := r) hh]
  calc (Finset.univ.filter fun t : Fin (ones σ).card =>
        (t : ℕ) ≠ 0 ∧ stepLen r h σ t = h).card * h
      = ∑ t ∈ Finset.univ.filter fun t : Fin (ones σ).card =>
          (t : ℕ) ≠ 0 ∧ stepLen r h σ t = h, stepLen r h σ t := by
        rw [Finset.sum_congr rfl fun t ht => (Finset.mem_filter.1 ht).2.2, Finset.sum_const,
          smul_eq_mul]
    _ ≤ ∑ t, stepLen r h σ t :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- the last site is at most `h L` for offsets `r ≤ h` -/
lemma lastSite_le {r h : ℕ} (hr : r ≤ h) : lastSite r h σ ≤ h * L := by
  unfold lastSite
  by_cases hne : (ones σ).Nonempty
  · simp only [hne, ↓reduceDIte]
    have h1 := Nat.mul_le_mul_right h (Nat.succ_le_of_lt ((ones σ).max' hne).2)
    rw [Nat.succ_mul, Nat.mul_comm L h] at h1
    omega
  · simp [hne]

/-- the empty pattern has no adjacent pairs of ones -/
lemma adjOnes_eq_zero_of_ones_eq_empty (hne : ¬ (ones σ).Nonempty) : adjOnes σ = 0 := by
  unfold adjOnes
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact hne ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi.1⟩⟩

/-- the product of the step bounds, in exponential form -/
lemma prod_stepBound_le {r h : ℕ} (hh : 0 < h) {Minit Mgap : ℕ → ENNReal} {Mord : ENNReal}
    {rate β C₁ : ℝ} (hC₁ : 1 ≤ C₁) (hβ : 0 ≤ β)
    (hMord : Mord ≤ ENNReal.ofReal (Real.exp (rate * h)))
    (hMgap : ∀ l, Mgap l ≤ ENNReal.ofReal (Real.exp (β * l)))
    (hMinit : ∀ l, Minit l ≤ ENNReal.ofReal (C₁ * Real.exp (β * l)))
    (hne : (ones σ).Nonempty) :
    ∏ t, stepBound r h σ Minit Mgap Mord t ≤
      ENNReal.ofReal (C₁ * Real.exp (rate * (adjOnes σ * h) +
        β * (lastSite r h σ - adjOnes σ * h))) := by
  classical
  have _ := hβ
  have hk : 0 < (ones σ).card := Finset.card_pos.2 hne
  have hC₁0 : (0 : ℝ) ≤ C₁ := by linarith
  have hfac : ∀ t : Fin (ones σ).card, stepBound r h σ Minit Mgap Mord t ≤
      ENNReal.ofReal ((if (t : ℕ) = 0 then C₁ else 1) *
        Real.exp ((if (t : ℕ) ≠ 0 ∧ stepLen r h σ t = h then rate * h - β * h else 0) +
          β * stepLen r h σ t)) := by
    intro t
    unfold stepBound
    by_cases h0 : (t : ℕ) = 0
    · simp only [h0, ↓reduceIte, ne_eq, not_true_eq_false, false_and, zero_add]
      exact hMinit _
    · by_cases h1 : stepLen r h σ t = h
      · simp only [h0, h1, ↓reduceIte, ne_eq, not_false_eq_true, and_self, one_mul,
          sub_add_cancel]
        exact hMord
      · simp only [h0, h1, ↓reduceIte, ne_eq, not_false_eq_true, and_false, one_mul, zero_add]
        exact hMgap _
  have hprodc : ∏ t : Fin (ones σ).card, (if (t : ℕ) = 0 then C₁ else 1) = C₁ := by
    rw [Finset.prod_eq_single (⟨0, hk⟩ : Fin (ones σ).card)]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ 0 := fun h0 => hb (Fin.ext h0)
      simp [this]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hsume : ∑ t : Fin (ones σ).card,
      ((if (t : ℕ) ≠ 0 ∧ stepLen r h σ t = h then rate * h - β * h else 0) +
        β * stepLen r h σ t) =
      rate * (adjOnes σ * h) + β * (lastSite r h σ - adjOnes σ * h) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
      card_ordinary_steps σ hh, ← Nat.cast_sum, sum_stepLen σ r h hne, nsmul_eq_mul]
    ring
  calc ∏ t, stepBound r h σ Minit Mgap Mord t
      ≤ ∏ t : Fin (ones σ).card, ENNReal.ofReal ((if (t : ℕ) = 0 then C₁ else 1) *
        Real.exp ((if (t : ℕ) ≠ 0 ∧ stepLen r h σ t = h then rate * h - β * h else 0) +
          β * stepLen r h σ t)) := Finset.prod_le_prod fun t _ => hfac t
    _ = ENNReal.ofReal (∏ t : Fin (ones σ).card, ((if (t : ℕ) = 0 then C₁ else 1) *
        Real.exp ((if (t : ℕ) ≠ 0 ∧ stepLen r h σ t = h then rate * h - β * h else 0) +
          β * stepLen r h σ t))) := by
        refine (ENNReal.ofReal_prod_of_nonneg fun t _ => ?_).symm
        refine mul_nonneg ?_ (Real.exp_pos _).le
        split_ifs
        · exact hC₁0
        · exact zero_le_one
    _ = ENNReal.ofReal (C₁ * Real.exp (rate * (adjOnes σ * h) +
        β * (lastSite r h σ - adjOnes σ * h))) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, hprodc, hsume]

end Bookkeeping

end RationalBilliards
