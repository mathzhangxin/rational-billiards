/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Lyapunov.LimitMatrix

/-!
# The increasing list of the exponents, and oblique projections

For the multiplicative ergodic theorem [Ru79].  `lv χ r`: the `r`-th smallest value of an antitone
family `χ : Fin (k+1) → ℝ` (and `χ 0 + 1` after the last one), a measurable function of `χ`;
`cnt χ`: the number of values.  `gap χ`: a measurable lower bound of the distances.  `obl F B`: the
projection onto the image of `B` along the image of `F`, a rational function of the two orthogonal
projections.
-/

open Set Filter Topology MeasureTheory Matrix Ruelle79
open scoped InnerProductSpace RealInnerProductSpace

namespace RationalBilliards
namespace Sat19Met

section Lev

variable {k : ℕ}

/-- the next value -/
noncomputable def nx (χ : Fin (k + 1) → ℝ) (v : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => if v < χ i then χ i else χ 0 + 1

/-- the `r`-th smallest value -/
noncomputable def lv (χ : Fin (k + 1) → ℝ) : ℕ → ℝ
  | 0 => χ (Fin.last k)
  | r + 1 => nx χ (lv χ r)

variable {χ : Fin (k + 1) → ℝ} (ha : Antitone χ)

include ha

lemma nx_ge {v : ℝ} (hv : χ 0 ≤ v) : nx χ v = χ 0 + 1 := by
  have h : ∀ i, (if v < χ i then χ i else χ 0 + 1) = χ 0 + 1 := fun i =>
    ite_eq_right (not_lt.2 ((ha (Fin.zero_le i)).trans hv))
  unfold nx
  simp only [h, Finset.inf'_const]

omit ha in
lemma nx_le {v : ℝ} {i : Fin (k + 1)} (hv : v < χ i) : nx χ v ≤ χ i := by
  have := Finset.inf'_le (s := Finset.univ) (fun i => if v < χ i then χ i else χ 0 + 1)
    (Finset.mem_univ i)
  simp only [hv, ite_true] at this
  exact this

omit ha in
lemma nx_mem {v : ℝ} (hv : v < χ 0) : nx χ v ∈ vals χ ∧ v < nx χ v := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ) Finset.univ_nonempty
    fun i => if v < χ i then χ i else χ 0 + 1
  have h1 : nx χ v = if v < χ i then χ i else χ 0 + 1 := hi
  split_ifs at h1 with h
  · exact ⟨mem_vals.2 ⟨i, h1.symm⟩, h1 ▸ h⟩
  · have := nx_le hv; linarith

lemma nx_gt {v : ℝ} (hv : v ≤ χ 0) : v < nx χ v := by
  rcases hv.lt_or_eq with h | h
  · exact (nx_mem h).2
  · rw [nx_ge ha h.ge]; linarith

lemma lv_cases (r : ℕ) : lv χ r ∈ vals χ ∨ lv χ r = χ 0 + 1 := by
  cases r with
  | zero => exact Or.inl (mem_vals.2 ⟨_, rfl⟩)
  | succ r =>
    rcases lt_or_ge (lv χ r) (χ 0) with h | h
    · exact Or.inl (nx_mem h).1
    · exact Or.inr (nx_ge ha h)

lemma vals_le {v : ℝ} (hv : v ∈ vals χ) : v ≤ χ 0 := by
  obtain ⟨i, rfl⟩ := mem_vals.1 hv; exact ha (Fin.zero_le i)

lemma le_vals {v : ℝ} (hv : v ∈ vals χ) : lv χ 0 ≤ v := by
  obtain ⟨i, rfl⟩ := mem_vals.1 hv; exact ha (Fin.le_last i)

lemma lv_mem_iff (r : ℕ) : lv χ r ∈ vals χ ↔ lv χ r ≤ χ 0 := by
  refine ⟨vals_le ha, fun h => (lv_cases ha r).resolve_right fun h1 => ?_⟩
  linarith

lemma lv_le_succ (r : ℕ) : lv χ r ≤ lv χ (r + 1) := by
  rcases lt_or_ge (χ 0) (lv χ r) with h | h
  · have h1 := (lv_cases ha r).resolve_left fun h1 => absurd (vals_le ha h1) (not_le.2 h)
    show _ ≤ nx χ (lv χ r)
    rw [nx_ge ha h.le, h1]
  · exact (nx_gt ha h).le

lemma lv_mono : Monotone (lv χ) := monotone_nat_of_le_succ (lv_le_succ ha)

lemma lv_lt_succ {r : ℕ} (h : lv χ r ≤ χ 0) : lv χ r < lv χ (r + 1) := nx_gt ha h

lemma lv_ex : ∃ r, χ 0 < lv χ r := by
  by_contra h
  push Not at h
  have h1 : StrictMono (lv χ) := strictMono_nat_of_lt_succ fun r => lv_lt_succ ha (h r)
  have h2 : ∀ r, lv χ r ∈ (vals χ : Set ℝ) := fun r => (lv_mem_iff ha r).2 (h r)
  exact (Set.infinite_range_of_injective h1.injective)
    ((vals χ).finite_toSet.subset (by rintro _ ⟨r, rfl⟩; exact h2 r))

omit ha in
/-- the number of values -/
noncomputable def cnt (χ : Fin (k + 1) → ℝ) : ℕ := by
  classical exact if h : ∃ r, χ 0 < lv χ r then Nat.find h else 0

lemma lt_cnt (r : ℕ) : r < cnt χ ↔ lv χ r ≤ χ 0 := by
  classical
  have h := lv_ex ha
  have h1 : cnt χ = Nat.find h := by unfold cnt; rw [dite_eq_left h]
  rw [h1]
  constructor
  · intro h2; exact not_lt.1 (Nat.find_min h h2)
  · intro h2
    by_contra h3
    exact absurd (h2.trans_lt (Nat.find_spec h)) (not_lt.2 (lv_mono ha (not_lt.1 h3)))

lemma lt_cnt_mem (r : ℕ) : r < cnt χ ↔ lv χ r ∈ vals χ := by rw [lt_cnt ha, lv_mem_iff ha]

lemma lv_cnt {r : ℕ} (h : cnt χ ≤ r) : lv χ r = χ 0 + 1 :=
  (lv_cases ha r).resolve_left fun h1 => absurd ((lt_cnt_mem ha r).2 h1) (not_lt.2 h)

lemma lv_strict {r r' : ℕ} (h : r < r') (h' : r' < cnt χ) : lv χ r < lv χ r' :=
  (lv_lt_succ ha ((lt_cnt ha r).1 (h.trans h'))).trans_le (lv_mono ha h)

lemma lv_surj {v : ℝ} (hv : v ∈ vals χ) : ∃ r < cnt χ, v = lv χ r := by
  by_contra h
  push Not at h
  have h1 : ∀ r, lv χ r < v := fun r => by
    induction r with
    | zero =>
      have h0 := le_vals ha hv
      exact lt_of_le_of_ne h0 fun h2 => h 0 ((lt_cnt_mem ha 0).2 (h2 ▸ hv)) h2.symm
    | succ r ih =>
      obtain ⟨i, hi⟩ := mem_vals.1 hv
      have h2 : lv χ (r + 1) ≤ v := by rw [← hi]; exact nx_le (by rw [hi]; exact ih)
      exact lt_of_le_of_ne h2 fun h3 => h (r + 1) ((lt_cnt_mem ha _).2 (h3 ▸ hv)) h3.symm
  obtain ⟨r, hr⟩ := lv_ex ha
  exact absurd ((h1 r).trans_le (vals_le ha hv)) (not_lt.2 hr.le)

omit ha in
/-- no value between two consecutive levels -/
lemma lv_between {r : ℕ} {v : ℝ} (hv : v ∈ vals χ) (h : lv χ r < v) : lv χ (r + 1) ≤ v := by
  obtain ⟨i, rfl⟩ := mem_vals.1 hv; exact nx_le h

omit ha in
/-- a lower bound of the distances of the values -/
noncomputable def gap (χ : Fin (k + 1) → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun q : Fin (k + 1) × Fin (k + 1) =>
    if χ q.1 = χ q.2 then 1 else min 1 |χ q.1 - χ q.2|

omit ha in
lemma gap_pos : 0 < gap χ := by
  refine (Finset.lt_inf'_iff _).2 fun q _ => ?_
  split_ifs with h
  · exact one_pos
  · exact lt_min one_pos (abs_pos.2 (sub_ne_zero.2 h))

omit ha in
lemma gap_le_one : gap χ ≤ 1 := by
  have := Finset.inf'_le (s := Finset.univ) (fun q : Fin (k + 1) × Fin (k + 1) =>
    if χ q.1 = χ q.2 then 1 else min 1 |χ q.1 - χ q.2|) (Finset.mem_univ (0, 0))
  simp only [ite_true] at this
  exact this

omit ha in
lemma gap_le {i j : Fin (k + 1)} (h : χ i < χ j) : χ i + gap χ ≤ χ j := by
  have h1 := Finset.inf'_le (s := Finset.univ) (fun q : Fin (k + 1) × Fin (k + 1) =>
    if χ q.1 = χ q.2 then 1 else min 1 |χ q.1 - χ q.2|) (Finset.mem_univ (j, i))
  simp only [h.ne', ite_false] at h1
  have h2 : gap χ ≤ |χ j - χ i| := h1.trans (min_le_right _ _)
  rw [abs_of_pos (by linarith)] at h2
  linarith

/-- separation from a level -/
lemma lv_sep (r : ℕ) (i : Fin (k + 1)) : χ i + gap χ ≤ lv χ r ∨ lv χ r ≤ χ i := by
  rcases lt_or_ge (χ i) (lv χ r) with h | h
  · left
    rcases lv_cases ha r with h1 | h1
    · obtain ⟨j, hj⟩ := mem_vals.1 h1
      rw [← hj] at h ⊢; exact gap_le h
    · rw [h1]; have := ha (Fin.zero_le i); have := gap_le_one (χ := χ); linarith
  · exact Or.inr h

omit ha in
lemma measurable_inf {ι α : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace α] {f : ι → α → ℝ}
    (hf : ∀ i, Measurable (f i)) :
    Measurable fun a => Finset.univ.inf' Finset.univ_nonempty fun i => f i a := by
  have h1 : Measurable (Finset.univ.inf' Finset.univ_nonempty f) :=
    Finset.inf'_induction Finset.univ_nonempty f (fun _ h _ h' => h.inf h') fun i _ => hf i
  convert h1 using 1
  ext a
  rw [Finset.inf'_apply]

omit ha in
lemma measurable_lv (r : ℕ) : Measurable fun χ : Fin (k + 1) → ℝ => lv χ r := by
  induction r with
  | zero => exact measurable_pi_apply _
  | succ r ih =>
    refine measurable_inf (f := fun i χ => if lv χ r < χ i then χ i else χ 0 + 1) fun i => ?_
    exact Measurable.ite (measurableSet_lt ih (measurable_pi_apply i)) (measurable_pi_apply i)
      ((measurable_pi_apply 0).add_const 1)

omit ha in
lemma measurable_gap : Measurable fun χ : Fin (k + 1) → ℝ => gap χ := by
  refine measurable_inf (f := fun (q : Fin (k + 1) × Fin (k + 1)) (χ : Fin (k + 1) → ℝ) =>
    if χ q.1 = χ q.2 then 1 else min 1 |χ q.1 - χ q.2|) fun q => ?_
  exact Measurable.ite (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))
    measurable_const (Continuous.measurable (by fun_prop))

end Lev

/-! ### Oblique projections -/

section Obl

variable {m : ℕ}

/-- the Euclidean space -/
abbrev EV (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- the projection onto the image of `B` along the image of `F` -/
noncomputable def obl (F B : EV m →L[ℝ] EV m) : EV m →L[ℝ] EV m :=
  eM (mE B * (mE F + mE B)⁻¹)

variable {F B : EV m →L[ℝ] EV m} (hF : ∀ x y, ⟪F x, y⟫ = ⟪x, F y⟫) (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫)
  (hF2 : ∀ x, F (F x) = F x) (hB2 : ∀ x, B (B x) = B x)
  (h0 : ∀ x, F x = x → B x = x → x = 0)
  (hd : Module.finrank ℝ (LinearMap.range F.toLinearMap) +
    Module.finrank ℝ (LinearMap.range B.toLinearMap) = m)

include hF hB hF2 hB2 h0 hd

lemma unit_add : IsUnit (mE F + mE B).det := by
  have h1 : LinearMap.range F.toLinearMap ⊔ LinearMap.range B.toLinearMap = ⊤ := by
    have h2 : LinearMap.range F.toLinearMap ⊓ LinearMap.range B.toLinearMap = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 ?_
      rintro x ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
      refine h0 x ?_ ?_
      · rw [← hy]; exact hF2 y
      · rw [← hz]; exact hB2 z
    have h3 := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.range F.toLinearMap) (LinearMap.range B.toLinearMap)
    rw [h2, finrank_bot, add_zero, hd] at h3
    exact Submodule.eq_top_of_finrank_eq (by rw [h3]; simp)
  have hinj : ∀ u : EV m, F u + B u = 0 → u = 0 := fun u hu => by
    have h2 : ⟪F u, F u⟫ + ⟪B u, B u⟫ = 0 := by
      rw [hF u (F u), hB u (B u), hF2, hB2, ← inner_add_right, hu, inner_zero_right]
    have h3 : F u = 0 := by
      have := real_inner_self_nonneg (x := F u); have := real_inner_self_nonneg (x := B u)
      exact inner_self_eq_zero (𝕜 := ℝ).1 (by linarith)
    have h4 : B u = 0 := by rw [h3, zero_add] at hu; exact hu
    have h5 : u ∈ LinearMap.range F.toLinearMap ⊔ LinearMap.range B.toLinearMap := h1 ▸ trivial
    obtain ⟨p, ⟨p', rfl⟩, q, ⟨q', rfl⟩, hpq⟩ := Submodule.mem_sup.1 h5
    have h6 : ⟪u, u⟫ = 0 := by
      conv_lhs => rw [← hpq]
      rw [inner_add_left]
      show ⟪F p', _⟫ + ⟪B q', _⟫ = 0
      rw [hpq, hF, hB, h3, h4, inner_zero_right, inner_zero_right, add_zero]
    exact inner_self_eq_zero.1 h6
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine hv ?_
  have h7 := hinj (WithLp.toLp 2 v) (by
    ext i
    have h8 := congrFun hv2 i
    rw [Matrix.add_mulVec] at h8
    have e1 := congrFun (mE_mulVec F (WithLp.toLp 2 v)) i
    have e2 := congrFun (mE_mulVec B (WithLp.toLp 2 v)) i
    show F _ i + B _ i = 0
    rw [← e1, ← e2]; exact h8)
  ext i
  exact congrArg (fun z : EV m => z i) h7

/-- the decomposition of a vector -/
lemma obl_spec (y : EV m) : B (obl F B y) = obl F B y ∧ F (y - obl F B y) = y - obl F B y := by
  have hu := unit_add hF hB hF2 hB2 h0 hd
  set u := eM (mE F + mE B)⁻¹ y with hudef
  have h1 : obl F B y = B u := by
    rw [obl, eM_mul, eM_mE]; rfl
  have h2 : F u + B u = y := by
    have h3 : eM (mE F + mE B) * eM (mE F + mE B)⁻¹ = 1 := by
      rw [← eM_mul, Matrix.mul_nonsing_inv _ hu, eM_one]
    have h4 : eM (mE F + mE B) = F + B := by
      have : eM (mE F + mE B) = eM (mE F) + eM (mE B) :=
        map_add (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)) _ _
      rw [this, eM_mE, eM_mE]
    rw [h4] at h3
    exact congrArg (fun G : EV m →L[ℝ] EV m => G y) h3
  have h5 : y - B u = F u := by rw [← h2]; abel
  rw [h1, h5]
  exact ⟨hB2 u, hF2 u⟩

lemma obl_eq {y p : EV m} (h1 : B p = p) (h2 : F (y - p) = y - p) : obl F B y = p := by
  obtain ⟨h3, h4⟩ := obl_spec hF hB hF2 hB2 h0 hd y
  refine sub_eq_zero.1 (h0 _ ?_ ?_)
  · have : obl F B y - p = (y - p) - (y - obl F B y) := by abel
    rw [this, map_sub, h2, h4]
  · rw [map_sub, h1, h3]

lemma obl_fix (y : EV m) : obl F B y = y ↔ B y = y := by
  constructor
  · intro h; have := (obl_spec hF hB hF2 hB2 h0 hd y).1; rwa [h] at this
  · intro h; exact obl_eq hF hB hF2 hB2 h0 hd h (by simp)

lemma obl_ker (y : EV m) : obl F B y = 0 ↔ F y = y := by
  constructor
  · intro h; have := (obl_spec hF hB hF2 hB2 h0 hd y).2; rwa [h, sub_zero] at this
  · intro h; exact obl_eq hF hB hF2 hB2 h0 hd (by simp) (by simpa using h)

lemma trace_obl : LinearMap.trace ℝ (EV m) (obl F B).toLinearMap =
    Module.finrank ℝ (LinearMap.range B.toLinearMap) := by
  have h1 : LinearMap.range (obl F B).toLinearMap = LinearMap.range B.toLinearMap := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨_, (obl_spec hF hB hF2 hB2 h0 hd y).1⟩
    · rintro ⟨y, rfl⟩; exact ⟨B y, (obl_fix hF hB hF2 hB2 h0 hd _).2 (hB2 y)⟩
  have h2 : LinearMap.IsProj (LinearMap.range (obl F B).toLinearMap) (obl F B).toLinearMap :=
    ⟨fun x => ⟨x, rfl⟩, by
      rintro _ ⟨y, rfl⟩
      exact (obl_fix hF hB hF2 hB2 h0 hd _).2 (obl_spec hF hB hF2 hB2 h0 hd y).1⟩
  rw [h2.trace, h1]

end Obl

end Sat19Met
end RationalBilliards
