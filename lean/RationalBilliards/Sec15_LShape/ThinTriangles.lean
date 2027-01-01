/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.MixingFiniteIndex

/-!
# Thin triangles and rotations (for Veech's lattice orbit formula)

`S = {(x, y) : 0 < y ≤ 1, |x| ≤ y}`.  The set `a_t⁻¹ S` is the triangle
`0 < y ≤ e^t`, `|x| ≤ e^{-2t} y`, of height `e^t` and small angle.  The set of the rotations `θ`
with `a_t r_θ v ∈ S` has

* the same measure `ang t > 0` for all `v` with `0 < |v| ≤ e^t`;
* at most this measure for every `v ≠ 0`, and it is empty for `|v| > e^t √(1 + e^{-4t})`.

Hence for a set `P` of nonzero integer vectors the average over the rotations of
`Θ_P(g) = #{p ∈ P : g p ∈ S}` at `a_t r_θ g` lies between `ang t` times the numbers of the `p ∈ P`
with `|g p| ≤ e^t` and with `|g p| ≤ e^t √(1 + e^{-4t})` (`le_circle`, `circle_le`).
-/

open Set Filter Topology MeasureTheory Function Matrix
open scoped ENNReal MatrixGroups Real

namespace RationalBilliards
namespace Sat20

/-- the linear action on the plane -/
def ap (g : SL(2, ℝ)) (v : ℝ × ℝ) : ℝ × ℝ :=
  (g.val 0 0 * v.1 + g.val 0 1 * v.2, g.val 1 0 * v.1 + g.val 1 1 * v.2)

lemma ap_mul (g h : SL(2, ℝ)) (v : ℝ × ℝ) : ap (g * h) v = ap g (ap h v) := by
  have e : ∀ i j, (g * h).val i j = g.val i 0 * h.val 0 j + g.val i 1 * h.val 1 j := fun i j => by
    change (g.val * h.val) i j = _
    rw [Matrix.mul_apply, Fin.sum_univ_two]
  unfold ap
  simp only [e]
  exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

lemma ap_one (v : ℝ × ℝ) : ap 1 v = v := by unfold ap; simp

lemma ap_a (t : ℝ) (v : ℝ × ℝ) : ap (SL2.aSL t) v = (Real.exp t * v.1, Real.exp (-t) * v.2) := by
  unfold ap; simp [SL2.aSL, SL2.a]

lemma ap_r (θ : ℝ) (v : ℝ × ℝ) : ap (SL2.rSL θ) v =
    (Real.cos θ * v.1 - Real.sin θ * v.2, Real.sin θ * v.1 + Real.cos θ * v.2) := by
  unfold ap; simp [SL2.rSL, SL2.r]; ring

lemma continuous_ap : Continuous fun q : SL(2, ℝ) × (ℝ × ℝ) => ap q.1 q.2 := by
  have h0 : ∀ i j, Continuous fun g : SL(2, ℝ) => g.val i j := fun i j =>
    (continuous_apply_apply i j).comp continuous_subtypeVal
  have h : ∀ i j, Continuous fun q : SL(2, ℝ) × (ℝ × ℝ) => q.1.val i j := fun i j =>
    (h0 i j).comp continuous_fst
  unfold ap
  have h1 := h 0 0
  have h2 := h 0 1
  have h3 := h 1 0
  have h4 := h 1 1
  fun_prop

/-- the square of the length -/
def nq (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2

lemma nq_nonneg (v : ℝ × ℝ) : 0 ≤ nq v := by unfold nq; positivity

lemma nq_r (θ : ℝ) (v : ℝ × ℝ) : nq (ap (SL2.rSL θ) v) = nq v := by
  rw [ap_r]; unfold nq; dsimp only
  linear_combination (v.1 ^ 2 + v.2 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- (D) the triangle -/
def tri : Set (ℝ × ℝ) := {v | 0 < v.2 ∧ v.2 ≤ 1 ∧ |v.1| ≤ v.2}

lemma measurableSet_tri : MeasurableSet tri := by
  have h1 : Measurable fun v : ℝ × ℝ => |v.1| := continuous_abs.measurable.comp measurable_fst
  exact (measurableSet_lt (f := fun _ : ℝ × ℝ => (0 : ℝ)) measurable_const measurable_snd).inter
    ((measurableSet_le (g := fun _ : ℝ × ℝ => (1 : ℝ)) measurable_snd measurable_const).inter
      (measurableSet_le h1 measurable_snd))

lemma nq_le_of_tri {v : ℝ × ℝ} (h : v ∈ tri) : nq v ≤ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
  unfold nq; nlinarith

/-- the angles in the thin cone about the vertical direction -/
def cone (t : ℝ) : Set ℝ := {θ | 0 < Real.cos θ ∧ |Real.sin θ| ≤ Real.exp (-(2 * t)) * Real.cos θ}

/-- (D) the measure of the angles of the thin triangle -/
noncomputable def ang (t : ℝ) : ℝ≥0∞ := volume (cone t ∩ Ioc 0 (2 * π))

lemma measurableSet_cone (t : ℝ) : MeasurableSet (cone t) := by
  have h1 : Measurable fun θ : ℝ => |Real.sin θ| :=
    continuous_abs.measurable.comp Real.measurable_sin
  exact (measurableSet_lt (f := fun _ : ℝ => (0 : ℝ)) measurable_const Real.measurable_cos).inter
    (measurableSet_le h1 (Real.measurable_cos.const_mul (Real.exp (-(2 * t)))))

lemma ang_ne_top (t : ℝ) : ang t ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (measure_mono (inter_subset_right (s := cone t)))

lemma ang_ne_zero (t : ℝ) : ang t ≠ 0 := by
  set U : Set ℝ := {θ | 0 < Real.cos θ ∧ |Real.sin θ| < Real.exp (-(2 * t)) * Real.cos θ} with hU
  have hUo : IsOpen U :=
    (isOpen_lt (f := fun _ => (0 : ℝ)) continuous_const Real.continuous_cos).inter
    (isOpen_lt (g := fun θ => Real.exp (-(2 * t)) * Real.cos θ) Real.continuous_sin.abs
      (Real.continuous_cos.const_mul _))
  have h0 : (0 : ℝ) ∈ U := by simp [hU, Real.exp_pos]
  have h1 : (U ∩ Ioo 0 (2 * π)).Nonempty := by
    have h2 : (0 : ℝ) ∈ closure (Ioo 0 (2 * π)) := by
      rw [closure_Ioo (by positivity)]; exact ⟨le_rfl, by positivity⟩
    exact mem_closure_iff.1 h2 U hUo h0
  have h3 := (hUo.inter isOpen_Ioo).measure_pos volume h1
  refine (h3.trans_le (measure_mono ?_)).ne'
  exact inter_subset_inter (fun θ h => ⟨h.1, h.2.le⟩) Ioo_subset_Ioc_self

lemma exists_polar (v : ℝ × ℝ) : ∃ α, v = (-(√(nq v) * Real.sin α), √(nq v) * Real.cos α) := by
  set z : ℂ := ⟨v.2, -v.1⟩ with hz
  have h1 : ‖z‖ = √(nq v) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, nq]; congr 1; ring
  refine ⟨z.arg, Prod.ext ?_ ?_⟩
  · rw [← h1, Complex.norm_mul_sin_arg]; simp [hz]
  · rw [← h1, Complex.norm_mul_cos_arg]

/-- the rotations that bring a vector of the direction `α` into the cone -/
lemma volume_shift (t α : ℝ) : volume {θ ∈ Ioc 0 (2 * π) | θ + α ∈ cone t} = ang t := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  set f : ℝ → ℝ≥0∞ := (cone t).indicator 1 with hf
  have hper : ∀ (k : AddSubgroup.zmultiples (2 * π)) (θ : ℝ), f (k +ᵥ θ) = f θ := by
    rintro ⟨_, k, rfl⟩ θ
    have h1 : ((⟨k • (2 * π), k, rfl⟩ : AddSubgroup.zmultiples (2 * π)) +ᵥ θ) =
        θ + k * (2 * π) := by
      change k • (2 * π) + θ = _
      rw [zsmul_eq_mul]; ring
    have h2 : θ + k * (2 * π) ∈ cone t ↔ θ ∈ cone t := by
      simp only [cone, mem_ofPred_eq, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    simp only [hf]
    change (cone t).indicator 1 ((⟨k • (2 * π), k, rfl⟩ : AddSubgroup.zmultiples (2 * π)) +ᵥ θ) = _
    rw [h1]
    by_cases h : θ ∈ cone t
    · rw [indicator_of_mem h, indicator_of_mem (h2.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (h2.1 h'))]
  have h1 := (isAddFundamentalDomain_Ioc hp α volume).setLIntegral_eq
    (isAddFundamentalDomain_Ioc hp 0 volume) f hper
  have hm := measurableSet_cone t
  rw [hf, setLIntegral_indicator hm, setLIntegral_indicator hm] at h1
  simp only [Pi.one_apply, setLIntegral_one, zero_add] at h1
  rw [ang, ← h1]
  have h2 : {θ ∈ Ioc 0 (2 * π) | θ + α ∈ cone t} = (· + α) ⁻¹' (cone t ∩ Ioc α (α + 2 * π)) := by
    ext θ
    simp only [mem_sep_iff, mem_preimage, mem_inter_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h3, by linarith, by linarith⟩
    · rintro ⟨h3, h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, h3⟩
  rw [h2, measure_preimage_add_right]

/-- the angles that bring `v` into the thin triangle -/
def ang' (t : ℝ) (v : ℝ × ℝ) : Set ℝ :=
  {θ ∈ Ioc 0 (2 * π) | ap (SL2.aSL t) (ap (SL2.rSL θ) v) ∈ tri}

lemma mem_tri_iff (t θ ρ α : ℝ) (hρ : 0 < ρ) :
    ap (SL2.aSL t) (ap (SL2.rSL θ) (-(ρ * Real.sin α), ρ * Real.cos α)) ∈ tri ↔
      θ + α ∈ cone t ∧ ρ * Real.cos (θ + α) ≤ Real.exp t := by
  have he := Real.exp_pos t
  have he' := Real.exp_pos (-t)
  have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
  have e1 : ap (SL2.rSL θ) (-(ρ * Real.sin α), ρ * Real.cos α) =
      (-(ρ * Real.sin (θ + α)), ρ * Real.cos (θ + α)) := by
    rw [ap_r, Real.sin_add, Real.cos_add]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  rw [e1, ap_a]
  set c := Real.cos (θ + α)
  set s := Real.sin (θ + α)
  simp only [tri, cone, mem_ofPred_eq]
  rw [mul_neg, abs_neg, abs_mul, abs_mul, abs_of_pos he, abs_of_pos hρ, h2]
  constructor
  · rintro ⟨h3, h4, h5⟩
    have h6 : 0 < c := by
      have := (mul_pos_iff_of_pos_left he').1 h3
      exact (mul_pos_iff_of_pos_left hρ).1 this
    refine ⟨⟨h6, ?_⟩, ?_⟩
    · have h7 : ρ * |s| ≤ ρ * (Real.exp (-t) * Real.exp (-t) * c) := by
        calc ρ * |s| = Real.exp (-t) * (Real.exp t * (ρ * |s|)) := by
              rw [← mul_assoc, mul_comm (Real.exp (-t)), h1, one_mul]
          _ ≤ Real.exp (-t) * (Real.exp (-t) * (ρ * c)) := mul_le_mul_of_nonneg_left h5 he'.le
          _ = _ := by ring
      exact le_of_mul_le_mul_left h7 hρ
    · calc ρ * c = Real.exp t * (Real.exp (-t) * (ρ * c)) := by rw [← mul_assoc, h1, one_mul]
        _ ≤ Real.exp t * 1 := mul_le_mul_of_nonneg_left h4 he.le
        _ = _ := mul_one _
  · rintro ⟨⟨h3, h4⟩, h5⟩
    refine ⟨by positivity, ?_, ?_⟩
    · calc Real.exp (-t) * (ρ * c) ≤ Real.exp (-t) * Real.exp t :=
            mul_le_mul_of_nonneg_left h5 he'.le
        _ = 1 := by rw [mul_comm, h1]
    · calc Real.exp t * (ρ * |s|) ≤ Real.exp t * (ρ * (Real.exp (-t) * Real.exp (-t) * c)) := by
            gcongr
        _ = (Real.exp t * Real.exp (-t)) * (Real.exp (-t) * (ρ * c)) := by ring
        _ = _ := by rw [h1, one_mul]

lemma volume_ang'_le (t : ℝ) {v : ℝ × ℝ} (hv : 0 < nq v) : volume (ang' t v) ≤ ang t := by
  obtain ⟨α, hα⟩ := exists_polar v
  rw [← volume_shift t α]
  refine measure_mono fun θ hθ => ⟨hθ.1, ?_⟩
  have h := hθ.2
  rw [hα] at h
  exact ((mem_tri_iff t θ _ α (Real.sqrt_pos.2 hv)).1 h).1

lemma volume_ang'_eq (t : ℝ) {v : ℝ × ℝ} (hv : 0 < nq v) (h1 : √(nq v) ≤ Real.exp t) :
    volume (ang' t v) = ang t := by
  refine le_antisymm (volume_ang'_le t hv) ?_
  obtain ⟨α, hα⟩ := exists_polar v
  rw [← volume_shift t α]
  refine measure_mono fun θ hθ => ⟨hθ.1, ?_⟩
  have h := (mem_tri_iff t θ _ α (Real.sqrt_pos.2 hv)).2 ⟨hθ.2, ?_⟩
  · rw [← hα] at h; exact h
  · refine le_trans ?_ h1
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.cos_le_one _)

lemma volume_ang'_zero (t : ℝ) {v : ℝ × ℝ}
    (h1 : Real.exp t * √(1 + Real.exp (-(4 * t))) < √(nq v)) : volume (ang' t v) = 0 := by
  have he := Real.exp_pos t
  have hv : 0 < √(nq v) := lt_of_le_of_lt (by positivity) h1
  obtain ⟨α, hα⟩ := exists_polar v
  suffices ang' t v = ∅ by rw [this, measure_empty]
  refine eq_empty_of_forall_notMem fun θ hθ => ?_
  have h := hθ.2
  rw [hα] at h
  obtain ⟨⟨h2, h3⟩, h4⟩ := (mem_tri_iff t θ _ α hv).1 h
  set c := Real.cos (θ + α)
  set s := Real.sin (θ + α)
  have h5 : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h6 : s ^ 2 ≤ Real.exp (-(4 * t)) * c ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs, mul_pow, ← Real.exp_natCast_mul] at this
    refine this.trans (le_of_eq ?_)
    congr 2; push_cast; ring
  have h7 : 1 ≤ (1 + Real.exp (-(4 * t))) * c ^ 2 := by linarith
  have h8 : nq v ≤ (Real.exp t) ^ 2 * (1 + Real.exp (-(4 * t))) := by
    have h9 : nq v * c ^ 2 ≤ Real.exp t ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h4 2
      rwa [mul_pow, Real.sq_sqrt (nq_nonneg v)] at this
    calc nq v = nq v * 1 := (mul_one _).symm
      _ ≤ nq v * ((1 + Real.exp (-(4 * t))) * c ^ 2) :=
          mul_le_mul_of_nonneg_left h7 (nq_nonneg v)
      _ = (nq v * c ^ 2) * (1 + Real.exp (-(4 * t))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h9 (by positivity)
  have h10 : √(nq v) ≤ Real.exp t * √(1 + Real.exp (-(4 * t))) := by
    refine (Real.sqrt_le_sqrt h8).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq he.le]
  linarith

/-! ## Sums over integer vectors -/

/-- an integer vector as a vector of the plane -/
def iv (p : ℤ × ℤ) : ℝ × ℝ := (p.1, p.2)

open Classical in
/-- (D) the number of the `p ∈ P` with `g p` in the triangle -/
noncomputable def Th (P : Set (ℤ × ℤ)) (g : SL(2, ℝ)) : ℝ≥0∞ :=
  ∑' p : ℤ × ℤ, if p ∈ P ∧ ap g (iv p) ∈ tri then 1 else 0

open Classical in
/-- (D) the number of the `p ∈ P` with `|g p| ≤ R` -/
noncomputable def Nn (P : Set (ℤ × ℤ)) (g : SL(2, ℝ)) (R : ℝ) : ℝ≥0∞ :=
  ∑' p : ℤ × ℤ, if p ∈ P ∧ √(nq (ap g (iv p))) ≤ R then 1 else 0

lemma ap_ne {g : SL(2, ℝ)} {p : ℤ × ℤ} (hp : p ≠ 0) : 0 < nq (ap g (iv p)) := by
  refine lt_of_le_of_ne (nq_nonneg _) fun h => hp ?_
  have h1 : ap g (iv p) = (0, 0) := by
    unfold nq at h
    have h2 : (ap g (iv p)).1 = 0 := by
      nlinarith [sq_nonneg (ap g (iv p)).1, sq_nonneg (ap g (iv p)).2]
    have h3 : (ap g (iv p)).2 = 0 := by
      nlinarith [sq_nonneg (ap g (iv p)).1, sq_nonneg (ap g (iv p)).2]
    exact Prod.ext h2 h3
  have h2 : iv p = (0, 0) := by
    rw [← ap_one (iv p), ← inv_mul_cancel g, ap_mul, h1]; simp [ap]
  have h3 := congrArg Prod.fst h2
  have h4 := congrArg Prod.snd h2
  simp only [iv, Int.cast_eq_zero] at h3 h4
  exact Prod.ext h3 h4

lemma measurable_Th (P : Set (ℤ × ℤ)) : Measurable (Th P) := by
  refine Measurable.tsum fun p => ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  by_cases hp : p ∈ P
  · simp only [hp, true_and]
    exact ((continuous_ap.comp (continuous_id.prodMk continuous_const)).measurable)
      measurableSet_tri
  · simp only [hp, false_and]; exact MeasurableSet.empty

lemma circle_eq (P : Set (ℤ × ℤ)) (g : SL(2, ℝ)) (t : ℝ) :
    ∫⁻ θ in Ioc 0 (2 * π), Th P (SL2.aSL t * SL2.rSL θ * g) =
      ∑' p : ℤ × ℤ, P.indicator (fun p => volume (ang' t (ap g (iv p)))) p := by
  classical
  have hc : Continuous fun θ : ℝ => SL2.aSL t * SL2.rSL θ * g :=
    (continuous_const.mul SL2.continuous_rSL).mul continuous_const
  have hm : ∀ p : ℤ × ℤ, Measurable fun θ : ℝ => ap (SL2.aSL t * SL2.rSL θ * g) (iv p) :=
    fun p => (continuous_ap.comp (hc.prodMk continuous_const)).measurable
  unfold Th
  rw [lintegral_tsum fun p => ?_]
  · refine tsum_congr fun p => ?_
    by_cases hp : p ∈ P
    · rw [indicator_of_mem hp]
      have h1 : ∀ θ,
          (if p ∈ P ∧ ap (SL2.aSL t * SL2.rSL θ * g) (iv p) ∈ tri then (1 : ℝ≥0∞) else 0) =
          {θ | ap (SL2.aSL t * SL2.rSL θ * g) (iv p) ∈ tri}.indicator 1 θ := fun θ => by
        simp only [hp, true_and, indicator, mem_ofPred_eq, Pi.one_apply]
      simp_rw [h1]
      rw [setLIntegral_indicator (s := {θ | ap (SL2.aSL t * SL2.rSL θ * g) (iv p) ∈ tri})
        (hm p measurableSet_tri)]
      simp only [Pi.one_apply, setLIntegral_one]
      congr 1
      ext θ
      simp only [ang', mem_inter_iff, mem_ofPred_eq, ap_mul]
      exact and_comm
    · rw [indicator_of_notMem hp]; simp [hp]
  · refine (Measurable.ite ?_ measurable_const measurable_const).aemeasurable
    by_cases hp : p ∈ P
    · simp only [hp, true_and]; exact hm p measurableSet_tri
    · simp only [hp, false_and]; exact MeasurableSet.empty

/-- the average over the rotations is at least the number of the `p ∈ P` with `|g p| ≤ e^t` -/
theorem le_circle {P : Set (ℤ × ℤ)} (h0 : (0 : ℤ × ℤ) ∉ P) (g : SL(2, ℝ)) (t : ℝ) :
    ang t * Nn P g (Real.exp t) ≤ ∫⁻ θ in Ioc 0 (2 * π), Th P (SL2.aSL t * SL2.rSL θ * g) := by
  rw [circle_eq, Nn, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p => ?_
  split_ifs with h
  · rw [indicator_of_mem h.1, volume_ang'_eq t (ap_ne fun e => h0 (e ▸ h.1)) h.2, mul_one]
  · simp

/-- the average over the rotations is at most the number of the `p ∈ P` with
`|g p| ≤ e^t √(1 + e^{-4t})` -/
theorem circle_le {P : Set (ℤ × ℤ)} (h0 : (0 : ℤ × ℤ) ∉ P) (g : SL(2, ℝ)) (t : ℝ) :
    ∫⁻ θ in Ioc 0 (2 * π), Th P (SL2.aSL t * SL2.rSL θ * g) ≤
      ang t * Nn P g (Real.exp t * √(1 + Real.exp (-(4 * t)))) := by
  rw [circle_eq, Nn, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun p => ?_
  by_cases hp : p ∈ P
  · rw [indicator_of_mem hp]
    split_ifs with h
    · rw [mul_one]; exact volume_ang'_le t (ap_ne fun e => h0 (e ▸ hp))
    · rw [volume_ang'_zero t (by by_contra h'; exact h ⟨hp, not_lt.1 h'⟩)]; exact zero_le
  · rw [indicator_of_notMem hp]; exact zero_le

end Sat20
end RationalBilliards
