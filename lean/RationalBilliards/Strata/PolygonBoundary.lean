/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.UnbranchedCyclicCovers

/-!
# A polygon near a point of its boundary

For a polygonal surface (`IsTranslationSurface`) and a point `v` on the frontier of a piece, with
the directions given by angles:

* `ray_iff`: near `v` the frontier is a union of rays, the directions of the sides at `v`;
* `Out`, `In`: the sides that leave `v` and that arrive at `v`; both, for a point inside a side;
* `sector`: from the direction of an outgoing side one turns counterclockwise by an angle
  `0 < α < 2 π` through the piece, up to an incoming side;
* `not_mem_closure`: with simple corners the rest of a disc about `v` is outside the closed piece.
-/

open Set Filter Topology Metric

namespace RationalBilliards
namespace Sat18

open PolySystem

/-- (D) the point with polar coordinates `(r, θ)` -/
noncomputable def pol (r θ : ℝ) : ℂ := r * Complex.exp (θ * Complex.I)

lemma pol_zero (θ : ℝ) : pol 0 θ = 0 := by simp [pol]
lemma norm_pol {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : ‖pol r θ‖ = r := by
  rw [pol, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr]
lemma pol_eq (r θ : ℝ) : pol r θ = r • pol 1 θ := by simp [pol]
lemma pol_one_ne (θ : ℝ) : pol 1 θ ≠ 0 := by simp [pol, Complex.exp_ne_zero]
lemma continuous_pol : Continuous fun p : ℝ × ℝ => pol p.1 p.2 := by unfold pol; fun_prop
lemma continuous_pol' (r : ℝ) : Continuous fun θ : ℝ => pol r θ := by unfold pol; fun_prop

lemma pol_add_int (r θ : ℝ) (k : ℤ) : pol r (θ + k * (2 * Real.pi)) = pol r θ := by
  unfold pol
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

/-- two angles with positively proportional directions -/
lemma angle_eq {θ θ' t : ℝ} (ht : 0 < t) (h : pol 1 θ = t • pol 1 θ') :
    ∃ k : ℤ, θ = θ' + k * (2 * Real.pi) := by
  have h1 : t = 1 := by
    have := congrArg norm h
    rw [norm_smul, norm_pol zero_le_one, norm_pol zero_le_one, Real.norm_of_nonneg ht.le,
      mul_one] at this
    exact this.symm
  rw [h1, one_smul] at h
  simp only [pol, Complex.ofReal_one, one_mul] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨k, ?_⟩
  have h2 : ((θ : ℝ) : ℂ) = ((θ' + k * (2 * Real.pi) : ℝ) : ℂ) := by
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [hk]; push_cast; ring
  exact Complex.ofReal_injective h2

/-- every direction has an angle -/
lemma exists_angle {d : ℂ} (hd : d ≠ 0) : ∃ θ : ℝ, ∃ t : ℝ, 0 < t ∧ pol 1 θ = t • d := by
  refine ⟨Complex.arg d, ‖d‖⁻¹, inv_pos.2 (norm_pos_iff.2 hd), ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I d
  have h1 : (‖d‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hd).ne'
  rw [pol, Complex.ofReal_one, one_mul, Complex.real_smul]
  push_cast
  rw [eq_inv_mul_iff_mul_eq₀ h1]; exact h

/-- the point with the coordinates `r = ‖z‖` and an angle in a given interval -/
lemma exists_pol (z : ℂ) (a : ℝ) : ∃ θ ∈ Ico a (a + 2 * Real.pi), z = pol ‖z‖ θ := by
  refine ⟨toIcoMod Real.two_pi_pos a (Complex.arg z), toIcoMod_mem_Ico _ _ _, ?_⟩
  have h := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a (Complex.arg z)
  rw [zsmul_eq_mul] at h
  rw [← pol_add_int _ _ (toIcoDiv Real.two_pi_pos a (Complex.arg z)), h]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

variable {ι : Type*} {S : PolySystem ι}

variable (S) in
/-- (D) the side `e` of the piece `i` leaves the point `v`, or passes through it -/
def Out (i : ι) (v : ℂ) (e : ℂ × ℂ) : Prop := e ∈ S.sides i ∧ v ∈ segment ℝ e.1 e.2 ∧ v ≠ e.2

variable (S) in
/-- (D) the side `e` of the piece `i` arrives at the point `v`, or passes through it -/
def In (i : ι) (v : ℂ) (e : ℂ × ℂ) : Prop := e ∈ S.sides i ∧ v ∈ segment ℝ e.1 e.2 ∧ v ≠ e.1

/-- (D) `θ` is the angle of the direction `d` -/
def Ang (θ : ℝ) (d : ℂ) : Prop := ∃ t : ℝ, 0 < t ∧ pol 1 θ = t • d

variable (S) in
/-- (D) `θ` is the direction of a side at `v` -/
def Ray (i : ι) (v : ℂ) (θ : ℝ) : Prop :=
  (∃ e, Out S i v e ∧ Ang θ (e.2 - e.1)) ∨ ∃ e, In S i v e ∧ Ang θ (e.1 - e.2)

lemma Ang.add_int {θ : ℝ} {d : ℂ} (h : Ang θ d) (k : ℤ) : Ang (θ + k * (2 * Real.pi)) d := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, by rw [pol_add_int, h]⟩

lemma Ang.unique {θ θ' : ℝ} {d : ℂ} (h : Ang θ d) (h' : Ang θ' d) :
    ∃ k : ℤ, θ = θ' + k * (2 * Real.pi) := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨t', ht', h'⟩ := h'
  refine angle_eq (t := t * t'⁻¹) (by positivity) ?_
  rw [h, h', smul_smul, mul_assoc, inv_mul_cancel₀ ht'.ne', mul_one]

/-- a short step along a side from a point of it -/
lemma mem_openSegment_of_ang {p q v : ℂ} (hv : v ∈ segment ℝ p q) (hne : v ≠ q) {θ : ℝ}
    (hθ : Ang θ (q - p)) {r : ℝ} (hr : 0 < r) (hr' : r < ‖q - v‖) :
    v + pol r θ ∈ openSegment ℝ p q := by
  obtain ⟨t, ht, h⟩ := hθ
  rw [segment_eq_image_lineMap] at hv
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hv
  rw [openSegment_eq_image_lineMap]
  have hd : AffineMap.lineMap p q s + pol r θ = AffineMap.lineMap p q (s + r * t) := by
    rw [pol_eq, h, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    simp only [Complex.real_smul]; push_cast; ring
  have ht1 : t * ‖q - p‖ = 1 := by
    have := congrArg norm h
    rw [norm_pol zero_le_one, norm_smul, Real.norm_of_nonneg ht.le] at this
    exact this.symm
  have h2 : q - AffineMap.lineMap p q s = (1 - s : ℝ) • (q - p) := by
    rw [AffineMap.lineMap_apply_module']
    simp only [Complex.real_smul]; push_cast; ring
  rw [h2, norm_smul, Real.norm_of_nonneg (by linarith)] at hr'
  refine ⟨s + r * t, ⟨by positivity, ?_⟩, hd.symm⟩
  have : r * t < (1 - s) * ‖q - p‖ * t := mul_lt_mul_of_pos_right hr' ht
  nlinarith

/-- the directions of a segment at one of its points -/
lemma ang_of_mem_segment {p q v : ℂ} (hv : v ∈ segment ℝ p q) {r θ : ℝ} (hr : 0 < r)
    (h : v + pol r θ ∈ segment ℝ p q) :
    (v ≠ q ∧ Ang θ (q - p)) ∨ (v ≠ p ∧ Ang θ (p - q)) := by
  rw [segment_eq_image_lineMap] at hv h
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hv
  obtain ⟨u, ⟨hu0, hu1⟩, hu⟩ := h
  have h1 : pol r θ = (u - s : ℝ) • (q - p) := by
    have := eq_sub_of_add_eq' hu.symm
    rw [this, AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module']
    simp only [Complex.real_smul]; push_cast; ring
  have h2 : pol 1 θ = ((u - s) / r : ℝ) • (q - p) := by
    rw [pol_eq] at h1
    rw [div_eq_inv_mul, ← smul_smul, ← h1, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hpq : q - p ≠ 0 := fun h0 => pol_one_ne θ (by rw [h2, h0, smul_zero])
  have hus : u ≠ s := by
    rintro rfl
    exact pol_one_ne θ (by rw [h2]; simp)
  rcases lt_or_gt_of_ne hus with h3 | h3
  · refine Or.inr ⟨fun h4 => ?_, (s - u) / r, div_pos (by linarith) hr, ?_⟩
    · rw [AffineMap.lineMap_apply_module'] at h4
      have h5 : s • (q - p) = 0 := by simpa using h4
      rcases smul_eq_zero.1 h5 with h6 | h6
      · linarith
      · exact hpq h6
    · rw [h2, ← neg_sub q p, smul_neg, ← neg_smul]; congr 1; ring
  · refine Or.inl ⟨fun h4 => ?_, (u - s) / r, div_pos (by linarith) hr, h2⟩
    rw [AffineMap.lineMap_apply_module'] at h4
    have h5 : (1 - s) • (q - p) = 0 := by
      rw [sub_smul, one_smul]; linear_combination -h4
    rcases smul_eq_zero.1 h5 with h6 | h6
    · linarith
    · exact hpq h6

/-- **near a point the frontier is a union of rays** -/
lemma ray_iff (hS : S.WellFormed) (i : ι) (v : ℂ) : ∃ ε > 0, ∀ r, 0 < r → r < ε → ∀ θ,
    (v + pol r θ ∈ frontier (S.piece i) ↔ Ray S i v θ) ∧
    (∀ e, Out S i v e → Ang θ (e.2 - e.1) → v + pol r θ ∈ openSegment ℝ e.1 e.2) ∧
    (∀ e, In S i v e → Ang θ (e.1 - e.2) → v + pol r θ ∈ openSegment ℝ e.1 e.2) := by
  have h1 : ∀ e ∈ S.sides i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ,
      (v + pol r θ ∈ segment ℝ e.1 e.2 → v ∈ segment ℝ e.1 e.2) ∧
      (v ≠ e.2 → r < ‖e.2 - v‖) ∧ (v ≠ e.1 → r < ‖e.1 - v‖) := by
    intro e _
    have a1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ θ,
        v + pol r θ ∈ segment ℝ e.1 e.2 → v ∈ segment ℝ e.1 e.2 := by
      by_cases hv : v ∈ segment ℝ e.1 e.2
      · exact Eventually.of_forall fun _ _ _ => hv
      · have hc : IsClosed (segment ℝ e.1 e.2) := by
          rw [segment_eq_image_lineMap]
          exact (isCompact_Icc.image (by fun_prop)).isClosed
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hc.isOpen_compl v hv
        filter_upwards [Ioo_mem_nhdsGT hε] with r hr θ h
        exact absurd h (hb (by rw [mem_ball_iff_norm, add_sub_cancel_left, norm_pol hr.1.le]
                               exact hr.2))
    have a2 : ∀ q : ℂ, ∀ᶠ r in 𝓝[>] (0 : ℝ), v ≠ q → r < ‖q - v‖ := fun q => by
      by_cases hq : v = q
      · exact Eventually.of_forall fun _ h => absurd hq h
      · have : 0 < ‖q - v‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hq))
        filter_upwards [Ioo_mem_nhdsGT this] with r hr _ using hr.2
    filter_upwards [a1, a2 e.2, a2 e.1] with r b1 b2 b3 θ using ⟨b1 θ, b2, b3⟩
  have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ e ∈ S.sides i, ∀ θ,
      (v + pol r θ ∈ segment ℝ e.1 e.2 → v ∈ segment ℝ e.1 e.2) ∧
      (v ≠ e.2 → r < ‖e.2 - v‖) ∧ (v ≠ e.1 → r < ‖e.1 - v‖) :=
    (Filter.eventually_all_finset _).2 h1
  obtain ⟨ε, hε, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
  refine ⟨ε, hε, fun r hr hrε θ => ?_⟩
  have h4 := h3 ⟨hr, hrε⟩
  have ho : ∀ e, Out S i v e → Ang θ (e.2 - e.1) → v + pol r θ ∈ openSegment ℝ e.1 e.2 :=
    fun e he ha => mem_openSegment_of_ang he.2.1 he.2.2 ha hr ((h4 e he.1 θ).2.1 he.2.2)
  have hi : ∀ e, In S i v e → Ang θ (e.1 - e.2) → v + pol r θ ∈ openSegment ℝ e.1 e.2 :=
    fun e he ha => by
      rw [openSegment_symm]
      exact mem_openSegment_of_ang (by rw [segment_symm]; exact he.2.1) he.2.2 ha hr
        ((h4 e he.1 θ).2.2 he.2.2)
  refine ⟨?_, ho, hi⟩
  rw [hS.frontier_eq, mem_iUnion₂]
  constructor
  · rintro ⟨e, he, h⟩
    have hv := (h4 e he θ).1 h
    rcases ang_of_mem_segment hv hr h with h5 | h5
    · exact Or.inl ⟨e, ⟨he, hv, h5.1⟩, h5.2⟩
    · exact Or.inr ⟨e, ⟨he, hv, h5.1⟩, h5.2⟩
  · rintro (⟨e, he, ha⟩ | ⟨e, he, ha⟩)
    · exact ⟨e, he.1, openSegment_subset_segment ℝ _ _ (ho e he ha)⟩
    · exact ⟨e, he.1, openSegment_subset_segment ℝ _ _ (hi e he ha)⟩

/-! ### The two sides of a side -/

/-- the difference of two points of a circle about `v`, seen from the direction of the first -/
lemma im_pol_div {θ θ' r t : ℝ} {d : ℂ} (h : pol 1 θ = t • d) :
    ((pol r θ' - pol r θ) / d).im = r * t * Real.sin (θ' - θ) := by
  have hd : d ≠ 0 := by rintro rfl; exact pol_one_ne θ (by rw [h, smul_zero])
  have h1 : pol r θ' = ((r * t : ℝ) : ℂ) * Complex.exp ((θ' - θ : ℝ) * Complex.I) * d := by
    have h2 : pol r θ' = r • (Complex.exp ((θ' - θ : ℝ) * Complex.I) * pol 1 θ) := by
      simp only [pol, Complex.real_smul, Complex.ofReal_one, one_mul]
      rw [← Complex.exp_add]; congr 2; push_cast; ring
    rw [h2, h]; simp only [Complex.real_smul]; push_cast; ring
  have h2 : pol r θ = ((r * t : ℝ) : ℂ) * d := by
    rw [pol_eq, h]; simp only [Complex.real_smul]; push_cast; ring
  rw [h1, h2, sub_div, mul_div_cancel_right₀ _ hd, mul_div_cancel_right₀ _ hd, Complex.sub_im,
    Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, Complex.ofReal_im, sub_zero]

/-- on the left of an outgoing side is the piece, on its right the complement -/
lemma out_sides (hL : S.LeftOriented) {i : ι} {v : ℂ} {e : ℂ × ℂ} (he : e ∈ S.sides i) {r θ : ℝ}
    (hr : 0 < r) (hp : v + pol r θ ∈ openSegment ℝ e.1 e.2) (ha : Ang θ (e.2 - e.1)) :
    (∀ᶠ φ in 𝓝[>] θ, v + pol r φ ∈ S.piece i) ∧ ∀ᶠ φ in 𝓝[<] θ, v + pol r φ ∉ S.piece i := by
  obtain ⟨t, ht, h⟩ := ha
  obtain ⟨ε, hε, hw⟩ := hL i e he _ hp
  have h1 : Tendsto (fun φ => pol r φ - pol r θ) (𝓝 θ) (𝓝 0) := by
    have := ((continuous_pol' r).tendsto θ).sub_const (pol r θ)
    rwa [sub_self] at this
  have h2 : ∀ᶠ φ in 𝓝 θ, ‖pol r φ - pol r θ‖ < ε := by
    have := h1.eventually (Metric.ball_mem_nhds 0 hε)
    filter_upwards [this] with φ hφ
    exact mem_ball_zero_iff.1 hφ
  have h3 : ∀ φ, v + pol r θ + (pol r φ - pol r θ) = v + pol r φ := fun φ => by ring
  constructor
  · filter_upwards [h2.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT
      (show θ < θ + Real.pi by linarith [Real.pi_pos])] with φ a1 a2
    rw [← h3]
    refine (hw _ a1).1 ?_
    rw [im_pol_div h]
    exact mul_pos (mul_pos hr ht)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [a2.1]) (by linarith [a2.2]))
  · filter_upwards [h2.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT
      (show θ - Real.pi < θ by linarith [Real.pi_pos])] with φ a1 a2
    rw [← h3]
    refine (hw _ a1).2 ?_
    rw [im_pol_div h]
    exact mul_neg_of_pos_of_neg (mul_pos hr ht)
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [a2.2]) (by linarith [a2.1]))

/-- for an incoming side it is the other way round -/
lemma in_sides (hL : S.LeftOriented) {i : ι} {v : ℂ} {e : ℂ × ℂ} (he : e ∈ S.sides i) {r θ : ℝ}
    (hr : 0 < r) (hp : v + pol r θ ∈ openSegment ℝ e.1 e.2) (ha : Ang θ (e.1 - e.2)) :
    (∀ᶠ φ in 𝓝[<] θ, v + pol r φ ∈ S.piece i) ∧ ∀ᶠ φ in 𝓝[>] θ, v + pol r φ ∉ S.piece i := by
  obtain ⟨t, ht, h⟩ := ha
  obtain ⟨ε, hε, hw⟩ := hL i e he _ hp
  have h1 : Tendsto (fun φ => pol r φ - pol r θ) (𝓝 θ) (𝓝 0) := by
    have := ((continuous_pol' r).tendsto θ).sub_const (pol r θ)
    rwa [sub_self] at this
  have h2 : ∀ᶠ φ in 𝓝 θ, ‖pol r φ - pol r θ‖ < ε := by
    have := h1.eventually (Metric.ball_mem_nhds 0 hε)
    filter_upwards [this] with φ hφ
    exact mem_ball_zero_iff.1 hφ
  have h3 : ∀ φ, v + pol r θ + (pol r φ - pol r θ) = v + pol r φ := fun φ => by ring
  have h4 : ∀ φ, ((pol r φ - pol r θ) / (e.2 - e.1)).im = -(r * t * Real.sin (φ - θ)) :=
    fun φ => by
      rw [← im_pol_div h, ← neg_sub e.1 e.2, div_neg, Complex.neg_im]
  constructor
  · filter_upwards [h2.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsLT
      (show θ - Real.pi < θ by linarith [Real.pi_pos])] with φ a1 a2
    rw [← h3]
    refine (hw _ a1).1 ?_
    rw [h4]
    exact neg_pos.2 (mul_neg_of_pos_of_neg (mul_pos hr ht)
      (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [a2.2]) (by linarith [a2.1])))
  · filter_upwards [h2.filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT
      (show θ < θ + Real.pi by linarith [Real.pi_pos])] with φ a1 a2
    rw [← h3]
    refine (hw _ a1).2 ?_
    rw [h4]
    exact neg_neg_of_pos (mul_pos (mul_pos hr ht)
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [a2.1]) (by linarith [a2.2])))

/-- in a sector without sides the piece is all or nothing -/
lemma sector_const (hS : S.WellFormed) {i : ι} {v : ℂ} {ε : ℝ} (hε : ∀ r, 0 < r → r < ε → ∀ θ,
      (v + pol r θ ∈ frontier (S.piece i) ↔ Ray S i v θ)) {a b : ℝ}
    (hab : ∀ θ ∈ Ioo a b, ¬ Ray S i v θ) {r r' θ θ' : ℝ} (hr : r ∈ Ioo 0 ε) (hr' : r' ∈ Ioo 0 ε)
    (hθ : θ ∈ Ioo a b) (hθ' : θ' ∈ Ioo a b) (h : v + pol r θ ∈ S.piece i) :
    v + pol r' θ' ∈ S.piece i := by
  have h1 : IsPreconnected ((fun p : ℝ × ℝ => v + pol p.1 p.2) '' (Ioo 0 ε ×ˢ Ioo a b)) :=
    (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
      (continuous_const.add continuous_pol).continuousOn
  have h2 : (fun p : ℝ × ℝ => v + pol p.1 p.2) '' (Ioo 0 ε ×ˢ Ioo a b) ⊆ S.piece i := by
    refine h1.subset_left_of_subset_union (hS.isOpen i) isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_ ⟨_, ⟨(r, θ), ⟨hr, hθ⟩, rfl⟩, h⟩
    rintro _ ⟨⟨p1, p2⟩, ⟨h2, h3⟩, rfl⟩
    by_cases h4 : v + pol p1 p2 ∈ S.piece i
    · exact Or.inl h4
    · refine Or.inr fun h5 => hab _ h3 ((hε _ h2.1 h2.2 _).1 ?_)
      rw [(hS.isOpen i).frontier_eq]; exact ⟨h5, h4⟩
  exact h2 ⟨(r', θ'), ⟨hr', hθ'⟩, rfl⟩

/-! ### Uniqueness of the sides at a point -/

lemma not_mem_openSegment_left {p q : ℂ} (h : p ≠ q) : p ∉ openSegment ℝ p q := by
  rw [left_mem_openSegment_iff]; exact h

lemma out_unique (hS : S.WellFormed) (hU : S.SimpleCorners) {i : ι} {v : ℂ} {e e' : ℂ × ℂ}
    (h : Out S i v e) (h' : Out S i v e') : e = e' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  by_contra hne
  by_cases hv : v = e.1
  · by_cases hv' : v = e'.1
    · exact hne (hU i e h1 e' h1' (hv.symm.trans hv'))
    · exact Set.disjoint_left.1 (hS.sides_disjoint i e' h1' e h1 (Ne.symm hne))
        (mem_openSegment_of_ne_left_right (Ne.symm hv') (Ne.symm h3') h2') h2
  · exact Set.disjoint_left.1 (hS.sides_disjoint i e h1 e' h1' hne)
      (mem_openSegment_of_ne_left_right (Ne.symm hv) (Ne.symm h3) h2) h2'

/-- **the sector at an outgoing side**: turning counterclockwise from it one stays in the piece up
to
an incoming side -/
lemma sector' (hW : S.WellFormed) (hL : S.LeftOriented) {i : ι} {v : ℂ} {e : ℂ × ℂ}
    (he : Out S i v e) {θ : ℝ}
    (hθ : Ang θ (e.2 - e.1)) : ∃ θ' ∈ Ioo θ (θ + 2 * Real.pi), ∃ f, In S i v f ∧
      Ang θ' (f.1 - f.2) ∧ (∀ φ ∈ Ioo θ θ', ¬ Ray S i v φ) ∧
      ∃ ε > 0, ∀ r ∈ Ioo 0 ε, ∀ φ ∈ Ioo θ θ', v + pol r φ ∈ S.piece i := by
  obtain ⟨ε, hε, hr⟩ := ray_iff hW i v
  have hr₀ : 0 < ε / 2 := by linarith
  have hr₁ : ε / 2 < ε := by linarith
  set r₀ := ε / 2
  have hF : ∀ φ, v + pol r₀ φ ∈ frontier (S.piece i) ↔ Ray S i v φ :=
    fun φ => (hr r₀ hr₀ hr₁ φ).1
  have hO := hW.isOpen i
  have hfr : ∀ φ, v + pol r₀ φ ∈ S.piece i → ¬ Ray S i v φ := fun φ h h' => by
    have := (hF φ).2 h'
    rw [hO.frontier_eq] at this; exact this.2 h
  have hπ := Real.two_pi_pos
  have h1 := out_sides hL he.1 hr₀ ((hr r₀ hr₀ hr₁ θ).2.1 e he hθ) hθ
  obtain ⟨b, hb, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1.1
  have hb : θ < b := hb
  -- the next direction
  let A : Set ℝ := {φ | v + pol r₀ φ ∈ frontier (S.piece i)} ∩ Icc (min b (θ + 2 * Real.pi))
    (θ + 2 * Real.pi)
  have hAc : IsCompact A := isCompact_Icc.inter_left
    (isClosed_frontier.preimage (continuous_const.add (continuous_pol' r₀)))
  have hθ2 : Ang (θ + 2 * Real.pi) (e.2 - e.1) := by simpa using hθ.add_int 1
  have hAne : A.Nonempty := ⟨θ + 2 * Real.pi, (hF _).2 (Or.inl ⟨e, he, hθ2⟩), min_le_right _ _,
    le_rfl⟩
  obtain ⟨θ', ⟨h3, h4, h5⟩, hmin⟩ := hAc.exists_isLeast hAne
  have hlt : θ < θ' := (lt_min hb (by linarith)).trans_le h4
  have hno : ∀ φ ∈ Ioo θ θ', ¬ Ray S i v φ := by
    intro φ hφ hray
    by_cases hφb : φ < b
    · exact hfr φ (h2 ⟨hφ.1, hφb⟩) hray
    · exact absurd (hmin ⟨(hF φ).2 hray, (min_le_left _ _).trans (not_lt.1 hφb),
        hφ.2.le.trans h5⟩) (not_le.2 hφ.2)
  obtain ⟨φ₀, hφ₀, hφ₀'⟩ := exists_between (lt_min hb hlt)
  have hin : v + pol r₀ φ₀ ∈ S.piece i := h2 ⟨hφ₀, hφ₀'.trans_le (min_le_left _ _)⟩
  have hall : ∀ r ∈ Ioo 0 ε, ∀ φ ∈ Ioo θ θ', v + pol r φ ∈ S.piece i := fun r hr' φ hφ =>
    sector_const hW (fun r a b θ => (hr r a b θ).1) hno ⟨hr₀, hr₁⟩ hr'
      ⟨hφ₀, hφ₀'.trans_le (min_le_right _ _)⟩ hφ hin
  have hleft : ∀ᶠ φ in 𝓝[<] θ', v + pol r₀ φ ∈ S.piece i := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with φ hφ using hall r₀ ⟨hr₀, hr₁⟩ φ hφ
  have hnotout : ∀ e', Out S i v e' → ¬ Ang θ' (e'.2 - e'.1) := fun e' he' ha => by
    have := (out_sides hL he'.1 hr₀ ((hr r₀ hr₀ hr₁ θ').2.1 e' he' ha) ha).2
    obtain ⟨φ, a, b⟩ := (hleft.and this).exists
    exact b a
  have hlt' : θ' < θ + 2 * Real.pi := lt_of_le_of_ne h5 fun h => hnotout e he (h ▸ hθ2)
  rcases (hF θ').1 h3 with ⟨e', he', ha⟩ | ⟨f, hf, ha⟩
  · exact absurd ha (hnotout e' he')
  · exact ⟨θ', ⟨hlt, hlt'⟩, f, hf, ha, hno, ε, hε, hall⟩

lemma sector (hS : S.IsTranslationSurface) {i : ι} {v : ℂ} {e : ℂ × ℂ} (he : Out S i v e) {θ : ℝ}
    (hθ : Ang θ (e.2 - e.1)) : ∃ θ' ∈ Ioo θ (θ + 2 * Real.pi), ∃ f, In S i v f ∧
      Ang θ' (f.1 - f.2) ∧ (∀ φ ∈ Ioo θ θ', ¬ Ray S i v φ) ∧
      ∃ ε > 0, ∀ r ∈ Ioo 0 ε, ∀ φ ∈ Ioo θ θ', v + pol r φ ∈ S.piece i :=
  sector' hS.wellFormed hS.leftOriented he hθ

/-- **the rest of the disc**: with one outgoing side at `v`, the directions beyond the sector are
outside the closed piece -/
lemma not_mem_closure (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) {i : ι} {v : ℂ}
    {e : ℂ × ℂ} (he : Out S i v e) {θ θ' : ℝ} (hθ : Ang θ (e.2 - e.1))
    (hθ' : θ' ∈ Ioo θ (θ + 2 * Real.pi)) {f : ℂ × ℂ} (hf : In S i v f)
    (hf' : Ang θ' (f.1 - f.2)) : ∃ ε > 0, ∀ r ∈ Ioo 0 ε, ∀ φ ∈ Ioo θ' (θ + 2 * Real.pi),
      v + pol r φ ∉ closure (S.piece i) := by
  obtain ⟨ε, hε, hr⟩ := ray_iff hS.wellFormed i v
  have hO := hS.wellFormed.isOpen i
  refine ⟨ε, hε, fun r hrr φ hφ hcl => ?_⟩
  have hF : ∀ φ, v + pol r φ ∈ frontier (S.piece i) ↔ Ray S i v φ :=
    fun φ => (hr r hrr.1 hrr.2 φ).1
  have hfr : ∀ φ, v + pol r φ ∈ S.piece i → ¬ Ray S i v φ := fun φ h h' => by
    have := (hF φ).2 h'
    rw [hO.frontier_eq] at this; exact this.2 h
  -- no outgoing direction beyond the sector
  have hnotout : ∀ φ ∈ Ioo θ' (θ + 2 * Real.pi), ∀ e', Out S i v e' → ¬ Ang φ (e'.2 - e'.1) := by
    intro φ hφ e' he' ha
    obtain rfl := out_unique hS.wellFormed hU he he'
    obtain ⟨k, hk⟩ := ha.unique hθ
    have h1 : (0 : ℝ) < k := by
      by_contra hc
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) Real.two_pi_pos.le
      linarith [hφ.1, hθ'.1]
    have h2 : (k : ℝ) < 1 := by
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_lt.1 hc) Real.two_pi_pos.le
      linarith [hφ.2]
    have h3 : 0 < k := by exact_mod_cast h1
    have h4 : k < 1 := by exact_mod_cast h2
    omega
  -- not in the piece
  have hnotin : ∀ φ ∈ Ioo θ' (θ + 2 * Real.pi), v + pol r φ ∉ S.piece i := by
    intro φ hφ hin
    let A : Set ℝ := {φ | v + pol r φ ∈ frontier (S.piece i)} ∩ Icc θ' φ
    have hAc : IsCompact A := isCompact_Icc.inter_left
      (isClosed_frontier.preimage (continuous_const.add (continuous_pol' r)))
    have hAne : A.Nonempty := ⟨θ', (hF _).2 (Or.inr ⟨f, hf, hf'⟩), le_rfl, hφ.1.le⟩
    obtain ⟨ψ, ⟨h3, h4, h5⟩, hmax⟩ := hAc.exists_isGreatest hAne
    have hne : ψ < φ := lt_of_le_of_ne h5 fun h => hfr φ hin ((hF φ).1 (h ▸ h3))
    have hno : ∀ χ ∈ Ioo ψ φ, ¬ Ray S i v χ := fun χ hχ hray =>
      absurd (hmax ⟨(hF χ).2 hray, h4.trans hχ.1.le, hχ.2.le⟩) (not_le.2 hχ.1)
    -- a point of the piece in the sector before `φ`
    have hev : ∀ᶠ χ in 𝓝[<] φ, v + pol r χ ∈ S.piece i :=
      (((continuous_const.add (continuous_pol' r)).tendsto φ).eventually
        (hO.mem_nhds hin)).filter_mono nhdsWithin_le_nhds
    obtain ⟨χ, hχ, hχ'⟩ := (hev.and (Ioo_mem_nhdsLT hne)).exists
    have hall : ∀ χ' ∈ Ioo ψ φ, v + pol r χ' ∈ S.piece i := fun χ' h' =>
      sector_const hS.wellFormed (fun r a b θ => (hr r a b θ).1) hno hrr hrr hχ' h' hχ
    have hright : ∀ᶠ χ in 𝓝[>] ψ, v + pol r χ ∈ S.piece i := by
      filter_upwards [Ioo_mem_nhdsGT hne] with χ hχ using hall χ hχ
    rcases (hF ψ).1 h3 with ⟨e', he', ha⟩ | ⟨f', hf1, ha⟩
    · rcases h4.eq_or_lt with h6 | h6
      · -- `θ'` itself is an incoming direction
        have a1 := (in_sides hS.leftOriented hf.1 hrr.1 ((hr r hrr.1 hrr.2 θ').2.2 f hf hf') hf').2
        rw [h6] at a1
        obtain ⟨χ, a, b⟩ := (hright.and a1).exists
        exact b a
      · exact hnotout ψ ⟨h6, hne.trans hφ.2⟩ e' he' ha
    · have a1 := (in_sides hS.leftOriented hf1.1 hrr.1 ((hr r hrr.1 hrr.2 ψ).2.2 f' hf1 ha) ha).2
      obtain ⟨χ, a, b⟩ := (hright.and a1).exists
      exact b a
  by_cases hin : v + pol r φ ∈ S.piece i
  · exact hnotin φ hφ hin
  · rcases (hF φ).1 (by rw [hO.frontier_eq]; exact ⟨hcl, hin⟩) with ⟨e', he', ha⟩ | ⟨f', hf1, ha⟩
    · exact hnotout φ hφ e' he' ha
    · have a1 := (in_sides hS.leftOriented hf1.1 hrr.1 ((hr r hrr.1 hrr.2 φ).2.2 f' hf1 ha) ha).1
      obtain ⟨χ, a, b⟩ := (a1.and (Ioo_mem_nhdsLT hφ.1)).exists
      exact hnotin χ ⟨b.1, b.2.trans hφ.2⟩ a

end Sat18
end RationalBilliards
