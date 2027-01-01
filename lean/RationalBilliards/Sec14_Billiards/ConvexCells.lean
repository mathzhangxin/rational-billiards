/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.UnfoldingStructure

/-!
# Convex cells and their edges

A bounded nonempty intersection `C` of finitely many open half planes is a polygon:

* `Cell a d`: the points on the left of the lines through `a k` with direction `d k`;
* `IsEdge C e`: `e` is an edge of `C`, oriented with `C` on its left;
* `exists_edge`: a line that meets the closure in two points carries an edge;
  `exists_edge_of_frontier`: the edges cover the frontier;
* `IsEdge.eq_of_mem`, `IsEdge.eq_of_fst`: different edges meet at endpoints only, and one edge
  starts
  at each corner; `IsEdge.left`: `C` is locally the left half plane at an inner point of an edge;
* `cellTable`: **the cell is a polygonal domain without slits and with simple corners.**
-/

open Set Filter Topology Metric Function

namespace RationalBilliards
namespace Sat18Cnt

/-! ### Sides of a line -/

/-- (D) positive on the left of the line through `a` with direction `d` -/
noncomputable def ht (a d w : ℂ) : ℝ := ((w - a) / d).im

lemma ht_add (a d w u : ℂ) : ht a d (w + u) = ht a d w + (u / d).im := by
  rw [ht, ht, add_sub_right_comm, add_div, Complex.add_im]

lemma ht_line {a d w : ℂ} (hd : d ≠ 0) (h : ht a d w = 0) : ∃ x : ℝ, w = a + x * d := by
  refine ⟨((w - a) / d).re, ?_⟩
  have h1 : (w - a) / d = (((w - a) / d).re : ℝ) := by
    apply Complex.ext
    · simp
    · simpa [ht] using h
  rw [← h1, div_mul_cancel₀ _ hd]; ring

lemma ht_on (a : ℂ) {d : ℂ} (hd : d ≠ 0) (x : ℝ) : ht a d (a + x * d) = 0 := by
  rw [ht, add_sub_cancel_left, mul_div_cancel_right₀ _ hd, Complex.ofReal_im]

lemma continuous_ht (a d : ℂ) : Continuous (ht a d) := by unfold ht; fun_prop

lemma im_real_smul_div (x : ℝ) (u d : ℂ) : ((x * u) / d).im = x * (u / d).im := by
  rw [mul_div_assoc, Complex.im_ofReal_mul]

lemma ht_conv {a d w w' : ℂ} (t : ℝ) :
    ht a d (w + t * (w' - w)) = (1 - t) * ht a d w + t * ht a d w' := by
  have h1 : ht a d w' = ht a d w + ((w' - w) / d).im := by
    rw [← ht_add]; congr 1; ring
  rw [ht_add, im_real_smul_div, h1]; ring

/-- real multiples: if `u / d` is real then `ht` with direction `u` is a multiple -/
lemma im_div_eq_zero {u v : ℂ} (hv : v ≠ 0) (h : (u / v).im = 0) : ∃ r : ℝ, u = r * v := by
  obtain ⟨x, hx⟩ := ht_line (a := 0) (w := u) hv (by simpa [ht] using h)
  exact ⟨x, by simpa using hx⟩

lemma ht_smul {a d w : ℂ} {r : ℝ} : ht a (r * d) w = r⁻¹ * ht a d w := by
  have h : (w - a) / d / (r : ℂ) = ((r⁻¹ : ℝ) : ℂ) * ((w - a) / d) := by
    push_cast; rw [div_eq_inv_mul]
  rw [ht, ht, ← div_div, div_right_comm, h, Complex.im_ofReal_mul]

lemma ht_base {a b d w : ℂ} (h : ht a d b = 0) : ht b d w = ht a d w := by
  have h1 : w = b + (w - b) := by ring
  conv_rhs => rw [h1, ht_add, h, zero_add]
  rfl

/-! ### Edges -/

/-- (D) `e` is an edge of the convex set `C`, with `C` on its left -/
structure IsEdge (C : Set ℂ) (e : ℂ × ℂ) : Prop where
  ne : e.1 ≠ e.2
  seg : segment ℝ e.1 e.2 = closure C ∩ {w | ht e.1 (e.2 - e.1) w = 0}
  pos : ∀ w ∈ C, 0 < ht e.1 (e.2 - e.1) w

lemma mem_seg_iff {p q w : ℂ} :
    w ∈ segment ℝ p q ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ w = p + t * (q - p) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by change p + t • (q - p) = _; rw [Complex.real_smul]⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨t, ⟨h0, h1⟩, by simp only [Complex.real_smul]⟩

lemma mem_oseg_iff {p q w : ℂ} :
    w ∈ openSegment ℝ p q ↔ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ w = p + t * (q - p) := by
  rw [openSegment_eq_image']
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨t, h0, h1, by change p + t • (q - p) = _; rw [Complex.real_smul]⟩
  · rintro ⟨t, h0, h1, rfl⟩
    exact ⟨t, ⟨h0, h1⟩, by simp only [Complex.real_smul]⟩

namespace IsEdge

variable {C : Set ℂ} {e e' : ℂ × ℂ}

lemma dir_ne (h : IsEdge C e) : e.2 - e.1 ≠ 0 := sub_ne_zero.2 h.ne.symm

lemma closure_nonneg (h : IsEdge C e) {w : ℂ} (hw : w ∈ closure C) :
    0 ≤ ht e.1 (e.2 - e.1) w :=
  closure_minimal (fun _ hz => (h.pos _ hz).le)
    (isClosed_le continuous_const (continuous_ht _ _)) hw

lemma mem_closure (h : IsEdge C e) {w : ℂ} (hw : w ∈ segment ℝ e.1 e.2) : w ∈ closure C :=
  (h.seg.subset hw).1

/-- two edges on one line are equal -/
lemma eq_of_line (h : IsEdge C e) (h' : IsEdge C e') (hne : C.Nonempty) {p : ℂ}
    (hp : ht e.1 (e.2 - e.1) p = 0) (hp' : ht e'.1 (e'.2 - e'.1) p = 0)
    (hd : ((e.2 - e.1) / (e'.2 - e'.1)).im = 0) : e = e' := by
  obtain ⟨r, hr⟩ := im_div_eq_zero h'.dir_ne hd
  obtain ⟨z, hz⟩ := hne
  have hr0 : r ≠ 0 := fun h0 => h.dir_ne (by rw [hr, h0]; simp)
  have key : ∀ w, ht e.1 (e.2 - e.1) w = r⁻¹ * ht e'.1 (e'.2 - e'.1) w := fun w => by
    rw [← ht_base hp, ← ht_base hp', hr, ht_smul]
  have hrp : 0 < r := by
    have h1 := h.pos z hz
    rw [key] at h1
    have h2 := (pos_iff_pos_of_mul_pos h1).2 (h'.pos z hz)
    exact inv_pos.1 h2
  have hs : segment ℝ e.1 e.2 = segment ℝ e'.1 e'.2 := by
    rw [h.seg, h'.seg]
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, key, mul_eq_zero, inv_eq_zero, hr0, false_or]
  have hD := h'.dir_ne
  obtain ⟨s, hs0, -, hs1⟩ := mem_seg_iff.1 (hs.subset (left_mem_segment ℝ _ _))
  obtain ⟨t, ht0, -, ht1⟩ := mem_seg_iff.1 (hs.superset (left_mem_segment ℝ _ _))
  obtain ⟨s', -, hs0', hs1'⟩ := mem_seg_iff.1 (hs.subset (right_mem_segment ℝ _ _))
  obtain ⟨t', -, ht0', ht1'⟩ := mem_seg_iff.1 (hs.superset (right_mem_segment ℝ _ _))
  have e1 : ((s + t * r : ℝ) : ℂ) * (e'.2 - e'.1) = 0 := by
    push_cast; rw [hr] at ht1; linear_combination -hs1 - ht1
  have e2 : s + t * r = 0 := by
    have := (mul_eq_zero.1 e1).resolve_right hD
    exact_mod_cast this
  have e3 : s = 0 := by nlinarith [mul_nonneg ht0 hrp.le]
  have e4 : (((1 - s') + (1 - t') * r : ℝ) : ℂ) * (e'.2 - e'.1) = 0 := by
    push_cast
    linear_combination hs1' + ht1' - (1 - t') * hr
  have e5 : (1 - s') + (1 - t') * r = 0 := by
    have := (mul_eq_zero.1 e4).resolve_right hD
    exact_mod_cast this
  have e6 : s' = 1 := by nlinarith [mul_nonneg (sub_nonneg.2 ht0') hrp.le]
  refine Prod.ext ?_ ?_
  · rw [hs1, e3]; simp
  · rw [hs1', e6]; push_cast; ring

/-- an inner point of an edge is in no other edge -/
lemma eq_of_mem (h : IsEdge C e) (h' : IsEdge C e') (hne : C.Nonempty) {p : ℂ}
    (hp : p ∈ openSegment ℝ e.1 e.2) (hp' : p ∈ segment ℝ e'.1 e'.2) : e = e' := by
  have h1 := (h'.seg.subset hp').2
  have h2 := (h.seg.subset (openSegment_subset_segment ℝ _ _ hp)).2
  have a := h'.closure_nonneg (h.mem_closure (left_mem_segment ℝ _ _))
  have b := h'.closure_nonneg (h.mem_closure (right_mem_segment ℝ _ _))
  obtain ⟨t, ht0, ht1, rfl⟩ := mem_oseg_iff.1 hp
  rw [mem_ofPred_eq, ht_conv] at h1
  have a0 : ht e'.1 (e'.2 - e'.1) e.1 = 0 := by nlinarith [mul_nonneg (sub_nonneg.2 ht1.le) a]
  have b0 : ht e'.1 (e'.2 - e'.1) e.2 = 0 := by nlinarith [mul_nonneg ht0.le b]
  refine h.eq_of_line h' hne (p := e.1) (by simp [ht]) a0 ?_
  have := ht_add e'.1 (e'.2 - e'.1) e.1 (e.2 - e.1)
  rw [add_sub_cancel, a0, b0] at this
  linarith

/-- one edge starts at each corner -/
lemma eq_of_fst (h : IsEdge C e) (h' : IsEdge C e') (hne : C.Nonempty) (h1 : e.1 = e'.1) :
    e = e' := by
  obtain ⟨z, hz⟩ := hne
  have a := h'.closure_nonneg (h.mem_closure (right_mem_segment ℝ _ _))
  have b := h.closure_nonneg (h'.mem_closure (right_mem_segment ℝ _ _))
  rw [ht, ← h1] at a
  rw [ht, h1] at b
  have h2 := h.dir_ne
  have h3 := h'.dir_ne
  rw [← h1] at h3 b
  have h4 : (e'.2 - e.1) / (e.2 - e.1) = ((e.2 - e.1) / (e'.2 - e.1))⁻¹ := by rw [inv_div]
  rw [h4, Complex.inv_im] at b
  have h5 : 0 < Complex.normSq ((e.2 - e.1) / (e'.2 - e.1)) :=
    Complex.normSq_pos.2 (div_ne_zero h2 h3)
  have h6 : ((e.2 - e.1) / (e'.2 - e.1)).im = 0 := by
    rw [le_div_iff₀ h5, zero_mul] at b
    linarith
  refine h.eq_of_line h' ⟨z, hz⟩ (p := e.1) (by simp [ht]) (by simp [ht, h1]) ?_
  rw [← h1]; exact h6

end IsEdge

/-! ### Cells -/

section Cell

variable {K : Type*} [Finite K] {a d : K → ℂ}

/-- (D) the points on the left of all lines -/
def Cell (a d : K → ℂ) : Set ℂ := {w | ∀ k, 0 < ht (a k) (d k) w}

lemma isOpen_cell : IsOpen (Cell a d) := by
  rw [Cell, ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const (continuous_ht _ _)

omit [Finite K] in
lemma mem_cell_conv {w z : ℂ} (hw : ∀ k, 0 ≤ ht (a k) (d k) w) (hz : z ∈ Cell a d) {t : ℝ}
    (h0 : 0 < t) (h1 : t ≤ 1) : w + t * (z - w) ∈ Cell a d := fun k => by
  rw [ht_conv]
  have := mul_nonneg (sub_nonneg.2 h1) (hw k)
  have := mul_pos h0 (hz k)
  linarith

omit [Finite K] in
lemma convex_cell : Convex ℝ (Cell a d) := by
  rw [convex_iff_segment_subset]
  intro x hx y hy w hw
  obtain ⟨t, h0, h1, rfl⟩ := mem_seg_iff.1 hw
  intro k
  rw [ht_conv]
  rcases h0.eq_or_lt with rfl | h0
  · simpa using hx k
  · have := mul_nonneg (sub_nonneg.2 h1) (hx k).le
    have := mul_pos h0 (hy k)
    linarith

omit [Finite K] in
lemma mem_closure_cell (hne : (Cell a d).Nonempty) {w : ℂ} :
    w ∈ closure (Cell a d) ↔ ∀ k, 0 ≤ ht (a k) (d k) w := by
  constructor
  · intro hw k
    exact closure_minimal (fun z hz => (hz k).le)
      (isClosed_le continuous_const (continuous_ht _ _)) hw
  · intro hw
    obtain ⟨z, hz⟩ := hne
    have h1 : Tendsto (fun t : ℝ => w + t * (z - w)) (𝓝[>] 0) (𝓝 w) := by
      have : ContinuousAt (fun t : ℝ => w + t * (z - w)) 0 := by fun_prop
      have h2 := this.tendsto
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos] with t ht0 using mem_cell_conv hw hz ht0.1 ht0.2

lemma mem_frontier_cell (hne : (Cell a d).Nonempty) {w : ℂ} : w ∈ frontier (Cell a d) ↔
    w ∈ closure (Cell a d) ∧ ∃ k, ht (a k) (d k) w = 0 := by
  rw [isOpen_cell.frontier_eq, Set.mem_sdiff]
  refine and_congr_right fun hw => ?_
  rw [mem_closure_cell hne] at hw
  simp only [Cell, mem_ofPred_eq, not_forall, not_lt]
  exact exists_congr fun k => ⟨fun h => h.antisymm (hw k), fun h => h.le⟩

/-- small steps in a direction that points into the half planes of the lines through `w` -/
lemma ray_mem (hne : (Cell a d).Nonempty) {w v : ℂ} (hw : ∀ k, 0 ≤ ht (a k) (d k) w)
    (hv : ∀ k, ht (a k) (d k) w = 0 → 0 ≤ (v / d k).im) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, w + t * v ∈ closure (Cell a d) := by
  have h2 : ∀ j, ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ ht (a j) (d j) (w + t * v) := fun j => by
    rcases (hw j).eq_or_lt with hj | hj
    · filter_upwards [self_mem_nhdsWithin] with t ht0
      rw [ht_add, ← hj, im_real_smul_div, zero_add]
      exact mul_nonneg (le_of_lt ht0) (hv j hj.symm)
    · have h3 : ContinuousAt (fun t : ℝ => ht (a j) (d j) (w + t * v)) 0 :=
        ((continuous_ht _ _).comp (by fun_prop)).continuousAt
      have h4 := h3.eventually (lt_mem_nhds (by simpa using hj))
      exact (h4.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.le
  filter_upwards [eventually_all.2 h2] with t ht0 using (mem_closure_cell hne).2 ht0

variable (hd : ∀ k, d k ≠ 0) (hne : (Cell a d).Nonempty) (hb : Bornology.IsBounded (Cell a d))
include hd hne hb

omit [Finite K] hne in
/-- a line of the family that meets the closure in two points carries an edge -/
lemma exists_edge {k : K} {w w' : ℂ} (hw : w ∈ closure (Cell a d)) (hw' : w' ∈ closure (Cell a d))
    (h : ht (a k) (d k) w = 0) (h' : ht (a k) (d k) w' = 0) (hww : w ≠ w') :
    ∃ e, IsEdge (Cell a d) e ∧ (∃ r : ℝ, 0 < r ∧ e.2 - e.1 = r * d k) ∧
      ht (a k) (d k) e.1 = 0 ∧ w ∈ segment ℝ e.1 e.2 ∧ w' ∈ segment ℝ e.1 e.2 := by
  set X : Set ℝ := {x : ℝ | a k + x * d k ∈ closure (Cell a d)} with hX
  have hcl : IsClosed X := isClosed_closure.preimage (by fun_prop)
  have hcv : IsPreconnected X := by
    have h1 : Convex ℝ X := by
      intro x hx y hy s t hs ht hst
      have h2 := convex_cell.closure hx hy hs ht hst
      rw [hX, mem_ofPred_eq]
      convert! h2 using 1
      simp only [Complex.real_smul, smul_eq_mul]; push_cast
      have : (s : ℂ) + t = 1 := by exact_mod_cast hst
      linear_combination (-a k) * this
    exact h1.isPreconnected
  obtain ⟨R, hR⟩ := hb.closure.exists_norm_le
  have hdk : 0 < ‖d k‖ := norm_pos_iff.2 (hd k)
  have hbd : ∀ x ∈ X, |x| ≤ (R + ‖a k‖) / ‖d k‖ := fun x hx => by
    rw [le_div_iff₀ hdk, ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul]
    have h1 := hR _ hx
    calc ‖(x : ℂ) * d k‖ = ‖(a k + x * d k) - a k‖ := by congr 1; ring
      _ ≤ ‖a k + x * d k‖ + ‖a k‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hbb : BddBelow X := ⟨_, fun x hx => (abs_le.1 (hbd x hx)).1⟩
  have hba : BddAbove X := ⟨_, fun x hx => (abs_le.1 (hbd x hx)).2⟩
  obtain ⟨x, rfl⟩ := ht_line (hd k) h
  obtain ⟨x', rfl⟩ := ht_line (hd k) h'
  have hI := eq_Icc_csInf_csSup_of_connected_bdd_closed ⟨⟨x, hw⟩, hcv⟩ hbb hba hcl
  set p := sInf X
  set q := sSup X
  have hx : x ∈ Icc p q := hI ▸ (hw : x ∈ X)
  have hx' : x' ∈ Icc p q := hI ▸ (hw' : x' ∈ X)
  have hpq : p < q := by
    rcases lt_or_ge p q with h1 | h1
    · exact h1
    · exact absurd (by rw [show x = x' by linarith [hx.1, hx.2, hx'.1, hx'.2]]) hww
  have hdir : (a k + q * d k) - (a k + p * d k) = ((q - p : ℝ) : ℂ) * d k := by push_cast; ring
  have hqp : (0 : ℝ) < q - p := by linarith
  have hhh : ∀ w, ht (a k + p * d k) ((a k + q * d k) - (a k + p * d k)) w =
      (q - p)⁻¹ * ht (a k) (d k) w := fun w => by
    rw [hdir, ht_smul, ht_base (ht_on _ (hd k) p)]
  have hseg : ∀ y : ℝ, a k + y * d k ∈ segment ℝ (a k + p * d k) (a k + q * d k) ↔ y ∈ Icc p q := by
    intro y
    rw [mem_seg_iff]
    constructor
    · rintro ⟨t, h0, h1, h2⟩
      have h3 : ((y - (p + t * (q - p)) : ℝ) : ℂ) * d k = 0 := by
        push_cast; linear_combination h2
      have h4 : y - (p + t * (q - p)) = 0 := by
        exact_mod_cast (mul_eq_zero.1 h3).resolve_right (hd k)
      constructor <;> nlinarith
    · rintro ⟨h0, h1⟩
      refine ⟨(y - p) / (q - p), div_nonneg (by linarith) hqp.le,
        (div_le_one hqp).2 (by linarith), ?_⟩
      have h3 : ((q : ℂ) - p) ≠ 0 := by exact_mod_cast hqp.ne'
      push_cast; field_simp; ring
  refine ⟨(a k + p * d k, a k + q * d k), ⟨?_, ?_, ?_⟩, ⟨q - p, hqp, hdir⟩, ht_on _ (hd k) p,
    (hseg x).2 hx, (hseg x').2 hx'⟩
  · intro h1
    have h2 := sub_eq_zero.2 h1.symm
    simp only at h2
    rw [hdir] at h2
    exact hqp.ne' (by exact_mod_cast (mul_eq_zero.1 h2).resolve_right (hd k))
  · ext w
    simp only [mem_inter_iff, mem_ofPred_eq, hhh, mul_eq_zero, inv_eq_zero, hqp.ne', false_or]
    constructor
    · intro h1
      obtain ⟨t, h0, h1, h2⟩ := mem_seg_iff.1 h1
      have h3 : w = a k + ((p + t * (q - p) : ℝ) : ℂ) * d k := by push_cast; linear_combination h2
      have h4 : p + t * (q - p) ∈ Icc p q := by constructor <;> nlinarith
      rw [← hI] at h4
      rw [h3]; exact ⟨h4, ht_on _ (hd k) _⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨y, rfl⟩ := ht_line (hd k) h2
      exact (hseg y).2 (hI ▸ (h1 : y ∈ X))
  · intro w hw
    rw [hhh]; exact mul_pos (inv_pos.2 hqp) (hw k)

omit hd hb in
/-- every edge is on a line of the family, with the same direction -/
lemma IsEdge.exists_line {e : ℂ × ℂ} (he : IsEdge (Cell a d) e) :
    ∃ k, ht (a k) (d k) e.1 = 0 ∧ ht (a k) (d k) e.2 = 0 := by
  have hm : e.1 + ((1 / 2 : ℝ) : ℂ) * (e.2 - e.1) ∈ segment ℝ e.1 e.2 :=
    mem_seg_iff.2 ⟨1 / 2, by norm_num, by norm_num, rfl⟩
  have h1 := he.seg.subset hm
  have h2 : e.1 + ((1 / 2 : ℝ) : ℂ) * (e.2 - e.1) ∉ Cell a d := fun h => (he.pos _ h).ne' h1.2
  have h3 := (mem_frontier_cell hne).1 (by
    rw [isOpen_cell.frontier_eq]; exact ⟨h1.1, h2⟩)
  obtain ⟨-, k, hk⟩ := h3
  have a1 := (mem_closure_cell hne).1 (he.mem_closure (left_mem_segment ℝ _ _)) k
  have a2 := (mem_closure_cell hne).1 (he.mem_closure (right_mem_segment ℝ _ _)) k
  rw [ht_conv] at hk
  exact ⟨k, by linarith, by linarith⟩

omit [Finite K] hb in
/-- a line of the family that contains two points of an edge is a positive multiple of it -/
lemma IsEdge.same_line {e : ℂ × ℂ} (he : IsEdge (Cell a d) e) {k : K}
    (h1 : ht (a k) (d k) e.1 = 0) (h2 : ht (a k) (d k) e.2 = 0) :
    ∃ r : ℝ, 0 < r ∧ e.2 - e.1 = r * d k ∧ ∀ w, ht (a k) (d k) w = r * ht e.1 (e.2 - e.1) w := by
  have h3 : ((e.2 - e.1) / d k).im = 0 := by
    have := ht_add (a k) (d k) e.1 (e.2 - e.1)
    rw [add_sub_cancel, h1, h2] at this; linarith
  obtain ⟨r, hr⟩ := im_div_eq_zero (hd k) h3
  have hr0 : r ≠ 0 := fun h0 => he.dir_ne (by rw [hr, h0]; simp)
  have h4 : ∀ w, ht (a k) (d k) w = r * ht e.1 (e.2 - e.1) w := fun w => by
    rw [hr, ht_smul, ht_base h1, mul_inv_cancel_left₀ hr0]
  refine ⟨r, ?_, hr, h4⟩
  obtain ⟨z, hz⟩ := hne
  have h5 := hz k
  rw [h4] at h5
  exact (pos_iff_pos_of_mul_pos h5).2 (he.pos z hz)

omit [Finite K] hd hb in
/-- the other lines do not pass through the inner points of an edge -/
lemma IsEdge.line_of_mem {e : ℂ × ℂ} (he : IsEdge (Cell a d) e) {k : K} {p : ℂ}
    (hp : p ∈ openSegment ℝ e.1 e.2) (h : ht (a k) (d k) p = 0) :
    ht (a k) (d k) e.1 = 0 ∧ ht (a k) (d k) e.2 = 0 := by
  have a1 := (mem_closure_cell hne).1 (he.mem_closure (left_mem_segment ℝ _ _)) k
  have a2 := (mem_closure_cell hne).1 (he.mem_closure (right_mem_segment ℝ _ _)) k
  obtain ⟨t, h0, h1, rfl⟩ := mem_oseg_iff.1 hp
  rw [ht_conv] at h
  constructor <;> nlinarith [mul_nonneg h0.le a2, mul_nonneg (sub_nonneg.2 h1.le) a1]

/-- **the edges cover the frontier** -/
lemma exists_edge_of_frontier {w : ℂ} (hw : w ∈ frontier (Cell a d)) :
    ∃ e, IsEdge (Cell a d) e ∧ w ∈ segment ℝ e.1 e.2 := by
  obtain ⟨hwc, k₀, hk₀⟩ := (mem_frontier_cell hne).1 hw
  have hwn := (mem_closure_cell hne).1 hwc
  obtain ⟨z, hz⟩ := id hne
  set u : ℝ → ℂ := fun θ => Complex.exp (θ * Complex.I) * (z - w) with hu
  have hL : ∀ k, Continuous fun θ => (u θ / d k).im := fun k => by simp only [hu]; fun_prop
  have h0 : ∀ k, ht (a k) (d k) w = 0 → 0 < (u 0 / d k).im := fun k hk => by
    have h1 := ht_add (a k) (d k) w (z - w)
    rw [add_sub_cancel, hk, zero_add] at h1
    have h2 : u 0 = z - w := by simp [hu]
    rw [h2, ← h1]; exact hz k
  set A : Set ℝ := {θ | θ ∈ Icc 0 Real.pi ∧ ∃ k, ht (a k) (d k) w = 0 ∧ (u θ / d k).im ≤ 0} with hA
  have hAc : IsClosed A := by
    have : A = Icc 0 Real.pi ∩ ⋃ k, {θ | ht (a k) (d k) w = 0 ∧ (u θ / d k).im ≤ 0} := by
      ext θ; simp [hA]
    rw [this]
    refine isClosed_Icc.inter (isClosed_iUnion_of_finite fun k => ?_)
    by_cases hk : ht (a k) (d k) w = 0
    · simp only [hk, true_and]; exact isClosed_le (hL k) continuous_const
    · simp [hk]
  have hpi : Real.pi ∈ A := by
    refine ⟨⟨Real.pi_pos.le, le_rfl⟩, k₀, hk₀, ?_⟩
    have h1 : u Real.pi = -u 0 := by simp [hu]
    rw [h1, neg_div, Complex.neg_im]
    linarith [h0 k₀ hk₀]
  have hbb : BddBelow A := ⟨0, fun θ h => h.1.1⟩
  obtain ⟨hθI, k, hk, hle⟩ := hAc.csInf_mem ⟨_, hpi⟩ hbb
  set θ := sInf A
  have hθ0 : 0 < θ := by
    refine lt_of_le_of_ne hθI.1 fun h => ?_
    rw [← h] at hle
    exact absurd (h0 k hk) (not_lt.2 hle)
  have hge : ∀ j, ht (a j) (d j) w = 0 → 0 ≤ (u θ / d j).im := fun j hj => by
    have h1 : Tendsto (fun θ' => (u θ' / d j).im) (𝓝[<] θ) (𝓝 (u θ / d j).im) :=
      ((hL j).tendsto θ).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsLT hθ0] with θ' hθ'
    by_contra h2
    exact notMem_of_lt_csInf hθ'.2 hbb ⟨⟨hθ'.1.le, hθ'.2.le.trans hθI.2⟩, j, hj, (not_le.1 h2).le⟩
  have hu0 : u θ ≠ 0 := by
    refine mul_ne_zero (Complex.exp_ne_zero _) (sub_ne_zero.2 fun h => ?_)
    have := hz k₀
    rw [h, hk₀] at this; exact lt_irrefl _ this
  have h1 := ray_mem hne hwn hge
  obtain ⟨t, ht1, ht0⟩ := (h1.and self_mem_nhdsWithin).exists
  have h3 : ht (a k) (d k) (w + t * u θ) = 0 := by
    rw [ht_add, hk, im_real_smul_div, zero_add, le_antisymm hle (hge k hk), mul_zero]
  obtain ⟨e, he, -, -, hwe, -⟩ := exists_edge hd hb hwc ht1 hk h3 (by
    intro h
    have h4 : (t : ℂ) * u θ = 0 := by linear_combination -h
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact (ne_of_gt ht0) (by exact_mod_cast h5)
    · exact hu0 h5)
  exact ⟨e, he, hwe⟩

omit hb in
/-- near an inner point of an edge the cell is the left half plane -/
lemma IsEdge.left {e : ℂ × ℂ} (he : IsEdge (Cell a d) e) {p : ℂ}
    (hp : p ∈ openSegment ℝ e.1 e.2) : ∃ ε > 0, ∀ w : ℂ, ‖w‖ < ε →
      (0 < (w / (e.2 - e.1)).im → p + w ∈ Cell a d) ∧
      ((w / (e.2 - e.1)).im < 0 → p + w ∉ Cell a d) := by
  have hps := openSegment_subset_segment ℝ _ _ hp
  have hp0 : ht e.1 (e.2 - e.1) p = 0 := (he.seg.subset hps).2
  have hpc := (mem_closure_cell hne).1 (he.mem_closure hps)
  have h1 : ∀ k, ∀ᶠ w : ℂ in 𝓝 0, 0 < (w / (e.2 - e.1)).im → 0 < ht (a k) (d k) (p + w) := by
    intro k
    rcases (hpc k).eq_or_lt with hk | hk
    · obtain ⟨a1, a2⟩ := he.line_of_mem hne hp hk.symm
      obtain ⟨r, hr, -, h2⟩ := he.same_line hd hne a1 a2
      refine Eventually.of_forall fun w hw => ?_
      rw [h2, ht_add, hp0, zero_add]; exact mul_pos hr hw
    · have h3 : ContinuousAt (fun w : ℂ => ht (a k) (d k) (p + w)) 0 :=
        ((continuous_ht _ _).comp (by fun_prop)).continuousAt
      exact (h3.eventually (lt_mem_nhds (by simpa using hk))).mono fun w hw _ => hw
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 h1)
  refine ⟨ε, hε, fun w hw => ⟨fun h k => h2 (by simpa using hw) k h, fun h h3 => ?_⟩⟩
  have := he.pos _ h3
  rw [ht_add, hp0, zero_add] at this
  linarith

omit hb in
lemma finite_edges : {e | IsEdge (Cell a d) e}.Finite := by
  choose f hf using fun e : {e | IsEdge (Cell a d) e} => IsEdge.exists_line hne e.2
  refine Set.finite_coe_iff.1 (Finite.of_injective f ?_)
  rintro ⟨e, he⟩ ⟨e', he'⟩ h
  obtain ⟨a1, a2⟩ := hf ⟨e, he⟩
  obtain ⟨b1, b2⟩ := hf ⟨e', he'⟩
  rw [← h] at b1 b2
  obtain ⟨r, hr, h1, h2⟩ := IsEdge.same_line hd hne he a1 a2
  obtain ⟨r', hr', h1', h2'⟩ := IsEdge.same_line hd hne he' b1 b2
  apply Subtype.ext
  refine IsEdge.eq_of_line he he' hne (p := e.1) (by simp [ht]) ?_ ?_
  · have := h2' e.1
    rw [a1] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hr'.ne'
  · rw [h1, h1', mul_div_mul_right _ _ (hd _), ← Complex.ofReal_div, Complex.ofReal_im]

/-- (D) the cell as a table -/
noncomputable def cellTable : Table where
  carrier := Cell a d
  sides := (finite_edges hd hne).toFinset

omit hb in
lemma mem_cellTable {e : ℂ × ℂ} :
    e ∈ (cellTable hd hne).sides ↔ IsEdge (Cell a d) e := (finite_edges hd hne).mem_toFinset

lemma cellTable_isPolygonalDomain : (cellTable hd hne).IsPolygonalDomain where
  isOpen := isOpen_cell
  isBounded := hb
  isConnected := ⟨hne, convex_cell.isPreconnected⟩
  frontier_eq := by
    ext w
    simp only [mem_iUnion, exists_prop, mem_cellTable hd hne]
    constructor
    · exact exists_edge_of_frontier hd hne hb
    · rintro ⟨e, he, hw⟩
      obtain ⟨h1, h2⟩ := he.seg.subset hw
      change w ∈ frontier (Cell a d)
      rw [isOpen_cell.frontier_eq]
      exact ⟨h1, fun h => (he.pos w h).ne' h2⟩
  side_ne e he := ((mem_cellTable hd hne).1 he).ne
  sides_disjoint e he e' he' h := disjoint_left.2 fun _ hp hp' =>
    h (((mem_cellTable hd hne).1 he).eq_of_mem ((mem_cellTable hd hne).1 he') hne hp hp')

omit hb in
lemma cellTable_leftOriented : (cellTable hd hne).LeftOriented := fun _ he _ hp =>
  ((mem_cellTable hd hne).1 he).left hd hne hp

omit hb in
lemma cellTable_simpleCorners : (cellTable hd hne).SimpleCorners := fun _ he _ he' h =>
  ((mem_cellTable hd hne).1 he).eq_of_fst ((mem_cellTable hd hne).1 he') hne h

end Cell

end Sat18Cnt
end RationalBilliards
