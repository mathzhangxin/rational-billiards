/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CylindersAndSaddlesCompared

/-!
# Surfaces with as many saddle connections as cylinders

If a marked translation surface has, for every `L`, as many saddle connections of length at most
`L` as cylinders of circumference at most `L`, then it is a torus with one marked point.

The map `σ` of `exists_side_injection` is then a bijection that preserves the length, for either
side.  So every saddle connection is a closed loop from a marked point `y` to itself, and it is the
whole boundary of a cylinder on each of its two sides.  Let `C` be the cylinder on the right of the
saddle connection `δ` and `C'` the one on the left.

* `eq_zero_of_two_sides`: the two half disks at `y` close up, so the total angle at `y` is `2π`;
* `StripOf.exists_cross`: a segment across `C'` is a saddle connection from `y` to a marked point on
  the other boundary of `C'`; it is a closed loop, so this is `y` again.  As `y` has one outgoing
  direction parallel to `δ`, the saddle connection on the other side of `C'` is `δ`, and `C' = C`;
* `StripOf.union_eq_univ`: `C` and its boundary `δ` are open and closed, so they are the surface;
* **`torus_of_counts`**: there is one marked point, and it is regular.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Moduli Sat11Top Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-! ### The boundary line -/

/-- the strip tends to its boundary value from all directions -/
lemma Str.tendsto_top {u : ℂ} (hu : u ≠ 0) {E : ℂ → S₀} {a b t : ℝ} (h : Str 𝓛 u E a b)
    (hab : a < b) {p : S₀} (hl : Lim E b t p) :
    Tendsto E (𝓝[{z : ℂ | z.im < b}] (pt t b)) (𝓝 p) := by
  rcases h.good_or_bad hu hab t with ⟨ε, hε, e, h1, h2⟩ | ⟨y, A, ρ, hb⟩
  · rw [← tendsto_nhds_unique (lim_of_good h1 h2 (t' := t) (by simpa using hε)) hl]
    refine ((h1 _ (mem_ball_self hε)).cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (pt t b) hε), self_mem_nhdsWithin]
      with z hz hzb using h2 z hz hzb
  · rw [← tendsto_nhds_unique hb.lim hl]
    obtain ⟨-, hA, hρ, -, hE⟩ := hb
    have hw : Tendsto (fun z : ℂ => z - pt t b) (𝓝[{z : ℂ | z.im < b}] (pt t b)) (𝓝 0) := by
      have : ContinuousAt (fun z : ℂ => z - pt t b) (pt t b) := by fun_prop
      have := this.tendsto
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (tendsto_center (𝓛 := 𝓛) y (tendsto_hr hA hw)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (pt t b) hρ), self_mem_nhdsWithin]
      with z hz hzb
    have := hE (z - pt t b) (by simpa [pt] using hzb) (by rwa [mem_ball, dist_eq_norm] at hz)
    rw [add_sub_cancel] at this
    exact this.symm

lemma Lim.add_one {u : ℂ} {E : ℂ → S₀} {a b t : ℝ} (h : Str 𝓛 u E a b) (hab : a < b) {p : S₀}
    (hl : Lim E b t p) : Lim E b (t + 1) p := by
  refine Tendsto.congr' ?_ hl
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hab)] with σ hσ
  have e : pt (t + 1) (b - σ) = pt t (b - σ) + 1 := by apply Complex.ext <;> simp [pt]
  rw [e]
  exact (h.per _ (by show a < b - σ; linarith [hσ.2]) (by show b - σ < b; linarith [hσ.1])).symm

/-- the boundary line near a marked point, in the natural coordinate -/
lemma BadTop.line {u : ℂ} (hu : u ≠ 0) {E : ℂ → S₀} {b t : ℝ} {y : S₀} {A : ℂ} {ρ : ℝ}
    (h : BadTop 𝓛 u E b t y A ρ) {r : ℝ} (hr0 : r ≠ 0) (hrρ : |r| < ρ) {p : S₀}
    (hl : Lim E b (t + r) p) : p = (𝓛.c y).symm (hr (𝓛.k y) A r) := by
  obtain ⟨ε, hε, h1, h2⟩ := h.good_near hu (t' := t + r) (by simpa using hr0) (by simpa using hrρ)
  rw [← tendsto_nhds_unique (lim_of_good h1 h2 (t' := t + r) (by simpa using hε)) hl]
  congr 2
  apply Complex.ext <;> simp [pt]

lemma TopSaddle.lim_one {u : ℂ} {E : ℂ → S₀} {b t₀ : ℝ} {γ : ℝ → S₀}
    (h : TopSaddle α 𝓛 u E b t₀ 1 γ) (τ : ℝ) : Lim E b (t₀ + τ) (γ τ) := by
  simpa using h.lim τ

/-- a boundary line with one saddle connection is a closed loop -/
lemma TopSaddle.periodic {u : ℂ} {E : ℂ → S₀} {a b t₀ : ℝ} {γ : ℝ → S₀}
    (h : TopSaddle α 𝓛 u E b t₀ 1 γ) (hE : Str 𝓛 u E a b) (hab : a < b) :
    Function.Periodic γ 1 := fun τ => by
  have h1 := h.lim_one (τ + 1)
  rw [← add_assoc] at h1
  exact tendsto_nhds_unique h1 ((h.lim_one τ).add_one hE hab)

/-! ### A segment across a cylinder -/

/-- **a segment that crosses a cylinder between marked points of its two boundary lines is a saddle
connection** -/
theorem StripOf.exists_cross (h𝓛 : IsNatural α 𝓛) {c : Cylinder α} {u : ℂ} {E : ℂ → S₀} {a b : ℝ}
    (hc : StripOf 𝓛 c u E a b) {t t' : ℝ} {y y' : S₀} (hy : y ∈ range p₀) (hy' : y' ∈ range p₀)
    (hl : Lim E b t y) (hl' : Lim (fun z => E (-z)) (-a) t' y') :
    ∃ γ v, IsSaddleConnection α γ v ∧ γ 0 = y' ∧ γ 1 = y := by
  have hab := hc.lt
  set z₀ : ℂ := -pt t' (-a) with hz₀
  set z₁ : ℂ := pt t b with hz₁
  have i0 : z₀.im = a := by simp [hz₀, pt]
  have i1 : z₁.im = b := rfl
  set w := z₁ - z₀ with hw
  have iw : w.im = b - a := by rw [hw, Complex.sub_im, i0, i1]
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_im] at iw; linarith
  set f : ℝ → S₀ := fun τ => E (z₀ + τ * w) with hf
  have him : ∀ τ : ℝ, (z₀ + τ * w).im = a + τ * (b - a) := fun τ => by
    rw [Complex.add_im, Complex.im_ofReal_mul, i0, iw]
  have hin : ∀ τ ∈ Ioo (0 : ℝ) 1, a < (z₀ + τ * w).im ∧ (z₀ + τ * w).im < b := fun τ hτ => by
    rw [him]; constructor <;> nlinarith [hτ.1, hτ.2]
  have hline : Continuous fun τ : ℝ => z₀ + τ * w := by fun_prop
  have hsol : ∀ τ ∈ Ioo (0 : ℝ) 1, Sol 𝓛 f (fun τ => (τ : ℂ) * (w * u)) τ := fun τ hτ => by
    have h1 := Sol.comp (g := fun τ : ℝ => z₀ + τ * w) (t' := τ)
      (hc.str.sol _ (hin τ hτ).1 (hin τ hτ).2) hline.continuousAt
    exact h1.congr_coord (-(z₀ * u)) (Eventually.of_forall fun s => by
      simp only [Function.comp_apply]; ring)
  have hfc : ContinuousOn f (Ioo 0 1) := fun τ hτ => (hsol τ hτ).cont.continuousWithinAt
  have hr1 : Tendsto f (𝓝[<] 1) (𝓝 y) := by
    refine (hc.str.tendsto_top hc.ne_zero hab hl).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := hline.tendsto 1
      rw [show z₀ + ((1 : ℝ) : ℂ) * w = pt t b by rw [hw]; push_cast; ring] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with τ hτ using (hin τ hτ).2
  have hr0 : Tendsto f (𝓝[>] 0) (𝓝 y') := by
    have h1 := hc.reverse.str.tendsto_top hc.reverse.ne_zero hc.reverse.lt hl'
    have h2 : Tendsto (fun τ : ℝ => -(z₀ + τ * w)) (𝓝[>] 0)
        (𝓝[{z : ℂ | z.im < -a}] (pt t' (-a))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := (by fun_prop : Continuous fun τ : ℝ => -(z₀ + τ * w)).tendsto 0
        rw [show -(z₀ + ((0 : ℝ) : ℂ) * w) = pt t' (-a) by rw [hz₀]; push_cast; ring] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT one_pos] with τ hτ
        show (-(z₀ + τ * w)).im < -a
        rw [Complex.neg_im]; linarith [(hin τ hτ).1]
    refine (h1.comp h2).congr fun τ => ?_
    simp only [Function.comp_apply, neg_neg, hf]
  have e0 := eq_lim_at_left_extendFrom_Ioo one_pos hr0
  have e1 := eq_lim_at_right_extendFrom_Ioo one_pos hr1
  have hEq : EqOn (extendFrom (Ioo 0 1) f) f (Ioo 0 1) := fun τ hτ =>
    extendFrom_eq (subset_closure hτ) (hfc τ hτ)
  refine ⟨extendFrom (Ioo 0 1) f, w * u, isSaddleConnection_of_sol h𝓛 (mul_ne_zero hw0 hc.ne_zero)
    (by rw [e0]; exact hy') (by rw [e1]; exact hy)
    (continuousOn_Icc_extendFrom_Ioo hfc hr0 hr1) fun τ hτ => (hsol τ hτ).congr ?_,
    e0, e1⟩
  filter_upwards [Ioo_mem_nhds hτ.1 hτ.2] with s hs using hEq hs

/-! ### The angle at the marked point -/

/-- the two square roots of the half turn in the coordinate of order `k + 1` differ, unless
`k = 0` -/
lemma eq_zero_of_roots {k : ℕ} {r : ℝ} (h0 : 0 < r) {A A' : ℂ} (hA : A ≠ 0) (hA' : A' ≠ 0)
    (h1 : hr k A r = hr k A' ((-r : ℝ) : ℂ)) (h2 : hr k A ((-r : ℝ) : ℂ) = hr k A' r) :
    k = 0 := by
  set w : ℂ := ((k + 1 : ℕ) : ℂ)⁻¹ with hw
  have hw0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  set p : ℂ := (r * Complex.I) ^ w with hp
  set q : ℂ := (((-r : ℝ) : ℂ) * Complex.I) ^ w with hq
  simp only [hr] at h1 h2
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hp2 : p * p = q * q := by
    have h3 : A * p = A' * q := h1
    have h4 : A * q = A' * p := h2
    refine mul_left_cancel₀ (mul_ne_zero hA hA') ?_
    linear_combination (A' * p) * h3 - (A' * q) * h4
  have ep : p = Complex.exp ((Real.log r + Real.pi / 2 * Complex.I) * w) := by
    rw [hp, Complex.cpow_def_of_ne_zero (mul_ne_zero hrC Complex.I_ne_zero),
      Complex.log_ofReal_mul h0 Complex.I_ne_zero, Complex.log_I]
  have eq' : q = Complex.exp ((Real.log r + -(Real.pi / 2) * Complex.I) * w) := by
    have : ((-r : ℝ) : ℂ) * Complex.I = r * (-Complex.I) := by push_cast; ring
    rw [hq, this, Complex.cpow_def_of_ne_zero (mul_ne_zero hrC (neg_ne_zero.2 Complex.I_ne_zero)),
      Complex.log_ofReal_mul h0 (neg_ne_zero.2 Complex.I_ne_zero), Complex.log_neg_I]
  rw [ep, eq', ← Complex.exp_add, ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int] at hp2
  obtain ⟨n, hn⟩ := hp2
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h5 : w = n := by
    have h6 : (2 * Real.pi * Complex.I) * (w - n) = 0 := by linear_combination hn
    exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_left
      (mul_ne_zero (mul_ne_zero two_ne_zero hπ) Complex.I_ne_zero))
  have h6 : ((k + 1 : ℕ) : ℂ) * n = 1 := by rw [← h5, hw, mul_inv_cancel₀ hw0]
  have h7 : ((k + 1 : ℕ) : ℤ) * n = 1 := by exact_mod_cast h6
  have h8 := Int.eq_one_or_neg_one_of_mul_eq_one h7
  omega

/-- **if a closed saddle connection `δ` is the whole boundary of a cylinder on each of its two
sides, its marked point is regular**: the two half disks at the marked point close up -/
theorem eq_zero_of_two_sides {u : ℂ} (hu : u ≠ 0) {E F : ℂ → S₀} {b b' t t' : ℝ} {y : S₀}
    {A A' : ℂ} {ρ ρ' : ℝ} (h : BadTop 𝓛 u E b t y A ρ) (h' : BadTop 𝓛 (-u) F b' t' y A' ρ')
    {δ δ' : ℝ → S₀} (hl : ∀ τ, Lim E b (t + τ) (δ τ)) (hl' : ∀ τ, Lim F b' (t' + τ) (δ' τ))
    (hδ : ∀ τ, δ' τ = δ (-τ)) : 𝓛.k y = 0 := by
  have hu' : -u ≠ 0 := neg_ne_zero.2 hu
  set r := min ρ ρ' / 2 with hr'
  have hm : 0 < min ρ ρ' := lt_min h.2.2.1 h'.2.2.1
  have hr0 : 0 < r := half_pos hm
  have hrm : r < min ρ ρ' := half_lt_self hm
  have hr1 := hrm.trans_le (min_le_left _ _)
  have hr2 := hrm.trans_le (min_le_right _ _)
  have key : ∀ x : ℝ, x ≠ 0 → |x| < ρ → |x| < ρ' →
      hr (𝓛.k y) A x = hr (𝓛.k y) A' ((-x : ℝ) : ℂ) := fun x hx h1 h2 => by
    have e1 := h.line hu hx h1 (hl x)
    have e2 := h'.line hu' (neg_ne_zero.2 hx) (by rwa [abs_neg]) (hl' (-x))
    rw [hδ, neg_neg, e1] at e2
    refine (𝓛.c y).symm.injOn (𝓛.ball_sub y (mem_ball_zero_iff.2 ?_))
      (𝓛.ball_sub y (mem_ball_zero_iff.2 ?_)) e2
    · exact hr_norm_lt h.2.1 (𝓛.δ_pos y) h.2.2.2.1
        (by rwa [Complex.norm_real, Real.norm_eq_abs]) hu
    · exact hr_norm_lt h'.2.1 (𝓛.δ_pos y) h'.2.2.2.1
        (by rwa [Complex.norm_real, Real.norm_eq_abs, abs_neg]) hu'
  have hA : ∀ {A v : ℂ}, v ≠ 0 → A ^ (𝓛.k y + 1) = -Complex.I * v → A ≠ 0 := fun hv hA h0 => by
    rw [h0, zero_pow (Nat.succ_ne_zero _)] at hA
    exact mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hv hA.symm
  have ha : |r| = r := abs_of_pos hr0
  refine eq_zero_of_roots hr0 (hA hu h.2.1) (hA hu' h'.2.1)
    (key r hr0.ne' (by rwa [ha]) (by rwa [ha])) ?_
  have := key (-r) (neg_ne_zero.2 hr0.ne') (by rwa [abs_neg, ha]) (by rwa [abs_neg, ha])
  rwa [neg_neg] at this

/-! ### One cylinder on both sides of the saddle connection -/

/-- **a cylinder bounded on both sides by one closed saddle connection with a regular marked point
is, with this saddle connection, the whole surface** -/
theorem StripOf.union_eq_univ {c : Cylinder α} {u : ℂ} {E : ℂ → S₀} {a b t t' : ℝ}
    {δ δ' : ℝ → S₀} (hc : StripOf 𝓛 c u E a b) (h : TopSaddle α 𝓛 u E b t 1 δ)
    (h' : TopSaddle α 𝓛 (-u) (fun z => E (-z)) (-a) t' 1 δ') (hδ : ∀ τ, δ' τ = δ (-τ))
    (hk : 𝓛.k (δ 0) = 0) : c.band ∪ range δ = univ := by
  have hu := hc.ne_zero
  have hc' := hc.reverse
  have hab := hc.lt
  have hper := h.periodic hc.str hab
  have hfr : ∀ τ, δ τ = δ (Int.fract τ) := fun τ => by
    have := hper.sub_int_mul_eq (x := τ) ⌊τ⌋
    rw [mul_one] at this
    exact this.symm
  -- closed
  have hcl : IsClosed (c.band ∪ range δ) := by
    have hR : IsClosed (range δ) := (hper.compact_of_continuous one_ne_zero h.cont).isClosed
    have hsub : closure c.band ⊆ c.band ∪ range δ := by
      intro x hx
      obtain ⟨𝒰, hU, hx⟩ := mem_closure_iff_ultrafilter.1 hx
      have hex : ∀ x ∈ c.band, ∃ z : ℂ, a < z.im ∧ z.im < b ∧ E z = x ∧ z ∈
          Icc (0 : ℝ) 1 ×ℂ Icc a b := fun x hx => by
        obtain ⟨z, h1, h2, h3⟩ := hc.cover x hx
        have e : (z + ((-⌊z.re⌋ : ℤ) : ℂ)).im = z.im := by simp
        have e' : (z + ((-⌊z.re⌋ : ℤ) : ℂ)).re = Int.fract z.re := by
          rw [Complex.add_re, Complex.intCast_re, Int.cast_neg, ← sub_eq_add_neg]; rfl
        refine ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ), by rwa [e], by rwa [e], by rw [hc.str.per_int _ z h1 h2,
          h3], ?_⟩
        rw [Complex.mem_reProdIm, e, e']
        exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, h1.le, h2.le⟩
      choose! ζ h1 h2 h3 h4 using hex
      have hK : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc a b) := isCompact_Icc.reProdIm isCompact_Icc
      obtain ⟨z, hz, hzl⟩ := hK.ultrafilter_le_nhds (𝒰.map ζ)
        (le_principal_iff.2 (mem_map.2 (mem_of_superset hU h4)))
      have hzl' : Tendsto ζ 𝒰 (𝓝 z) := hzl
      have hE : ∀ {p}, Tendsto (fun x => E (ζ x)) 𝒰 (𝓝 p) → p = x := fun hp =>
        tendsto_nhds_unique (hp.congr' (by filter_upwards [hU] with x hx using h3 x hx)) hx
      rw [Complex.mem_reProdIm] at hz
      rcases hz.2.2.eq_or_lt with hb | hb
      · -- the upper boundary line
        right
        have hz' : z = pt z.re b := Complex.ext rfl hb
        have h5 := h.lim_one (z.re - t)
        rw [add_sub_cancel] at h5
        rw [← hE ((hc.str.tendsto_top hu hab h5).comp (tendsto_nhdsWithin_iff.2
          ⟨hz' ▸ hzl', by filter_upwards [hU] with x hx using h2 x hx⟩))]
        exact ⟨_, rfl⟩
      rcases hz.2.1.eq_or_lt with ha | ha
      · -- the lower boundary line
        right
        have hz' : -z = pt (-z.re) (-a) := by apply Complex.ext <;> simp [pt, ha]
        have h5 := h'.lim_one (-z.re - t')
        rw [add_sub_cancel] at h5
        have h6 := (hc'.str.tendsto_top hc'.ne_zero hc'.lt h5).comp (f := fun x => -ζ x) (x := 𝒰)
          (tendsto_nhdsWithin_iff.2 ⟨hz' ▸ hzl'.neg, by
            filter_upwards [hU] with x hx
            show (-ζ x).im < -a
            rw [Complex.neg_im]; linarith [h1 x hx]⟩)
        simp only [Function.comp_def, neg_neg] at h6
        rw [← hE h6, hδ]
        exact ⟨_, rfl⟩
      · left
        rw [← hE ((hc.str.sol z ha hb).cont.tendsto.comp hzl')]
        exact hc.mem z ha hb
    refine isClosed_of_closure_subset ?_
    rw [closure_union, hR.closure_eq]
    exact union_subset hsub subset_union_right
  -- open
  have hop : IsOpen (c.band ∪ range δ) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro x (hx | ⟨τ, rfl⟩)
    · obtain ⟨z, h1, h2, rfl⟩ := hc.cover x hx
      refine nhds_le_map hu (hc.str.sol z h1 h2) (mem_map.2 ?_)
      have h3 : ∀ᶠ w : ℂ in 𝓝 z, a < w.im ∧ w.im < b :=
        (Complex.continuous_im.continuousAt.eventually_const_lt h1).and
          (Complex.continuous_im.continuousAt.eventually_lt_const h2)
      filter_upwards [h3] with w hw using Or.inl (hc.mem w hw.1 hw.2)
    rw [hfr]
    rcases (Int.fract_nonneg τ).eq_or_lt with h0 | h0
    · -- the marked point
      rw [← h0]
      set y := δ 0 with hy
      obtain ⟨A, ρ, hb⟩ := h.start
      obtain ⟨A', ρ', hb'⟩ := h'.start
      rw [hδ, neg_zero, ← hy] at hb'
      rw [← hy] at hb
      have hδy := 𝓛.δ_pos y
      set c₀ := 𝓛.c y with hc₀
      have hmap : map c₀.symm (𝓝 0) = 𝓝 y := by
        have h1 : (0 : ℂ) ∈ c₀.symm.source := 𝓛.ball_sub y (mem_ball_self hδy)
        have := c₀.symm.map_nhds_eq h1
        rwa [𝓛.symm_zero] at this
      rw [← hmap, mem_map]
      have hun := norm_pos_iff.2 hu
      set η := min (min ρ ρ') (b - a) with hη
      have hη0 : 0 < η := lt_min (lt_min hb.2.2.1 hb'.2.2.1) (sub_pos.2 hab)
      filter_upwards [ball_mem_nhds (0 : ℂ) (mul_pos hη0 hun)] with w hw
      set ω := w / u with hω
      have hωw : ω * u = w := div_mul_cancel₀ _ hu
      have hωn : ‖ω‖ < η := by
        rw [hω, norm_div, div_lt_iff₀ hun]; exact mem_ball_zero_iff.1 hw
      have hω1 := hωn.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hω2 := hωn.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hω3 := (Complex.abs_im_le_norm ω).trans_lt (hωn.trans_le (min_le_right _ _))
      rw [abs_lt] at hω3
      have e1 : hr (𝓛.k y) A ω = w := by
        have := hr_pow hb.2.1 ω
        rw [hk, zero_add, pow_one] at this
        rw [hk, this, hωw]
      have e2 : hr (𝓛.k y) A' (-ω) = w := by
        have := hr_pow hb'.2.1 (-ω)
        rw [hk, zero_add, pow_one] at this
        rw [hk, this, neg_mul_neg, hωw]
      show c₀.symm w ∈ c.band ∪ range δ
      rcases lt_trichotomy ω.im 0 with hi | hi | hi
      · left
        have h1 := hb.2.2.2.2 ω hi hω1
        rw [show A * (ω * Complex.I) ^ (((𝓛.k y + 1 : ℕ) : ℂ)⁻¹) = w from e1] at h1
        rw [← h1]
        exact hc.mem _ (by rw [pt_add_im]; linarith) (by rw [pt_add_im]; linarith)
      · right
        have hre : ω = ((ω.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
        by_cases h0 : ω.re = 0
        · refine ⟨0, ?_⟩
          rw [h0, Complex.ofReal_zero] at hre
          rw [← hωw, hre, zero_mul, 𝓛.symm_zero]
        · refine ⟨ω.re, ?_⟩
          rw [← e1, hb.line hu h0 ((Complex.abs_re_le_norm ω).trans_lt hω1) (h.lim_one _), ← hre]
      · left
        have h1 := hb'.2.2.2.2 (-ω) (by rw [Complex.neg_im]; linarith) (by rwa [norm_neg])
        rw [show A' * (-ω * Complex.I) ^ (((𝓛.k y + 1 : ℕ) : ℂ)⁻¹) = w from e2] at h1
        rw [← h1]
        exact hc'.mem _ (by rw [pt_add_im, Complex.neg_im]; linarith)
          (by rw [pt_add_im, Complex.neg_im]; linarith)
    · -- an interior point of the saddle connection
      set τ' := Int.fract τ with hτ'
      have hτ : τ' ∈ Ioo (0 : ℝ) 1 := ⟨h0, Int.fract_lt_one _⟩
      obtain ⟨ε, hε, e, e0, e1, e2, e3⟩ := h.exists_ext hτ
      obtain ⟨ε', hε', f, f0, f1, f2, -⟩ := h'.exists_ext (τ := 1 - τ')
        ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
      have f0' : f 0 = δ τ' := by
        rw [f0, hδ, ← hper (-(1 - τ'))]; congr 1; ring
      set η := min (min ε ε') (b - a) with hη
      have hη0 : 0 < η := lt_min (lt_min hε hε') (sub_pos.2 hab)
      have b1 : ball (0 : ℂ) η ⊆ ball 0 ε :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))
      have b2 : ball (0 : ℂ) η ⊆ ball 0 ε' :=
        ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))
      have hneg : ∀ w ∈ ball (0 : ℂ) η, -w ∈ ball (0 : ℂ) η := fun w hw => by
        rw [mem_ball_zero_iff] at hw ⊢; rwa [norm_neg]
      have heq : EqOn e (fun w => f (-w)) (ball (0 : ℂ) η) := by
        refine Sol.eqOn (𝓛 := 𝓛) (convex_ball _ _).isPreconnected (fun w hw => e1 w (b1 hw))
          (fun w hw => ?_) (mem_ball_self hη0) (by simp [e0, f0'])
        have h4 := Sol.comp (g := fun w : ℂ => -w) (t' := w) (f1 _ (b2 (hneg w hw))) (by fun_prop)
        exact h4.congr_coord 0 (Eventually.of_forall fun s => by
          simp only [Function.comp_apply]; ring)
      rw [← e0]
      refine nhds_le_map hu (e1 0 (mem_ball_self hε)) (mem_map.2 ?_)
      filter_upwards [ball_mem_nhds (0 : ℂ) hη0] with w hw
      have hi3 := (Complex.abs_im_le_norm w).trans_lt
        ((mem_ball_zero_iff.1 hw).trans_le (min_le_right _ _))
      rw [abs_lt] at hi3
      show e w ∈ c.band ∪ range δ
      rcases lt_trichotomy w.im 0 with hi | hi | hi
      · left
        rw [e2 w (b1 hw) hi]
        exact hc.mem _ (by rw [pt_add_im]; linarith) (by rw [pt_add_im]; linarith)
      · right
        have hre : w = ((w.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
        rw [hre, e3 w.re ((Complex.abs_re_le_norm w).trans_lt (mem_ball_zero_iff.1 (b1 hw)))]
        exact ⟨_, rfl⟩
      · left
        rw [heq hw]
        show f (-w) ∈ _
        rw [f2 (-w) (b2 (hneg w hw)) (by rw [Complex.neg_im]; linarith)]
        exact hc'.mem _ (by rw [pt_add_im, Complex.neg_im]; linarith)
          (by rw [pt_add_im, Complex.neg_im]; linarith)
  exact IsClopen.eq_univ ⟨hcl, hop⟩ ⟨δ 0, Or.inr ⟨0, rfl⟩⟩

/-! ### Equal counts -/

/-- an injection that does not increase the length is a bijection that preserves it, if the two
counts agree and are finite -/
lemma bijective_of_counts (hp : Function.Injective p₀)
    (H : ∀ L : ℚ, 0 < L → cylCount α L = sadCount α L) {σ : Cylinder α → Saddle α}
    (hσ : Function.Injective σ) (hle : ∀ c, ‖(σ c).vec‖ ≤ ‖c.vec‖) :
    Function.Surjective σ ∧ ∀ c, ‖(σ c).vec‖ = ‖c.vec‖ := by
  have key : ∀ L : ℚ, 0 < L → σ '' {c | ‖c.vec‖ ≤ L} = {d : Saddle α | ‖d.vec‖ ≤ L} :=
    fun L hL => by
      refine (finite_saddles hp α L).eq_of_subset_of_encard_le' ?_ ?_
      · rintro _ ⟨c, hc, rfl⟩
        exact (hle c).trans hc
      · rw [hσ.encard_image]; exact (H L hL).ge
  refine ⟨fun d => ?_, fun c => (hle c).antisymm (not_lt.1 fun hlt => ?_)⟩
  · obtain ⟨L, hL⟩ := exists_rat_gt ‖d.vec‖
    have hL0 : (0 : ℚ) < L := by exact_mod_cast (norm_nonneg _).trans_lt hL
    have h1 : d ∈ {d : Saddle α | ‖d.vec‖ ≤ L} := hL.le
    rw [← key L hL0] at h1
    obtain ⟨c, -, hc⟩ := h1
    exact ⟨c, hc⟩
  · obtain ⟨L, h1, h2⟩ := exists_rat_btwn hlt
    have hL0 : (0 : ℚ) < L := by exact_mod_cast (norm_nonneg _).trans_lt h1
    have h3 : σ c ∈ {d : Saddle α | ‖d.vec‖ ≤ L} := h1.le
    rw [← key L hL0] at h3
    obtain ⟨c', hc', e⟩ := h3
    rw [hσ e] at hc'
    exact absurd h2 (not_lt.2 hc')

/-- two saddle connections with the same holonomy and the same segment, on the closed interval -/
lemma _root_.RationalBilliards.IsSaddleConnection.eqOn_Icc {γ γ' : ℝ → S₀} {v : ℂ}
    (h : IsSaddleConnection α γ v) (h' : IsSaddleConnection α γ' v)
    (hs : γ '' Ioo (0 : ℝ) 1 = γ' '' Ioo (0 : ℝ) 1) : EqOn γ γ' (Icc 0 1) := by
  have h1 : γ (1 / 2) ∈ γ' '' Ioo (0 : ℝ) 1 := by
    rw [← hs]; exact mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  obtain ⟨t', ht', e⟩ := h1
  exact ((h.eqOn_of_eq h' (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ht' e.symm).2).of_subset_closure
    h.continuousOn h'.continuousOn Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])

/-- **equal counts for all lengths occur only on tori with one marked point**: let `X` have as many
saddle connections of length at most `L` as cylinders of circumference at most `L`, for every
rational `L > 0`; then `X` has one marked point, and it is regular -/
theorem torus_of_counts (hp : Function.Injective p₀) [Nonempty (Fin m)]
    (α : TranslationStructure S₀ p₀ κ) (d : Saddle α)
    (H : ∀ L : ℚ, 0 < L → cylCount α L = sadCount α L) : m = 1 ∧ ∀ i, κ i = 0 := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  choose E a b hE using fun c : Cylinder α => c.exists_stripOf h𝓛
  have hone : ∀ {ς : Cylinder α → ℂ} (_ : (∀ c, ς c = c.vec) ∨ ∀ c, ς c = -c.vec)
      {F : Cylinder α → ℂ → S₀} {a b : Cylinder α → ℝ}
      (_ : ∀ c, StripOf 𝓛 c (ς c) (F c) (a c) (b c)),
      ∃ (σ : Cylinder α → Saddle α) (t : Cylinder α → ℝ) (γ : Cylinder α → ℝ → S₀),
        Function.Surjective σ ∧ (∀ c, TopSaddle α 𝓛 (ς c) (F c) (b c) (t c) 1 (γ c)) ∧
        ∀ c, (σ c).vec = c.vec ∧ (σ c).seg = γ c '' Ioo (0 : ℝ) 1 := by
    intro ς hς F a b hF
    obtain ⟨σ, t, s, γ, h1, h2, h3⟩ := exists_side_injection h𝓛 hς hF
    have hn : ∀ c, ‖(σ c).vec‖ = s c * ‖c.vec‖ := fun c => by
      rw [(h3 c).1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (h2 c).pos.le]
    obtain ⟨h4, h5⟩ := bijective_of_counts hp H h1 fun c => by
      rw [hn]; exact mul_le_of_le_one_left (norm_nonneg _) (h2 c).le_one
    have hs : ∀ c, s c = 1 := fun c => by
      have h6 := h5 c
      rw [hn] at h6
      exact mul_right_cancel₀ (norm_pos_iff.2 c.vec_ne).ne' (h6.trans (one_mul _).symm)
    refine ⟨σ, t, γ, h4, fun c => by have := h2 c; rwa [hs c] at this, fun c => ⟨?_, (h3 c).2⟩⟩
    rw [(h3 c).1, hs c, Complex.ofReal_one, one_mul]
  obtain ⟨σ, t, γ, hσ, hT, hσs⟩ := hone (Or.inl fun _ => rfl) hE
  obtain ⟨σ', t', γ', hσ', hT', hσs'⟩ := hone (Or.inr fun _ => rfl) fun c => (hE c).reverse
  have hsad : ∀ c, IsSaddleConnection α (γ c) c.vec := fun c => by simpa using (hT c).sad
  have hsad' : ∀ c, IsSaddleConnection α (γ' c) (-c.vec) := fun c => by simpa using (hT' c).sad
  have hper : ∀ c, Function.Periodic (γ c) 1 := fun c => (hT c).periodic (hE c).str (hE c).lt
  have hper' : ∀ c, Function.Periodic (γ' c) 1 := fun c =>
    (hT' c).periodic (hE c).reverse.str (hE c).reverse.lt
  -- every saddle connection is a closed loop
  have hloop' : ∀ (δ : ℝ → S₀) (v : ℂ), Pos v → IsSaddleConnection α δ v → δ 0 = δ 1 := by
    intro δ v hv hδ
    obtain ⟨c, hc⟩ := hσ (mkSaddle hδ)
    have h1 : c.vec = v := by rw [← (hσs c).1, hc, mkSaddle_vec_of_pos hδ hv]
    have h2 := (h1 ▸ hsad c).eqOn_Icc hδ (by rw [← (hσs c).2, hc, mkSaddle_seg])
    rw [← h2 (left_mem_Icc.2 zero_le_one), ← h2 (right_mem_Icc.2 zero_le_one)]
    simpa using (hper c 0).symm
  have hloop : ∀ (δ : ℝ → S₀) (v : ℂ), IsSaddleConnection α δ v → δ 0 = δ 1 := by
    intro δ v hδ
    rcases pos_or hδ.ne_zero with h | h
    · exact hloop' δ v h hδ
    · simpa using (hloop' _ _ h hδ.neg).symm
  -- the cylinders on the two sides of a saddle connection
  obtain ⟨c, hc⟩ := hσ d
  obtain ⟨c', hc'⟩ := hσ' d
  have hv : c'.vec = c.vec := by rw [← (hσs c).1, ← (hσs' c').1, hc, hc']
  have hδI : EqOn (γ' c') (fun τ => γ c (1 - τ)) (Icc 0 1) :=
    (hv ▸ hsad' c').eqOn_Icc (hsad c).neg (by
      rw [image_reverse, ← (hσs' c').2, ← (hσs c).2, hc, hc'])
  have hδ : ∀ τ, γ' c' τ = γ c (-τ) := fun τ => by
    have h1 := (hper' c').sub_int_mul_eq (x := τ) ⌊τ⌋
    have h2 := (hper c).sub_int_mul_eq (x := 1 - Int.fract τ) (1 + ⌊τ⌋)
    rw [mul_one] at h1 h2
    rw [← h1, show τ - ⌊τ⌋ = Int.fract τ from rfl,
      hδI ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
    show γ c (1 - Int.fract τ) = _
    rw [← h2]
    congr 1
    rw [← Int.self_sub_floor]; push_cast; ring
  set y := γ c 0 with hy
  have hy' : γ' c' 0 = y := by rw [hδ, neg_zero]
  obtain ⟨A, ρ, hb⟩ := (hT c).start
  obtain ⟨A', ρ', hb'⟩ := (hT' c').start
  rw [hy', hv] at hb'
  have hk : 𝓛.k y = 0 := eq_zero_of_two_sides c.vec_ne hb hb' (hT c).lim_one (hT' c').lim_one hδ
  -- the other boundary of the cylinder on the left
  obtain ⟨A₂, ρ₂, hb₂⟩ := (hT c').start
  have hy₂ : γ c' 0 = y := by
    have l1 := (hT c').lim_one 0
    have l2 := (hT' c').lim_one 0
    rw [hy'] at l2
    obtain ⟨δ, v, h1, h2, h3⟩ := (hE c').exists_cross h𝓛 hb₂.1 hb.1 l1 l2
    rw [← h3, ← hloop δ v h1, h2]
  rw [hy₂, hv] at hb₂
  have hAA : A₂ = A := by
    have h1 := hb.2.1
    have h2 := hb₂.2.1
    rw [← hy, hk, zero_add, pow_one] at h1
    rw [hk, zero_add, pow_one] at h2
    rw [h1, h2]
  have hcc : c = c' := by
    obtain ⟨r, hr0, hr1⟩ := exists_between (lt_min (lt_min hb.2.2.1 hb₂.2.2.1) one_pos)
    have hr2 := (hr1.trans_le (min_le_left _ _))
    have ha : |r| = r := abs_of_pos hr0
    have e1 := hb.line c.vec_ne hr0.ne' (by rw [ha]; exact hr2.trans_le (min_le_left _ _))
      ((hT c).lim_one r)
    have e2 := hb₂.line c.vec_ne hr0.ne' (by rw [ha]; exact hr2.trans_le (min_le_right _ _))
      ((hT c').lim_one r)
    rw [hAA] at e2
    have hrI : r ∈ Ioo (0 : ℝ) 1 := ⟨hr0, hr1.trans_le (min_le_right _ _)⟩
    have b1 := (hT c).below (hE c) hrI
    have b2 := (hT c').below (hE c') hrI
    rw [e1] at b1
    rw [e2] at b2
    exact eq_of_below h𝓛 one_pos (by rw [hv, Complex.ofReal_one, one_mul]) (Or.inl rfl)
      (Or.inl rfl) b1 b2
  subst hcc
  have huniv := (hE c).union_eq_univ (hT c) (hT' c) hδ hk
  have hall : ∀ i, p₀ i = y := fun i => by
    rcases huniv.symm ▸ mem_univ (p₀ i) with h | ⟨τ, h⟩
    · obtain ⟨z, h1, h2, h3⟩ := (hE c).cover _ h
      exact absurd ⟨i, h3.symm⟩ ((hE c).str.sol z h1 h2).notMem
    · have h1 := (hper c).sub_int_mul_eq (x := τ) ⌊τ⌋
      rw [mul_one, h, show τ - ⌊τ⌋ = Int.fract τ from rfl] at h1
      rcases (Int.fract_nonneg τ).eq_or_lt with h0 | h0
      · rw [← h1, ← h0]
      · exact absurd ⟨i, h1.symm⟩ ((hsad c).interior _ ⟨h0, Int.fract_lt_one _⟩)
  refine ⟨?_, fun i => ?_⟩
  · have h1 : ∀ i j : Fin m, i = j := fun i j => hp ((hall i).trans (hall j).symm)
    have h2 : Subsingleton (Fin m) := ⟨h1⟩
    have h3 := Fintype.card_le_one_iff_subsingleton.2 h2
    have h4 := Fintype.card_pos (α := Fin m)
    rw [Fintype.card_fin] at h3 h4
    omega
  · have h1 := hk
    rw [← hall i, h𝓛.1, ordFun_marked hp] at h1
    exact h1

end Sat18Cnt
end RationalBilliards
