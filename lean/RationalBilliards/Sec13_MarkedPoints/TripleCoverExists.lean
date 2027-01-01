/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.CubeRootSurface

/-!
# Section 13: "Such a cover exists"

`exists_tripleCover`: every marked translation surface with at least two obstacles has a cyclic
triple cover, totally ramified at each obstacle (tex 5096–5109).  The cover is `z³ = f`
(`Sat18TopTri`) for the function `f` of `Sat18TopDvf`.

* `exists_lift_structure`: over a map with such coordinates the pulled back form is the form of a
  translation structure;
* `exists_tripleCover`: "pull back the differential and divide lengths by `√3`, so that `X̃` has
  area one" (tex 5101–5102).
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) complex coordinates centred at the points; a power of each is a primitive of the form -/
structure BaseCharts (a : TranslationStructure S₀ p₀ κ) (e : S₀ → OpenPartialHomeomorph S₀ ℂ) :
    Prop where
  mem : ∀ x, x ∈ (e x).source
  zero : ∀ x, e x x = 0
  hd : ∀ x, ∀ y ∈ (e x).source, HD (fun y => e x y ^ (ordFun p₀ κ x + 1)) (cv a y) y
  c1 : ∀ x, ∀ y ∈ (e x).source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (e x) y
  c1_symm : ∀ x, ∀ z ∈ (e x).target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (e x).symm z

lemma exists_baseCharts (a : TranslationStructure S₀ p₀ κ) : ∃ e, BaseCharts a e := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural a
  have hO : ∀ x, IsOpen ((𝓛.c x).source ∩ 𝓛.c x ⁻¹' ball 0 (𝓛.δ x)) := fun x =>
    (𝓛.c x).isOpen_inter_preimage isOpen_ball
  let e : S₀ → OpenPartialHomeomorph S₀ ℂ := fun x => (𝓛.c x).restrOpen _ (hO x)
  have hes : ∀ x, (e x).source = (𝓛.c x).source ∩ _ := fun x => (𝓛.c x).restrOpen_source _ (hO x)
  refine ⟨e, fun x => ?_, 𝓛.c_self, fun x y hy => ?_, fun x y hy => ?_, fun x z hz => ?_⟩
  · rw [hes]
    refine ⟨𝓛.mem x, 𝓛.mem x, ?_⟩
    rw [mem_preimage, 𝓛.c_self]
    exact mem_ball_self (𝓛.δ_pos x)
  · rw [hes] at hy
    have h1 := hd_natural h𝓛 x hy.1 hy.2.2
    rw [h𝓛.1] at h1
    exact h1
  · rw [hes] at hy
    exact contMDiffAt_nat a (h𝓛.2 x).1 hy.1
  · have h1 := (e x).map_target hz
    rw [hes] at h1
    have h2 : z ∈ (𝓛.c x).target := by
      have h3 := (𝓛.c x).map_source h1.1
      have h4 : 𝓛.c x ((e x).symm z) = z := (e x).right_inv hz
      rwa [h4] at h3
    exact contMDiffAt_nat_symm a (h𝓛.2 x).1 h2

variable {a : TranslationStructure S₀ p₀ κ} {e : S₀ → OpenPartialHomeomorph S₀ ℂ}

lemma BaseCharts.compat (he : BaseCharts a e) (x y : S₀) :
    Compat (e x) (e y) (ordFun p₀ κ x + 1) (ordFun p₀ κ y + 1) := fun w hx hy =>
  const_of_hd (η := cv a)
    (by filter_upwards [(e x).open_source.mem_nhds hx] with z hz using he.hd x z hz)
    (by filter_upwards [(e y).open_source.mem_nhds hy] with z hz using he.hd y z hz)

/-- the coordinates have nonvanishing quotients -/
theorem BaseCharts.coords (he : BaseCharts a e) : Coords e := by
  refine ⟨he.mem, he.zero, fun x b hb => ?_⟩
  let g : ℂ → ℂ := (e b).symm ≫ₕ e x
  let g' : ℂ → ℂ := (e x).symm ≫ₕ e b
  have h0t : (0 : ℂ) ∈ (e b).target := by rw [← he.zero b]; exact (e b).map_source (he.mem b)
  have h0 : (e b).symm 0 = b := by rw [← he.zero b, (e b).left_inv (he.mem b)]
  have hs : (0 : ℂ) ∈ ((e b).symm ≫ₕ e x).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨h0t, by rw [mem_preimage, h0]; exact hb⟩
  have hs' : e x b ∈ ((e x).symm ≫ₕ e b).source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨(e x).map_source hb, by rw [mem_preimage, (e x).left_inv hb]; exact he.mem b⟩
  have hg : AnalyticAt ℂ g 0 := analyticAt_trans (Nat.succ_ne_zero _) (he.compat b x) hs
  have hg' : AnalyticAt ℂ g' (e x b) := analyticAt_trans (Nat.succ_ne_zero _) (he.compat x b) hs'
  have hg0 : g 0 = e x b := congrArg (e x) h0
  have hd : deriv g 0 ≠ 0 := fun h => by
    have h1 : HasDerivAt g 0 0 := by
      have h1 := hg.differentiableAt.hasDerivAt
      rwa [h] at h1
    have h2 : HasDerivAt g' (deriv g' (g 0)) (g 0) := by
      rw [hg0]; exact hg'.differentiableAt.hasDerivAt
    have h3 := h2.comp (0 : ℂ) h1
    have h4 : (g' ∘ g) =ᶠ[𝓝 0] id := by
      filter_upwards [((e b).symm ≫ₕ e x).open_source.mem_nhds hs] with z hz
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
      change e b ((e x).symm (e x ((e b).symm z))) = z
      rw [(e x).left_inv hz.2, (e b).right_inv hz.1]
    have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id (0 : ℂ))
    rw [mul_zero] at h5
    exact zero_ne_one h5
  have hc : ∀ᶠ z in 𝓝 (0 : ℂ), ContinuousAt (dslope g 0) z := by
    filter_upwards [hg.eventually_analyticAt] with z hz
    by_cases h : z = 0
    · rw [h]; exact continuousAt_dslope_same.2 hg.differentiableAt
    · exact (continuousAt_dslope_of_ne h).2 hz.continuousAt
  have ht : Tendsto (e b) (𝓝 b) (𝓝 0) := by
    have := ((e b).continuousAt (he.mem b)).tendsto
    rwa [he.zero] at this
  refine ⟨fun y => dslope g 0 (e b y), ?_, ?_, ?_⟩
  · filter_upwards [ht.eventually hc, (e b).open_source.mem_nhds (he.mem b)] with y hy hys
    exact ContinuousAt.comp (g := dslope g 0) hy ((e b).continuousAt hys)
  · change dslope g 0 (e b b) ≠ 0
    rw [he.zero, dslope_same]; exact hd
  · filter_upwards [(e b).open_source.mem_nhds (he.mem b)] with y hy
    have h1 := sub_smul_dslope g 0 (e b y)
    rw [sub_zero, smul_eq_mul, hg0] at h1
    rw [h1]
    change _ = e x ((e b).symm (e b y)) - _
    rw [(e b).left_inv hy]

/-! ## The structure over a branched cover -/

/-- (D) coordinates of a space over `S₀`: at a point `t` over `x` a coordinate whose `d t`-th power
is the coordinate of `x` -/
structure LiftCharts {T : Type} [TopologicalSpace T] (pr : T → S₀)
    (e : S₀ → OpenPartialHomeomorph S₀ ℂ) (q : Fin m → T) (d : T → ℕ)
    (χ : T → OpenPartialHomeomorph T ℂ) : Prop where
  mem : ∀ t, t ∈ (χ t).source
  zero : ∀ t, χ t t = 0
  pow : ∀ t, ∀ u ∈ (χ t).source, pr u ∈ (e (pr t)).source ∧ χ t u ^ d t = e (pr t) (pr u)
  mark : ∀ i, d (q i) = 3
  reg : ∀ t, t ∉ range q → d t = 1

/-- **the pulled back form is the form of a translation structure** with zeros of order `3 a + 2`
over the zeros of order `a` -/
theorem exists_lift_structure (hinj : Function.Injective p₀) (he : BaseCharts a e) {T : Type}
    [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T] {pr : T → S₀}
    (hpr : Continuous pr) {q : Fin m → T} (hq : ∀ i, pr (q i) = p₀ i)
    (hq' : ∀ i t, pr t = p₀ i → t = q i) {d : T → ℕ} {χ : T → OpenPartialHomeomorph T ℂ}
    (hχ : LiftCharts pr e q d χ) :
    ∃ (_ : ChartedSpace ℂ T) (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T)
      (b : TranslationStructure T q (upOrder κ)),
      (∀ t ∉ range q, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 pr t ∧ cv b t = pul pr (cv a) t) ∧
      ∀ g : T ≃ₜ T, (∀ t, pr (g t) = pr t) → ∀ t ∉ range q,
        ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 g t := by
  have hd0 : ∀ t, d t ≠ 0 := fun t => by
    by_cases h : t ∈ range q
    · obtain ⟨i, rfl⟩ := h; rw [hχ.mark]; norm_num
    · rw [hχ.reg t h]; norm_num
  have hpw : ∀ t, ∀ u ∈ (χ t).source, χ t u ^ (d t * (ordFun p₀ κ (pr t) + 1)) =
      e (pr t) (pr u) ^ (ordFun p₀ κ (pr t) + 1) := fun t u hu => by
    rw [pow_mul, (hχ.pow t u hu).2]
  let H : ConeAtlas T :=
    { chart := χ
      deg := fun t => d t * (ordFun p₀ κ (pr t) + 1)
      deg_ne := fun t => mul_ne_zero (hd0 t) (Nat.succ_ne_zero _)
      mem := hχ.mem
      centre := hχ.zero
      compat := fun x y w hx hy => by
        have h1 := he.compat (pr x) (pr y) (pr w) (hχ.pow x w hx).1 (hχ.pow y w hy).1
        filter_upwards [(hpr.tendsto w).eventually h1, (χ x).open_source.mem_nhds hx,
          (χ y).open_source.mem_nhds hy] with u h2 hux huy
        rw [hpw x u hux, hpw y u huy, hpw x w hx, hpw y w hy]
        exact h2 }
  have hqi : Function.Injective q := fun i j h => hinj (by rw [← hq, ← hq, h])
  have hnm : ∀ t ∉ range q, pr t ∉ range p₀ := fun t ht ⟨i, hi⟩ => ht ⟨i, (hq' i t hi.symm).symm⟩
  let _ : ChartedSpace ℂ T := H.charted
  have hM : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T := H.isManifold_real _
  have hM1 : IsManifold 𝓘(ℝ, ℂ) 1 T := H.isManifold_real _
  have hat : ∀ t, χ t ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) 1 T := fun t =>
    IsManifold.subset_maximalAtlas (mem_range_self (f := H.chart) t)
  have hc1 : ∀ t, ∀ u ∈ (χ t).source, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (χ t) u := fun t u hu =>
    contMDiffAt_of_mem_maximalAtlas (hat t) hu
  have hc2 : ∀ t, ∀ z ∈ (χ t).target, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (χ t).symm z := fun t z hz =>
    contMDiffAt_symm_of_mem_maximalAtlas (hat t) hz
  have h0t : ∀ t, (0 : ℂ) ∈ (χ t).target := fun t => by
    rw [← hχ.zero t]; exact (χ t).map_source (hχ.mem t)
  let b : TranslationStructure T q (upOrder κ) := H.structureOn hqi
    (fun i => by
      change d (q i) * (ordFun p₀ κ (pr (q i)) + 1) = _
      rw [hχ.mark, hq, ordFun_marked hinj, upOrder]; ring)
    (fun t ht => by
      change d t * (ordFun p₀ κ (pr t) + 1) = _
      rw [hχ.reg t ht, ordFun_unmarked (hnm t ht)])
    (fun t => hc1 t t (hχ.mem t)) (fun t => hc2 t 0 (h0t t))
  have h1 : ∀ t ∉ range q, ∀ u ∈ (χ t).source, χ t u = e (pr t) (pr u) := fun t ht u hu => by
    have := (hχ.pow t u hu).2
    rwa [hχ.reg t ht, pow_one] at this
  have hprc : ∀ t ∉ range q, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 pr t := fun t ht => by
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun u => (e (pr t)).symm (χ t u)) t :=
      ContMDiffAt.comp (g := (e (pr t)).symm) t (by
        rw [hχ.zero]
        refine he.c1_symm _ _ ?_
        rw [← he.zero (pr t)]; exact (e (pr t)).map_source (he.mem _)) (hc1 t t (hχ.mem t))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(χ t).open_source.mem_nhds (hχ.mem t)] with u hu
    rw [h1 t ht u hu, (e (pr t)).left_inv (hχ.pow t u hu).1]
  refine ⟨inferInstance, hM, b, fun t ht => ⟨hprc t ht, ?_⟩, fun g hg t ht => ?_⟩
  · have hdeg : H.deg t = 1 := by
      change d t * (ordFun p₀ κ (pr t) + 1) = _
      rw [hχ.reg t ht, ordFun_unmarked (hnm t ht)]
    -- the form is the derivative of the chart
    have a1 : cv b t = dm (χ t) t := by
      refine ContinuousLinearMap.ext fun v => ?_
      have hz : χ t ∈ atlas ℂ (Cx b) := mem_range_self (f := H.chart) t
      have b1 := cov_coeff (α := b) (z := χ t) hz (y := t) (hχ.mem t) v
      have b2 : (om b).coeff (χ t) (Z b (χ t) t) = H.deg t * (χ t t) ^ (H.deg t - 1) :=
        H.coeff_form t ((χ t).map_source (hχ.mem t))
      rw [cv_apply, b1, b2, hdeg]
      simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, one_mul]
      rfl
    have a2 : HD (χ t) (dm (χ t) t) t := HD.of_contMDiffAt (hc1 t t (hχ.mem t))
    have a3 := (he.hd (pr t) (pr t) (he.mem _)).comp (HD.of_contMDiffAt (hprc t ht))
    have a4 : HD (χ t) (pul pr (cv a) t) t := by
      refine a3.congr ?_
      filter_upwards [(χ t).open_source.mem_nhds (hχ.mem t)] with u hu
      rw [h1 t ht u hu, ordFun_unmarked (hnm t ht), zero_add, pow_one]
    rw [a1, a2.unique a4]
  · have hgt : g t ∉ range q := by
      rintro ⟨i, hi⟩
      refine ht ⟨i, (hq' i t ?_).symm⟩
      rw [← hg t, ← hi, hq]
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun u => (χ (g t)).symm (χ t u)) t :=
      ContMDiffAt.comp (g := (χ (g t)).symm) t (by rw [hχ.zero]; exact hc2 _ _ (h0t _))
        (hc1 t t (hχ.mem t))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(χ t).open_source.mem_nhds (hχ.mem t),
      g.continuous.continuousAt.eventually ((χ (g t)).open_source.mem_nhds (hχ.mem (g t)))]
      with u hu hgu
    have h3 : χ t u = χ (g t) (g u) := by rw [h1 t ht u hu, h1 (g t) hgt (g u) hgu, hg, hg]
    rw [h3, (χ (g t)).left_inv hgu]

lemma sqrt3_smul (w : ℂ) : ![w.re, w.im] =
    √3 • ![(((√3)⁻¹ : ℝ) * w : ℂ).re, (((√3)⁻¹ : ℝ) * w : ℂ).im] := by
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  ext i
  fin_cases i
  · exact (mul_inv_cancel_left₀ h3 _).symm
  · exact (mul_inv_cancel_left₀ h3 _).symm

/-- **"Such a cover exists"** (tex 5096–5109) -/
theorem exists_tripleCover : ExistsTripleCover := by
  intro S₀ _ _ _ _ _ _ m p₀ κ α hinj hm
  classical
  obtain ⟨e, he⟩ := exists_baseCharts α
  have hsc : SecondCountableTopology S₀ := ChartedSpace.secondCountable_of_sigmaCompact ℂ S₀
  have hmet : TopologicalSpace.MetrizableSpace S₀ :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable S₀
  obtain ⟨f, hf, hf0, hfe⟩ := exists_fun he.coords hinj hm
  have hfp : ∀ i, f (p₀ i) = 0 := fun i => (hf0 _).2 (mem_range_self i)
  let q : Fin m → Tri f := fun i => Tri.mk (p₀ i) 0 (by rw [hfp]; norm_num)
  have hq : ∀ i, (q i).pr = p₀ i := fun i => rfl
  have hq' : ∀ i (t : Tri f), t.pr = p₀ i → t = q i := fun i t h =>
    Tri.eq_of_zero h (by rw [h]; exact hfp i)
  have hcpt : CompactSpace (Tri f) := Tri.compactSpace hf
  have hconn : ConnectedSpace (Tri f) := Tri.connectedSpace hf (hfp ⟨0, by omega⟩)
  let d : Tri f → ℕ := fun t => if t ∈ range q then 3 else 1
  have hch : ∀ t : Tri f, ∃ χ : OpenPartialHomeomorph (Tri f) ℂ, t ∈ χ.source ∧ χ t = 0 ∧
      ∀ u ∈ χ.source, u.pr ∈ (e t.pr).source ∧ χ u ^ d t = e t.pr u.pr := fun t => by
    by_cases ht : t ∈ range q
    · have hdt : d t = 3 := if_pos ht
      obtain ⟨i, hi⟩ := ht
      have hpt : t.pr = p₀ i := by rw [← hi]; exact hq i
      obtain ⟨k, hk, u, hu⟩ := hfe i
      rw [hdt]
      rw [← hpt] at hu
      exact Tri.exists_chart_mark hf t (by rw [hpt]; exact hfp i) (e t.pr) (he.mem _) (he.zero _)
        hk hu
    · have hdt : d t = 1 := if_neg ht
      rw [hdt]
      refine Tri.exists_chart_reg hf t (fun h => ht ?_) (e t.pr) (he.mem _) (he.zero _)
      obtain ⟨i, hi⟩ := (hf0 _).1 h
      exact ⟨i, (hq' i t hi.symm).symm⟩
  choose χ hχ1 hχ2 hχ3 using hch
  obtain ⟨_, hM, b, hb, hg⟩ := exists_lift_structure hinj he Tri.pr_cont hq hq'
    (⟨hχ1, hχ2, hχ3, fun i => if_pos (mem_range_self i), fun t ht => if_neg ht⟩ :
      LiftCharts Tri.pr e q d χ)
  have h3 : (√3 : ℝ) ≠ 0 := by positivity
  obtain ⟨b', hb'⟩ := exists_const_smul b (c := ((√3)⁻¹ : ℝ)) (by exact_mod_cast inv_ne_zero h3)
  have hqi : Function.Injective q := fun i j h => hinj (congrArg Tri.pr h)
  have hnz : ∀ t ∉ range q, f t.pr ≠ 0 := fun t ht h => by
    obtain ⟨i, hi⟩ := (hf0 _).1 h
    exact ht ⟨i, (hq' i t hi.symm).symm⟩
  have hdeck : ∀ (g : Tri f ≃ₜ Tri f), (∀ t, (g t).pr = t.pr) → ∀ t ∉ range q, ∀ v : ℂ,
      cv b (g t) (dm g t v) = cv b t v := fun g hgp t ht v => by
    have hgt : g t ∉ range q := by
      rintro ⟨i, hi⟩
      exact ht ⟨i, (hq' i t (by rw [← hgp t, ← hi]; exact hq i)).symm⟩
    have c1 := (HD.of_contMDiffAt (hb _ hgt).1).comp (HD.of_contMDiffAt (hg g hgp t ht))
    have c2 : HD Tri.pr ((dm Tri.pr (g t)).comp (dm g t)) t :=
      c1.congr (Eventually.of_forall fun u => (hgp u).symm)
    have c3 := c2.unique (HD.of_contMDiffAt (hb t ht).1)
    rw [(hb _ hgt).2, (hb t ht).2]
    simp only [pul, ContinuousLinearMap.comp_apply]
    rw [hgp, ← c3]; rfl
  refine ⟨Tri f, inferInstance, inferInstance, hcpt, hconn, inferInstance, hM, q, b', Tri.pr,
    Tri.tau f, hqi, ?_⟩
  exact
    { continuous := Tri.pr_cont
      surjective := Tri.pr_surj
      map_marked := hq
      deck :=
        { aut :=
            { map_marked := fun i => hq' i _ rfl
              smooth := fun t ht => (hg _ Tri.pr_tau t ht).contMDiffWithinAt
              smooth_symm := fun t ht => (hg (Tri.tau f).symm (fun _ => rfl) t ht).contMDiffWithinAt
              form := fun t ht v => by
                have c4 : b.complexCovector (Tri.tau f t)
                    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Tri.tau f) t v) = b.complexCovector t v :=
                  hdeck _ Tri.pr_tau t ht v
                rw [Matrix.one_mulVec, TranslationStructure.realCovector_def,
                  TranslationStructure.realCovector_def, hb', hb']
                exact congrArg (fun w : ℂ => ![(((√3)⁻¹ : ℝ) * w : ℂ).re,
                  (((√3)⁻¹ : ℝ) * w : ℂ).im]) c4 }
          cube := Tri.tau_cube
          ne := by
            obtain ⟨x, hx⟩ := exists_regular p₀
            obtain ⟨t, rfl⟩ := Tri.pr_surj (f := f) x
            exact ⟨t, Tri.tau_ne fun h => hx ((hf0 _).1 h)⟩ }
      fibre := Tri.fibre
      free := fun t ht => Tri.tau_ne (hnz t ht)
      smooth := fun t ht => (hb t ht).1.contMDiffWithinAt
      form := fun t ht v => by
        have c5 : b.complexCovector t v = α.complexCovector t.pr (dm Tri.pr t v) :=
          congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (hb t ht).2
        rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, hb', c5]
        exact sqrt3_smul _ }

end Sec13
end RationalBilliards
