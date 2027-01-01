/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.FlatDistance

/-!
# Section 13: translation structures converging on a fixed surface

Used for "Persistence" in the proof of Lemma 13.1 (tex 5138–5150).  The structures `a n` and `a₀`
live on one surface `S₀` with one set of marked points; `Conv a a₀` says that the forms converge
uniformly on compact sets of the smooth charts, as in a continuous family (`Conv.of_family`,
PaperLib's `IsContinuousFamily`).

* `cvL a c z`: the form of `a` in the smooth chart `c`, a real-linear map `ℂ → ℂ`;
* `Conv.near`: points near `x` are at small flat distance from `x`, uniformly in `n`;
* `Conv.far`: points at small flat distance are close on the surface, uniformly in `n`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) the form of `a` in the smooth chart `c`, at the point with coordinate `z` -/
noncomputable def cvL (a : TranslationStructure S₀ p₀ κ) (c : OpenPartialHomeomorph S₀ ℂ) (z : ℂ) :
    ℂ →L[ℝ] ℂ :=
  ((show ℂ →L[ℂ] ℂ from om a (toC a (c.symm z))).restrictScalars ℝ).comp
    ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC a) (c.symm z)).comp
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z))

lemma cvL_apply (a : TranslationStructure S₀ p₀ κ) (c : OpenPartialHomeomorph S₀ ℂ) (z v : ℂ) :
    cvL a c z v = a.complexCovector (c.symm z)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z) v) := rfl

lemma isManifold_one : IsManifold 𝓘(ℝ, ℂ) 1 S₀ :=
  IsManifold.of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by simp)

lemma contMDiffAt_c {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {y : S₀}
    (hy : y ∈ c.source) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c y := by
  have := isManifold_one (S₀ := S₀)
  exact contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hy

lemma contMDiffAt_cs {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z : ℂ}
    (hz : z ∈ c.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 c.symm z := by
  have := isManifold_one (S₀ := S₀)
  exact contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc) hz

/-- the velocity of a path in a smooth chart -/
lemma velocity_chart (a : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {γ : ℝ → S₀} {s : ℝ} (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s)
    (hs : γ s ∈ c.source) :
    ∃ w, HasDerivAt (fun s => c (γ s)) w s ∧ pathVelocity a γ s = cvL a c (c (γ s)) w := by
  have h1 := ((contMDiffAt_c hc hs).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 := HasMFDerivAt.comp s h1 hγ.hasMFDerivAt
  let D1 : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (γ s)
  let D2 : ℝ →L[ℝ] ℂ := mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ s
  have h2' : HasFDerivAt (fun s => c (γ s)) (D1.comp D2) s := h2.hasFDerivAt
  have h3 : HasDerivAt (fun s => c (γ s)) (D1 (D2 1)) s := h2'.hasDerivAt
  refine ⟨_, h3, ?_⟩
  have hev : γ =ᶠ[𝓝 s] fun s => c.symm (c (γ s)) := by
    filter_upwards [hγ.continuousAt.eventually (c.open_source.mem_nhds hs)] with t ht
      using (c.left_inv ht).symm
  rw [pathVelocity_congr a hev]
  have h4 := ((contMDiffAt_cs hc (c.map_source hs)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h5 := (HasMFDerivAt.comp s h4 h2).mfderiv
  rw [cvL_apply, pathVelocity]
  exact congrArg (fun L : ℝ →L[ℝ] ℂ => a.complexCovector (c.symm (c (γ s))) (L 1)) h5

/-- the form has a primitive in every closed disk of a smooth chart -/
lemma exists_prim_cvL (a : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {z : ℂ} (hz : z ∈ c.target) :
    ∃ F : ℂ → ℂ, ContDiffAt ℝ 1 F z ∧ ∀ᶠ w in 𝓝 z, HasFDerivAt F (cvL a c w) w := by
  obtain ⟨f, hf, hfp⟩ := exists_c1_prim a (c.symm z)
  refine ⟨f ∘ c.symm, contMDiffAt_iff_contDiffAt.1 (hf.comp z (contMDiffAt_cs hc hz)), ?_⟩
  filter_upwards [(c.continuousAt_symm hz).eventually hfp, c.open_target.mem_nhds hz] with w hw hwt
  obtain ⟨L, hL, hLv⟩ := hw
  have h1 := HasMFDerivAt.comp w hL
    ((contMDiffAt_cs hc hwt).mdifferentiableAt one_ne_zero).hasMFDerivAt
  refine h1.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  exact hLv _

lemma continuousOn_cvL (a : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) : ContinuousOn (cvL a c) c.target := fun z hz => by
  obtain ⟨F, hF, hFd⟩ := exists_prim_cvL a hc hz
  refine ContinuousAt.continuousWithinAt ((hF.continuousAt_fderiv one_ne_zero).congr ?_)
  filter_upwards [hFd] with w hw using hw.fderiv

/-- the coordinate has an injective derivative -/
lemma cs_inj {c : OpenPartialHomeomorph S₀ ℂ} (hc : c ∈ atlas ℂ S₀) {z : ℂ} (hz : z ∈ c.target)
    {v : ℂ} (hv : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z) v = 0) : v = 0 := by
  have h1 := ((contMDiffAt_cs hc hz).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 := ((contMDiffAt_c hc (c.map_target hz)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  let A' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c (c.symm z)
  let B' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm z
  have h3 : HasFDerivAt (c ∘ c.symm) (A'.comp B') z := (HasMFDerivAt.comp z h2 h1).hasFDerivAt
  have h4 : HasFDerivAt (c ∘ c.symm) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).congr_of_eventuallyEq (by
      filter_upwards [c.open_target.mem_nhds hz] with w hw using c.right_inv hw)
  have h5 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h3.unique h4)
  have h6 : A' (B' v) = v := h5
  rw [← h6, show B' v = 0 from hv, map_zero]

lemma cvL_inj (a : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {z : ℂ} (hz : z ∈ c.target) (hp : c.symm z ∉ range p₀) {v : ℂ}
    (hv : cvL a c z v = 0) : v = 0 := by
  refine cs_inj hc hz ?_
  rw [cvL_apply] at hv
  exact Sat10Top.covector_inj a hp hv

omit [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] bc
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- a continuous family of injective real-linear maps on a compact set is bounded below -/
lemma exists_lower_gen {K : Set ℂ} (hK : IsCompact K) {L : ℂ → ℂ →L[ℝ] ℂ} (hL : ContinuousOn L K)
    (hinj : ∀ z ∈ K, ∀ v, L z v = 0 → v = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ K, ∀ v, b * ‖v‖ ≤ ‖L z v‖ := by
  rcases K.eq_empty_or_nonempty with hK0 | hne
  · exact ⟨1, one_pos, fun z hz => absurd hz (by rw [hK0]; exact notMem_empty z)⟩
  have hS : IsCompact (K ×ˢ sphere (0 : ℂ) 1) := hK.prod (isCompact_sphere _ _)
  have h1S : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by rw [mem_sphere_zero_iff_norm, norm_one]
  have hcont : ContinuousOn (fun q : ℂ × ℂ => ‖L q.1 q.2‖) (K ×ˢ sphere (0 : ℂ) 1) := by
    refine ContinuousOn.norm (ContinuousOn.clm_apply ?_ continuousOn_snd)
    exact hL.comp continuousOn_fst fun q hq => hq.1
  obtain ⟨q₀, hq₀, hmin⟩ := hS.exists_isMinOn (hne.prod ⟨1, h1S⟩) hcont
  have hv₀ : q₀.2 ≠ 0 := norm_ne_zero_iff.1 (by
    rw [mem_sphere_zero_iff_norm.1 hq₀.2]; exact one_ne_zero)
  refine ⟨‖L q₀.1 q₀.2‖, norm_pos_iff.2 fun h => hv₀ (hinj _ hq₀.1 _ h), fun z hz v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · rw [norm_zero, mul_zero]; exact norm_nonneg _
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hmem : (z, (‖v‖⁻¹ : ℝ) • v) ∈ K ×ˢ sphere (0 : ℂ) 1 := ⟨hz, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn.ne']⟩
  have h1 : ‖L q₀.1 q₀.2‖ ≤ ‖L z ((‖v‖⁻¹ : ℝ) • v)‖ := isMinOn_iff.1 hmin _ hmem
  rw [map_smul, norm_smul, norm_inv, norm_norm] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 hvn.le
  rwa [mul_comm (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hvn.ne', mul_one] at h2

/-- on a compact set without marked points the form is bounded below -/
lemma exists_lower (a : TranslationStructure S₀ p₀ κ) {c : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) {K : Set ℂ} (hK : IsCompact K) (hKt : K ⊆ c.target)
    (hKp : ∀ z ∈ K, c.symm z ∉ range p₀) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ K, ∀ v, b * ‖v‖ ≤ ‖cvL a c z v‖ :=
  exists_lower_gen hK ((continuousOn_cvL a hc).mono hKt) fun z hz _ hv =>
    cvL_inj a hc (hKt hz) (hKp z hz) hv

/-! ## Convergence -/

/-- (D) **the forms of `a n` converge to that of `a₀`**, uniformly on compact sets of the smooth
charts -/
def Conv (a : ℕ → TranslationStructure S₀ p₀ κ) (a₀ : TranslationStructure S₀ p₀ κ) : Prop :=
  ∀ c ∈ atlas ℂ S₀, ∀ K ⊆ c.target, IsCompact K → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K, ∀ v,
    ‖cvL (a n) c z v - cvL a₀ c z v‖ ≤ ε * ‖v‖

/-- a real-linear map is small if it is small on `1` and `i` -/
lemma lin_le {L : ℂ →L[ℝ] ℂ} {ε : ℝ} (h1 : ‖L 1‖ ≤ ε / 2) (h2 : ‖L Complex.I‖ ≤ ε / 2) (v : ℂ) :
    ‖L v‖ ≤ ε * ‖v‖ := by
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  have h0 : 0 ≤ ε / 2 := (norm_nonneg _).trans h1
  calc ‖L v‖ = ‖v.re • L 1 + v.im • L Complex.I‖ := by
        conv_lhs => rw [hv, map_add, map_smul, map_smul]
    _ ≤ |v.re| * ‖L 1‖ + |v.im| * ‖L Complex.I‖ := by
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖v‖ * (ε / 2) + ‖v‖ * (ε / 2) := add_le_add
        (mul_le_mul (Complex.abs_re_le_norm v) h1 (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (Complex.abs_im_le_norm v) h2 (norm_nonneg _) (norm_nonneg _))
    _ = ε * ‖v‖ := by ring

/-- **a continuous family of structures** (PaperLib's `IsContinuousFamily`) converges in this
sense -/
theorem Conv.of_family {T : Type*} [TopologicalSpace T] {b : T → TranslationStructure S₀ p₀ κ}
    (hb : TranslationStructure.IsContinuousFamily b) {t : ℕ → T} {t₀ : T}
    (ht : Tendsto t atTop (𝓝 t₀)) : Conv (fun n => b (t n)) (b t₀) := by
  intro c hc K hKt hK ε hε
  have key : ∀ v : ℂ, ∀ᶠ n in atTop, ∀ z ∈ K, ‖cvL (b (t n)) c z v - cvL (b t₀) c z v‖ ≤ ε / 2 := by
    intro v
    let f : T → ℂ → ℂ := fun t z => cvL (b t) c z v
    have hf : ContinuousOn (Function.uncurry f) (univ ×ˢ K) := by
      have h1 := (hb c hc v).mono (prod_mono_right (s := (univ : Set T)) hKt)
      have h2 : ContinuousOn (fun q : T × ℂ => ((⟨(b q.1).realCovector (c.symm q.2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q.2 ((NormedSpace.fromTangentSpace q.2).symm v)) 0,
          (b q.1).realCovector (c.symm q.2)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c.symm q.2 ((NormedSpace.fromTangentSpace q.2).symm v)) 1⟩ : ℂ)))
          (univ ×ˢ K) := by
        have a0 := (continuousOn_pi.1 h1) 0
        have a1 := (continuousOn_pi.1 h1) 1
        exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (a0.prodMk a1)
      exact h2
    obtain ⟨u, hu, hu2⟩ := hK.mem_uniformity_of_prod hf (mem_univ t₀)
      (Metric.dist_mem_uniformity (half_pos hε))
    rw [nhdsWithin_univ] at hu
    filter_upwards [ht hu] with n hn z hz
    have := hu2 (t n) hn z hz
    have h3 : dist (f (t n) z) (f t₀ z) < ε / 2 := this
    rw [dist_eq_norm] at h3
    exact h3.le
  filter_upwards [key 1, key Complex.I] with n h1 h2 z hz v
  exact lin_le (L := cvL (b (t n)) c z - cvL (b t₀) c z) (h1 z hz) (h2 z hz) v

variable {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}

/-- **near points are at small flat distance, uniformly in `n`** -/
theorem Conv.near (h : Conv a a₀) (x : S₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ O ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ O, flatDist (a n) x y < ENNReal.ofReal δ := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (c.open_target.mem_nhds (c.map_source hx))
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (c x) r).exists_bound_of_continuousOn
    ((continuousOn_cvL a₀ hc).mono hb)
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ (c x) (mem_closedBall_self hr.le))
  let σ := Real.smoothTransition
  have hσc : ContDiff ℝ 1 σ := Real.smoothTransition.contDiff
  obtain ⟨Cσ, hCσ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hσc.continuous_deriv le_rfl).continuousOn
  have hCσ0 : 0 ≤ Cσ := (norm_nonneg _).trans (hCσ 0 (left_mem_Icc.2 zero_le_one))
  set M := (M₀ + 1) * Cσ + 1 with hM
  have hMp : 0 < M := by positivity
  refine ⟨c.source ∩ c ⁻¹' ball (c x) (min r (δ / M)), ?_, ?_⟩
  · exact (c.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ (lt_min hr (div_pos hδ hMp)))
      |> fun h' => inter_mem (c.open_source.mem_nhds hx) h'
  filter_upwards [h c hc _ hb (isCompact_closedBall _ _) 1 one_pos] with n hn y hy
  obtain ⟨hys, hyb⟩ := hy
  have hyb' : ‖c y - c x‖ < min r (δ / M) := by rw [← dist_eq_norm]; exact hyb
  let ζ : ℝ → ℂ := fun s => c x + (σ s : ℂ) * (c y - c x)
  have hζc : ContDiff ℝ 1 ζ := contDiff_const.add
    ((Complex.ofRealCLM.contDiff.comp hσc).mul contDiff_const)
  have hζb : ∀ s, ζ s ∈ closedBall (c x) r := fun s => by
    rw [mem_closedBall, dist_eq_norm]
    simp only [ζ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg s)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)).trans
      (hyb'.le.trans (min_le_left _ _))
  let γ : ℝ → S₀ := fun s => c.symm (ζ s)
  have hγ : IsC1Path x y γ := by
    refine ⟨fun s => ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := c.symm) (f := ζ) s
      (contMDiffAt_cs hc (hb (hζb s))) hζc.contMDiff.contMDiffAt, ?_, ?_⟩
    · simp only [γ, ζ, σ, Real.smoothTransition.zero]; simp [c.left_inv hx]
    · simp only [γ, ζ, σ, Real.smoothTransition.one]; simp [c.left_inv hys]
  refine (flatDist_le _ hγ).trans_lt ?_
  have hvel : ∀ s ∈ Icc (0 : ℝ) 1, ‖pathVelocity (a n) γ s‖ ≤ (M₀ + 1) * Cσ * ‖c y - c x‖ :=
    fun s hs => by
      have hsrc : γ s ∈ c.source := c.map_target (hb (hζb s))
      obtain ⟨w, hw, hv⟩ := velocity_chart (a n) hc
        (hγ.smooth.mdifferentiable one_ne_zero s) hsrc
      have hcγ : ∀ s, c (γ s) = ζ s := fun s => c.right_inv (hb (hζb s))
      have hw2 : HasDerivAt ζ (((deriv σ s : ℝ) : ℂ) * (c y - c x)) s := by
        have h1 : HasDerivAt (fun s => (σ s : ℂ)) ((deriv σ s : ℝ) : ℂ) s :=
          (show HasDerivAt σ (deriv σ s) s from
            (hσc.differentiable one_ne_zero s).hasDerivAt).ofReal_comp
        exact (h1.mul_const _).const_add _
      have hwe : w = ((deriv σ s : ℝ) : ℂ) * (c y - c x) :=
        hw.unique (hw2.congr_of_eventuallyEq (Eventually.of_forall hcγ))
      rw [hv, hcγ]
      have h1 := hn (ζ s) (hζb s) w
      have h2 : ‖cvL a₀ c (ζ s) w‖ ≤ M₀ * ‖w‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hM₀ _ (hζb s)) (norm_nonneg _))
      have h3 : ‖cvL (a n) c (ζ s) w‖ ≤ (M₀ + 1) * ‖w‖ := by
        have := norm_le_norm_add_norm_sub' (cvL (a n) c (ζ s) w) (cvL a₀ c (ζ s) w)
        linarith
      refine h3.trans ?_
      rw [hwe, norm_mul, Complex.norm_real, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hCσ s hs) (norm_nonneg _))
        (by positivity)
  calc pathLen (a n) γ ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((M₀ + 1) * Cσ * ‖c y - c x‖) := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hvel s hs)
    _ = ENNReal.ofReal ((M₀ + 1) * Cσ * ‖c y - c x‖) := by simp
    _ < ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_lt_ofReal_iff hδ]
        have h1 := hyb'.trans_le (min_le_right _ _)
        rw [lt_div_iff₀ hMp] at h1
        have : (M₀ + 1) * Cσ * ‖c y - c x‖ ≤ ‖c y - c x‖ * M := by
          rw [hM]; nlinarith [norm_nonneg (c y - c x)]
        linarith

/-- **points at small flat distance are close, uniformly in `n`**: a path that leaves a
neighbourhood of `x` crosses an annulus without marked points -/
theorem Conv.far (h : Conv a a₀) (x : S₀) {O : Set S₀} (hO : O ∈ 𝓝 x) :
    ∃ O' ∈ 𝓝 x, ∃ δ > 0, ∀ᶠ n in atTop, ∀ y ∈ O', ∀ y' ∉ O, ENNReal.ofReal δ ≤
      flatDist (a n) y y' := by
  classical
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  have hs : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  have e1 : ∀ᶠ y in 𝓝 x, y ∉ range p₀ \ {x} :=
    ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hh => hh.2 rfl
  obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((c.open_target.eventually_mem (c.map_source hx)).and (hs.eventually (e1.and hO)))
  set z₀ := c x with hz₀
  let K : Set ℂ := closedBall z₀ r \ ball z₀ (r / 2)
  have hK : IsCompact K := IsCompact.diff (isCompact_closedBall _ _) isOpen_ball
  have hKt : K ⊆ c.target := fun z hz => (hb hz.1).1
  have hKp : ∀ z ∈ K, c.symm z ∉ range p₀ := fun z hz hp => by
    refine (hb hz.1).2.1 ⟨hp, fun e => hz.2 ?_⟩
    have : z = z₀ := by rw [← c.right_inv (hKt hz), show c.symm z = x from e]
    rw [this]; exact mem_ball_self (half_pos hr)
  obtain ⟨μ, hμ, hμK⟩ := exists_lower a₀ hc hK hKt hKp
  -- the cut-off function
  let σ := Real.smoothTransition
  let g₀ : ℂ → ℝ := fun z => σ ((‖z - z₀‖ ^ 2 / r ^ 2 - 1 / 4) * (16 / 5))
  have hg₀ : ContDiff ℝ 1 g₀ := Real.smoothTransition.contDiff.comp
    ((((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _ |>.sub contDiff_const).mul
      contDiff_const)
  have hg0 : ∀ z, ‖z - z₀‖ ≤ r / 2 → g₀ z = 0 := fun z hz => by
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h1 : ‖z - z₀‖ ^ 2 ≤ (r / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have h2 : ‖z - z₀‖ ^ 2 / r ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hg1 : ∀ z, 3 / 4 * r ≤ ‖z - z₀‖ → g₀ z = 1 := fun z hz => by
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : (3 / 4 * r) ^ 2 ≤ ‖z - z₀‖ ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
    have h2 : 9 / 16 ≤ ‖z - z₀‖ ^ 2 / r ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn
    ((hg₀.continuous_fderiv one_ne_zero).continuousOn)
  have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ z₀ (mem_closedBall_self hr.le))
  let D : Set S₀ := c.symm '' closedBall z₀ (3 / 4 * r)
  have h34 : closedBall z₀ (3 / 4 * r) ⊆ closedBall z₀ r :=
      closedBall_subset_closedBall (by linarith)
  have hDc : IsClosed D := ((isCompact_closedBall _ _).image_of_continuousOn
    (c.continuousOn_symm.mono fun z hz => (hb (h34 hz)).1)).isClosed
  let V : Set S₀ := c.source ∩ c ⁻¹' ball z₀ r
  have hVo : IsOpen V := c.isOpen_inter_preimage isOpen_ball
  let g : S₀ → ℝ := fun y => if y ∈ V then g₀ (c y) else 1
  have hgV : ∀ y ∈ V, g =ᶠ[𝓝 y] fun y => g₀ (c y) := fun y hy => by
    filter_upwards [hVo.mem_nhds hy] with w hw
    simp only [g, hw, ↓reduceIte]
  have hgD : ∀ y ∉ D, g y = 1 := fun y hy => by
    by_cases hyV : y ∈ V
    · simp only [g, hyV, ↓reduceIte]
      refine hg1 _ (not_lt.1 fun hlt => hy ⟨c y, ?_, c.left_inv hyV.1⟩)
      rw [mem_closedBall, dist_eq_norm]; exact hlt.le
    · simp only [g, hyV, ↓reduceIte]
  have hgD' : ∀ y ∉ V, g =ᶠ[𝓝 y] fun _ => 1 := fun y hy => by
    have hyD : y ∉ D := by
      rintro ⟨z, hz, rfl⟩
      have hzt := (hb (h34 hz)).1
      refine hy ⟨c.map_target hzt, ?_⟩
      rw [mem_preimage, c.right_inv hzt]
      exact (mem_closedBall.1 hz).trans_lt (by linarith)
    filter_upwards [hDc.isOpen_compl.mem_nhds hyD] with w hw using hgD w hw
  have hgs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 g := fun y => by
    by_cases hy : y ∈ V
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hgV y hy)
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := g₀) (f := c) y
        hg₀.contMDiff.contMDiffAt (contMDiffAt_c hc hy.1)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hgD' y hy)
  set C : ℝ := C₀ * (2 / μ) with hC
  refine ⟨V ∩ c ⁻¹' ball z₀ (r / 2), ?_, 1 / (C + 1), by positivity, ?_⟩
  · refine inter_mem (hVo.mem_nhds ⟨hx, mem_ball_self (x := c x) hr⟩) ?_
    exact (c.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ (half_pos hr))
  filter_upwards [h c hc K hKt hK (μ / 2) (half_pos hμ)] with n hn y hy y' hy'
  refine le_iInf₂ fun γ hγ => ?_
  -- the function along the path
  have hG : ContDiff ℝ 1 (fun s => g (γ s)) := contMDiff_iff_contDiff.1 (hgs.comp hγ.smooth)
  have hder : ∀ s, ‖deriv (fun s => g (γ s)) s‖ ≤ C * ‖pathVelocity (a n) γ s‖ := fun s => by
    by_cases hsV : γ s ∈ V
    · obtain ⟨w, hw, hv⟩ := velocity_chart (a n) hc
        (hγ.smooth.mdifferentiable one_ne_zero s) hsV.1
      have h1 : HasDerivAt (fun s => g₀ (c (γ s))) (fderiv ℝ g₀ (c (γ s)) w) s :=
        ((hg₀.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt s hw
      have h2 : (fun s => g (γ s)) =ᶠ[𝓝 s] fun s => g₀ (c (γ s)) :=
        hγ.smooth.continuous.continuousAt.eventually (hgV _ hsV)
      rw [h2.deriv_eq, h1.deriv]
      have hin : c (γ s) ∈ closedBall z₀ r := ball_subset_closedBall hsV.2
      by_cases hsh : c (γ s) ∈ ball z₀ (r / 2)
      · have h3 : g₀ =ᶠ[𝓝 (c (γ s))] fun _ => 0 := by
          filter_upwards [isOpen_ball.mem_nhds hsh] with z hz
          exact hg0 z (by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le)
        rw [h3.fderiv_eq]
        simp only [fderiv_fun_const, zero_apply, norm_zero]
        positivity
      · have hsK : c (γ s) ∈ K := ⟨hin, hsh⟩
        have h4 := hn _ hsK w
        have h5 := hμK _ hsK w
        have h6 : μ / 2 * ‖w‖ ≤ ‖pathVelocity (a n) γ s‖ := by
          rw [hv]
          have := norm_sub_norm_le (cvL a₀ c (c (γ s)) w) (cvL (a n) c (c (γ s)) w)
          rw [norm_sub_rev] at this
          linarith
        have h7 : ‖w‖ ≤ 2 / μ * ‖pathVelocity (a n) γ s‖ := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
        calc _ ≤ C₀ * ‖w‖ := (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hC₀ _ hin) (norm_nonneg _))
          _ ≤ C₀ * (2 / μ * ‖pathVelocity (a n) γ s‖) := mul_le_mul_of_nonneg_left h7 hC0
          _ = _ := by rw [hC]; ring
    · have h2 : (fun s => g (γ s)) =ᶠ[𝓝 s] fun _ => 1 :=
        hγ.smooth.continuous.continuousAt.eventually (hgD' _ hsV)
      rw [h2.deriv_eq]
      simp only [deriv_const, norm_zero]
      positivity
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun s _ => (hG.differentiable one_ne_zero s).hasDerivAt)
    ((hG.continuous_deriv le_rfl).intervalIntegrable _ _)
  have h2 : g (γ 0) = 0 := by
    rw [hγ.left]
    simp only [g, hy.1, ↓reduceIte]
    exact hg0 _ (by rw [← dist_eq_norm]; exact (mem_ball.1 hy.2).le)
  have h3 : g (γ 1) = 1 := by
    rw [hγ.right]
    refine hgD _ ?_
    rintro ⟨z, hz, rfl⟩
    exact hy' (hb (h34 hz)).2.2
  rw [h2, h3, sub_zero] at h1
  have h4 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C + 1) * pathLen (a n) γ := by
    calc (1 : ℝ≥0∞) = ‖∫ s in (0 : ℝ)..1, deriv (fun s => g (γ s)) s‖ₑ := by rw [h1]; simp
      _ ≤ ∫⁻ s in Ioc (0 : ℝ) 1, ‖deriv (fun s => g (γ s)) s‖ₑ := by
          rw [intervalIntegral.integral_of_le zero_le_one]
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (C + 1) * ‖pathVelocity (a n) γ s‖ₑ := by
          refine (lintegral_mono_set Ioc_subset_Icc_self).trans
            (setLIntegral_mono' measurableSet_Icc fun s _ => ?_)
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ((hder s).trans ?_)
          exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have h5 : ENNReal.ofReal (C + 1) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  calc (ENNReal.ofReal (C + 1))⁻¹ = (ENNReal.ofReal (C + 1))⁻¹ * 1 := (mul_one _).symm
    _ ≤ (ENNReal.ofReal (C + 1))⁻¹ * (ENNReal.ofReal (C + 1) * pathLen (a n) γ) :=
        mul_le_mul_right h4 _
    _ = pathLen (a n) γ := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel h5 ENNReal.ofReal_ne_top, one_mul]

end Sec13
end RationalBilliards
