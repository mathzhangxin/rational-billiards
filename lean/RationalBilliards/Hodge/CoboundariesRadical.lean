/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.AreasOfStructures
import RationalBilliards.MarkedCover.Identifications
import RationalBilliards.Sec13_MarkedPoints.ClosedFormsCovers

/-!
# The coboundaries lie in the radical of the area form

Paper, tex 774–782: the kernel `K` of `H¹(S, Σ; ℝ) → H¹(S; ℝ)` is the radical of the area form
on
relative classes.  Here the half that is used is proved from the class of strata: a coboundary `k`
satisfies `Ω(k, u) = 0` for every `u`, when `Ω` is the area form in a period chart.

The proof does not use Stokes' theorem.  Near the zero `p i` there is a function `G` that is `1`
near
`p i`, supported in the disk of flat radius `ρ` about it, with `|dG| ≤ C / ρ` in the flat metric
(`exists_bump`).  For `s = ± ρ / (2 C)` the surface `a + s dG` has the periods of `a` plus `s k`, so
its area is that of `a` plus `s Ω(k, y)`; and it differs from `a` only in the disk, where the area
is
at most a constant times `ρ²`.  So `|Ω(k, y)| ≤ C' ρ` for every small `ρ`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

section Bump

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- a smooth function on the plane, `1` near `0` and `0` off the disk of radius `1 / 2` -/
lemma exists_plane_bump : ∃ (Φ : ℂ → ℂ) (M : ℝ), ContDiff ℝ 1 Φ ∧ 0 < M ∧
    (∀ᶠ z in 𝓝 0, Φ z = 1) ∧ (∀ z, 1 / 2 < ‖z‖ → Φ z = 0) ∧ ∀ z, ‖fderiv ℝ Φ z‖ ≤ M := by
  let Ψ : ContDiffBump (0 : ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let Φ : ℂ → ℂ := fun z => ((Ψ z : ℝ) : ℂ)
  have h1 : ContDiff ℝ 1 Φ := Complex.ofRealCLM.contDiff.comp Ψ.contDiff
  have h2 : HasCompactSupport Φ := Ψ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) rfl
  obtain ⟨M, hM⟩ := (h2.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (h1.continuous_fderiv one_ne_zero)
  refine ⟨Φ, max M 1, h1, by positivity, ?_, fun z hz => ?_, fun z =>
      (hM z).trans (le_max_left _ _)⟩
  · filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 4 by norm_num)] with z hz
    have : Ψ z = 1 := Ψ.one_of_mem_closedBall (ball_subset_closedBall hz)
    simp only [Φ, this, Complex.ofReal_one]
  · have : Ψ z = 0 := Ψ.zero_of_le_dist (by rw [dist_zero_right]; exact hz.le)
    simp only [Φ, this, Complex.ofReal_zero]

/-- **functions with small support near a zero** -/
theorem exists_bump (a : TranslationStructure S₀ p₀ κ) (hinj : Function.Injective p₀) (i : Fin m) :
    ∃ C > 0, ∃ᶠ ρ : ℝ in 𝓝[>] 0, ∃ G : S₀ → ℂ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G ∧ dm G ∈ VF p₀ ∧
      (∀ j, G (p₀ j) = ((Pi.single i 1 : Fin m → ℝ) j : ℂ)) ∧
      (∀ x v, ‖dm G x v‖ ≤ C / ρ * ‖cv a x v‖) ∧ ∃ V : Set S₀, MeasurableSet[borel S₀] V ∧
        (∀ x ∉ V, dm G x = 0) ∧ energyMeas a a.ω V ≤ ENNReal.ofReal (C * ρ ^ 2) := by
  classical
  obtain ⟨Φ, M, hΦ, hM, hΦ1, hΦ0, hΦM⟩ := exists_plane_bump
  obtain ⟨𝓛, h𝓛⟩ := exists_natural a
  set c := 𝓛.c (p₀ i) with hc
  set k := 𝓛.k (p₀ i) with hk
  set δ := 𝓛.δ (p₀ i) with hδ
  have hcm := (h𝓛.2 (p₀ i)).1
  have hci : p₀ i ∈ c.source := 𝓛.mem _
  have hc0 : c (p₀ i) = 0 := 𝓛.c_self _
  set N : Set S₀ := c.source ∩ c ⁻¹' ball 0 δ with hN
  have hNo : IsOpen N := c.isOpen_inter_preimage isOpen_ball
  have hiN : p₀ i ∈ N := ⟨hci, by rw [mem_preimage, hc0]; exact mem_ball_self (𝓛.δ_pos _)⟩
  have hNp : ∀ j, p₀ j ∈ N → j = i := fun j hj => by
    by_contra hne
    have h1 : c (p₀ j) ≠ 0 := fun h => hne (hinj (c.injOn hj.1 hci (h.trans hc0.symm)))
    refine 𝓛.notMem (p₀ i) (c (p₀ j)) hj.2 h1 ?_
    rw [← hc, c.left_inv hj.1]; exact mem_range_self j
  -- the primitive
  have hF : ∀ y ∈ N, HD (fun y => c y ^ (k + 1)) (cv a y) y := fun y hy =>
    hd_natural h𝓛 (p₀ i) hy.1 hy.2
  have hFc : ∀ y ∈ N, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun y => c y ^ (k + 1)) y := fun y hy =>
    ((contDiff_id.pow (k + 1)).contMDiff.contMDiffAt (x := c y)).comp y (contMDiffAt_nat a hcm hy.1)
  refine ⟨max M ((k + 1) ^ 2 * Real.pi), by positivity, ?_⟩
  -- the radii `r ^ (k + 1)`
  have ht : Tendsto (fun r : ℝ => r ^ (k + 1)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun r : ℝ => r ^ (k + 1)) (𝓝 0) (𝓝 (0 ^ (k + 1))) :=
        (continuous_pow (k + 1)).tendsto 0
      rw [zero_pow (Nat.succ_ne_zero k)] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr using mem_Ioi.2 (pow_pos (mem_Ioi.1 hr) _)
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT (𝓛.δ_pos (p₀ i))] with r hr
  set ρ := r ^ (k + 1) with hρ
  have hρ0 : 0 < ρ := pow_pos hr.1 _
  let G : S₀ → ℂ := fun y => if y ∈ N then Φ (((ρ⁻¹ : ℝ) : ℂ) * c y ^ (k + 1)) else 0
  -- the compact disk
  set K' : Set S₀ := c.symm '' closedBall 0 r with hK'
  have hsub : closedBall (0 : ℂ) r ⊆ ball 0 δ := closedBall_subset_ball hr.2
  have hK'c : IsClosed K' := ((isCompact_closedBall (0 : ℂ) r).image_of_continuousOn
    (c.continuousOn_symm.mono (hsub.trans (𝓛.ball_sub _)))).isClosed
  have hK'N : K' ⊆ N := by
    rintro _ ⟨w, hw, rfl⟩
    have h1 := 𝓛.ball_sub _ (hsub hw)
    exact ⟨c.map_target h1, by rw [mem_preimage, c.right_inv h1]; exact hsub hw⟩
  have hbig : ∀ y ∈ N, r ≤ ‖c y‖ → 1 / 2 < ‖((ρ⁻¹ : ℝ) : ℂ) * c y ^ (k + 1)‖ := fun y _ hy => by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hρ0.le)]
    have h1 : ρ ≤ ‖c y‖ ^ (k + 1) := pow_le_pow_left₀ hr.1.le hy _
    have h2 : 1 ≤ ρ⁻¹ * ‖c y‖ ^ (k + 1) := by
      rw [inv_mul_eq_div, le_div_iff₀ hρ0, one_mul]; exact h1
    linarith
  have hout : ∀ y ∉ K', G =ᶠ[𝓝 y] fun _ => 0 := fun y hy => by
    filter_upwards [hK'c.isOpen_compl.mem_nhds hy] with z hz
    by_cases hzN : z ∈ N
    · have h1 : r ≤ ‖c z‖ := by
        by_contra hlt
        exact hz ⟨c z, mem_closedBall_zero_iff.2 (not_le.1 hlt).le, c.left_inv hzN.1⟩
      simp only [G, ite_eq_left hzN]
      exact hΦ0 _ (hbig z hzN h1)
    · simp only [G, ite_eq_right hzN]
  have hin : ∀ y ∈ N, G =ᶠ[𝓝 y] fun y => Φ (((ρ⁻¹ : ℝ) : ℂ) * c y ^ (k + 1)) := fun y hy => by
    filter_upwards [hNo.mem_nhds hy] with z hz
    simp only [G, ite_eq_left hz]
  have hGc : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G := fun y => by
    by_cases hy : y ∈ N
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hin y hy)
      have h1 : ContDiff ℝ 1 fun z : ℂ => Φ (((ρ⁻¹ : ℝ) : ℂ) * z) :=
        hΦ.comp (contDiff_const.mul contDiff_id)
      exact ContMDiffAt.comp (g := fun z : ℂ => Φ (((ρ⁻¹ : ℝ) : ℂ) * z))
        (f := fun y => c y ^ (k + 1)) y h1.contMDiff.contMDiffAt (hFc y hy)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hout y fun h => hy (hK'N h))
  have hdG : ∀ y ∈ N, dm G y = (fderiv ℝ Φ (((ρ⁻¹ : ℝ) : ℂ) * c y ^ (k + 1))).comp
      (((ρ⁻¹ : ℝ) : ℂ) • cv a y) := fun y hy => by
    refine HD.dm_eq (HD.congr ?_ (hin y hy))
    exact ((hF y hy).const_smul _).outer
      ((hΦ.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
  have hd0 : ∀ {y : S₀} {t : ℂ}, G =ᶠ[𝓝 y] (fun _ => t) → dm G y = 0 := fun {y t} h =>
    ((HD.const t y).congr h).dm_eq
  -- constant near the marked points
  have hconst : ∀ j, G =ᶠ[𝓝 (p₀ j)] fun _ => ((Pi.single i 1 : Fin m → ℝ) j : ℂ) := fun j => by
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same, Complex.ofReal_one]
      have h1 : Tendsto (fun y => ((ρ⁻¹ : ℝ) : ℂ) * c y ^ (k + 1)) (𝓝 (p₀ j)) (𝓝 0) := by
        have h2 : ContinuousAt (fun y => ((ρ⁻¹ : ℝ) : ℂ) * c y ^ (k + 1)) (p₀ j) :=
          continuousAt_const.mul ((c.continuousAt hci).pow _)
        have h3 := h2.tendsto
        simp only [hc0, zero_pow (Nat.succ_ne_zero k), mul_zero] at h3
        exact h3
      filter_upwards [hin _ hiN, h1.eventually hΦ1] with y h2 h3
      rw [h2, h3]
    · rw [Pi.single_eq_of_ne hj, Complex.ofReal_zero]
      exact hout _ fun h => hj (hNp j (hK'N h))
  refine ⟨G, hGc, ⟨isCl_dm hGc, fun j => ?_⟩, fun j => (hconst j).self_of_nhds, fun x v => ?_,
    c.symm '' ball 0 r, ?_, fun x hx => ?_, ?_⟩
  · filter_upwards [(hconst j).eventually_nhds] with y hy using hd0 hy
  · by_cases hx : x ∈ N
    · rw [hdG x hx]
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ Φ (((ρ⁻¹ : ℝ) : ℂ) * c x ^ (k + 1)))
        ((((ρ⁻¹ : ℝ) : ℂ) • cv a x) v)).trans ?_
      have h1 : ‖(((ρ⁻¹ : ℝ) : ℂ) • cv a x) v‖ = ρ⁻¹ * ‖cv a x v‖ := by
        show ‖((ρ⁻¹ : ℝ) : ℂ) * cv a x v‖ = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hρ0.le)]
      rw [h1, div_eq_mul_inv, mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hΦM _).trans (le_max_left _ _)) (by positivity)
    · rw [hd0 (hout x fun h => hx (hK'N h))]
      show ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; positivity
  · let _ : MeasurableSpace S₀ := borel S₀
    have _ : BorelSpace S₀ := ⟨rfl⟩
    exact (c.symm.isOpen_image_of_subset_source isOpen_ball
      ((ball_subset_closedBall.trans hsub).trans (𝓛.ball_sub _))).measurableSet
  · by_cases hxN : x ∈ N
    · have h1 : r ≤ ‖c x‖ := by
        by_contra hlt
        exact hx ⟨c x, mem_ball_zero_iff.2 (not_le.1 hlt), c.left_inv hxN.1⟩
      have h2 : fderiv ℝ Φ (((ρ⁻¹ : ℝ) : ℂ) * c x ^ (k + 1)) = 0 := by
        have h3 : Φ =ᶠ[𝓝 (((ρ⁻¹ : ℝ) : ℂ) * c x ^ (k + 1))] fun _ => 0 := by
          have h4 : IsOpen {z : ℂ | 1 / 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
          filter_upwards [h4.mem_nhds (hbig x hxN h1)] with z hz using hΦ0 z hz
        rw [h3.fderiv_eq]; exact fderiv_const_apply _
      rw [hdG x hxN, h2, ContinuousLinearMap.zero_comp]
    · exact hd0 (hout x fun h => hxN (hK'N h))
  · refine (meas_disk h𝓛 (p₀ i) hr.1.le hr.2.le).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hk]
    calc (((k : ℝ) + 1) * r ^ k) ^ 2 * (Real.pi * r ^ 2)
        = ((k + 1) ^ 2 * Real.pi) * ρ ^ 2 := by rw [hρ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

end Bump

section Chart

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- the area of a change of the surface that is supported in a small set -/
lemma area_change {a b : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {ξ : FF 𝔐.S₀} (hs : Small a ξ)
    (hb : cv b = cv a + ξ) {V : Set 𝔐.S₀} (hV : MeasurableSet[borel 𝔐.S₀] V)
    (h0 : ∀ x ∉ V, ξ x = 0) : flatArea b ≤ flatArea a + 4 * energyMeas a a.ω V := by
  have h1 : energyMeas b b.ω V ≤ ENNReal.ofReal (2 ^ 2) * energyMeas a a.ω V :=
    meas_le (by norm_num) hV fun x _ v => by
      rw [hb]
      refine (norm_add_le (cv a x v) (ξ x v)).trans ?_
      linarith [hs x v, norm_nonneg (cv a x v)]
  have h2 : energyMeas b b.ω Vᶜ ≤ ENNReal.ofReal (1 ^ 2) * energyMeas a a.ω Vᶜ :=
    meas_le (by norm_num) (@MeasurableSet.compl _ _ (borel 𝔐.S₀) hV) fun x hx v => by
      rw [hb, one_mul]
      refine le_of_eq ?_
      show ‖cv a x v + ξ x v‖ = _
      rw [h0 x hx, show (0 : ℂ →L[ℝ] ℂ) v = 0 from rfl, add_zero]
  rw [one_pow, ENNReal.ofReal_one, one_mul] at h2
  have h4 : ENNReal.ofReal (2 ^ 2) = 4 := by norm_num
  rw [h4] at h1
  calc flatArea b = energyMeas b b.ω (V ∪ Vᶜ) := by rw [union_compl_self]; rfl
    _ ≤ energyMeas b b.ω V + energyMeas b b.ω Vᶜ := measure_union_le _ _
    _ ≤ 4 * energyMeas a a.ω V + energyMeas a a.ω Vᶜ := add_le_add h1 h2
    _ ≤ 4 * energyMeas a a.ω V + energyMeas a a.ω univ :=
        add_le_add le_rfl (measure_mono (subset_univ _))
    _ = _ := add_comm _ _

/-- **the coboundary of a zero is orthogonal to the imaginary parts of the periods of the point** -/
theorem om_zero {y : X} (C : PCh 𝔐 y)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2) (i : Fin m) :
    Ω (kpV C (Pi.single i 1)) (C.e y).2 = 0 := by
  obtain ⟨K, hK, hfr⟩ := exists_bump (C.β y) 𝔐.spec.1 i
  obtain ⟨ε, hε, hrep⟩ := rep C
  set k := kpV C (Pi.single i 1) with hk
  set k' : Fin (abelianPeriodDim g m) → ℂ := fun l => (k l : ℂ) with hk'
  set w := Ω k (C.e y).2 with hw
  -- the points with the periods `E + s k`
  have hZ : Tendsto (fun s : ℝ => s • k') (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ => s • k' := by fun_prop
    have h2 := h1.tendsto 0
    rwa [zero_smul] at h2
  have hZy : Tendsto C.Z (𝓝 0) (𝓝 y) := by
    have := C.Z_near.self_of_nhds.1.tendsto
    rwa [C.Z_zero] at this
  have hAs : ∀ᶠ s : ℝ in 𝓝 0, A (C.Z (s • k')) = A y + s * w := by
    filter_upwards [hZ.eventually C.Z_near, (hZy.comp hZ).eventually hA] with s h1 h2
    have h3 : C.e (C.Z (s • k')) = ((C.e y).1 + s • k, (C.e y).2) := by
      refine (pcH _).injective ?_
      refine h1.2.2.trans ?_
      funext l
      simp [PCh.E, pcH, hk']
      ring
    have h4 : A (C.Z (s • k')) = Ω (C.e (C.Z (s • k'))).1 (C.e (C.Z (s • k'))).2 := h2
    rw [h4, h3, hA.self_of_nhds]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, ‖s • k'‖ < ε := by
    filter_upwards [hZ.eventually (ball_mem_nhds _ hε)] with s hs using mem_ball_zero_iff.1 hs
  -- one deformation
  have key : ∃ᶠ ρ : ℝ in 𝓝[>] 0, |w| ≤ 8 * K ^ 2 * ρ := by
    have hsm : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ ∧ ∀ σ : ℝ, |σ| = 1 →
        A (C.Z ((σ * (ρ / (2 * K))) • k')) = A y + σ * (ρ / (2 * K)) * w ∧
          ‖(σ * (ρ / (2 * K))) • k'‖ < ε := by
      obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff_ball.1 (hAs.and hsmall)
      filter_upwards [Ioo_mem_nhdsGT (show 0 < r * (2 * K) by positivity)] with ρ hρ
      refine ⟨hρ.1, fun σ hσ => hr' _ ?_⟩
      rw [mem_ball_zero_iff, norm_mul, Real.norm_eq_abs σ, hσ, one_mul,
        Real.norm_of_nonneg (div_nonneg hρ.1.le (by positivity)), div_lt_iff₀ (by positivity)]
      exact hρ.2
    refine (hfr.and_eventually hsm).mono ?_
    rintro ρ ⟨⟨G, hG, hv, hGp, hb, V, hV, hV0, hVa⟩, hρ, hσ⟩
    have h1 : ∀ σ : ℝ, |σ| = 1 → σ * (ρ / (2 * K)) * w ≤ 4 * (K * ρ ^ 2) := fun σ h => by
      obtain ⟨h2, h3⟩ := hσ σ h
      set s := σ * (ρ / (2 * K)) with hs
      have hsn : ‖(s : ℂ)‖ = ρ / (2 * K) := by
        rw [Complex.norm_real, hs, norm_mul, Real.norm_eq_abs σ, h, one_mul,
          Real.norm_of_nonneg (by positivity)]
      have h4 : Small (C.β y) ((s : ℂ) • dm G) := fun x v => by
        show ‖(s : ℂ) * dm G x v‖ ≤ _
        rw [norm_mul, hsn]
        refine (mul_le_mul_of_nonneg_left (hb x v) (by positivity)).trans (le_of_eq ?_)
        field_simp
      have h5 : (s : ℂ) • dm G ∈ VF 𝔐.p₀ := Submodule.smul_mem _ _ hv
      obtain ⟨b, hbb⟩ := exists_add 𝔐.spec.1 (C.β y) h5 h4
      have h6 : C.pr ((s : ℂ) • dm G) = s • k' := by
        funext l
        show fP ((s : ℂ) • dm G) (C.γ l) = _
        rw [fP_smul, fP_dm_γ hG hGp, Pi.smul_apply, Complex.real_smul]
      have h7 := hrep _ h5 h4 (by rw [h6]; exact h3) b hbb
      rw [h6] at h7
      have h8 := area_change h4 hbb hV fun x hx => by
        show (s : ℂ) • dm G x = 0
        rw [hV0 x hx]; exact csmul_zero _
      rw [flatArea_markedDiffeo h7, 𝔐.spec.2.2.2.2.2.2, h2,
        ← flatArea_markedDiffeo (C.eqv y C.mem), 𝔐.spec.2.2.2.2.2.2] at h8
      have hA0 : 0 < A y := hS.periodManifold.isQuadraticConeScaling.area_pos y
      have h9 := h8.trans (add_le_add le_rfl (mul_le_mul_right hVa 4))
      have h10 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [h10, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hA0.le (by positivity),
        ENNReal.ofReal_le_ofReal_iff (by positivity)] at h9
      linarith
    have h2 := h1 1 (by simp)
    have h3 := h1 (-1) (by simp)
    have h4 : ρ / (2 * K) * |w| ≤ 4 * (K * ρ ^ 2) := by
      rcases abs_cases w with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
    have h5 : ρ * |w| ≤ ρ * (8 * K ^ 2 * ρ) := by
      have h6 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * K by positivity)
      calc ρ * |w| = 2 * K * (ρ / (2 * K) * |w|) := by field_simp
        _ ≤ 2 * K * (4 * (K * ρ ^ 2)) := h6
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 hρ
  have h1 : |w| ≤ 0 := by
    by_contra hlt
    rw [not_le] at hlt
    have h2 : Tendsto (fun ρ : ℝ => 8 * K ^ 2 * ρ) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun ρ : ℝ => 8 * K ^ 2 * ρ := by fun_prop
      have h3 := this.tendsto 0
      rw [mul_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    obtain ⟨ρ, h3, h4⟩ := (key.and_eventually (h2.eventually (gt_mem_nhds hlt))).exists
    exact absurd h4 (not_lt.2 h3)
  exact abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))

/-- **the coboundaries lie in the radical of the area form** (tex 774–782) -/
theorem rad' {x : X} (C : PCh 𝔐 x)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 x, A z = Ω (C.e z).1 (C.e z).2) (f : Fin m → ℝ) : Ω (kpV C f) = 0 := by
  have h1 : ∀ i, Ω (kpV C (Pi.single i 1)) = 0 := fun i => by
    have h2 : ∀ᶠ y in 𝓝 x, Ω (kpV C (Pi.single i 1)) (C.e y).2 = 0 := by
      filter_upwards [hA.eventually_nhds, C.isOpen.mem_nhds C.mem] with y h3 h4
      exact om_zero (cen C h4) h3 i
    have h3 : ∀ᶠ w in 𝓝 (C.e x), Ω (kpV C (Pi.single i 1)) w.2 = 0 := by
      rw [← C.e.map_nhds_eq (C.sub C.mem), eventually_map]; exact h2
    refine LinearMap.ext fun u => ?_
    have h4 : Tendsto (fun t : ℝ => ((C.e x).1, (C.e x).2 + t • u)) (𝓝 0) (𝓝 (C.e x)) := by
      have h5 : Continuous fun t : ℝ => ((C.e x).1, (C.e x).2 + t • u) := by fun_prop
      have h6 := h5.tendsto 0
      simpa only [zero_smul, add_zero] using h6
    obtain ⟨t, ht, ht0⟩ := (((h4.eventually h3).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ))).exists
    have h7 := h3.self_of_nhds
    rw [map_add, h7, zero_add, map_smul, smul_eq_mul] at ht
    exact (mul_eq_zero.1 ht).resolve_left ht0
  have h2 : Ω ∘ₗ kpV C = 0 := LinearMap.pi_ext' fun i => LinearMap.ext_ring (h1 i)
  exact LinearMap.congr_fun h2 f

end Chart

end Sat19Com
end RationalBilliards
