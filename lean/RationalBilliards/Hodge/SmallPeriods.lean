/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.FormsAgreeNearZero
import RationalBilliards.Hodge.DirichletPrinciple

/-!
# Small energy gives small periods

Paper, tex 812, 1647–1649 (continuous dependence of the harmonic representatives).

* `exact_of_per`: a real closed form whose periods are those of a function on the zeros is `dG`;
* `per_small`: the periods of a real closed form with small energy are small, when near each zero
  the form is the real part of a holomorphic form in a fixed disk.  The absolute part is a pairing
  with fixed forms; the relative part is `zero_osc`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix ComplexConjugate

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- **a real closed form with the periods of a function on the zeros is exact** -/
theorem exact_of_per {y : X} (C : PCh 𝔐 y) {ζ : FF 𝔐.S₀} (hζ : IsCl ζ)
    (rζ : ∀ x v, (ζ x v).im = 0) {f : Fin m → ℝ}
    (h : ∀ k, (fP ζ (C.γ k)).re = kpV C f k) : ∃ G : 𝔐.S₀ → ℂ,
      ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G ∧ (∀ x, (G x).im = 0) ∧ (∀ i, G (𝔐.p₀ i) = f i) ∧
        ζ = dm G := by
  have := nonempty_fin (hS := hS)
  obtain ⟨ξ, hξ, rξ, G₁, hG₁, r₁, h₁, hu⟩ := split_real 𝔐.spec.1 hζ rζ
  obtain ⟨G₂, hG₂, h₂, hv⟩ := exists_const 𝔐.spec.1 fun i => (f i : ℂ)
  have hζ' : ξ + (-1 : ℂ) • dm G₂ ∈ VF 𝔐.p₀ :=
    Submodule.add_mem _ hξ (Submodule.smul_mem _ _ hv)
  obtain ⟨F, hF, hFd, hF0⟩ := exists_primitive_of_arcs hζ' fun i j δ' hδ => dep C hζ' (fun k => by
    have hc := (C.adm k).1
    have e1 : fP ζ (C.γ k) = fP ξ (C.γ k) := by
      rw [hu, fP_add hξ.1 (isCl_dm hG₁) hc, fP_dm hG₁ hc, (en_spec C k).1, (en_spec C k).2, h₁, h₁]
      simp
    rw [fP_add hξ.1 (hv.1.smul _) hc, fP_smul, fP_dm_γ hG₂ h₂, ← e1, fP_real rζ, h k]
    ring) hδ.adm
  let H : 𝔐.S₀ → ℂ := fun x => F x + (G₂ x + G₁ x)
  have hadd : ContDiff ℝ 1 fun p : ℂ × ℂ × ℂ => p.1 + (p.2.1 + p.2.2) := by fun_prop
  have hH : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 H :=
    hadd.comp_contMDiff (hF.prodMk_space (hG₂.prodMk_space hG₁))
  have hHd : dm H = ζ := funext fun x => by
    have h1 := (hFd x).add ((HD.of_contMDiffAt (hG₂ x)).add (HD.of_contMDiffAt (hG₁ x)))
    refine h1.dm_eq.trans ?_
    rw [hu]
    refine ContinuousLinearMap.ext fun v => ?_
    show ξ x v + (-1) * dm G₂ x v + (dm G₂ x v + dm G₁ x v) = ξ x v + dm G₁ x v
    ring
  refine ⟨fun x => (((H x).re : ℝ) : ℂ), (reG hH).1, fun x => Complex.ofReal_im _, fun i => ?_, ?_⟩
  · simp only [H, hF0, h₁, h₂, zero_add, add_zero, Complex.ofReal_re]
  · rw [(reG hH).2, hHd]
    funext x
    exact ContinuousLinearMap.ext fun v => Complex.ext rfl (rζ x v)

lemma aff_id {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
    [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {p₀ : Fin m → S₀}
    (a : TranslationStructure S₀ p₀ κ) : IsAffineHomeo a a 1 (Homeomorph.refl S₀) :=
  IsAffineHomeo.refl a

/-- a linear map has a generalized inverse -/
lemma exists_geninv {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (L : V →ₗ[ℝ] W) : ∃ g : W →ₗ[ℝ] V, ∀ s, L (g (L s)) = L s := by
  obtain ⟨g₀, hg₀⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  obtain ⟨g, hg⟩ := g₀.exists_extend
  refine ⟨g, fun s => ?_⟩
  have h1 : g (L s) = g₀ (L.rangeRestrict s) := LinearMap.congr_fun hg (L.rangeRestrict s)
  rw [h1]
  exact congrArg Subtype.val (LinearMap.congr_fun hg₀ (L.rangeRestrict s))

/-- the two norms -/
lemma memLp_of_lint {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {f : Y → ℂ}
    (hf : AEStronglyMeasurable f ν) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ∂ν ≠ ⊤) : MemLp f 2 ν := by
  refine (memLp_two_iff_integrable_sq_norm hf).2 ⟨(hf.norm.pow 2), ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) h.lt_top
  rw [Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h2 : ∀ a b : ℝ≥0∞, a ≤ b → (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b h => by
    obtain ⟨c, rfl⟩ := exists_add_of_le h
    calc (a + (a + c)) ^ 2 = 4 * a ^ 2 + 4 * (a * c) + c ^ 2 := by ring
      _ ≤ 4 * a ^ 2 + 4 * (a * c) + c ^ 2 + c ^ 2 := le_self_add
      _ = _ := by ring
  rcases le_total a b with h | h
  · exact h2 a b h
  · rw [add_comm a b, add_comm (2 * a ^ 2)]; exact h2 b a h

/-- **small energy gives small periods** -/
theorem per_small {y : X} (C : PCh 𝔐 y) {a : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ}
    (hf : IsAffineHomeo (C.β y) a 1 (Homeomorph.refl 𝔐.S₀)) {θ : Fin (abelianPeriodDim g m) →
        FF 𝔐.S₀} (hθ : Dual C θ)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2)
    (hrad : ∀ v, (∀ u, Ω u v = 0) → ∃ f, kpV C f = v) {ν : Measure (Cx a)}
    (hν : IsEnergy (om a) ν) {R : Fin m → ℝ} (hR : ∀ i, 0 < R i)
    (hRt : ∀ i, ball (chartAt ℂ (toC a (𝔐.p₀ i)) (toC a (𝔐.p₀ i))) (R i) ⊆
      (chartAt ℂ (toC a (𝔐.p₀ i))).target)
    (hθ0 : ∀ i, ∀ u ∈ ball (chartAt ℂ (toC a (𝔐.p₀ i)) (toC a (𝔐.p₀ i))) (R i),
      ∀ k, θ k (Zs a (chartAt ℂ (toC a (𝔐.p₀ i))) u) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ≥0∞, δ ≠ 0 ∧ ∀ ζ : FF 𝔐.S₀, IsCl ζ → (∀ x v, (ζ x v).im = 0) →
      (∀ i, ∃ k : ℂ → ℂ, DifferentiableOn ℂ k
          (ball (chartAt ℂ (toC a (𝔐.p₀ i)) (toC a (𝔐.p₀ i))) (R i)) ∧
        ∀ u ∈ ball (chartAt ℂ (toC a (𝔐.p₀ i)) (toC a (𝔐.p₀ i))) (R i), ∀ v,
          (ζ (Zs a (chartAt ℂ (toC a (𝔐.p₀ i))) u) v).re =
            (k u * dm (Z a (chartAt ℂ (toC a (𝔐.p₀ i))))
              (Zs a (chartAt ℂ (toC a (𝔐.p₀ i))) u) v).re) →
      ∀ q, IsQ a ζ q → ∫⁻ x : Cx a, ‖q x‖ₑ ^ 2 ∂ν ≤ δ →
        ∀ k, |(fP ζ (C.γ k)).re| ≤ ε := by
  have hfin := finite_energy hν
  -- the functions of the dual forms
  choose qθ hqθ using fun k => exists_q a (hθ.real k)
  choose Kk hKk bKk using fun k => (hqθ k).bounded (hθ.mem k)
  set Kθ : ℝ := ∑ k, Kk k with hKθ
  have hKθ0 : 0 ≤ Kθ := Finset.sum_nonneg fun k _ => hKk k
  have hKle : ∀ k, Kk k ≤ Kθ := fun k =>
    Finset.single_le_sum (fun k _ => hKk k) (Finset.mem_univ k)
  -- the values at the zeros
  have hz := fun ij : Fin m × Fin m => zero_osc hν (toC a (𝔐.p₀ ij.1)) (toC a (𝔐.p₀ ij.2))
    (half_pos (hR ij.1)) (half_pos (hR ij.2))
    ((ball_subset_ball (half_le_self (hR _).le)).trans (hRt ij.1))
    ((ball_subset_ball (half_le_self (hR _).le)).trans (hRt ij.2))
    (ε := ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.2 (half_pos hε)).ne'
  choose δz hδz hδz' using hz
  set δ₀ : ℝ≥0∞ := min 1 (Finset.univ.inf δz) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min one_pos ((Finset.lt_inf_iff ENNReal.zero_lt_top).2 fun ij _ =>
    pos_iff_ne_zero.2 (hδz ij))
  -- the absolute part
  let Λ : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) :=
    LinearMap.pi fun k => Ω (Pi.single k 1)
  obtain ⟨L, hL⟩ := exists_geninv Λ
  set Lc := LinearMap.toContinuousLinearMap L with hLc
  obtain ⟨η, hη0, hηε, hη⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ ε / 2 ∧
      2 * ENNReal.ofReal ((η * Kθ) ^ 2) * ν univ ≤ δ₀ / 2 := by
    have h1 : Tendsto (fun η : ℝ => 2 * ENNReal.ofReal ((η * Kθ) ^ 2) * ν univ) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun η : ℝ => (η * Kθ) ^ 2 := by fun_prop
      have h3 := ENNReal.Tendsto.mul_const (b := ν univ) (ENNReal.Tendsto.const_mul (a := 2)
        (ENNReal.tendsto_ofReal (h2.tendsto 0)) (Or.inr (by simp))) (Or.inr (measure_ne_top ν univ))
      simpa using h3
    obtain ⟨η, h2, h3⟩ := (((h1.eventually (ge_mem_nhds (ENNReal.half_pos hδ₀0.ne'))).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))).and (Ioc_mem_nhdsGT (half_pos hε))).exists
    exact ⟨η, h3.1, h3.2, h2⟩
  have hLp : 0 < ‖Lc‖ + 1 := by positivity
  obtain ⟨s, δ₁, hs, hs', hδ₁, hsδ⟩ := exists_eps (C := ENNReal.ofReal Kθ) (V := ν univ)
    ENNReal.ofReal_ne_top (measure_ne_top ν univ)
    (ε := ENNReal.ofReal (η / (‖Lc‖ + 1))) (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine ⟨min δ₁ (δ₀ / 4), ?_, fun ζ hζ rζ hnear q hq hen => ?_⟩
  · exact (lt_min (pos_iff_ne_zero.2 hδ₁) (ENNReal.div_pos hδ₀0.ne' (by simp))).ne'
  have hen1 := hen.trans (min_le_left _ _)
  have hen2 := hen.trans (min_le_right _ _)
  have hqm : AEStronglyMeasurable (fun x : Cx a => q x) ν := meas_off hν (hq.continuousOn hζ rζ)
  have hδ₀t : δ₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have lq : MemLp (fun x : Cx a => q x) 2 ν := memLp_of_lint hqm
    (ne_top_of_le_ne_top (ENNReal.div_ne_top hδ₀t four_ne_zero) hen2)
  set w : Fin (abelianPeriodDim g m) → ℝ := fun k => (fP ζ (C.γ k)).re with hw
  -- the pairings are small
  have hΛ : ∀ k, |Λ w k| ≤ η / (‖Lc‖ + 1) := fun k => by
    have h1 := pair_cl C hf hA hν hζ rζ hq lq (hθ.mem k) (hθ.real k) (hqθ k)
    have h2 : (fun j => (fP (θ k) fun t => (Homeomorph.refl 𝔐.S₀) (C.γ j t)).re) =
        Pi.single k 1 := funext fun j => by
      show (fP (θ k) (C.γ j)).re = _
      rw [hθ.dual, Pi.single_apply]
      by_cases h : k = j
      · rw [ite_eq_left h, ite_eq_left h.symm]; simp
      · rw [ite_eq_right h, ite_eq_right fun e => h e.symm]; simp
    rw [h2] at h1
    have h3 : Λ w k = ∫ x : Cx a, (qθ k x * conj (q x)).im ∂ν := h1.symm
    have h4 : ‖Λ w k‖ₑ ≤ ENNReal.ofReal (η / (‖Lc‖ + 1)) := by
      rw [h3]
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_trans ?_ hsδ)
      have h5 : ∫⁻ x : Cx a, ‖(qθ k x * conj (q x)).im‖ₑ ∂ν ≤
          ∫⁻ x : Cx a, ENNReal.ofReal Kθ * (s * ‖q x‖ₑ ^ 2 + s⁻¹) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [Sat17.ae_notMem hν (finite_range 𝔐.p₀)] with x hx
        have h6 : ‖(qθ k x * conj (q x)).im‖ₑ ≤ ENNReal.ofReal Kθ * ‖q x‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hKθ0]
          refine ENNReal.ofReal_le_ofReal ((Complex.abs_im_le_norm _).trans ?_)
          rw [norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_right ((bKk k x hx).trans (hKle k)) (norm_nonneg _)
        exact h6.trans (mul_le_mul_right (le_sq_add _ hs hs') _)
      refine h5.trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
        lintegral_const_mul' _ _ hs', lintegral_const]
      gcongr
    rw [← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    exact h4
  -- the linear part and the coboundary
  set w' := L (Λ w) with hw'
  have hw'η : ‖w'‖ ≤ η := by
    have h1 : ‖w'‖ ≤ ‖Lc‖ * ‖Λ w‖ := Lc.le_opNorm _
    have h2 : ‖Λ w‖ ≤ η / (‖Lc‖ + 1) := (pi_norm_le_iff_of_nonneg (by positivity)).2 hΛ
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans ?_)
    rw [mul_div_assoc', div_le_iff₀ hLp]
    nlinarith [norm_nonneg Lc]
  obtain ⟨f, hf'⟩ := hrad (w - w') fun u => by
    have h1 : Λ (w - w') = 0 := by rw [map_sub, hw', hL, sub_self]
    have h2 : u = ∑ k, u k • (Pi.single k 1 : Fin (abelianPeriodDim g m) → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [h2, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    have h3 : Ω (Pi.single k 1) (w - w') = 0 := congrFun h1 k
    rw [h3, smul_zero]
  -- the form is exact up to the linear part
  let c : Fin (abelianPeriodDim g m) → ℂ := fun k => ((-w' k : ℝ) : ℂ)
  have hcl : IsCl (ζ + lin θ c) := hζ.add (lin_mem hθ.mem c).1
  have rl : ∀ x v, (lin θ c x v).im = 0 := fun x v => by
    rw [Sec13.lin_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Complex.im_ofReal_mul, hθ.real, mul_zero]
  have rcl : ∀ x v, ((ζ + lin θ c) x v).im = 0 := fun x v => by
    show (ζ x v + lin θ c x v).im = 0
    rw [Complex.add_im, rζ, rl, add_zero]
  have hpl : ∀ k, (fP (lin θ c) (C.γ k)).re = -w' k := fun k => by
    have h3 : ∀ i, c i * fP (θ i) (C.γ k) = if i = k then c i else 0 :=
      fun i => by rw [hθ.dual i k]; split_ifs <;> simp
    rw [fP_lin (fun k => (hθ.mem k).1) _ (C.adm k).1, Finset.sum_congr rfl fun i _ => h3 i]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact Complex.ofReal_re _
  obtain ⟨G, hG, rG, hGf, hGd⟩ := exact_of_per C hcl rcl (f := f) fun k => by
    rw [fP_add hζ (lin_mem hθ.mem c).1 (C.adm k).1, Complex.add_re, hpl, hf']
    show w k + -w' k = w k - w' k
    ring
  -- its energy
  have hgr : ∀ x : 𝔐.S₀, x ∉ range 𝔐.p₀ → Sat17.gr (om a) (fun y : Cx a => (G y).re) (toC a x) =
      q x + ∑ k, c k * qθ k x := fun x hx => by
    refine (isQ_dm (a := a) hG rG).unique_at hx fun v => ?_
    rw [← hGd]
    show ζ x v + lin θ c x v = _
    rw [Sec13.lin_apply, hq x hx v, add_mul, Complex.add_re, Finset.sum_mul, Complex.re_sum,
      Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hqθ k x hx v, mul_assoc, Complex.re_ofReal_mul, Complex.ofReal_mul]
  have hψ : C1 (a := a) fun y : Cx a => (G y).re := C1.of hG
  have hE : En ν (fun y : Cx a => (G y).re) ≤ δ₀ := by
    have h1 : En ν (fun y : Cx a => (G y).re) ≤
        ∫⁻ x : Cx a, (2 * ‖q x‖ₑ ^ 2 + 2 * ENNReal.ofReal ((η * Kθ) ^ 2)) ∂ν := by
      refine lintegral_mono_ae ?_
      filter_upwards [Sat17.ae_notMem hν (finite_range 𝔐.p₀)] with x hx
      have h2 := hgr x hx
      have h3 : ‖∑ k, c k * qθ k x‖ ≤ η * Kθ := by
        refine (norm_sum_le _ _).trans ?_
        rw [hKθ, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul]
        refine mul_le_mul ?_ (bKk k x hx) (norm_nonneg _) hη0.le
        rw [Complex.norm_real, norm_neg]
        exact (norm_le_pi_norm w' k).trans hw'η
      have h4 : ‖Sat17.gr (om a) (fun y : Cx a => (G y).re) x‖ₑ ^ 2 =
        ‖q x + ∑ k, c k * qθ k x‖ₑ ^ 2 := congrArg (fun z : ℂ => ‖z‖ₑ ^ 2) h2
      refine h4.le.trans (((pow_le_pow_left₀ zero_le (eNorm_add_le _ _) 2).trans
          (sq_add_le _ _)).trans ?_)
      gcongr
      rw [ENNReal.ofReal_pow (by positivity), ← ofReal_norm]
      gcongr
    refine h1.trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
      lintegral_const]
    calc 2 * ∫⁻ x : Cx a, ‖q x‖ₑ ^ 2 ∂ν + 2 * ENNReal.ofReal ((η * Kθ) ^ 2) * ν univ
        ≤ 2 * (δ₀ / 4) + δ₀ / 2 := add_le_add (mul_le_mul_right hen2 _) hη
      _ = δ₀ := by
        have h2 : 2 * (δ₀ / 4) = δ₀ / 2 := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (by simp) (by simp), ← mul_assoc, ← mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
        rw [h2, ENNReal.add_halves]
  -- the function is harmonic near the zeros
  have hharm : ∀ i, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F
      (ball (chartAt ℂ (toC a (𝔐.p₀ i)) (toC a (𝔐.p₀ i))) (R i / 2)) ∧
      ∀ w ∈ ball (chartAt ℂ (toC a (𝔐.p₀ i)) (toC a (𝔐.p₀ i))) (R i / 2),
        (G (Zs a (chartAt ℂ (toC a (𝔐.p₀ i))) w)).re = (F w).re := fun i => by
    obtain ⟨k, hk, hkζ⟩ := hnear i
    refine harm_near (a := a) hG (chart_mem_atlas ℂ _) (hR i) (hRt i) hk fun u hu v => ?_
    rw [← hkζ u hu v, ← hGd]
    show (ζ _ v + lin θ c _ v).re = _
    rw [Sec13.lin_apply, Finset.sum_eq_zero fun k _ => by rw [hθ0 i u hu k]; simp, add_zero]
  have hval : ∀ i j, |f j - f i| ≤ ε / 2 := fun i j => by
    have h1 := hδz' (i, j) _ hψ (hharm i) (hharm j)
      (hE.trans ((min_le_right _ _).trans (Finset.inf_le (Finset.mem_univ _))))
    have h2 : ‖(G (𝔐.p₀ j)).re - (G (𝔐.p₀ i)).re‖ₑ ≤ ENNReal.ofReal (ε / 2) := h1
    rw [hGf, hGf, Complex.ofReal_re, Complex.ofReal_re, ← ofReal_norm,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    exact h2
  intro k
  have h1 : w k = w' k + kpV C f k := by rw [hf', Pi.sub_apply]; ring
  have h2 : |w' k| ≤ ε / 2 := ((norm_le_pi_norm w' k).trans hw'η).trans hηε
  have h3 : |kpV C f k| ≤ ε / 2 := hval (en C k).1 (en C k).2
  show |w k| ≤ ε
  rw [h1]
  exact (abs_add_le _ _).trans (by linarith)

end Sat19Com
end RationalBilliards
