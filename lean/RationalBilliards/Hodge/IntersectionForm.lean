/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.FormsOverDifferential
import RationalBilliards.MarkedCover.Identifications

/-!
# The area form is the intersection form: closed forms

Paper, tex 774–775.  `C` is a period chart at `y` and `a'` a surface isomorphic to that of `y`.
If the area is `Ω (x, y)` in the period coordinates near `y`, then

  `∫ u₁ ∧ u₂ = Ω (periods of u₁, periods of u₂)`

for real closed forms `u₁`, `u₂` that vanish near the zeros (`polar`).  The proof takes the area of
`a' + s u₁ + i t u₂`, which is the point with the periods changed by `s` and `t` times those of
`u₁`,
`u₂` (`Sec13.rep`), and compares the coefficients of `s t`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups Matrix ComplexConjugate

namespace RationalBilliards
namespace Sat19Com

open Sec13 Sat11Top Sat12Com Cx Sat13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b : TranslationStructure S₀ p₀ κ}

lemma finite_energy {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) : IsFiniteMeasure ν :=
  ⟨Sat18Com.isEnergy_lt_top (Sat17.om_holo a) hν⟩

/-- functions that are continuous off the zeros are measurable -/
lemma meas_off {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) {q : S₀ → ℂ}
    (hq : ContinuousOn q (range p₀)ᶜ) : AEStronglyMeasurable (fun x : Cx a => q x) ν := by
  let P : Set (Cx a) := range p₀
  have hP : P.Finite := finite_range p₀
  have h1 : AEStronglyMeasurable (fun x : Cx a => q x) (ν.restrict Pᶜ) :=
    ContinuousOn.aestronglyMeasurable (α := Cx a) hq hP.isClosed.isOpen_compl.measurableSet
  have h2 : ν.restrict Pᶜ = ν := Measure.restrict_eq_self_of_ae_mem (Sat17.ae_notMem hν hP)
  rwa [h2] at h1

/-- bounded ones are integrable -/
lemma int_off {ν : Measure (Cx a)} (hν : IsEnergy (om a) ν) {q : S₀ → ℂ}
    (hq : ContinuousOn q (range p₀)ᶜ) {C : ℝ} (hC : ∀ x ∉ range p₀, ‖q x‖ ≤ C) :
    Integrable (fun x : Cx a => q x) ν := by
  have := finite_energy hν
  refine Integrable.of_bound (meas_off hν hq) C ?_
  filter_upwards [Sat17.ae_notMem hν (finite_range p₀)] with x hx using hC x hx

/-- the integral of a real form is real -/
lemma fP_real {u : FF S₀} (hr : ∀ x v, (u x v).im = 0) (δ : ℝ → S₀) :
    fP u δ = ((fP u δ).re : ℂ) := by
  have h1 : fP u δ = ((∫ t in (0 : ℝ)..1, (fv u δ t).re : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    exact intervalIntegral.integral_congr fun t _ => Complex.ext rfl (hr _ _)
  rw [h1, Complex.ofReal_re]

end Surface

section Chart

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A}

/-- **the area of a small change of an isomorphic surface** in the period chart -/
theorem area_rep {y : X} (C : PCh 𝔐 y) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {f : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (hf : IsAffineHomeo (C.β y) a' 1 f)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2) {u₁ u₂ : FF 𝔐.S₀} (h₁ : u₁ ∈ VF 𝔐.p₀)
    (h₂ : u₂ ∈ VF 𝔐.p₀) (r₁ : ∀ x v, (u₁ x v).im = 0) (r₂ : ∀ x v, (u₂ x v).im = 0) :
    ∀ᶠ s : ℝ × ℝ in 𝓝 0, ∃ b : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ,
      cv b = cv a' + ((s.1 : ℂ) • u₁ + (Complex.I * (s.2 : ℂ)) • u₂) ∧
      0 < Ω ((C.e y).1 + s.1 • fun k => (fP u₁ fun t => f (C.γ k t)).re)
        ((C.e y).2 + s.2 • fun k => (fP u₂ fun t => f (C.γ k t)).re) ∧
      flatArea b = ENNReal.ofReal (Ω ((C.e y).1 + s.1 • fun k => (fP u₁ fun t => f (C.γ k t)).re)
        ((C.e y).2 + s.2 • fun k => (fP u₂ fun t => f (C.γ k t)).re)) := by
  set p₁ : Fin (abelianPeriodDim g m) → ℝ := fun k => (fP u₁ fun t => f (C.γ k t)).re with hp₁
  set p₂ : Fin (abelianPeriodDim g m) → ℝ := fun k => (fP u₂ fun t => f (C.γ k t)).re with hp₂
  let ζ : ℝ × ℝ → FF 𝔐.S₀ := fun s => (s.1 : ℂ) • u₁ + (Complex.I * (s.2 : ℂ)) • u₂
  have hζ : ∀ s, ζ s ∈ VF 𝔐.p₀ := fun s =>
    Submodule.add_mem _ (Submodule.smul_mem _ _ h₁) (Submodule.smul_mem _ _ h₂)
  let v : ℝ × ℝ → Fin (abelianPeriodDim g m) → ℂ :=
    fun s k => (s.1 : ℂ) * p₁ k + Complex.I * (s.2 : ℂ) * p₂ k
  have hpr : ∀ s, C.pr (pul f (ζ s)) = v s := fun s => funext fun k => by
    have hc := (Adm.comp (C.adm k) hf).1
    show fP (pul f (ζ s)) (C.γ k) = _
    rw [fP_pul (aff_c1 hf).1 (C.adm k).1, fP_add (h₁.1.smul _) (h₂.1.smul _) hc, fP_smul, fP_smul,
      fP_real r₁, fP_real r₂]
  have hvt : Tendsto v (𝓝 0) (𝓝 0) := by
    have h1 : Continuous v := by fun_prop
    have h2 := h1.tendsto 0
    have h3 : v 0 = 0 := funext fun k => by simp [v]
    rwa [h3] at h2
  have hZ : Tendsto C.Z (𝓝 0) (𝓝 y) := by
    have := C.Z_near.self_of_nhds.1.tendsto
    rwa [C.Z_zero] at this
  obtain ⟨ε, hε, hsm⟩ := exists_small a' (η := ![u₁, u₂]) (fun i => by
    fin_cases i
    · exact h₁
    · exact h₂)
  obtain ⟨ε', hε', hrep⟩ := rep C
  have hw : Tendsto (fun s : ℝ × ℝ => ![(s.1 : ℂ), Complex.I * (s.2 : ℂ)]) (𝓝 0) (𝓝 0) := by
    have h1 : Continuous fun s : ℝ × ℝ => ![(s.1 : ℂ), Complex.I * (s.2 : ℂ)] := by fun_prop
    have h2 := h1.tendsto 0
    have h3 : ![(((0 : ℝ × ℝ).1 : ℝ) : ℂ), Complex.I * (((0 : ℝ × ℝ).2 : ℝ) : ℂ)] = 0 := by
      ext i; fin_cases i <;> simp
    rwa [h3] at h2
  filter_upwards [hw.eventually (ball_mem_nhds _ hε), hvt.eventually (ball_mem_nhds _ hε'),
    hvt.eventually C.Z_near, (hZ.comp hvt).eventually hA] with s a1 a2 a3 a4
  have hs : Small a' (ζ s) := by
    have h1 := hsm _ (mem_ball_zero_iff.1 a1)
    have h2 : lin ![u₁, u₂] ![(s.1 : ℂ), Complex.I * (s.2 : ℂ)] = ζ s := by
      simp [lin, ζ, Fin.sum_univ_two]
    rwa [h2] at h1
  obtain ⟨b, hb⟩ := exists_add 𝔐.spec.1 a' (hζ s) hs
  obtain ⟨c, hc⟩ := exists_add 𝔐.spec.1 (C.β y) (pul_mem hf (hζ s)) (hs.pul hf)
  have hcb : IsAffineHomeo c b 1 f := aff_of_pul (aff_c1 hf).1 (aff_c1 (aff_symm hf)).1
    hf.map_marked (by rw [hb, pul_add, (aff_c1 hf).2, hc])
  have h3 := hrep _ (pul_mem hf (hζ s)) (hs.pul hf) (by
    rw [hpr]; exact mem_ball_zero_iff.1 a2) c hc
  rw [hpr] at h3
  have h4 : flatArea b = ENNReal.ofReal (A (C.Z (v s))) := by
    rw [flatArea_markedDiffeo hcb.isMarkedDiffeoEquiv, flatArea_markedDiffeo h3,
      𝔐.spec.2.2.2.2.2.2]
  have h5 : C.e (C.Z (v s)) = ((C.e y).1 + s.1 • p₁, (C.e y).2 + s.2 • p₂) := by
    refine (pcH _).injective ?_
    refine a3.2.2.trans ?_
    funext l
    simp [PCh.E, pcH, v]
    ring
  have h6 : A (C.Z (v s)) = Ω ((C.e y).1 + s.1 • p₁) ((C.e y).2 + s.2 • p₂) := by
    have h7 : A (C.Z (v s)) = Ω (C.e (C.Z (v s))).1 (C.e (C.Z (v s))).2 := a4
    rw [h7, h5]
  refine ⟨b, hb, ?_, ?_⟩
  · rw [← h6]; exact hS.periodManifold.isQuadraticConeScaling.area_pos _
  · rw [h4, h6]

/-- **the area form is the intersection form on closed forms that vanish near the zeros** -/
theorem polar {y : X} (C : PCh 𝔐 y) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {f : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (hf : IsAffineHomeo (C.β y) a' 1 f)
    {Ω : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hA : ∀ᶠ z in 𝓝 y, A z = Ω (C.e z).1 (C.e z).2) {u₁ u₂ : FF 𝔐.S₀} (h₁ : u₁ ∈ VF 𝔐.p₀)
    (h₂ : u₂ ∈ VF 𝔐.p₀) (r₁ : ∀ x v, (u₁ x v).im = 0) (r₂ : ∀ x v, (u₂ x v).im = 0)
    {q₁ q₂ : 𝔐.S₀ → ℂ} (hq₁ : IsQ a' u₁ q₁) (hq₂ : IsQ a' u₂ q₂) {ν : Measure (Cx a')}
    (hν : IsEnergy (om a') ν) :
    ∫ x : Cx a', (q₁ x * conj (q₂ x)).im ∂ν =
      Ω (fun k => (fP u₁ fun t => f (C.γ k t)).re) (fun k => (fP u₂ fun t => f (C.γ k t)).re) := by
  have hfin := finite_energy hν
  obtain ⟨K₁, hK₁, b₁⟩ := hq₁.bounded h₁
  obtain ⟨K₂, hK₂, b₂⟩ := hq₂.bounded h₂
  have i₁ := int_off hν (hq₁.continuousOn h₁.1 r₁) b₁
  have i₂ := int_off hν (hq₂.continuousOn h₂.1 r₂) b₂
  have i₃ : Integrable (fun x : Cx a' => q₁ x * conj (q₂ x)) ν := by
    refine int_off hν (q := fun x => q₁ x * conj (q₂ x)) ((hq₁.continuousOn h₁.1 r₁).mul
      (Complex.continuous_conj.comp_continuousOn (hq₂.continuousOn h₂.1 r₂))) (C := K₁ * K₂) ?_
    intro x hx
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (b₁ x hx) (b₂ x hx) (norm_nonneg _) hK₁
  set p₁ : Fin (abelianPeriodDim g m) → ℝ := fun k => (fP u₁ fun t => f (C.γ k t)).re with hp₁
  set p₂ : Fin (abelianPeriodDim g m) → ℝ := fun k => (fP u₂ fun t => f (C.γ k t)).re with hp₂
  set W := ∫ x : Cx a', (q₁ x * conj (q₂ x)).im ∂ν with hW
  -- the area of `a' + s u₁ + i t u₂` as an integral
  have key : ∀ᶠ s : ℝ × ℝ in 𝓝 0, (∫ _x : Cx a', (1 : ℝ) ∂ν) + s.1 * (∫ x : Cx a', (q₁ x).re ∂ν) -
      s.2 * (∫ x : Cx a', (q₂ x).im ∂ν) + s.1 * s.2 * W =
        Ω ((C.e y).1 + s.1 • p₁) ((C.e y).2 + s.2 • p₂) := by
    have hsmall : ∀ᶠ s : ℝ × ℝ in 𝓝 0, |s.1| * K₁ + |s.2| * K₂ + |s.1| * |s.2| * (K₁ * K₂) < 1 := by
      have h1 : Continuous fun s : ℝ × ℝ =>
          |s.1| * K₁ + |s.2| * K₂ + |s.1| * |s.2| * (K₁ * K₂) := by fun_prop
      have h2 := h1.tendsto 0
      refine h2.eventually (Iio_mem_nhds ?_)
      simp
    filter_upwards [area_rep C hf hA h₁ h₂ r₁ r₂, hsmall] with s hs hsm
    obtain ⟨b, hb, hpos, har⟩ := hs
    let P : 𝔐.S₀ → ℂ := fun x => 1 + (s.1 : ℂ) * q₁ x
    let R : 𝔐.S₀ → ℂ := fun x => -Complex.I + (s.2 : ℂ) * q₂ x
    have hexp : ∀ x, (P x * conj (R x)).im = 1 + s.1 * (q₁ x).re - s.2 * (q₂ x).im +
        s.1 * s.2 * (q₁ x * conj (q₂ x)).im := fun x => by
      simp only [P, R, map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
        Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]
      ring
    have h0 : ∀ x ∉ range 𝔐.p₀, 0 ≤ (P x * conj (R x)).im := fun x hx => by
      rw [hexp]
      have c1 : |s.1 * (q₁ x).re| ≤ |s.1| * K₁ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (b₁ x hx)) (abs_nonneg _)
      have c2 : |s.2 * (q₂ x).im| ≤ |s.2| * K₂ := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (b₂ x hx)) (abs_nonneg _)
      have c3 : |s.1 * s.2 * (q₁ x * conj (q₂ x)).im| ≤ |s.1| * |s.2| * (K₁ * K₂) := by
        rw [abs_mul, abs_mul]
        refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans ?_) (by positivity)
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (b₁ x hx) (b₂ x hx) (norm_nonneg _) hK₁
      have d1 := (abs_le.1 c1).1
      have d2 := (abs_le.1 c2).2
      have d3 := (abs_le.1 c3).1
      linarith
    have h1 := flatArea_density (a := a') (b := b) (p := P) (r := R) (fun x hx v => by
      rw [hb]
      show cv a' x v + ((s.1 : ℂ) * u₁ x v + Complex.I * (s.2 : ℂ) * u₂ x v) = _
      rw [hq₁ x hx, hq₂ x hx]
      set w := cv a' x v
      apply Complex.ext <;>
      simp only [P, R, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.one_re,
        Complex.one_im, Complex.neg_re, Complex.neg_im] <;> ring) h0 hν
    have j : Integrable (fun x : Cx a' => (P x * conj (R x)).im) ν := by
      have j1 := (((integrable_const (μ := ν) (1 : ℝ)).add
        ((Complex.reCLM.integrable_comp i₁).const_mul s.1)).sub
        ((Complex.imCLM.integrable_comp i₂).const_mul s.2)).add
        ((Complex.imCLM.integrable_comp i₃).const_mul (s.1 * s.2))
      refine j1.congr (Eventually.of_forall fun x => ?_)
      exact (hexp x).symm
    have j0 : 0 ≤ᵐ[ν] fun x : Cx a' => (P x * conj (R x)).im := by
      filter_upwards [Sat17.ae_notMem hν (finite_range 𝔐.p₀)] with x hx using h0 x hx
    rw [har, ← ofReal_integral_eq_lintegral_ofReal j j0,
      ENNReal.ofReal_eq_ofReal_iff hpos.le (integral_nonneg_of_ae j0)] at h1
    have h9 : ∫ x : Cx a', (P x * conj (R x)).im ∂ν = ∫ x : Cx a', (1 + s.1 * (q₁ x).re -
        s.2 * (q₂ x).im + s.1 * s.2 * (q₁ x * conj (q₂ x)).im) ∂ν :=
      integral_congr_ae (Eventually.of_forall fun x => hexp x)
    rw [h1, h9, integral_add, integral_sub, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul]
    · exact integrable_const _
    · exact (Complex.reCLM.integrable_comp i₁).const_mul s.1
    · exact (integrable_const _).add ((Complex.reCLM.integrable_comp i₁).const_mul s.1)
    · exact (Complex.imCLM.integrable_comp i₂).const_mul s.2
    · exact ((integrable_const _).add ((Complex.reCLM.integrable_comp i₁).const_mul s.1)).sub
        ((Complex.imCLM.integrable_comp i₂).const_mul s.2)
    · exact (Complex.imCLM.integrable_comp i₃).const_mul (s.1 * s.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 key
  have hσ : 0 < δ / 2 := half_pos hδ
  have e : ∀ s t : ℝ, |s| ≤ δ / 2 → |t| ≤ δ / 2 → (s, t) ∈ ball (0 : ℝ × ℝ) δ := fun s t hs ht => by
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact (max_le hs ht).trans_lt (half_lt_self hδ)
  have a0 : |(0 : ℝ)| ≤ δ / 2 := by rw [abs_zero]; exact hσ.le
  have a1 : |δ / 2| ≤ δ / 2 := by rw [abs_of_pos hσ]
  have k1 := hball _ (e _ _ a1 a1)
  have k2 := hball _ (e _ _ a1 a0)
  have k3 := hball _ (e _ _ a0 a1)
  have k4 := hball _ (e _ _ a0 a0)
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, zero_mul,
    mul_zero, add_zero, sub_zero] at k1 k2 k3 k4
  have k5 : δ / 2 * (δ / 2) * W = δ / 2 * (δ / 2) * Ω p₁ p₂ := by linarith
  exact mul_left_cancel₀ (by positivity) k5

end Chart

end Sat19Com
end RationalBilliards
