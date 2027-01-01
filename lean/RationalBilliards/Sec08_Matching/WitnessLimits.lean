/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.JointTests

/-!
# Limits of witnesses in Lemma 8.8

Lemma 8.8, step "A bounded list of possible displacements" (tex 3411–3443): the coordinate change
`𝖢` of the recentering (7.8) (`recG`, tex 2694–2708), the limiting pair of terminal centres of a
sequence of witnesses with vanishing errors (`TerminalPair`), and the relation of their rays at the
limit (`hlim_of_terminal`, with the scales of tex 3374–3392).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace WitnessLimits

open StageChartsV2 StageForecastV3 Meas77

section Core

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- the parameters `(r, a, b, w)` of the recentering (eq:recenter) at the center
`c₀ = (h₀, t₀, z₀)` with scalar generator `c` -/
noncomputable def recP (c₀ : ℝ × ℝ × Q) (c : ℝ) : ℝ × ℝ × ℝ × Q :=
  (-c₀.1, Real.exp c₀.1 / c, -(Real.exp c₀.1 / c * c₀.2.1), -(Real.exp c₀.1 • c₀.2.2))

/-- **The coordinate change `𝖢` of (eq:recenter)** (tex 2694–2701: "At a center
`(h₀,t₀,z₀,u₀)` use the generator `cv+Mw` with `c ≠ 0` … `h' = h - h₀`,
`t' = e^{h₀}(t - t₀)/c`, `z' = e^{h₀}(z - z₀)`"), as an element of `𝒢` -/
noncomputable def recG (c₀ : ℝ × ℝ × Q) (c : ℝ) (hc : c ≠ 0) : GPar Q :=
  ⟨recP c₀ c, div_ne_zero (Real.exp_pos _).ne' hc⟩

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
/-- the formula (eq:recenter) -/
lemma recG_smul (c₀ : ℝ × ℝ × Q) {c : ℝ} (hc : c ≠ 0) (x : ℝ × ℝ × Q) :
    recG c₀ c hc • x = (x.1 - c₀.1, Real.exp c₀.1 * (x.2.1 - c₀.2.1) / c,
      Real.exp c₀.1 • (x.2.2 - c₀.2.2)) := by
  rw [GPar.smul_def]
  simp only [recG, recP, gAct, neg_neg, Prod.mk.injEq, smul_sub]
  refine ⟨by ring, by ring, by abel⟩

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
/-- the recentering at `c₀` sends `c₀` to the origin -/
lemma recG_smul_center (c₀ : ℝ × ℝ × Q) {c : ℝ} (hc : c ≠ 0) : recG c₀ c hc • c₀ = 0 := by
  rw [recG_smul]
  simp

/-- **The dilation `𝒟_γ (h, t, z) = (h, γ t, z)`** (tex 3367: "With `𝒟_b(h,t,z)=(h,bt,z)`"), as
an element of `𝒢` -/
noncomputable def dG (γ : ℝ) (hγ : γ ≠ 0) : GPar Q := ⟨(0, γ, 0, 0), hγ⟩

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
lemma dG_smul {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ × ℝ × Q) :
    (dG γ hγ : GPar Q) • x = dScale γ 1 x := by
  rw [GPar.smul_def]
  simp [dG, gAct, dScale]

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
lemma dG_inv_smul_zero {γ : ℝ} (hγ : γ ≠ 0) : (dG γ hγ : GPar Q)⁻¹ • (0 : ℝ × ℝ × Q) = 0 := by
  rw [GPar.smul_def, GPar.coe_inv]
  simp [dG, gAct, gInv]

/-- **`𝖫 = 𝒟_{γ₂}⁻¹ 𝖢 𝒟_{γ₁}`** (tex 3441) with `𝖢` the recentering at the displaced center
`𝒟_{γ₁} ξ` -/
noncomputable def limG {γ₁ γ₂ c : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hc : c ≠ 0)
    (ξ : ℝ × ℝ × Q) : GPar Q :=
  (dG γ₂ hγ₂)⁻¹ * recG (dScale γ₁ 1 ξ) c hc * dG γ₁ hγ₁

omit [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [BorelSpace Q] in
/-- the extracted measure of the zero leaf is zero -/
lemma theta77_zero {M : Type*} [MeasurableSpace M] {w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M) : theta77 φ Ψ (0 : Measure M) = 0 := by
  unfold theta77
  split_ifs <;> simp [extract, withDensity_zero_left]

/-- the integral of a bump in affine coordinates `u ↦ A u + c` is `|det A|⁻¹ ∫ φ` -/
lemma lintegral_comp_affine {w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ)
    (A : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) (hA : LinearMap.det A ≠ 0) (c : Fin w → ℝ) :
    ∫⁻ u, φ (A u + c) = ENNReal.ofReal |(LinearMap.det A)⁻¹| * ∫⁻ u, φ u := by
  have hAm : Measurable A := (LinearMap.continuous_of_finiteDimensional A).measurable
  have h1 : ∫⁻ u, φ (A u + c) = ∫⁻ y, φ (y + c) ∂(Measure.map A volume) := by
    rw [lintegral_map (f := fun y => φ (y + c)) (hφ.comp (measurable_add_const c)) hAm]
  rw [h1, Real.map_linearMap_volume_pi_eq_smul_volume_pi hA, lintegral_smul_measure,
    lintegral_add_right_eq_self (μ := volume) φ c, smul_eq_mul]

/-- **The recentering formula for extracted measures** (tex 2694–2708, (eq:recenter): "Substitution
gives the change of coordinates … Only a constant Jacobian comes from `u`. Use one version on
each fiber … Thus (eq:recenter) compares any two retained centers on a fiber").

Hypotheses:
* `φ, hφ, hφ1` (D): "Extract `Θ` by a bump function of unit integral in `u`" (tex 2690);
* `hΨ₂` (G): the coordinates at the second center are a measurable embedding ("by the complete
  parametrization", tex 2691);
* `Θ, h77` (E (7.7), derived on the stratum by `F77.Coord77.h77S`): the leaf is `du dΘ` in the
  coordinates `Ψ₁` of the first center ("Hence the unweighted conditional measure is
  `du dΘ(h,t,z)`");
* `g, A, hA, b, hb, hsub` (G): the substitution "`h' = h - h₀, t' = e^{h₀}(t-t₀)/c,
  z' = e^{h₀}(z-z₀), u' = N⁻¹(e^{h₀}(u-u₀) - t'w)`": the same point has coordinates `(v, u)` at the
  first center and `(g v, A u + b v)` at the second (`A = e^{h₀} N⁻¹`, `b` affine in `v`; any
  invertible `A` and measurable `b` are allowed).

Conclusion: the extracted measure at the second center (same leaf `l`) is
`|det A|⁻¹ g_* Θ`. -/
theorem theta77_recenter {M : Type*} [MeasurableSpace M] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M} (hΨ₂ : MeasurableEmbedding Ψ₂)
    {l : Measure M} (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ]
    (h77 : l = (Θ.prod volume).map Ψ₁)
    (g : GPar Q) (A : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) (hA : LinearMap.det A ≠ 0)
    (b : ℝ × ℝ × Q → Fin w → ℝ) (hb : Measurable b)
    (hsub : ∀ v u, Ψ₁ (v, u) = Ψ₂ (g • v, A u + b v)) :
    theta77 φ Ψ₂ l = ENNReal.ofReal |(LinearMap.det A)⁻¹| • Θ.map (gAct g.1) := by
  have hAm : Measurable A := (LinearMap.continuous_of_finiteDimensional A).measurable
  have hgm : Measurable (gAct g.1) := measurable_gAct' g.1
  set T : (ℝ × ℝ × Q) × (Fin w → ℝ) → (ℝ × ℝ × Q) × (Fin w → ℝ) :=
    fun z => (gAct g.1 z.1, A z.2 + b z.1) with hTdef
  have hT : Measurable T := (hgm.comp measurable_fst).prodMk
    ((hAm.comp measurable_snd).add (hb.comp measurable_fst))
  have hΨ : Ψ₁ = Ψ₂ ∘ T := funext fun z => hsub z.1 z.2
  have hl : l.comap Ψ₂ = (Θ.prod volume).map T := by
    rw [h77, hΨ, ← Measure.map_map hΨ₂.measurable hT, hΨ₂.comap_map]
  set c := ENNReal.ofReal |(LinearMap.det A)⁻¹|
  have hext : extract φ ((Θ.prod volume).map T) = c • Θ.map (gAct g.1) := by
    ext S hS
    have hpre : MeasurableSet (Prod.fst ⁻¹' S : Set ((ℝ × ℝ × Q) × (Fin w → ℝ))) :=
      measurable_fst hS
    have hf : Measurable ((Prod.fst ⁻¹' S).indicator fun z : (ℝ × ℝ × Q) × (Fin w → ℝ) =>
        φ z.2) := (hφ.comp measurable_snd).indicator hpre
    rw [extract, Measure.map_apply measurable_fst hS, withDensity_apply _ hpre,
      ← lintegral_indicator hpre, lintegral_map hf hT,
      lintegral_prod (fun a => (Prod.fst ⁻¹' S).indicator (fun z : (ℝ × ℝ × Q) × (Fin w → ℝ) =>
        φ z.2) (T a)) (hf.comp hT).aemeasurable]
    have hin : ∀ v, ∫⁻ u, (Prod.fst ⁻¹' S).indicator (fun z : (ℝ × ℝ × Q) × (Fin w → ℝ) =>
        φ z.2) (T (v, u)) = (gAct g.1 ⁻¹' S).indicator (fun _ => c) v := by
      intro v
      by_cases hv : gAct g.1 v ∈ S
      · simp only [hTdef, indicator, mem_preimage, hv, ↓reduceIte]
        rw [lintegral_comp_affine φ hφ A hA, hφ1, mul_one]
      · simp only [hTdef, indicator, mem_preimage, hv, ↓reduceIte, lintegral_zero]
    simp_rw [hin]
    rw [lintegral_indicator_const (hgm hS), smul_apply, Measure.map_apply hgm hS, smul_eq_mul]
  have hfin : IsFiniteMeasureOnCompacts (c • Θ.map (gAct g.1)) := by
    have : IsFiniteMeasureOnCompacts (Θ.map (gAct g.1)) := by
      refine ⟨fun K hK => ?_⟩
      rw [Measure.map_apply hgm hK.measurableSet]
      have hsub' : gAct g.1 ⁻¹' K ⊆ gAct (gInv g.1) '' K := fun x hx =>
        ⟨gAct g.1 x, hx, gAct_gInv g.2 x⟩
      exact (measure_mono hsub').trans_lt ((hK.image (continuous_gAct _)).measure_lt_top)
    exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  unfold theta77
  rw [hl, hext]
  simp only [hfin, ↓reduceIte]

/-- **The recentering formula for rays** (`theta77_recenter` with (7.7) in the form of the field
`h77S` of the builders, with a finite constant): the centered ray at the second center of the
same leaf is the push-forward of the centered ray at the first center by the coordinate change.
Hypotheses as in `theta77_recenter`; `h77` (E (7.7); the constant is finite: the leaf measures
are Radon, tex 2372–2375). -/
theorem ray_theta77_recenter {M : Type*} [MeasurableSpace M] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M} (hΨ₂ : MeasurableEmbedding Ψ₂) {l : Measure M}
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ l = c₀ • ((theta77 φ Ψ₁ l).prod volume).map Ψ₁)
    (g : GPar Q) (A : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) (hA : LinearMap.det A ≠ 0)
    (b : ℝ × ℝ × Q → Fin w → ℝ) (hb : Measurable b)
    (hsub : ∀ v u, Ψ₁ (v, u) = Ψ₂ (g • v, A u + b v)) :
    ray (theta77 φ Ψ₂ l) = g • ray (theta77 φ Ψ₁ l) := by
  obtain ⟨c₀, hc₀, hl⟩ := h77
  have hΨ₁ : Measurable Ψ₁ := by
    have hT : Measurable fun z : (ℝ × ℝ × Q) × (Fin w → ℝ) => (gAct g.1 z.1, A z.2 + b z.1) :=
      ((measurable_gAct' g.1).comp measurable_fst).prodMk
        (((LinearMap.continuous_of_finiteDimensional A).measurable.comp measurable_snd).add
          (hb.comp measurable_fst))
    have e : Ψ₁ = Ψ₂ ∘ fun z => (gAct g.1 z.1, A z.2 + b z.1) := funext fun z => hsub z.1 z.2
    rw [e]
    exact hΨ₂.measurable.comp hT
  rw [smul_ray]
  by_cases h0 : c₀ = 0
  · rw [h0, zero_smul] at hl
    rw [hl, theta77_zero, theta77_zero, Measure.map_zero]
  · have := IsFiniteMeasureOnCompacts.smul (theta77 φ Ψ₁ l) hc₀
    have hl' : l = ((c₀ • theta77 φ Ψ₁ l).prod volume).map Ψ₁ := by
      rw [Measure.prod_smul_left, Measure.map_smul _ hΨ₁.aemeasurable]
      exact hl
    have h := theta77_recenter φ hφ hφ1 hΨ₂ (c₀ • theta77 φ Ψ₁ l) hl' g A hA b hb hsub
    rw [Measure.map_smul _ (measurable_gAct' g.1).aemeasurable, smul_smul] at h
    refine Quotient.sound (s := raySetoid Q) ⟨_, ?_, ?_, h⟩
    · refine mul_ne_zero ?_ h0
      exact (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hA))).ne'
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc₀

omit [FiniteDimensional ℝ Q] in
/-- **The identification of limits of witnesses** (Lemma 8.8, tex 3436–3443): if the genuine
terminal rays `Θa, Θb` at the two limiting terminal centers satisfy the scales
`Θa ∼ (𝒟_{γ₁})_* θ₁`, `Θb ∼ (𝒟_{γ₂})_* θ₂` ((8.scales), `h1, h2`) and the recentering
`Θb ∼ 𝖢_* Θa` at the displaced center `𝒟_{γ₁} ξ` (`hR`, from `ray_theta77_recenter`), then
`𝖫 = 𝒟_{γ₂}⁻¹ 𝖢 𝒟_{γ₁}` satisfies `𝖫_*θ₁ ∼ θ₂` and `𝖫 ξ = 0`. -/
theorem witness_limit_identity {θ₁ θ₂ Θa Θb : Measure (ℝ × ℝ × Q)} {γ₁ γ₂ c : ℝ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hc : c ≠ 0) (ξ : ℝ × ℝ × Q)
    (h1 : ray Θa = (dG γ₁ hγ₁ : GPar Q) • ray θ₁) (h2 : ray Θb = (dG γ₂ hγ₂ : GPar Q) • ray θ₂)
    (hR : ray Θb = recG (dScale γ₁ 1 ξ) c hc • ray Θa) :
    limG hγ₁ hγ₂ hc ξ • ray θ₁ = ray θ₂ ∧ limG hγ₁ hγ₂ hc ξ • ξ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [limG, mul_smul, mul_smul, ← h1, ← hR, h2, inv_smul_smul]
  · rw [limG, mul_smul, mul_smul, dG_smul, recG_smul_center, dG_inv_smul_zero]

end Core

section Terminal

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- **The limiting configuration of one witness** (Lemma 8.8, tex 3415–3443).  Centers of type
`Mc` carry a leaf measure `lc q` (on the stratum: the leaf of the enlarged disintegration of the
label of `q` at its enlarged coset, `lcOf I qc (lab (pr q)) (qc q)`) and coordinates `Ψ q`; the
centered ray at `q` is `theta77 φ (Ψ q) (lc q)` (on the stratum: `ThetaM`).  Fields:
* `q₁, q₂` (D): the two limiting terminal centers ("Pass to convergent subsequences of all the
  bounded data", tex 3416–3417; "The enlarged chart has room to undo the small diagonal shift.
  After undoing it, the convex slice at fixed row puts the centers on the same marked component",
  tex 3431–3433);
* `hsame` (D/G): they are centers of the same conditional measure ("Their labels agree in the
  limit, by closedness of equality of probability measures. Both are genuine centers of the same
  conditional measure, by our choice of compact set", tex 3433–3435; "Use one version on each
  fiber", tex 2703);
* `h77` (E (7.7) at a retained center, derived by `F77.Coord77.h77S`; finite constant: Radon
  leaves);
* `hemb` (G): the coordinates at `q₂` are a measurable embedding (complete parametrization);
* `A, hA, b, hb, hsub` (G): the substitution of (eq:recenter) between the two terminal centers,
  the second center having coordinates `𝒟_{γ₁} ξ` in the source terminal quotient ("In the
  source terminal quotient, the coordinates of `w` are `(γ₁ Ω(H₀πx, q), Δ₀x)`", tex 3424–3427;
  "Lemma 7.10 identifies their projected flags. The terminal quotient units agree up to sign …
  Consequently the coordinate change `𝖢` of (eq:recenter) between the two terminal centers",
  tex 3435–3442);
* `hsc₁, hsc₂` (G (8.scales), tex 3380–3392: "`Θ_i ∼ (𝒟_{γ_i})_* θ_i`"; the finite-stage form is
  the builder field `hscale`): the scales at the two terminal centers. -/
structure TerminalPair {Mc M : Type*} [MeasurableSpace M] {w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (lc : Mc → Measure M) (Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → M) {γ₁ γ₂ c : ℝ}
    (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) (hc : c ≠ 0) (ξ : ℝ × ℝ × Q)
    (θ₁ θ₂ : Measure (ℝ × ℝ × Q)) where
  q₁ : Mc
  q₂ : Mc
  hsame : lc q₂ = lc q₁
  h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
    lc q₁ = c₀ • ((theta77 φ (Ψ q₁) (lc q₁)).prod volume).map (Ψ q₁)
  hemb : MeasurableEmbedding (Ψ q₂)
  A : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)
  hA : LinearMap.det A ≠ 0
  b : ℝ × ℝ × Q → Fin w → ℝ
  hb : Measurable b
  hsub : ∀ v u, Ψ q₁ (v, u) = Ψ q₂ (recG (dScale γ₁ 1 ξ) c hc • v, A u + b v)
  hsc₁ : ray (theta77 φ (Ψ q₁) (lc q₁)) = (dG γ₁ hγ₁ : GPar Q) • ray θ₁
  hsc₂ : ray (theta77 φ (Ψ q₂) (lc q₂)) = (dG γ₂ hγ₂ : GPar Q) • ray θ₂

variable {Mc M : Type*} [MeasurableSpace M] {w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
  {lc : Mc → Measure M} {Ψ : Mc → (ℝ × ℝ × Q) × (Fin w → ℝ) → M} {γ₁ γ₂ c : ℝ}
  {hγ₁ : γ₁ ≠ 0} {hγ₂ : γ₂ ≠ 0} {hc : c ≠ 0} {ξ : ℝ × ℝ × Q} {θ₁ θ₂ : Measure (ℝ × ℝ × Q)}

/-- **The conclusion of Lemma 8.8's limit step for one terminal pair**: `𝖫_*θ₁ ∼ θ₂` and
`𝖫 ξ = 0` (recentering of rays, `ray_theta77_recenter`, then `witness_limit_identity`).
`φ, hφ, hφ1` (D): the bump of unit integral. -/
theorem TerminalPair.identity (P : TerminalPair φ lc Ψ hγ₁ hγ₂ hc ξ θ₁ θ₂)
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1) :
    limG hγ₁ hγ₂ hc ξ • ray θ₁ = ray θ₂ ∧ limG hγ₁ hγ₂ hc ξ • ξ = 0 := by
  have hR := ray_theta77_recenter φ hφ hφ1 P.hemb P.h77 _ P.A P.hA P.b P.hb P.hsub
  have h2 := P.hsc₂
  rw [P.hsame] at h2
  exact witness_limit_identity hγ₁ hγ₂ hc ξ P.hsc₁ h2 hR

/-- **The field `hlim` of a displacement model, derived** (Lemma 8.8, tex 3411–3443). For any data
(`L, π, Θ₁, Θ₂, l, Wt, dat`, with `Θ₂ y` the second prescaled ray of the datum `y`): if `L` is
`𝒟_{γ₂}⁻¹ 𝖢 𝒟_{γ₁}` (`hLdef`, D: tex 3441, with the parameters `γ₁, γ₂` and the generator ratio
`cS` among the coordinates of the compact parameter range, "Pass to convergent subsequences of all
the bounded data just listed, including the rays, the scaled maps, `ξ` and both `γ_i`", tex
3416–3418; "including sign choices for the terminal generator", tex 3449) and every limit of
witnesses has a `TerminalPair` (`hterm`, classified in `TerminalPair`), then the conclusion of
`hlim` holds. `φ, hφ, hφ1` (D). -/
theorem hlim_of_terminal {X Y E V : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (L : X → GPar Q) (π : X → ℝ × ℝ × Q) (Θ₁ Θ₂ : Y → Measure (ℝ × ℝ × Q)) (l : Filter E)
    (Wt : E → V → Set X) (dat : V → Y) (γ₁' γ₂' cS : X → ℝ) (hγ₁' : ∀ x, γ₁' x ≠ 0)
    (hγ₂' : ∀ x, γ₂' x ≠ 0) (hcS : ∀ x, cS x ≠ 0)
    (hLdef : ∀ x, L x = limG (hγ₁' x) (hγ₂' x) (hcS x) (π x))
    (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (hterm : ∀ (e : ℕ → E) (v : ℕ → V) (x : ℕ → X) (x₀ : X) (y₀ : Y),
      Tendsto e atTop l → (∀ n, x n ∈ Wt (e n) (v n)) → Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun n => dat (v n)) atTop (𝓝 y₀) →
      Nonempty (TerminalPair φ lc Ψ (hγ₁' x₀) (hγ₂' x₀) (hcS x₀) (π x₀) (Θ₁ y₀) (Θ₂ y₀))) :
    ∀ (e : ℕ → E) (v : ℕ → V) (x : ℕ → X) (x₀ : X) (y₀ : Y),
      Tendsto e atTop l → (∀ n, x n ∈ Wt (e n) (v n)) → Tendsto x atTop (𝓝 x₀) →
      Tendsto (fun n => dat (v n)) atTop (𝓝 y₀) →
      L x₀ • ray (Θ₁ y₀) = ray (Θ₂ y₀) ∧ L x₀ • π x₀ = 0 := by
  intro e v x x₀ y₀ he hx hx₀ hy₀
  obtain ⟨P⟩ := hterm e v x x₀ y₀ he hx hx₀ hy₀
  rw [hLdef]
  exact P.identity hφ hφ1

end Terminal

end WitnessLimits

end RationalBilliards
