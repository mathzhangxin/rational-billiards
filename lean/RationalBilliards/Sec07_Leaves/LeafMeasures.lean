/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.TranslationInvariant
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Leaf measures of a disintegration over a Borel partition

Section 7 of the paper disintegrates an infinite (σ-finite) measure `m` over a Borel partition,
`m = ∫ m_b dβ(b)` (formula (7.1)), and uses three measure-theoretic facts about the "leaf
measures" `m_b`.  This file proves them in an abstract setting.

The setting is `IsFiberDisintegration m π β κ`: `π : X → B` is the measurable label map, `β` a
measure on the labels, `κ b` (the leaf measure `m_b`) a measurably varying family of measures
on `X` with `m E = ∫⁻ b, κ b E ∂β`, and `κ b` is carried by the fiber of `π` over `b`, in the
form `κ b (π ⁻¹' A) = 0` for measurable `A ∌ b`.

* **(A)**, Lemma 7.8 ("genuine invariance"): `ae_leaf_map_apply_eq`, `ae_leaf_map_eq`,
  `ae_leaf_translation_invariant`.  A measurable map `τ` preserving `m` and the labels preserves
  almost every leaf measure: for measurable `E` and `A`,
  `∫_A κ b (τ⁻¹ E) dβ = m (τ⁻¹ (E ∩ π⁻¹ A)) = m (E ∩ π⁻¹ A) = ∫_A κ b E dβ`,
  so `κ b (τ⁻¹ E) = κ b E` for almost every `b`, simultaneously for countably many `E`.  For
  locally finite leaf measures on a second countable space, the finite intersections of a
  countable basis determine the measure.  For translations of a finite-dimensional space, the
  set of translations preserving a locally finite measure is closed
  (`isClosed_setOf_map_add_right_eq`), so invariance passes from a countable set to its closure.
-/

open MeasureTheory Measure Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal CompactlySupported

namespace RationalBilliards

section FinInter

variable {X : Type*}

/-- The finite intersections of members of a family of sets. -/
private def finInter (𝒞 : Set (Set X)) : Set (Set X) :=
  range fun s : Finset 𝒞 => ⋂ i ∈ s, (i : Set X)

private lemma countable_finInter {𝒞 : Set (Set X)} (h : 𝒞.Countable) :
    (finInter 𝒞).Countable := by
  have : Countable 𝒞 := h.to_subtype
  exact countable_range _

private lemma subset_finInter (𝒞 : Set (Set X)) : 𝒞 ⊆ finInter 𝒞 := fun E hE =>
  ⟨{⟨E, hE⟩}, by simp⟩

private lemma isPiSystem_finInter (𝒞 : Set (Set X)) : IsPiSystem (finInter 𝒞) := by
  classical
  rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ -
  exact ⟨s ∪ t, Finset.set_biInter_inter s t _⟩

end FinInter

section Disintegration

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] {m : Measure X} {π : X → B}
  {β β' : Measure B} {κ κ' : B → Measure X}

/-- `(β, κ)` is a disintegration of the measure `m` over the label map `π`, formula (7.1) of the
paper: `m = ∫ κ b dβ(b)`, where the leaf measure `κ b` depends measurably on `b` and is carried
by the fiber of `π` over `b`, in the sense that `κ b (π ⁻¹' A) = 0` for every measurable set `A`
of labels not containing `b`.  (Equivalently `κ b (π ⁻¹' A) = A.indicator (fun _ => κ b univ) b`
for measurable `A`, see `IsFiberDisintegration.leaf_preimage`.) -/
structure IsFiberDisintegration (m : Measure X) (π : X → B) (β : Measure B)
    (κ : B → Measure X) : Prop where
  /-- the label map is measurable -/
  measurable_proj : Measurable π
  /-- the leaf measures depend measurably on the label -/
  measurable_leaf : ∀ E, MeasurableSet E → Measurable fun b => κ b E
  /-- `m` is the integral of the leaf measures -/
  measure_eq : ∀ E, MeasurableSet E → m E = ∫⁻ b, κ b E ∂β
  /-- the leaf measure of `b` is carried by the fiber over `b` -/
  fiber : ∀ b A, MeasurableSet A → b ∉ A → κ b (π ⁻¹' A) = 0

namespace IsFiberDisintegration

/-- The leaf measures form a measurable family of measures. -/
theorem measurable_kappa (h : IsFiberDisintegration m π β κ) : Measurable κ :=
  Measure.measurable_of_measurable_coe κ h.measurable_leaf

/-- Cutting a set by a union of fibers. -/
theorem leaf_inter_preimage (h : IsFiberDisintegration m π β κ) (S : Set X) {A : Set B}
    (hA : MeasurableSet A) (b : B) :
    κ b (S ∩ π ⁻¹' A) = A.indicator (fun b => κ b S) b := by
  by_cases hb : b ∈ A
  · rw [indicator_of_mem hb]
    have h0 : κ b (π ⁻¹' A)ᶜ = 0 := by
      rw [← preimage_compl]
      exact h.fiber b Aᶜ hA.compl (by simpa using hb)
    exact measure_inter_conull h0
  · rw [indicator_of_notMem hb]
    exact measure_mono_null inter_subset_right (h.fiber b A hA hb)

/-- The fiber property in indicator form. -/
theorem leaf_preimage (h : IsFiberDisintegration m π β κ) {A : Set B} (hA : MeasurableSet A)
    (b : B) : κ b (π ⁻¹' A) = A.indicator (fun b => κ b univ) b := by
  simpa using h.leaf_inter_preimage univ hA b

/-- The "unweighted identity over every Borel base set" in the proof of Lemma 7.8. -/
theorem setLIntegral_leaf (h : IsFiberDisintegration m π β κ) {S : Set X}
    (hS : MeasurableSet S) {A : Set B} (hA : MeasurableSet A) :
    ∫⁻ b in A, κ b S ∂β = m (S ∩ π ⁻¹' A) := by
  rw [h.measure_eq _ (hS.inter (h.measurable_proj hA)), ← lintegral_indicator hA]
  exact lintegral_congr fun b => (h.leaf_inter_preimage S hA b).symm

end IsFiberDisintegration

/-- **(A)** A fiber-preserving, measure-preserving map preserves almost every leaf measure,
tested on a countable family of sets. -/
theorem ae_leaf_map_apply_eq [SigmaFinite β] (h : IsFiberDisintegration m π β κ)
    (τ : X → X) (hτ : Measurable τ) (hπτ : ∀ x, π (τ x) = π x) (hmτ : m.map τ = m)
    (𝓔 : Set (Set X)) (h𝓔c : 𝓔.Countable) (h𝓔m : ∀ E ∈ 𝓔, MeasurableSet E) :
    ∀ᵐ b ∂β, ∀ E ∈ 𝓔, κ b (τ ⁻¹' E) = κ b E := by
  rw [ae_ball_iff h𝓔c]
  intro E hE
  have hEm := h𝓔m E hE
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (h.measurable_leaf _ (hτ hEm))
    (h.measurable_leaf _ hEm) fun A hA _ => ?_
  rw [h.setLIntegral_leaf (hτ hEm) hA, h.setLIntegral_leaf hEm hA]
  have h1 : τ ⁻¹' E ∩ π ⁻¹' A = τ ⁻¹' (E ∩ π ⁻¹' A) := by
    ext x
    simp [hπτ]
  rw [h1, ← Measure.map_apply hτ (hEm.inter (h.measurable_proj hA)), hmτ]

/-- **(A')** For locally finite leaf measures on a second countable space: `τ_* m_b = m_b` for
almost every `b`, simultaneously for a countable family of maps. -/
theorem ae_leaf_map_eq [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]
    [SigmaFinite β] (h : IsFiberDisintegration m π β κ)
    (hκ : ∀ᵐ b ∂β, IsLocallyFiniteMeasure (κ b))
    {ι : Type*} [Countable ι] (τ : ι → X → X) (hτ : ∀ i, Measurable (τ i))
    (hπτ : ∀ i x, π (τ i x) = π x) (hmτ : ∀ i, m.map (τ i) = m) :
    ∀ᵐ b ∂β, ∀ i, (κ b).map (τ i) = κ b := by
  have h𝒞c : (countableBasis X).Countable := countable_countableBasis X
  have hopen : ∀ E ∈ finInter (countableBasis X), IsOpen E := by
    rintro _ ⟨s, rfl⟩
    exact isOpen_biInter_finset fun i _ => isOpen_of_mem_countableBasis i.2
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom (finInter (countableBasis X)) := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := X), (isBasis_countableBasis X).borel_eq_generateFrom]
      exact MeasurableSpace.generateFrom_mono (subset_finInter _)
    · exact MeasurableSpace.generateFrom_le fun E hE => (hopen E hE).measurableSet
  have key : ∀ i, ∀ᵐ b ∂β, ∀ E ∈ finInter (countableBasis X), κ b (τ i ⁻¹' E) = κ b E :=
    fun i => ae_leaf_map_apply_eq h (τ i) (hτ i) (hπτ i) (hmτ i) _ (countable_finInter h𝒞c)
      fun E hE => (hopen E hE).measurableSet
  filter_upwards [hκ, ae_all_iff.2 key] with b hb hkey i
  symm
  refine Measure.ext_of_generateFrom_of_cover_subset
    (T := {E ∈ finInter (countableBasis X) | κ b E ≠ ∞}) hgen (isPiSystem_finInter _)
    (sep_subset _ _) ((countable_finInter h𝒞c).mono (sep_subset _ _)) ?_ (fun s hs => hs.2)
    fun E hE => ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨U, hU, hUfin⟩ := (κ b).finiteAt_nhds x
    obtain ⟨V, hV, hxV, hVU⟩ := (isBasis_countableBasis X).mem_nhds_iff.1 hU
    exact mem_sUnion.2
      ⟨V, ⟨subset_finInter _ hV, ((measure_mono hVU).trans_lt hUfin).ne⟩, hxV⟩
  · rw [Measure.map_apply (hτ i) (hopen E hE).measurableSet, hkey i E hE]

/-- **(B) Lemma 7.7 (independence of the weight), abstract form.**  If `(β, κ)` is a fiber
disintegration of `m` and `w : X → ℝ≥0∞` is a measurable weight with
`c b := ∫⁻ x, w x ∂(κ b)` in `(0, ∞)` for almost every `b`, then
`(β.withDensity c, fun b => (c b)⁻¹ • κ b)` is again a fiber disintegration of `m`, and its
weighted conditional measures `(c b)⁻¹ • (κ b).withDensity w` are probability measures for
almost every `b` (with respect to `β`, hence also with respect to `β.withDensity c`). -/
theorem IsFiberDisintegration.reweight (h : IsFiberDisintegration m π β κ) {w : X → ℝ≥0∞}
    (hw : Measurable w) (hc0 : ∀ᵐ b ∂β, ∫⁻ x, w x ∂(κ b) ≠ 0)
    (hctop : ∀ᵐ b ∂β, ∫⁻ x, w x ∂(κ b) ≠ ∞) :
    IsFiberDisintegration m π (β.withDensity fun b => ∫⁻ x, w x ∂(κ b))
      (fun b => (∫⁻ x, w x ∂(κ b))⁻¹ • κ b) ∧
    ∀ᵐ b ∂β, IsProbabilityMeasure ((∫⁻ x, w x ∂(κ b))⁻¹ • (κ b).withDensity w) := by
  have hc : Measurable fun b => ∫⁻ x, w x ∂(κ b) :=
    (Measure.measurable_lintegral hw).comp h.measurable_kappa
  have hmeas : ∀ E, MeasurableSet E →
      Measurable fun b => ((∫⁻ x, w x ∂(κ b))⁻¹ • κ b) E := fun E hE => by
    simp only [smul_apply, smul_eq_mul]
    exact hc.inv.mul (h.measurable_leaf E hE)
  refine ⟨⟨h.measurable_proj, fun E hE => ?_, fun E hE => ?_, fun b A hA hb => ?_⟩, ?_⟩
  · exact hmeas E hE
  · rw [h.measure_eq E hE, lintegral_withDensity_eq_lintegral_mul β hc (hmeas E hE)]
    refine lintegral_congr_ae ?_
    filter_upwards [hc0, hctop] with b h0 htop
    simp only [Pi.mul_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.mul_inv_cancel_left h0 htop]
  · simp only [smul_apply, smul_eq_mul]
    rw [h.fiber b A hA hb, mul_zero]
  · filter_upwards [hc0, hctop] with b h0 htop
    refine ⟨?_⟩
    simp only [smul_apply, smul_eq_mul]
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ENNReal.inv_mul_cancel h0 htop]

end Disintegration

section Translation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- The set of translations preserving a measure which is finite on compact sets is closed. -/
theorem isClosed_setOf_map_add_right_eq (μ : Measure X) [IsFiniteMeasureOnCompacts μ] :
    IsClosed {a : X | μ.map (fun x => x + a) = μ} := by
  refine isClosed_of_closure_subset fun a ha => ?_
  have hreg : Regular (μ.map fun x => x + a) := Regular.map (Homeomorph.addRight a)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
  rw [integral_map_add_right μ a (h := ⇑f) (map_continuous f)]
  have hcl : IsClosed {b : X | ∫ x, f (x + b) ∂μ = ∫ x, f x ∂μ} :=
    isClosed_eq (continuous_integral_comp_add_right μ f.continuous f.hasCompactSupport)
      continuous_const
  refine hcl.closure_subset_iff.2 (fun b hb => ?_) ha
  have hb' : μ.map (fun x => x + b) = μ := hb
  change ∫ x, f (x + b) ∂μ = ∫ x, f x ∂μ
  rw [← integral_map_add_right μ b (h := ⇑f) (map_continuous f), hb']

/-- **(A'') Lemma 7.8 (genuine invariance), abstract form**: on a finite-dimensional real normed
space `X`, if the translations by a countable set `D` of vectors preserve `m` and the labels,
then almost every leaf measure is invariant under translation by every element of the closure
of `D`. -/
theorem ae_leaf_translation_invariant {B : Type*} [MeasurableSpace B]
    {m : Measure X} {π : X → B} {β : Measure B} [SigmaFinite β] {κ : B → Measure X}
    (h : IsFiberDisintegration m π β κ) (hκ : ∀ᵐ b ∂β, IsLocallyFiniteMeasure (κ b))
    (D : Set X) (hD : D.Countable) (hπD : ∀ v ∈ D, ∀ x, π (x + v) = π x)
    (hmD : ∀ v ∈ D, m.map (· + v) = m) :
    ∀ᵐ b ∂β, ∀ v ∈ closure D, (κ b).map (· + v) = κ b := by
  have : Countable D := hD.to_subtype
  have key := ae_leaf_map_eq h hκ (ι := D) (fun v x => x + (v : X))
    (fun v => measurable_add_const _) (fun v x => hπD v v.2 x) (fun v => hmD v v.2)
  filter_upwards [hκ, key] with b hb hkey v hv
  exact (isClosed_setOf_map_add_right_eq (κ b)).closure_subset_iff.2
    (fun w hw => hkey ⟨w, hw⟩) hv

/-- **(C) The image multiplier along a line is exponential** (Lemma 7.16): if a nonzero locally
finite measure `θ` on a finite-dimensional space satisfies `θ.map (· + t • e) = c t • θ` for all
real `t`, with `0 < c t < ∞`, then `c t = exp (lam * t)` for some real `lam`. -/
theorem exists_exp_multiplier (θ : Measure X) [IsLocallyFiniteMeasure θ] (hθ : θ ≠ 0) (e : X)
    (c : ℝ → ℝ) (hc : ∀ t, 0 < c t)
    (hθc : ∀ t, θ.map (· + t • e) = ENNReal.ofReal (c t) • θ) :
    ∃ lam : ℝ, ∀ t, c t = Real.exp (lam * t) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : C_c(X, ℝ), ∫ x, φ x ∂θ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hθ (Measure.ext_of_integral_eq_on_compactlySupported fun f => by simp [hcon f])
  -- the multiplier acts on integrals of continuous functions
  have hS : ∀ t : ℝ, ∀ g : X → ℝ, Continuous g →
      ∫ x, g (x + t • e) ∂θ = c t * ∫ x, g x ∂θ := by
    intro t g hg
    rw [← integral_map_add_right θ (t • e) hg, hθc t, integral_smul_measure,
      ENNReal.toReal_ofReal (hc t).le, smul_eq_mul]
  -- multiplicativity
  have hmul : ∀ s t, c (s + t) = c s * c t := by
    intro s t
    have h1 := hS (s + t) φ φ.continuous
    have h2 := hS s (fun x => φ (x + t • e)) (by fun_prop)
    have h3 : ∀ x, φ (x + s • e + t • e) = φ (x + (s + t) • e) := fun x => by
      rw [add_smul, add_assoc]
    simp only [h3] at h2
    rw [h1, hS t φ φ.continuous, ← mul_assoc] at h2
    exact mul_right_cancel₀ hφ h2
  -- continuity
  have hcont : Continuous c := by
    have h1 : Continuous fun t : ℝ => ∫ x, φ (x + t • e) ∂θ :=
      (continuous_integral_comp_add_right θ φ.continuous φ.hasCompactSupport).comp
        (continuous_id.smul continuous_const)
    have h2 : c = fun t : ℝ => (∫ x, φ (x + t • e) ∂θ) / ∫ x, φ x ∂θ := by
      funext t
      rw [hS t φ φ.continuous, mul_div_assoc, div_self hφ, mul_one]
    rw [h2]
    exact h1.div_const _
  -- `log ∘ c` is a continuous additive map, hence linear
  let G : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => Real.log (c t)) fun s t => by
    rw [hmul, Real.log_mul (hc s).ne' (hc t).ne']
  have hG : Continuous G := hcont.log fun t => (hc t).ne'
  refine ⟨Real.log (c 1), fun t => ?_⟩
  have h1 : G.toRealLinearMap hG (t • (1 : ℝ)) = t • G.toRealLinearMap hG 1 := map_smul _ _ _
  have h2 : Real.log (c t) = t * Real.log (c 1) := by
    simp only [smul_eq_mul, mul_one, AddMonoidHom.coe_toRealLinearMap] at h1
    exact h1
  rw [mul_comm, ← h2, Real.exp_log (hc t)]

end Translation

end RationalBilliards
