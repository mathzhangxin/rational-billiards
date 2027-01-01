/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.RayAlgebraAtCentre
import RationalBilliards.Sec07_Leaves.SlicingIdentity
import RationalBilliards.Sec07_Leaves.L717_ErgodicityStep

/-!
# The recentering (7.8) and the ray algebra at a stage

Sections 7.4 and 7.5 (tex 2662–2830): two points of one leaf are related in the coordinates (7.7)
by the recentering (7.8) (`Ray717E.recentered_PsiN`), and the projected ray algebra does not change
under a deck change (`Ray717E.prRA_image_eq_of_mapN`). `RayFacts717E` and `ChartFacts717E` list
what the proof of Lemma 7.17 uses.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported BoundedContinuousFunction

namespace RationalBilliards
namespace Ray717E

set_option linter.unusedSectionVars false

open StageForecastV3 Meas77 StratumExp ExperimentCore

section DeckN

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **parameters of a deck change in the coordinates (7.7), with a general linear part on `z`**:
`(h, t, z) ↦ (h + r, a t + b, N z + w)` with `a ≠ 0` and `N` invertible. -/
structure DPar (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  r : ℝ
  a : ℝ
  b : ℝ
  N : Q ≃L[ℝ] Q
  w : Q
  ha : a ≠ 0

/-- the action of a deck parameter on the coordinates `(h, t, z)` -/
def dAct (g : DPar Q) (x : ℝ × ℝ × Q) : ℝ × ℝ × Q :=
  (x.1 + g.r, g.a * x.2.1 + g.b, g.N x.2.2 + g.w)

/-- the inverse parameters -/
noncomputable def DPar.inv (g : DPar Q) : DPar Q where
  r := -g.r
  a := g.a⁻¹
  b := -(g.a⁻¹ * g.b)
  N := g.N.symm
  w := -g.N.symm g.w
  ha := inv_ne_zero g.ha

lemma dAct_inv_dAct (g : DPar Q) (x : ℝ × ℝ × Q) : dAct g.inv (dAct g x) = x := by
  obtain ⟨h, t, z⟩ := x
  simp only [dAct, DPar.inv, map_add, ContinuousLinearEquiv.symm_apply_apply]
  refine Prod.ext (by ring) (Prod.ext ?_ (by simp only [add_neg_cancel_right]))
  field_simp [g.ha]
  ring

lemma continuous_dAct (g : DPar Q) : Continuous (dAct g) := by
  unfold dAct
  have := g.N.continuous
  fun_prop

variable [MeasurableSpace Q] [BorelSpace Q]

lemma measurable_dAct (g : DPar Q) : Measurable (dAct g) := (continuous_dAct g).measurable

/-- the deck parameters of an element of `𝒢` (the case `N = e^{-r}`) -/
noncomputable def DPar.ofG (g : GPar Q) : DPar Q where
  r := g.1.1
  a := g.1.2.1
  b := g.1.2.2.1
  N := ContinuousLinearEquiv.smulLeft (Units.mk0 (Real.exp (-g.1.1)) (Real.exp_pos _).ne')
  w := g.1.2.2.2
  ha := g.2

lemma dAct_ofG (g : GPar Q) (x : ℝ × ℝ × Q) : dAct (DPar.ofG g) x = g • x := by
  rw [GPar.smul_def]
  rfl

/-- the coefficients of the conjugate `g ∘ F ∘ g⁻¹` of the field `F = (r, α, B, D)` by a deck
parameter `g`: `(r, α, a B - α b, N D + r w)`; the projection to `(r, α)` is unchanged -/
noncomputable def adN (g : DPar Q) (F : ℝ × ℝ × ℝ × Q) : ℝ × ℝ × ℝ × Q :=
  (F.1, F.2.1, g.a * F.2.2.1 - F.2.1 * g.b, g.N F.2.2.2 + F.1 • g.w)

lemma prRA_adN (g : DPar Q) (F : ℝ × ℝ × ℝ × Q) : prRA (adN g F) = prRA F := rfl

/-- the flow of the conjugate field is the conjugate flow -/
theorem gAct_fieldFlow_adN (g : DPar Q) (F : ℝ × ℝ × ℝ × Q) (L : ℝ) (y : ℝ × ℝ × Q) :
    gAct (fieldFlow (adN g F) L) (dAct g y) = dAct g (gAct (fieldFlow F L) y) := by
  obtain ⟨r, α, B, D⟩ := F
  obtain ⟨h, t, z⟩ := y
  have h1 := mul_fInt_add_one α L
  have h2 := mul_fInt_add_one (-r) L
  simp only [gAct_fieldFlow, dAct, adN, Prod.mk.injEq]
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination (-g.b : ℝ) * h1
  · have e1 : Real.exp (-(r * L)) = 1 - r * fInt (-r) L := by
      rw [show -(r * L) = -r * L by ring]; linarith
    rw [e1]
    simp only [map_add, map_smul]
    module

/-- a field of the ray algebra conjugated by a deck parameter lies in the ray algebra of the
pushed measure -/
theorem adN_mem_rayAlgebra {Θ : Measure (ℝ × ℝ × Q)} (g : DPar Q) {F : ℝ × ℝ × ℝ × Q}
    (hF : F ∈ rayAlgebra Θ) : adN g F ∈ rayAlgebra (Θ.map (dAct g)) := by
  intro L
  obtain ⟨c, hc0, hct, hc⟩ := hF L
  refine ⟨c, hc0, hct, ?_⟩
  have hg := measurable_dAct g
  rw [Measure.map_map (measurable_gAct' _) hg]
  have e : (gAct (fieldFlow (adN g F) L) ∘ dAct g) = dAct g ∘ gAct (fieldFlow F L) :=
    funext fun y => gAct_fieldFlow_adN g F L y
  rw [e, ← Measure.map_map hg (measurable_gAct' _), hc, Measure.map_smul _ hg.aemeasurable]

lemma prRA_image_subset_mapN {Θ : Measure (ℝ × ℝ × Q)} (g : DPar Q) :
    prRA '' rayAlgebra Θ ⊆ prRA '' rayAlgebra (Θ.map (dAct g)) := by
  rintro _ ⟨F, hF, rfl⟩
  exact ⟨adN g F, adN_mem_rayAlgebra g hF, prRA_adN g F⟩

/-- **The projected ray algebra is unchanged by a deck parameter** (with a general linear part on
`z`): if `Θ₂ = c • g_* Θ₁` with `c` positive and finite, the projections to `(r, α)` of the two ray
algebras agree. -/
theorem prRA_image_eq_of_mapN {Θ₁ Θ₂ : Measure (ℝ × ℝ × Q)} (g : DPar Q) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ⊤) (h : Θ₂ = c • Θ₁.map (dAct g)) :
    prRA '' rayAlgebra Θ₂ = prRA '' rayAlgebra Θ₁ := by
  rw [h, Top21.rayAlgebra_smul _ hc0 hct]
  refine Subset.antisymm ?_ (prRA_image_subset_mapN g)
  have e : (Θ₁.map (dAct g)).map (dAct g.inv) = Θ₁ := by
    rw [Measure.map_map (measurable_dAct _) (measurable_dAct _)]
    have : dAct g.inv ∘ dAct g = id := funext fun x => dAct_inv_dAct g x
    rw [this, Measure.map_id]
  have := prRA_image_subset_mapN (Θ := Θ₁.map (dAct g)) g.inv
  rwa [e] at this

theorem map_prRA_eq_of_mapN [FiniteDimensional ℝ Q] {Θ₁ Θ₂ : Measure (ℝ × ℝ × Q)}
    [IsFiniteMeasureOnCompacts Θ₁] [IsFiniteMeasureOnCompacts Θ₂] (g : DPar Q) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hct : c ≠ ⊤) (h : Θ₂ = c • Θ₁.map (dAct g)) :
    (rayAlgSub Θ₂).map prRA = (rayAlgSub Θ₁).map prRA := by
  apply SetLike.coe_injective
  simp only [Submodule.map_coe, coe_rayAlgSub]
  exact prRA_image_eq_of_mapN g hc0 hct h

end DeckN

section ThetaN

open WitnessLimits Top21

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q] {M : Type*} [MeasurableSpace M] {w : ℕ}

/-- **The recentering formula for extracted measures, for a deck parameter with a general linear
part on `z`** (as `WitnessLimits.theta77_recenter`, whose proof is followed verbatim with
`dAct g` in place of an element of `𝒢`). -/
theorem theta77_recenterN (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M} (hΨ₂ : MeasurableEmbedding Ψ₂)
    {l : Measure M} (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ]
    (h77 : l = (Θ.prod volume).map Ψ₁)
    (g : DPar Q) (A : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) (hA : LinearMap.det A ≠ 0)
    (b : ℝ × ℝ × Q → Fin w → ℝ) (hb : Measurable b)
    (hsub : ∀ v u, Ψ₁ (v, u) = Ψ₂ (dAct g v, A u + b v)) :
    theta77 φ Ψ₂ l = ENNReal.ofReal |(LinearMap.det A)⁻¹| • Θ.map (dAct g) := by
  have hAm : Measurable A := (LinearMap.continuous_of_finiteDimensional A).measurable
  have hgm : Measurable (dAct g) := measurable_dAct g
  set T : (ℝ × ℝ × Q) × (Fin w → ℝ) → (ℝ × ℝ × Q) × (Fin w → ℝ) :=
    fun z => (dAct g z.1, A z.2 + b z.1) with hTdef
  have hT : Measurable T := (hgm.comp measurable_fst).prodMk
    ((hAm.comp measurable_snd).add (hb.comp measurable_fst))
  have hΨ : Ψ₁ = Ψ₂ ∘ T := funext fun z => hsub z.1 z.2
  have hl : l.comap Ψ₂ = (Θ.prod volume).map T := by
    rw [h77, hΨ, ← Measure.map_map hΨ₂.measurable hT, hΨ₂.comap_map]
  set c := ENNReal.ofReal |(LinearMap.det A)⁻¹|
  have hext : extract φ ((Θ.prod volume).map T) = c • Θ.map (dAct g) := by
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
        φ z.2) (T (v, u)) = (dAct g ⁻¹' S).indicator (fun _ => c) v := by
      intro v
      by_cases hv : dAct g v ∈ S
      · simp only [hTdef, indicator, mem_preimage, hv, ↓reduceIte]
        rw [lintegral_comp_affine φ hφ A hA, hφ1, mul_one]
      · simp only [hTdef, indicator, mem_preimage, hv, ↓reduceIte, lintegral_zero]
    simp_rw [hin]
    rw [lintegral_indicator_const (hgm hS), smul_apply, Measure.map_apply hgm hS, smul_eq_mul]
  have hfin : IsFiniteMeasureOnCompacts (c • Θ.map (dAct g)) := by
    have : IsFiniteMeasureOnCompacts (Θ.map (dAct g)) := by
      refine ⟨fun K hK => ?_⟩
      rw [Measure.map_apply hgm hK.measurableSet]
      have hsub' : dAct g ⁻¹' K ⊆ dAct g.inv '' K := fun x hx =>
        ⟨dAct g x, hx, dAct_inv_dAct g x⟩
      exact (measure_mono hsub').trans_lt ((hK.image (continuous_dAct _)).measure_lt_top)
    exact IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  unfold theta77
  rw [hl, hext]
  simp only [hfin, ↓reduceIte]

/-- **Deck changes with a general linear part on `z` leave the projected ray algebra unchanged**:
if the leaf at the second center is a positive finite multiple of the transport `σ_* l` of the leaf
`l` at the first center, and the deck change acts on coordinates by
`(v, u) ↦ (dAct g v, A u + b v)`, the projections to `(r, α)` of the two ray algebras agree. -/
theorem map_prRA_theta77_deckN (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ)
    (hφ1 : ∫⁻ u, φ u = 1) {Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M}
    (hΨ₁ : MeasurableEmbedding Ψ₁) (hΨ₂ : MeasurableEmbedding Ψ₂) {l l₂ : Measure M}
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ l = c₀ • ((theta77 φ Ψ₁ l).prod volume).map Ψ₁)
    (σ : M ≃ᵐ M) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) (hl₂ : l₂ = c • l.map σ)
    (g : DPar Q) (A : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) (hA : LinearMap.det A ≠ 0)
    (b : ℝ × ℝ × Q → Fin w → ℝ) (hb : Measurable b)
    (hsub : ∀ v u, σ (Ψ₁ (v, u)) = Ψ₂ (dAct g v, A u + b v)) :
    (rayAlgSub (theta77 φ Ψ₂ l₂)).map prRA = (rayAlgSub (theta77 φ Ψ₁ l)).map prRA := by
  obtain ⟨c₀, hc₀, hl⟩ := h77
  have hth := theta77_map_comp φ hΨ₁ σ l
  by_cases h0 : c₀ = 0
  · have hl0 : l = 0 := by rw [hl, h0, zero_smul]
    have hl20 : l₂ = 0 := by rw [hl₂, hl0, Measure.map_zero, smul_zero]
    refine map_prRA_eq_of_mapN g one_ne_zero ENNReal.one_ne_top ?_
    rw [hl20, hl0, theta77_zero, theta77_zero, Measure.map_zero, smul_zero]
  have hl' : l.map σ = ((c₀ • theta77 φ Ψ₁ l).prod volume).map (σ ∘ Ψ₁) := by
    conv_lhs => rw [hl]
    rw [Measure.map_smul _ σ.measurable.aemeasurable, Measure.map_map σ.measurable hΨ₁.measurable,
      Measure.prod_smul_left, Measure.map_smul _ (σ.measurable.comp hΨ₁.measurable).aemeasurable]
  have := IsFiniteMeasureOnCompacts.smul (theta77 φ Ψ₁ l) hc₀
  have h := theta77_recenterN φ hφ hφ1 hΨ₂ (c₀ • theta77 φ Ψ₁ l) hl' g A hA b hb
    (fun v u => hsub v u)
  rw [Measure.map_smul _ (measurable_dAct g).aemeasurable, smul_smul] at h
  have h2 : theta77 φ Ψ₂ l₂ = (c * (ENNReal.ofReal |(LinearMap.det A)⁻¹| * c₀)) •
      (theta77 φ Ψ₁ l).map (dAct g) := by
    rw [hl₂, theta77_smul φ Ψ₂ _ hc0 hct, h, smul_smul]
  refine map_prRA_eq_of_mapN g ?_ ?_ h2
  · refine mul_ne_zero hc0 (mul_ne_zero ?_ h0)
    exact (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero hA))).ne'
  · exact ENNReal.mul_ne_top hct (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc₀)

end ThetaN

end Ray717E

namespace Thm18
namespace Ray717E

set_option linter.unusedSectionVars false

open Dynamics Moduli GeomCoords StratumInputs LabelMeas StratumExp ExperimentCore
open Centered Units2 SectionToBox Glue18 Meas77 RaysV3 StageForecastV3 BackwardMoments
open _root_.RationalBilliards.Ray717E

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-! ### 2. Generic points on the leaves -/

/-- **A conull set of generic points, carried by almost every leaf** ("Generic points here can be
chosen after the parameter, by taking a conull set on the entire larger coset first"): the points
of the cover over generic, single-branch points of `η`, on complete components. -/
theorem exists_genT (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {B : Type*} [MeasurableSpace B] {qc : I.G.Mt → B} {νc : Measure B}
    {lc : B → Measure I.G.Mt} (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc) :
    ∃ GenT : Set I.G.Mt, MeasurableSet GenT ∧
      (∀ p ∈ GenT, I.G.comp p ∈ I.G.completeC ∧ I.G.pr p ∈ I.G.Ωs ∧
        IsPositiveGeneric η (I.G.pr p)) ∧
      ∀ᵐ p ∂(I.G.lift η), lc (qc p) GenTᶜ = 0 := by
  have : TopologicalSpace.PseudoMetrizableSpace (unitAreaLocus A) := by
    have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
    infer_instance
  obtain ⟨Gen₀, hGen₀m, hGen₀, hGen₀ae⟩ := StratumSym.exists_genericSet η
  set Gen : Set (unitAreaLocus A) := Gen₀ ∩ I.G.Ωs with hGendef
  have hGenm : MeasurableSet Gen := hGen₀m.inter I.G.measurableSet_Ωs
  have hGen : ∀ᵐ x ∂η, x ∈ Gen := hGen₀ae.and hgood |>.mono fun x h => ⟨h.1, h.2.1⟩
  set GenT : Set I.G.Mt := I.G.pr ⁻¹' Gen ∩ I.G.comp ⁻¹' I.G.completeC with hGenT
  have hGenTm : MeasurableSet GenT := (I.G.pr_cont.measurable hGenm).inter
    (I.G.measurable_comp I.G.measurableSet_completeC)
  have hGenT0 : I.G.lift η GenTᶜ = 0 := by
    rw [I.G.lift_apply η _ hGenTm.compl]
    refine (lintegral_congr_ae ((hGen.and hC).mono fun x hx => ?_)).trans lintegral_zero
    have he : I.G.pr ⁻¹' {x} ∩ GenTᶜ = ∅ := by
      ext p
      simp only [hGenT, mem_inter_iff, mem_preimage, mem_singleton_iff, mem_compl_iff,
        mem_empty_iff_false, iff_false, not_and]
      intro hp h1
      rw [hp] at h1
      exact h1 hx.1 (hx.2 p hp)
    rw [he, Set.encard_empty]
    rfl
  have hleafGen : ∀ᵐ b ∂νc, lc b GenTᶜ = 0 := by
    rw [hdis.measure_eq _ hGenTm.compl] at hGenT0
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf _ hGenTm.compl)).1 hGenT0
  refine ⟨GenT, hGenTm, fun p hp => ⟨hp.2, hp.1.2, hGen₀ _ hp.1.1⟩, ?_⟩
  exact hdis.ae_of_ae_base (hdis.measurable_leaf _ hGenTm.compl (measurableSet_singleton 0))
    hleafGen

/-! ### 3. The field `r = 1`: slice agreement and "`ξ_0 ≠ 0` almost surely" -/

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- **Agreement of `g_1` with `a_1 R_z` where the time component of the field vanishes** (tex
2806–2808, 2750–2751, 2762–2765).  For a field `F = (1, α, B, D)` read in the coordinates `Ψ` of
one enlarged fiber, its spatial component at the point with coordinates `(h, t, z)` is
`ξ = e^h (B + α t)` ("`ξ_j = e^h (B + α t)`", tex 2750). At every point where `ξ = 0`, the time-one
map `g_1` lifted fixing `u` ("Lift `g_L` fixing `u` in one frame chosen for the entire enlarged
fiber", tex 2762) moves the point by `a_1 R_z` for some `z ∈ K` ("`g_1` at a generic center with
`ξ_0 = 0` gives another generic point related by `a_1 R_z`", tex 2807).  This is a statement about
the coordinates only, true for every vector `F` (`sliceAgree1_PsiN`), not about the ray. -/
def SliceAgree1 {w : ℕ} (Ψ : (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt) (F : ℝ × ℝ × ℝ × Q) : Prop :=
  ∀ x u, F.2.1 * x.2.1 + F.2.2.1 = 0 → ∃ z ∈ I.G.V.K,
    SL2.aSL 1 • I.G.Rwc z (Ψ (x, u)) = Ψ (gAct (fieldFlow F 1) x, u)

omit [FiniteDimensional ℝ Q] in
/-- the lift `(x, u) ↦ (g x, u)` of a ray-preserving map multiplies `Θ ⊗ du` by the ray constant -/
lemma map_prod_lift {w : ℕ} (Θ : Measure (ℝ × ℝ × Q)) [SFinite Θ] {g' : ℝ × ℝ × Q → ℝ × ℝ × Q}
    (hg : Measurable g') {c : ℝ≥0∞} (hc : Θ.map g' = c • Θ) :
    (Θ.prod (volume : Measure (Fin w → ℝ))).map (fun y => (g' y.1, y.2)) =
      c • Θ.prod (volume : Measure (Fin w → ℝ)) := by
  have h := map_prod_fibered_affine (w := w) Θ hg (LinearEquiv.refl ℝ _) (b := fun _ => 0)
    measurable_const
  simp only [LinearEquiv.refl_apply, add_zero] at h
  rw [h, hc, Measure.prod_smul_left, smul_smul]
  have : LinearMap.det ((LinearEquiv.refl ℝ (Fin w → ℝ) : (Fin w → ℝ) ≃ₗ[ℝ] (Fin w → ℝ)) :
      (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) = 1 := LinearMap.det_id
  rw [this, inv_one, abs_one, ENNReal.ofReal_one, one_mul]

/-- **"Here `ξ_0 ≠ 0` almost surely", in the frame of the fiber** (tex 2806–2808): at almost every
center `p`, for a field `F = (1, α, B, D)` of the ray algebra of `Θ_p` whose time-one map agrees
with `a_1 R_z` wherever its spatial component vanishes (`SliceAgree1`), the set of points of the
fiber where that component vanishes is `Θ_p`-null.

Proof (the paper's): `g_1` preserves the ray, so its lift fixing `u` preserves the measure class of
`Θ_p ⊗ du`, hence of the leaf by (7.7).  If the slice `{α t + B = 0}` had positive mass, some point
of it and its image would both be generic, and they are related by `a_1 R_z`: impossible by
Lemma 5.5 (`lem:genericpair`) with Lemma 7.3 (`false_of_genericPair_diag`).

Hypotheses: `hR` (G), `η` (D), `h73` (Lemma 7.3), `hgood` (Section 7b), `hC` (Lemma 7.2 a.s.),
`hdis` (D), `Ψ, hΨ` (D), `h77` ((7.7)). -/
theorem ae_slice_null_one (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (h73 : ∀ s : ℝ, s ≠ 0 → ∀ z ∈ I.G.V.K, ∀ R : I.G.RelTransDomain z,
      η.map (fun x => SL2.aSL s • R.map x) ≠ η)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {B : Type*} [MeasurableSpace B] {qc : I.G.Mt → B} {νc : Measure B}
    {lc : B → Measure I.G.Mt} (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc)
    (Θ : I.G.Mt → Measure (ℝ × ℝ × Q)) [∀ p, IsFiniteMeasureOnCompacts (Θ p)] {w : ℕ}
    (Ψ : I.G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt) (hΨ : ∀ p, Measurable (Ψ p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qc p) = c • ((Θ p).prod (volume : Measure (Fin w → ℝ))).map (Ψ p)) :
    ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × Q, F.1 = 1 → F ∈ rayAlgebra (Θ p) →
      SliceAgree1 I (Ψ p) F → Θ p {x | F.2.1 * x.2.1 + F.2.2.1 = 0} = 0 := by
  obtain ⟨GenT, hGm, hGen, hGae⟩ := exists_genT I η hgood hC hdis
  filter_upwards [hGae, hdis.ae_leaf_ne_zero, h77] with p hpG hp0 ⟨c, hc⟩ F hF1 hFa hag
  by_contra hS
  set ν := (Θ p).prod (volume : Measure (Fin w → ℝ)) with hν
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hp0 hc
  -- the generic set has full `ν`-measure in coordinates
  have hN0 : ν (Ψ p ⁻¹' GenTᶜ) = 0 := by
    rw [hc, smul_apply, Measure.map_apply (hΨ p) hGm.compl, smul_eq_mul] at hpG
    exact (mul_eq_zero.1 hpG).resolve_left hc0
  -- the lift of `g_1` preserves the `ν`-null sets
  set g1 := gAct (fieldFlow F 1) with hg1
  have hg1m : Measurable g1 := measurable_gAct' _
  obtain ⟨c₁, -, -, hc₁⟩ := hFa 1
  set Φ : (ℝ × ℝ × Q) × (Fin w → ℝ) → (ℝ × ℝ × Q) × (Fin w → ℝ) := fun y => (g1 y.1, y.2)
  have hΦm : Measurable Φ := (hg1m.comp measurable_fst).prodMk measurable_snd
  have hΦ : ν.map Φ = c₁ • ν := map_prod_lift (Θ p) hg1m hc₁
  have hN1 : ν (Φ ⁻¹' (Ψ p ⁻¹' GenTᶜ)) = 0 := by
    rw [← Measure.map_apply hΦm ((hΨ p) hGm.compl), hΦ, smul_apply, hN0, smul_zero]
  -- the slice has positive `ν`-measure
  set S : Set (ℝ × ℝ × Q) := {x | F.2.1 * x.2.1 + F.2.2.1 = 0}
  have hSm : MeasurableSet S :=
    measurableSet_eq_fun ((measurable_const.mul (measurable_fst.comp measurable_snd)).add
      measurable_const) measurable_const
  have hvol : (volume : Measure (Fin w → ℝ)) univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero]; exact NeZero.ne _
  have hpos : ν (S ×ˢ univ) ≠ 0 := by
    rw [hν, Measure.prod_prod]
    exact mul_ne_zero hS hvol
  obtain ⟨y, hyS, hy⟩ : (S ×ˢ univ \ (Ψ p ⁻¹' GenTᶜ ∪ Φ ⁻¹' (Ψ p ⁻¹' GenTᶜ))).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hemp
    exact hpos (measure_mono_null hemp (measure_union_null hN0 hN1))
  have h1 : Ψ p y ∈ GenT := by
    by_contra h; exact hy (Or.inl h)
  have h2 : Ψ p (Φ y) ∈ GenT := by
    by_contra h; exact hy (Or.inr h)
  obtain ⟨z, hz, hzeq⟩ := hag y.1 y.2 hyS.1
  have h2' : SL2.aSL 1 • I.G.Rw z (Ψ p y) ∈ GenT := by
    rw [← I.G.Rwc_of_complete (hGen _ h1).1]
    have e : (y.1, y.2) = y := rfl
    rw [e] at hzeq
    rw [hzeq]
    exact h2
  exact I.false_of_genericPair_diag hR η h73 hgood hC one_ne_zero hz (hGen _ h1).1
    (hGen _ h1).2.1 (hGen _ h1).2.2 (hGen _ h2').2.2

/-! ### 4. The field `r = 0`, `α = 1`: slice agreement and `ζ_0 = 0` -/

/-- **Agreement of `g_L` with a relative translation along `Q` where the time component of the
field vanishes** (tex 2800–2802, 2750–2751).  For a field `F = (0, 1, B, D)` in the coordinates `Ψ`
of one enlarged fiber, its spatial components at the point `(h, t, z)` are `ξ = e^h (t + B)`,
`ζ = e^h D`.  At every point where `ξ = 0`, the flow `g_L` lifted fixing `u` acts by the relative
translation `R_{L ζ}` ("For each rational `L` the flow at index zero now acts at the given center
by `R_{L ζ_0}`", tex 2800): there is `c ≠ 0` (the factor `e^h`) with `g_L = R_{ι_Q (c L D)}` at
that point, for all `L`.  A statement about the coordinates only, true for every vector `F`
(`sliceAgree0_PsiN`). -/
def SliceAgree0 {w : ℕ} (ιQ : Q →ₗ[ℝ] (Fin I.G.V.dV → ℝ))
    (Ψ : (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt) (F : ℝ × ℝ × ℝ × Q) : Prop :=
  ∀ x u, x.2.1 + F.2.2.1 = 0 → ∃ c : ℝ, c ≠ 0 ∧ ∀ L : ℝ,
    I.G.Rwc (ιQ ((c * L) • F.2.2.2)) (Ψ (x, u)) = Ψ (gAct (fieldFlow F L) x, u)

/-- **"Lemma 5.5 for all rational `L` gives `ζ_0 ∈ S ∩ Q = 0`", in the frame of the fiber**
(tex 2800–2802): at almost every center `p`, for a field `F = (0, 1, B, D)` of the ray algebra of
`Θ_p ≠ 0` such that `Θ_p` is carried by the slice `{t + B = 0}` where the spatial component `ξ`
vanishes ("Hence `ξ_0 = 0` almost surely"), and whose flow agrees there with `R_{L ζ}`
(`SliceAgree0`), we have `D = 0`.

Proof: the lifts of `g_L` (`L` rational) preserve the measure class of `Θ_p ⊗ du` (ray invariance),
hence of the leaf by (7.7); choose one point of the slice which is generic together with all its
images; Lemma 5.5 (`mem_relStabGroup_of_genericPair`) puts every `ι_Q (c L D)` in the relative
stabilizer; closedness of the stabilizer and `Q ∩ S = 0` give `c D = 0`.

Hypotheses: `hdeck, hR, I7` (G), `η` (D), `hgood, hC`, `ιQ, hιQ, hιQK, hQS` (D: Definition 7.4,
`Q = K ⊖ S`), `hdis` (D), `Ψ, hΨ` (D), `h77` ((7.7)). -/
theorem ae_zeta_zero_of_slice (I7 : Sec7Inputs I.G) (hdeck : I.G.DeckPermutesComponents)
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (ιQ : Q →ₗ[ℝ] (Fin I.G.V.dV → ℝ)) (hιQ : Function.Injective ιQ)
    (hιQK : ∀ q, ιQ q ∈ I.G.V.K) (hQS : LinearMap.range ιQ ⊓ I.relStab η = ⊥)
    {B : Type*} [MeasurableSpace B] {qc : I.G.Mt → B} {νc : Measure B}
    {lc : B → Measure I.G.Mt} (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc)
    (Θ : I.G.Mt → Measure (ℝ × ℝ × Q)) [∀ p, IsFiniteMeasureOnCompacts (Θ p)] {w : ℕ}
    (Ψ : I.G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt) (hΨ : ∀ p, Measurable (Ψ p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lc (qc p) = c • ((Θ p).prod (volume : Measure (Fin w → ℝ))).map (Ψ p)) :
    ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × Q, F.1 = 0 → F.2.1 = 1 → F ∈ rayAlgebra (Θ p) →
      Θ p ≠ 0 → Θ p {x | x.2.1 + F.2.2.1 ≠ 0} = 0 → SliceAgree0 I ιQ (Ψ p) F →
      F.2.2.2 = 0 := by
  obtain ⟨GenT, hGm, hGen, hGae⟩ := exists_genT I η hgood hC hdis
  filter_upwards [hGae, hdis.ae_leaf_ne_zero, h77] with p hpG hp0 ⟨c, hc⟩ F hF0 hF1 hFa hΘ0
    hsl hag
  set ν := (Θ p).prod (volume : Measure (Fin w → ℝ)) with hν
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hp0 hc
  have hN0 : ν (Ψ p ⁻¹' GenTᶜ) = 0 := by
    rw [hc, smul_apply, Measure.map_apply (hΨ p) hGm.compl, smul_eq_mul] at hpG
    exact (mul_eq_zero.1 hpG).resolve_left hc0
  set Φ : ℚ → (ℝ × ℝ × Q) × (Fin w → ℝ) → (ℝ × ℝ × Q) × (Fin w → ℝ) :=
    fun L y => (gAct (fieldFlow F L) y.1, y.2)
  have hΦm : ∀ L, Measurable (Φ L) := fun L =>
    ((measurable_gAct' _).comp measurable_fst).prodMk measurable_snd
  have hN1 : ∀ L : ℚ, ν (Φ L ⁻¹' (Ψ p ⁻¹' GenTᶜ)) = 0 := by
    intro L
    obtain ⟨c₁, -, -, hc₁⟩ := hFa L
    have hΦ : ν.map (Φ L) = c₁ • ν := map_prod_lift (Θ p) (measurable_gAct' _) hc₁
    rw [← Measure.map_apply (hΦm L) ((hΨ p) hGm.compl), hΦ, smul_apply, hN0, smul_zero]
  set S : Set (ℝ × ℝ × Q) := {x | x.2.1 + F.2.2.1 ≠ 0}
  have hNS : ν (S ×ˢ univ) = 0 := by
    rw [hν, Measure.prod_prod, hsl, zero_mul]
  have hνne : ν univ ≠ 0 := by
    rw [hν, ← univ_prod_univ, Measure.prod_prod]
    refine mul_ne_zero (fun h => hΘ0 (Measure.measure_univ_eq_zero.1 h)) ?_
    rw [Ne, Measure.measure_univ_eq_zero]; exact NeZero.ne _
  obtain ⟨y, hy⟩ : (S ×ˢ univ ∪ Ψ p ⁻¹' GenTᶜ ∪ ⋃ L : ℚ, Φ L ⁻¹' (Ψ p ⁻¹' GenTᶜ))ᶜ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    refine hνne ?_
    rw [← hemp]
    exact measure_union_null (measure_union_null hNS hN0) (measure_iUnion_null hN1)
  simp only [mem_compl_iff, mem_union, mem_iUnion, not_or, not_exists] at hy
  obtain ⟨⟨hyS, hyG⟩, hyL⟩ := hy
  have hyS' : y.1.2.1 + F.2.2.1 = 0 := by
    by_contra h; exact hyS ⟨h, mem_univ _⟩
  have h1 : Ψ p y ∈ GenT := by
    by_contra h; exact hyG h
  obtain ⟨c', hc', hag'⟩ := hag y.1 y.2 hyS'
  have hmem : ∀ L : ℚ, ιQ ((c' * L) • F.2.2.2) ∈ I.relStabGroup η := by
    intro L
    have h2 : Ψ p (Φ L y) ∈ GenT := by
      by_contra h; exact hyL L h
    have e : Ψ p (Φ L y) = I.G.Rw (ιQ ((c' * L) • F.2.2.2)) (Ψ p y) := by
      rw [← I.G.Rwc_of_complete (hGen _ h1).1]
      exact (hag' L).symm
    rw [e] at h2
    exact I.mem_relStabGroup_of_genericPair hdeck hR η hgood hC (hιQK _) (hGen _ h1).1
      (hGen _ h1).2.1 (hGen _ h1).2.2 (hGen _ h2).2.1 (hGen _ h2).2.2
  have hz : c' • F.2.2.2 = 0 := by
    refine eq_zero_of_rat_smul_mem_stabilizer (I.relStabGroup η) (I.isClosed_relStabGroup I7 η)
      (LinearMap.toContinuousLinearMap ιQ) (fun q hq => ?_) (c' • F.2.2.2) (fun L => ?_)
    · have h2 : ιQ q ∈ LinearMap.range ιQ ⊓ I.relStab η := ⟨⟨q, rfl⟩, hq⟩
      rw [hQS, Submodule.mem_bot] at h2
      exact hιQ (h2.trans (map_zero ιQ).symm)
    · have := hmem L
      show ιQ ((L : ℝ) • c' • F.2.2.2) ∈ I.relStabGroup η
      rwa [smul_smul, mul_comm]
  exact (smul_eq_zero.1 hz).resolve_left hc'

/-! ### 5. The slice agreements hold for the stage coordinates (7.7) -/

section PsiN

variable {I} {dw dq : ℕ}

/-- **`SliceAgree1` holds for the coordinates (7.7), for every vector `F = (1, α, B, D)`**: on
the slice `α t + B = 0` the time component is fixed by `g_1`, and the change of `z` is the
relative translation `R_{ι_Q v}`, which is `z ↦ z + e^{-h} v` in the coordinates (7.7)
(`RayStage.Rwc_PsiN`).  Hypotheses (D): `NFrame` at the center; the frame of `Q` lies in `K`
("`z ∈ Q`", `Q = K ⊖ S`). -/
theorem sliceAgree1_PsiN {D : I.CoordData dw dq} {p : I.G.Mt} (hp : NFrame D p)
    (hQK : ∀ v, D.ιQ *ᵥ v ∈ I.G.V.K) {α B : ℝ} {d : Fin dq → ℝ} :
    SliceAgree1 I (PsiN D p) ((1 : ℝ), α, B, d) := by
  rintro ⟨h, t, z⟩ u hs
  simp only at hs
  set v : Fin dq → ℝ := Real.exp h • (Real.exp (-1) • z + fInt (-1) 1 • d - z)
  refine ⟨D.ιQ *ᵥ v, hQK v, ?_⟩
  rw [RayStage.Rwc_PsiN hp (hQK v), RayStage.aSL_smul_PsiN', gAct_fieldFlow]
  have h1 := mul_fInt_add_one α 1
  have ht : Real.exp (α * 1) * t + fInt α 1 * B = t := by
    rw [← h1]; linear_combination fInt α 1 * hs
  have hz : z + Real.exp (-h) • v = Real.exp (-(1 * 1)) • z + fInt (-1) 1 • d := by
    simp only [v, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, mul_one]
    abel
  simp only [mul_one] at ht hz ⊢
  rw [ht, hz]

/-- **`SliceAgree0` holds for the coordinates (7.7), for every vector `F = (0, 1, B, D)`**, with
`c = e^h`: on the slice `t + B = 0` the flow `g_L` fixes `(h, t)` and moves `z` by `L D`, which is
the relative translation `R_{ι_Q (e^h L D)}` (`RayStage.Rwc_PsiN`).  Hypotheses (D) as in
`sliceAgree1_PsiN`. -/
theorem sliceAgree0_PsiN {D : I.CoordData dw dq} {p : I.G.Mt} (hp : NFrame D p)
    (hQK : ∀ v, D.ιQ *ᵥ v ∈ I.G.V.K) {B : ℝ} {d : Fin dq → ℝ} :
    SliceAgree0 I D.ιQ.mulVecLin (PsiN D p) ((0 : ℝ), (1 : ℝ), B, d) := by
  rintro ⟨h, t, z⟩ u hs
  simp only at hs
  refine ⟨Real.exp h, (Real.exp_pos h).ne', fun L => ?_⟩
  simp only [Matrix.mulVecLin_apply]
  rw [RayStage.Rwc_PsiN hp (hQK _), gAct_fieldFlow]
  have h1 : fInt 1 L + 1 = Real.exp L := by simpa using mul_fInt_add_one 1 L
  have ht : Real.exp L * t + fInt 1 L * B = t := by
    rw [← h1]; linear_combination fInt 1 L * hs
  simp only [zero_mul, add_zero, neg_zero, Real.exp_zero, one_smul, fInt_zero_left,
    smul_smul, ← mul_assoc, ← Real.exp_add, neg_add_cancel, one_mul]
  rw [ht]

end PsiN

/-! ### 6. Recentering (7.8): from the frame of the fiber to almost every center -/

/-- **The recentering relation between the coordinates of two centers of one fiber** (D/G:
"Substitution gives the change of coordinates (7.8) … Thus (7.8) compares any two retained centers
on a fiber", tex 2694–2708): the same point has coordinates `(v, u)` at the first center and
`(g v, A u + b v)` at the second, with `g ∈ 𝒢`, `A` invertible, `b` measurable. This is the shape
of the field `hUfree`. -/
def Recentered {M : Type*} {w : ℕ} (Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M) : Prop :=
  ∃ (g' : StageForecastV3.GPar Q) (A' : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ))
    (b : ℝ × ℝ × Q → Fin w → ℝ),
    LinearMap.det A' ≠ 0 ∧ Measurable b ∧ ∀ v u, Ψ₁ (v, u) = Ψ₂ (g' • v, A' u + b v)

omit [FiniteDimensional ℝ Q] in
/-- **A field read at a recentered point** (`adF`, (7.8)): if the second center has coordinates
`(x, u)` at the first and is the origin of its own (centered) coordinates, a field `(r, α, B, D)`
of the ray at the first center becomes a field `(r, α, a (B + α t), D')` of the ray at the second
center, with `a ≠ 0` and `t = x.2.1`: the time coefficient at the new origin is a nonzero multiple
of the time component `B + α t` of the field at that point. -/
theorem recenter_field [FiniteDimensional ℝ Q] {M : Type*} [MeasurableSpace M] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M} (hΨ₂ : MeasurableEmbedding Ψ₂) {l : Measure M}
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ l = c₀ • ((theta77 φ Ψ₁ l).prod volume).map Ψ₁)
    (hrec : Recentered Ψ₁ Ψ₂) {x : ℝ × ℝ × Q} {u u₀ : Fin w → ℝ} (hcen : Ψ₂ (0, u₀) = Ψ₁ (x, u))
    {F : ℝ × ℝ × ℝ × Q} (hF : F ∈ rayAlgebra (theta77 φ Ψ₁ l)) :
    ∃ a : ℝ, a ≠ 0 ∧ ∃ D' : Q,
      (F.1, F.2.1, a * (F.2.2.1 + F.2.1 * x.2.1), D') ∈ rayAlgebra (theta77 φ Ψ₂ l) := by
  obtain ⟨g', A', b, hA, hb, hsub⟩ := hrec
  have hray := WitnessLimits.ray_theta77_recenter φ hφ hφ1 hΨ₂ h77 g' A' hA b hb hsub
  rw [smul_ray] at hray
  obtain ⟨c, hc0, hct, hc⟩ := Quotient.exact (s := raySetoid Q) hray
  have hx : g' • x = 0 := by
    have h1 : Ψ₂ (g' • x, A' u + b x) = Ψ₂ (0, u₀) := by rw [← hsub, hcen]
    exact congrArg Prod.fst (hΨ₂.injective h1)
  rw [GPar.smul_def] at hx
  have ht : g'.1.2.1 * x.2.1 + g'.1.2.2.1 = 0 := congrArg (fun y => y.2.1) hx
  refine ⟨g'.1.2.1, g'.2, (Top21.adF g'.1 F).2.2.2, ?_⟩
  have hmem := Top21.adF_mem_rayAlgebra (g := g'.1) hF
  rw [← Top21.rayAlgebra_smul _ hc0 hct, ← hc] at hmem
  have e : Top21.adF g'.1 F =
      (F.1, F.2.1, g'.1.2.1 * (F.2.2.1 + F.2.1 * x.2.1), (Top21.adF g'.1 F).2.2.2) := by
    simp only [Top21.adF, Prod.mk.injEq, true_and, and_true]
    linear_combination (-F.2.1) * ht
  rwa [e] at hmem

/-- **An almost sure property of the points is found on almost every nonzero leaf**: for
`β`-almost every label with a nonzero leaf there is a point of its fiber with the property. -/
theorem ae_base_exists {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B]
    [MeasurableSingletonClass B] {m : Measure Y} {π : Y → B} {β : Measure B} {κ : B → Measure Y}
    (h : IsFiberDisintegration m π β κ) {P : Y → Prop} (hP : ∀ᵐ x ∂m, P x) :
    ∀ᵐ b ∂β, κ b ≠ 0 → ∃ x, π x = b ∧ P x := by
  set N := toMeasurable m {x | ¬ P x}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : m N = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 hP
  rw [h.measure_eq _ hNm] at hN0
  filter_upwards [(lintegral_eq_zero_iff (h.measurable_leaf _ hNm)).1 hN0] with b hb hκ
  by_contra hno
  push Not at hno
  have hf : κ b (π ⁻¹' {b}ᶜ) = 0 := h.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp)
  apply hκ
  refine Measure.measure_univ_eq_zero.1 (measure_mono_null (fun x _ => ?_)
    (measure_union_null hb hf))
  by_cases hx : π x = b
  · left
    exact subset_toMeasurable m _ (show ¬ P x from fun hPx => hno x hx hPx)
  · right
    exact hx

/-- the leaf through `p` is carried by the fiber of `p` -/
lemma ae_leaf_fiber {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B]
    [MeasurableSingletonClass B] {m : Measure Y} {π : Y → B} {β : Measure B} {κ : B → Measure Y}
    (h : IsFiberDisintegration m π β κ) (p : Y) : ∀ᵐ p' ∂κ (π p), π p' = π p := by
  rw [ae_iff]
  exact h.fiber (π p) {π p}ᶜ (measurableSet_singleton _).compl (by simp)

/-- under (7.7) with a nonzero constant, leaf-almost sure properties hold at `Θ ⊗ du`-almost every
coordinate point -/
lemma ae_coords_of_ae_leaf {M : Type*} [MeasurableSpace M] {w : ℕ} {l : Measure M}
    {ν : Measure ((ℝ × ℝ × Q) × (Fin w → ℝ))} {Ψ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M}
    (hΨ : Measurable Ψ) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hl : l = c • ν.map Ψ) {P : M → Prop}
    (hP : ∀ᵐ y ∂l, P y) : ∀ᵐ y ∂ν, P (Ψ y) := by
  rw [hl, Measure.ae_ennreal_smul_measure_iff hc0] at hP
  exact ae_of_ae_map hΨ.aemeasurable hP

/-- **"Here `ξ_0 ≠ 0` almost surely" at almost every center** (tex 2806–2808), for a measurable
choice `Fv` of the field over `(1, α)`: its time coefficient at the (centered) origin is nonzero
almost surely.  Proof: at a good center `p`, every point `p'` of the leaf with vanishing
coefficient lies, by (7.8) (`recenter_field`) and the triviality of the kernel at `p'`, on the
slice `{α t + B = 0}` of the frame at `p`, which is `Θ_p`-null (`hslice`, from
`ae_slice_null_one`); so the leaf gives it mass zero, and so does the counting lift.

Hypotheses: `hdis` (D, with measurable singletons of the index); `φ` (D); `hΨe` (G: the coordinates
are a measurable embedding); `h77fin` ((7.7) with a finite constant); `hcen` (D: "For almost every
center, use its centered ray", tex 2711: the coordinates of `p` are centered at `p`); `hrec` (D/G:
(7.8) between centers of one fiber); `hker` (the kernel of the projection to `(r, α)` is trivial,
premise of `Lemma717Given`); `hslice` (the conclusion of `ae_slice_null_one`); `Fv` (D: the
measurable field over `(1, α)`). -/
theorem ae_coef_ne_zero_one (η : Measure (unitAreaLocus A)) {B : Type*} [MeasurableSpace B]
    [MeasurableSingletonClass B] {qc : I.G.Mt → B} {νc : Measure B} {lc : B → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc) {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (Ψ : I.G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (Ψ p))
    (h77fin : ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
      lc (qc p) = c₀ • ((theta77 φ (Ψ p) (lc (qc p))).prod volume).map (Ψ p))
    (hcen : ∀ᵐ p ∂(I.G.lift η), ∃ u, Ψ p (0, u) = p)
    (hrec : ∀ᵐ p ∂(I.G.lift η), ∀ᵐ p' ∂(lc (qc p)), Recentered (Ψ p) (Ψ p'))
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Q),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) → b = 0 ∧ d = 0)
    (hslice : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × Q, F.1 = 1 →
      F ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) →
      theta77 φ (Ψ p) (lc (qc p)) {x | F.2.1 * x.2.1 + F.2.2.1 = 0} = 0)
    {α : ℝ} (Fv : I.G.Mt → ℝ × ℝ × ℝ × Q) (hFvm : Measurable Fv)
    (hFv : ∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) ∧
      prRA (Fv p) = (1, α)) :
    ∀ᵐ p ∂(I.G.lift η), (Fv p).2.2.1 ≠ 0 := by
  set E : Set I.G.Mt := {p | (Fv p).2.2.1 = 0}
  have hEm : MeasurableSet E :=
    measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hFvm)))
      measurable_const
  -- the properties of the points of the leaves
  have hQ := ae_ae_leaf hdis (((hcen.and hΨe).and hker).and hFv)
  have hgood : ∀ᵐ p ∂(I.G.lift η), lc (qc p) E = 0 := by
    filter_upwards [hΨe, h77fin, hslice, hFv, hrec, hQ] with p hpe hpc hps hpF hpr hpQ
    obtain ⟨c₀, hc₀, hc⟩ := hpc
    set Θ := theta77 φ (Ψ p) (lc (qc p))
    set ν := Θ.prod (volume : Measure (Fin w → ℝ)) with hν
    obtain ⟨hpFa, hpFp⟩ := hpF
    set S : Set (ℝ × ℝ × Q) := {x | α * x.2.1 + (Fv p).2.2.1 = 0}
    have hSm : MeasurableSet S :=
      measurableSet_eq_fun ((measurable_const.mul (measurable_fst.comp measurable_snd)).add
        measurable_const) measurable_const
    have hα : (Fv p).2.1 = α := congrArg Prod.snd hpFp
    have hS0 : Θ S = 0 := by
      have := hps (Fv p) (congrArg Prod.fst hpFp) hpFa
      rwa [hα] at this
    have himg : lc (qc p) (Ψ p '' (S ×ˢ univ)) = 0 := by
      rw [hc, smul_apply, Measure.map_apply hpe.measurable
        (hpe.measurableSet_image' (hSm.prod MeasurableSet.univ)),
        hpe.injective.preimage_image, hν, Measure.prod_prod, hS0, zero_mul, smul_zero]
    have hrange : lc (qc p) (range (Ψ p))ᶜ = 0 := by
      rw [hc, smul_apply, Measure.map_apply hpe.measurable hpe.measurableSet_range.compl]
      simp
    have hkey : ∀ᵐ p' ∂(lc (qc p)), p' ∈ E → p' ∈ Ψ p '' (S ×ˢ univ) := by
      filter_upwards [hpQ, hpr, ae_leaf_fiber hdis p, measure_eq_zero_iff_ae_notMem.1 hrange]
        with p' ⟨⟨⟨⟨u₀, hu₀⟩, hpe'⟩, hk'⟩, hF'a, hF'p⟩ hrec' hq' hran hE
      obtain ⟨⟨x, u⟩, hxu⟩ : p' ∈ range (Ψ p) := by simpa using hran
      have hcen' : Ψ p' (0, u₀) = Ψ p (x, u) := by rw [hu₀, hxu]
      rw [hq'] at hF'a hk'
      obtain ⟨a, ha, D', hD'⟩ := recenter_field φ hφ hφ1 hpe' ⟨c₀, hc₀, hc⟩ hrec'
        hcen' hpFa
      have hm1 : ((Fv p).1, (Fv p).2.1, a * ((Fv p).2.2.1 + (Fv p).2.1 * x.2.1), D') ∈
          rayAlgSub (theta77 φ (Ψ p') (lc (qc p))) := by
        rw [← SetLike.mem_coe, coe_rayAlgSub]; exact hD'
      have hm2 : Fv p' ∈ rayAlgSub (theta77 φ (Ψ p') (lc (qc p))) := by
        rw [← SetLike.mem_coe, coe_rayAlgSub]; exact hF'a
      have hsub := (rayAlgSub (theta77 φ (Ψ p') (lc (qc p)))).sub_mem hm1 hm2
      have e1 : (Fv p).1 = 1 := congrArg Prod.fst hpFp
      have e2 : (Fv p').1 = 1 := congrArg Prod.fst hF'p
      have e3 : (Fv p').2.1 = α := congrArg Prod.snd hF'p
      have hE' : (Fv p').2.2.1 = 0 := hE
      have e : ((Fv p).1, (Fv p).2.1, a * ((Fv p).2.2.1 + (Fv p).2.1 * x.2.1), D') - Fv p' =
          ((0 : ℝ), (0 : ℝ), a * ((Fv p).2.2.1 + α * x.2.1), D' - (Fv p').2.2.2) := by
        refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
          simp [e1, e2, e3, hE', hα]
      rw [e] at hsub
      have h0 := (hk' _ _ hsub).1
      refine ⟨(x, u), ⟨?_, mem_univ _⟩, hxu⟩
      show α * x.2.1 + (Fv p).2.2.1 = 0
      have := (mul_eq_zero.1 h0).resolve_left ha
      linarith
    refine measure_mono_null (fun p' hp' => ?_) (measure_union_null himg (ae_iff.1 hkey))
    by_cases h : p' ∈ Ψ p '' (S ×ˢ univ)
    · exact Or.inl h
    · exact Or.inr fun hk => h (hk hp')
  have hb := ae_base_exists hdis hgood
  have hE0 : I.G.lift η E = 0 := by
    rw [hdis.measure_eq _ hEm]
    refine (lintegral_congr_ae (hb.mono fun b hb => ?_)).trans lintegral_zero
    by_cases hκ : lc b = 0
    · rw [hκ]; rfl
    · obtain ⟨p, rfl, hp⟩ := hb hκ
      exact hp
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with p hp
  exact hp

/-- **"Hence `ξ_0 = 0` almost surely", read in the frame of the fiber** (tex 2799–2800): if at
almost every center the field over `(0, 1)` has time coefficient `0` at its (centered) origin, then
at almost every center `Θ_p` is carried by the slice `{t = 0}` of its frame (where the spatial
component `ξ = e^h t` of the field `(0, 1, 0, D)` vanishes).  Proof: by (7.8)
(`recenter_field`) the coefficient at the point `p'` with coordinates `(x, u)` is `a x.2.1` with
`a ≠ 0`; it vanishes at leaf-almost every `p'`, hence at `Θ_p ⊗ du`-almost every `(x, u)`.

Hypotheses as in `ae_coef_ne_zero_one`, with `hξ` (the first part of the step, proved from the
sheets: `In717Repair.ae_xi0_eq_zero_D` with `hB`) in place of `hker, hslice, Fv`. -/
theorem ae_slice_full_zero_one (η : Measure (unitAreaLocus A)) {B : Type*} [MeasurableSpace B]
    [MeasurableSingletonClass B] {qc : I.G.Mt → B} {νc : Measure B} {lc : B → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc) {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (Ψ : I.G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (Ψ p))
    (h77fin : ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
      lc (qc p) = c₀ • ((theta77 φ (Ψ p) (lc (qc p))).prod volume).map (Ψ p))
    (hcen : ∀ᵐ p ∂(I.G.lift η), ∃ u, Ψ p (0, u) = p)
    (hrec : ∀ᵐ p ∂(I.G.lift η), ∀ᵐ p' ∂(lc (qc p)), Recentered (Ψ p) (Ψ p'))
    (hξ : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Q),
      ((0 : ℝ), (1 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) → b = 0) :
    ∀ᵐ p ∂(I.G.lift η), ∀ d : Q,
      ((0 : ℝ), (1 : ℝ), (0 : ℝ), d) ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) →
      theta77 φ (Ψ p) (lc (qc p)) {x | x.2.1 + 0 ≠ 0} = 0 := by
  have hQ := ae_ae_leaf hdis ((hcen.and hΨe).and hξ)
  filter_upwards [hΨe, h77fin, hdis.ae_leaf_ne_zero, hrec, hQ] with p hpe hpc hp0 hpr hpQ d hF
  obtain ⟨c₀, hc₀, hc⟩ := hpc
  set Θ := theta77 φ (Ψ p) (lc (qc p))
  set ν := Θ.prod (volume : Measure (Fin w → ℝ)) with hν
  have hc0 : c₀ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact hp0 hc
  have hleaf : ∀ᵐ p' ∂(lc (qc p)), (((∃ u, Ψ p' (0, u) = p') ∧ MeasurableEmbedding (Ψ p')) ∧
      ∀ (b : ℝ) (d : Q), ((0 : ℝ), (1 : ℝ), b, d) ∈
        rayAlgebra (theta77 φ (Ψ p') (lc (qc p'))) → b = 0) ∧
      Recentered (Ψ p) (Ψ p') ∧ qc p' = qc p := by
    filter_upwards [hpQ, hpr, ae_leaf_fiber hdis p] with p' h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hy : ∀ᵐ y ∂ν, y.1.2.1 = 0 := by
    filter_upwards [ae_coords_of_ae_leaf hpe.measurable hc0 hc hleaf] with y hy
    obtain ⟨⟨⟨⟨u₀, hu₀⟩, hpe'⟩, hξ'⟩, hrec', hq'⟩ := hy
    rw [hq'] at hξ'
    have hcen' : Ψ (Ψ p y) (0, u₀) = Ψ p (y.1, y.2) := hu₀
    obtain ⟨a, ha, D', hD'⟩ := recenter_field φ hφ hφ1 hpe' ⟨c₀, hc₀, hc⟩ hrec' hcen' hF
    have h0 := hξ' _ _ hD'
    simp only [zero_add, one_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left ha
  have hset : {y : (ℝ × ℝ × Q) × (Fin w → ℝ) | ¬ y.1.2.1 = 0} =
      {x : ℝ × ℝ × Q | x.2.1 + 0 ≠ 0} ×ˢ univ := by
    ext y; simp
  have h0 := ae_iff.1 hy
  rw [hset, hν, Measure.prod_prod] at h0
  have hvol : (volume : Measure (Fin w → ℝ)) univ ≠ 0 := by
    rw [Ne, Measure.measure_univ_eq_zero]; exact NeZero.ne _
  exact (mul_eq_zero.1 h0).resolve_right hvol

/-! ### 7. `In717E` and Lemma 7.17 -/

open In717Repair in
/-- **"A field with `r = 1`, `α ≥ 0`"**.  "Here `ξ_0 ≠ 0` almost surely" (`ae_slice_null_one` +
`ae_coef_ne_zero_one`), the multiplier is trivial (`In717Repair.ae_chi_eq_zero_L`), then
`In717Repair.false_of_field_one_nonneg_L`. -/
theorem ae_h1posE (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (h73 : ∀ s : ℝ, s ≠ 0 → ∀ z ∈ I.G.V.K, ∀ R : I.G.RelTransDomain z,
      η.map (fun x => SL2.aSL s • R.map x) ≠ η)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B] {qc : I.G.Mt → B}
    {νc : Measure B} {lc : B → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc) {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (Ψ : I.G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt) (hΨ : ∀ p, Measurable (Ψ p))
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (Ψ p))
    (h77fin : ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
      lc (qc p) = c₀ • ((theta77 φ (Ψ p) (lc (qc p))).prod volume).map (Ψ p))
    (hcen : ∀ᵐ p ∂(I.G.lift η), ∃ u, Ψ p (0, u) = p)
    (hrec : ∀ᵐ p ∂(I.G.lift η), ∀ᵐ p' ∂(lc (qc p)), Recentered (Ψ p) (Ψ p'))
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun p => ∫ z, f z ∂(theta77 φ (Ψ p) (lc (qc p))))
    (hW : ∃ W₀ : Submodule ℝ (ℝ × ℝ), ∀ᵐ p ∂(I.G.lift η),
      (rayAlgSub (theta77 φ (Ψ p) (lc (qc p)))).map prRA = W₀)
    (hker : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Q),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) → b = 0 ∧ d = 0)
    (hag1 : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × Q, F.1 = 1 →
      F ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) → SliceAgree1 I (Ψ p) F)
    [SigmaFinite (I.G.lift η)] (hm0 : I.G.lift η ≠ 0)
    (hdata : ∀ α : ℝ, 0 ≤ α → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × Q, Measurable Fv →
      (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) ∧
        prRA (Fv p) = (1, α) ∧
        ∀ F ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))), prRA F = (1, α) → F = Fv p) →
      Nonempty (I.FieldOnePosDataB η α fun p => (Fv p).2.2.1)) :
    ∀ᵐ p ∂(I.G.lift η), ∀ (α b : ℝ) (d : Q), 0 ≤ α →
      ((1 : ℝ), α, b, d) ∉ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) := by
  set Θ : I.G.Mt → Measure (ℝ × ℝ × Q) := fun p => theta77 φ (Ψ p) (lc (qc p))
  have hslice : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × Q, F.1 = 1 →
      F ∈ rayAlgebra (Θ p) → Θ p {x | F.2.1 * x.2.1 + F.2.2.1 = 0} = 0 := by
    filter_upwards [ae_slice_null_one I hR η h73 hgood hC hdis Θ Ψ hΨ
      (h77fin.mono fun p ⟨c, _, hc⟩ => ⟨c, hc⟩), hag1] with p h1 h2 F hF1 hFa
    exact h1 F hF1 hFa (h2 F hF1 hFa)
  obtain ⟨φt, hφ0, hdet⟩ := exists_determining_seq (E := ℝ × ℝ × Q)
  obtain ⟨qe, hqe⟩ := exists_surjective_nat ℚ
  obtain ⟨W₀, hW⟩ := hW
  have key := ae_forall_not_mem_of_measurable_field (I.G.lift η)
    (fun p F => fieldViol (Θ p) φt qe F) (fun F => measurable_fieldViol Θ hΘm φt qe F)
    (fun p => continuous_fieldViol (Θ p) φt qe) (fun p F => fieldViol_nonneg _ _ _ _)
    (fun p => rayAlgSub (Θ p))
    (fun p => by ext F; exact (fieldViol_eq_zero_iff (Θ p) φt hφ0 hdet hqe F).symm) hker hW
    {v | v.1 = 1 ∧ 0 ≤ v.2} ?_
  · filter_upwards [key] with p hp α b d hα hF
    exact hp _ hF ⟨rfl, hα⟩
  · rintro ⟨v1, α⟩ ⟨hv1, hα⟩ Fv hFvm hFv
    simp only at hv1 hα
    subst hv1
    obtain ⟨D⟩ := hdata α hα Fv hFvm hFv
    have hξ0 : Measurable fun p => (Fv p).2.2.1 :=
      measurable_fst.comp (measurable_snd.comp (measurable_snd.comp hFvm))
    have hξ0ne : ∀ᵐ p ∂(I.G.lift η), (Fv p).2.2.1 ≠ 0 :=
      ae_coef_ne_zero_one I η hdis φ hφ hφ1 Ψ hΨe h77fin hcen hrec hker hslice Fv hFvm
        (hFv.mono fun p hp => ⟨hp.1, hp.2.1⟩)
    have he : ∀ j, Measurable (Glue18.eOne D.e D.ζ0n j) := fun j =>
      (D.he j).add (measurable_const.mul (continuous_abs.measurable.comp D.hζ0))
    have hdm : ∀ L j, Measurable (Glue18.dispOne α D.ξ D.ζn L j) := fun L j =>
      (measurable_const.mul (continuous_abs.measurable.comp (D.hξm _))).add
        (measurable_const.mul (D.hζnm _))
    have hdec : ∀ᵐ y ∂(I.G.lift η), Tendsto (fun j => Glue18.eOne D.e D.ζ0n j y) atTop
        (𝓝 0) := by
      filter_upwards [D.hdec] with y hy
      refine Meas77.tendsto_eOne' ?_
      have hk : Tendsto (fun j : ℕ => Real.exp (-(D.κr * j))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop D.hκr)
      have := hk.mul hy
      simp only [zero_mul] at this
      refine this.congr fun j => ?_
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have h0 := ae_chi_eq_zero_L (I.G.lift η) D.φ D.ρ D.q D.hq 1 D.P D.χ D.χ0 D.hχ0
      (Glue18.dispOne α D.ξ D.ζn) hdm (Glue18.eOne D.e D.ζ0n) he hdec D.hret (fun C hC => by
        obtain ⟨N, S, hS⟩ := D.hsheets C hC
        exact ⟨N, fun i => (S i).toMultSheet, hS⟩)
    exact false_of_field_one_nonneg_L (I.G.lift η) hm0 D.φ D.ρ D.q D.hq D.P D.ξ D.ζn D.hξm
      (fun p => (Fv p).2.2.1) D.ζ0n hξ0 D.hζ0 D.e D.he hα D.hκr hξ0ne D.hdec D.hret
      (fun C hC => by
        obtain ⟨N, S, hS⟩ := D.hsheets C hC
        exact ⟨N, fun i => (S i).toOneSheet D.hχ0 h0, hS⟩)

/-- **The field `r = 0`, `α = 1`**.  From "Hence `ξ_0 = 0` almost surely" (`hξ`), the ray is
carried by the slice where the field's time component vanishes (`ae_slice_full_zero_one`), and
there the flow is `R_{L ζ}`, so `ζ_0 = 0` (`ae_zeta_zero_of_slice`). -/
theorem ae_h01E (I7 : Sec7Inputs I.G) (hdeck : I.G.DeckPermutesComponents)
    (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (ιQ : Q →ₗ[ℝ] (Fin I.G.V.dV → ℝ)) (hιQ : Function.Injective ιQ)
    (hιQK : ∀ q, ιQ q ∈ I.G.V.K) (hQS : LinearMap.range ιQ ⊓ I.relStab η = ⊥)
    {B : Type*} [MeasurableSpace B] [MeasurableSingletonClass B] {qc : I.G.Mt → B}
    {νc : Measure B} {lc : B → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) qc νc lc) {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (Ψ : I.G.Mt → (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt) (hΨ : ∀ p, Measurable (Ψ p))
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (Ψ p))
    (h77fin : ∀ᵐ p ∂(I.G.lift η), ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
      lc (qc p) = c₀ • ((theta77 φ (Ψ p) (lc (qc p))).prod volume).map (Ψ p))
    (hcen : ∀ᵐ p ∂(I.G.lift η), ∃ u, Ψ p (0, u) = p)
    (hrec : ∀ᵐ p ∂(I.G.lift η), ∀ᵐ p' ∂(lc (qc p)), Recentered (Ψ p) (Ψ p'))
    (hΘ0 : ∀ᵐ p ∂(I.G.lift η), theta77 φ (Ψ p) (lc (qc p)) ≠ 0)
    (hag0 : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × Q, F.1 = 0 → F.2.1 = 1 →
      F ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) → SliceAgree0 I ιQ (Ψ p) F)
    (hξ : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Q),
      ((0 : ℝ), (1 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) → b = 0) :
    ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Q),
      ((0 : ℝ), (1 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lc (qc p))) → b = 0 ∧ d = 0 := by
  filter_upwards [hξ, ae_slice_full_zero_one I η hdis φ hφ hφ1 Ψ hΨe h77fin hcen hrec hξ,
    ae_zeta_zero_of_slice I I7 hdeck hR η hgood hC ιQ hιQ hιQK hQS hdis
      (fun p => theta77 φ (Ψ p) (lc (qc p))) Ψ hΨ (h77fin.mono fun p ⟨c, _, hc⟩ => ⟨c, hc⟩),
    hΘ0, hag0] with p h1 h2 h3 h4 h5 b d hbd
  have hb := h1 b d hbd
  subst hb
  exact ⟨rfl, h3 _ rfl rfl hbd h4 (h2 d hbd) (h5 _ rfl rfl hbd)⟩

/-- **The inputs of Lemma 7.17 at one label, faithful form**. Changes:
* `hag1`: for a field `(1, α, B, D)` of the ray algebra, `g_1` agrees with some `a_1 R_z` at every
  point of the fiber where the field's time component `e^h (B + α t)` vanishes (`SliceAgree1`, tex
  2806–2808); it holds for the coordinates (7.7) for every vector (`sliceAgree1_PsiN`);
* `hflow` (global leaf quasi-invariance) is replaced by `hag0`: for a field `(0, 1, B, D)`, `g_L`
  agrees with `R_{L ζ}` on the slice where `e^h (t + B)` vanishes (`SliceAgree0`, tex 2800–2802);
  it holds for (7.7) (`sliceAgree0_PsiN`);
* `hdeckN`: the deck changes act by a general invertible linear map `N` on `z` (`DPar`; "The
  projected space is unchanged … by deck changes", tex 2740–2741);
* `hB` is asked only under its premise `hker` at the center; it holds for `ξ₀ = xi0Ray`
  (`hB_xi0Ray`);
* two (D) fields make the reading at the centers explicit, which the paper uses when it passes from
  the frame of the fiber to "a generic center" (tex 2697–2708, 2711): `hcen` (the coordinates of
  `p` are centered at `p`: "For almost every center, use its centered ray `Θ`") and `hrec` (two
  centers of one fiber are related by (7.8), `Recentered`). The other fields are the facts of the
  sheets and of the rays. -/
structure In717E (η : Measure (unitAreaLocus A)) {B : Type} [MeasurableSpace B]
    (qc : I.G.Mt → B) {n w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt) : Type 1 where
  hm0 : I.G.lift η ≠ 0
  hΘm : ∀ f : C_c(ℝ × ℝ × (Fin n → ℝ), ℝ),
    Measurable fun p => ∫ z, f z ∂(theta77 φ (Ψ p) (lcOf I qc η (qc p)))
  hUfree : ∀ s : ℝ, ∀ᵐ p ∂(I.G.lift η), qc (SL2.uSL s • p) = qc p ∧
    ∃ (Au : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) (bu : ℝ × ℝ × (Fin n → ℝ) → Fin w → ℝ),
      LinearMap.det Au ≠ 0 ∧ Measurable bu ∧
      ∀ v u, Ψ p (v, u) = Ψ (SL2.uSL s • p) (v, Au u + bu v)
  τd : I.G.Γ → B ≃ᵐ B
  hτd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), qc (γ • p) = τd γ (qc p)
  hdeckN : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η),
    ∃ (gd : DPar (Fin n → ℝ)) (Ad : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ))
      (bd : ℝ × ℝ × (Fin n → ℝ) → Fin w → ℝ), LinearMap.det Ad ≠ 0 ∧ Measurable bd ∧
      ∀ v u, γ • Ψ p (v, u) = Ψ (γ • p) (dAct gd v, Ad u + bd v)
  hcen : ∀ᵐ p ∂(I.G.lift η), ∃ u, Ψ p (0, u) = p
  hrec : ∀ᵐ p ∂(I.G.lift η), ∀ᵐ p' ∂(lcOf I qc η (qc p)), Recentered (Ψ p) (Ψ p')
  hag1 : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × (Fin n → ℝ), F.1 = 1 →
    F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) → SliceAgree1 I (Ψ p) F
  hdataPos : ∀ α : ℝ, 0 ≤ α → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin n → ℝ), Measurable Fv →
    (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) ∧
      prRA (Fv p) = (1, α) ∧
      ∀ F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))), prRA F = (1, α) → F = Fv p) →
    Nonempty (I.FieldOnePosDataB η α fun p => (Fv p).2.2.1)
  hdataNeg : ∀ α : ℝ, α < 0 → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin n → ℝ), Measurable Fv →
    (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) ∧
      prRA (Fv p) = (1, α) ∧
      ∀ F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))), prRA F = (1, α) → F = Fv p) →
    Nonempty (I.FieldOneNegDataB η α)
  ιQ : (Fin n → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)
  hιQ : Function.Injective ιQ
  hιQK : ∀ q, ιQ q ∈ I.G.V.K
  hQS : LinearMap.range ιQ ⊓ I.relStab η = ⊥
  hag0 : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × (Fin n → ℝ), F.1 = 0 → F.2.1 = 1 →
    F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) → SliceAgree0 I ιQ (Ψ p) F
  ξ0 : I.G.Mt → ℝ
  hξ0 : Measurable ξ0
  hB : ∀ᵐ p ∂(I.G.lift η), (∀ (b : ℝ) (d : Fin n → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) →
        b = 0 ∧ d = 0) →
    ∀ (b : ℝ) (d : Fin n → ℝ),
      (0, 1, b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) → b = ξ0 p
  Y0 : Type
  Z0 : Type
  [tY0 : TopologicalSpace Y0]
  [mY0 : MeasurableSpace Y0]
  [mZ0 : MeasurableSpace Z0]
  φ0 : ℕ → I.G.Mt → Y0
  ρ0 : ℤ → Measure Z0
  q0 : ℕ → Z0 → I.G.Mt
  hq0 : ∀ j, Measurable (q0 j)
  qd0 : ℕ → Z0 → unitAreaLocus A
  P0 : ℤ → Z0 → Z0
  ξ : ℕ → Z0 → ℝ
  ζn : ℕ → Z0 → ℝ
  hξm : ∀ j, Measurable (ξ j)
  hζnm : ∀ j, Measurable (ζn j)
  ζ0n : I.G.Mt → ℝ
  hζ0 : Measurable ζ0n
  ξ0d : unitAreaLocus A → ℝ
  hξ0d : Measurable ξ0d
  e0 : ℕ → I.G.Mt → ℝ
  he0 : ∀ j, Measurable (e0 j)
  hdec0 : ∀ᵐ y ∂(I.G.lift η), Tendsto (fun j => e0 j y) atTop (𝓝 0)
  hret0 : In717Repair.ReturnsL (I.G.lift η) φ0
  χ : Z0 → ℝ
  χ0 : I.G.Mt → ℝ
  hχ0 : Measurable χ0
  hsheets0 : ∀ C : Set Y0, IsCompact C → ∃ (N : ℕ)
    (S : Fin N → In717Repair.ZeroOneSheetD (I.G.lift η) η φ0 ρ0 q0 qd0 P0 ξ ζn ξ0 ζ0n ξ0d e0 χ
      χ0), C ⊆ ⋃ i, (S i).U

attribute [instance] In717E.tY0 In717E.mY0 In717E.mZ0

variable {I}

open In717Repair StratumInputs in
/-- **Lemma 7.17 at one label from `In717E`**: the ergodicity step with the deck changes of
`hdeckN` (`map_prRA_theta77_deckN`), the field `r = 0`, `α = 1` by the sheets ("Hence `ξ_0 = 0`
almost surely", `In717Repair.ae_xi0_eq_zero_D`, with `hB` under `hker`) and `ae_h01E`, the fields
`r = 1` by `ae_h1posE` and `StratumInputs.ae_h1negB`, then `local_symmetries`. -/
theorem In717E.lemma717Given (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    {η : Measure (unitAreaLocus A)} [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    (hexc : BackwardMoments.IsExceptional id μ η)
    {B : Type} [MeasurableSpace B] [MeasurableEq B] {qc : I.G.Mt → B} (hqc : Measurable qc)
    (I7 : Sec7Inputs I.G) {n w : ℕ}
    {φ : (Fin w → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt} (hΨ : ∀ p, Measurable (Ψ p))
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (Ψ p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (Ψ p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lcOf I qc η (qc p) = c • ((theta77 φ (Ψ p) (lcOf I qc η (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p))
    (D : In717E I η qc φ Ψ) : Lemma717Given I η qc (lcOf I qc η) φ Ψ := by
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 η hqc)
  have hrad : ∀ᵐ p ∂(I.G.lift η), ∀ K, IsCompact K → lcOf I qc η (qc p) K ≠ ∞ := by
    filter_upwards [F77.ae_comp_of_ae_base hdis (F77.ae_isLocallyFiniteMeasure_leaf' hdis)]
      with p hp K hK
    exact hK.measure_lt_top.ne
  have h77fin := ae_h77_fin hΨc hrad h77
  have hu : ∀ s : ℝ, ∀ᵐ p ∂(I.G.lift η), (rayAlgSub (theta77 φ (Ψ (SL2.uSL s • p))
      (lcOf I qc η (qc (SL2.uSL s • p))))).map prRA =
      (rayAlgSub (theta77 φ (Ψ p) (lcOf I qc η (qc p)))).map prRA := fun s => by
    filter_upwards [D.hUfree s, h77fin, ae_uSL_of_ae η s hΨe] with p ⟨hq, Au, bu, hA, hb, hsub⟩
      hfin hemb
    rw [hq]
    refine Top21.map_prRA_eq_of_ray (g := (1 : StageForecastV3.GPar (Fin n → ℝ))) ?_
    exact WitnessLimits.ray_theta77_recenter φ hφ hφ1 hemb hfin 1 Au hA bu hb
      (fun v u => by rw [one_smul]; exact hsub v u)
  have hdk : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), (rayAlgSub (theta77 φ (Ψ (γ • p))
      (lcOf I qc η (qc (γ • p))))).map prRA =
      (rayAlgSub (theta77 φ (Ψ p) (lcOf I qc η (qc p)))).map prRA := fun γ => by
    have htr := ae_leaf_transport_sigma hdis (deckEquiv I γ) (map_lift_deckEquiv η γ) (D.τd γ)
      (D.hτd γ)
    filter_upwards [htr, D.hdeckN γ, h77fin, hΨe, I.ae_deck_of_ae η γ hΨe] with p
      ⟨c, hc0, hct, hl⟩ ⟨gd, Ad, bd, hA, hb, hsub⟩ hfin hemb hemb₂
    exact map_prRA_theta77_deckN φ hφ hφ1 hemb hemb₂ hfin (deckEquiv I γ) hc0 hct hl gd Ad hA
      bd hb hsub
  have hW := Top21.ae_eq_projAlg_family_ae I η hgood
    (fun p => theta77 φ (Ψ p) (lcOf I qc η (qc p))) D.hΘm hu hdk
  intro hker
  have hΘ0 := I.ae_theta77_ne_zero η hdis φ Ψ h77
  have hB' : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin n → ℝ),
      ((0 : ℝ), (1 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) →
        b = D.ξ0 p := by
    filter_upwards [D.hB, hker] with p h1 h2
    exact h1 h2
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hx := ae_xi0_eq_zero_D (I.G.lift η) η D.φ0 D.ρ0 D.q0 D.hq0 D.qd0 D.P0 D.ξ D.ζn D.hξm
    D.hζnm D.ξ0 D.ζ0n D.hξ0 D.hζ0 D.ξ0d D.hξ0d D.e0 D.he0 D.hdec0 D.χ D.χ0 D.hχ0 D.hret0
    D.hsheets0
  have hξ : ∀ᵐ p ∂(I.G.lift η), ∀ (b : ℝ) (d : Fin n → ℝ),
      ((0 : ℝ), (1 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) →
        b = 0 := by
    filter_upwards [hx, hB'] with p h1 h2 b d hbd
    rw [h2 b d hbd, h1]
  have h01 := ae_h01E I I7 hdeck hR η hgood hC D.ιQ D.hιQ D.hιQK D.hQS hdis φ hφ hφ1 Ψ hΨ hΨe
    h77fin D.hcen D.hrec hΘ0 D.hag0 hξ
  have h73 := I.h73_of_inputs hdeck hμ herg η (map_uSL_of_ergodic η) hgood hC hgen hexc
  have hpos := ae_h1posE I hR η h73 hgood hC hdis φ hφ hφ1 Ψ hΨ hΨe h77fin D.hcen D.hrec D.hΘm
    hW hker D.hag1 D.hm0 D.hdataPos
  have hneg := I.ae_h1negB η (fun p => theta77 φ (Ψ p) (lcOf I qc η (qc p))) D.hΘm hW hker
    D.hm0 D.hdataNeg
  filter_upwards [hΘ0, hker, h01, hpos, hneg] with p h0 hk h1 hp hn
  exact local_symmetries _ h0 hk h1 hp hn

/-! ### 8. The slice agreements and `hB` -/

section Inhabit

/-- **`hB` holds with `ξ₀ = xi0Ray`** (`RayStage.xi0Ray_spec`), which is measurable as soon as the
centered rays are (`RayStage.measurable_xi0Ray`, from the field `hΘm`): no hypothesis beyond `hΘm`
is needed, the premise `hker` being part of the field. -/
theorem hB_xi0Ray {η : Measure (unitAreaLocus A)} {B : Type} [MeasurableSpace B]
    {qc : I.G.Mt → B} {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin n → ℝ), ℝ),
      Measurable fun p => ∫ z, f z ∂(theta77 φ (Ψ p) (lcOf I qc η (qc p)))) :
    Measurable (RayStage.xi0Ray fun p => theta77 φ (Ψ p) (lcOf I qc η (qc p))) ∧
    ∀ᵐ p ∂(I.G.lift η), (∀ (b : ℝ) (d : Fin n → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) →
        b = 0 ∧ d = 0) →
    ∀ (b : ℝ) (d : Fin n → ℝ),
      (0, 1, b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) →
        b = RayStage.xi0Ray (fun p => theta77 φ (Ψ p) (lcOf I qc η (qc p))) p :=
  ⟨RayStage.measurable_xi0Ray _ hΘm,
    ae_of_all _ fun _ hk _ _ hF => RayStage.xi0Ray_spec hk hF⟩

variable {dw dq : ℕ}

/-- equal coordinates are recentered by the identity -/
theorem recentered_of_eq {M : Type*} {w : ℕ} {Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M}
    (h : Ψ₁ = Ψ₂) : Recentered Ψ₁ Ψ₂ :=
  ⟨1, LinearMap.id, fun _ => 0, by simp, measurable_const, fun v u => by
    rw [h, one_smul, LinearMap.id_apply, add_zero]⟩

/-- **The recentering (7.8) for the stage coordinates (7.7)**: two points of one enlarged coset
have the same coordinates (`SlicePL.PsiN_eq_of_qcP`: the canonical origin `Z₀` is common to the
coset), so `Recentered` holds with the identity. The coordinates (7.7) are therefore *not centered*
at the center (`PsiN D p (0, 0) = Zs D p`), so they do not satisfy `hcen`. -/
theorem recentered_PsiN {D : I.CoordData dw dq}
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p') {p p' : I.G.Mt}
    (hp : SlicePL.GoodF D Pf p) (hq : qcP Pf p' = qcP Pf p) :
    Recentered (PsiN D p) (PsiN D p') :=
  recentered_of_eq (SlicePL.PsiN_eq_of_qcP hPc hp hq).symm

end Inhabit

/-! ### 9. The facts of the charts and of the rays, and the construction of `In717E` -/

section Builder

open Sheets717 In717Repair GeomIn717 Sheets717D StratumInputs

variable (I) in
/-- **Chart facts of Lemma 7.17, faithful form**: `hdeckN`: deck changes act on `z` by a general
invertible linear map (tex 2740–2741); `hcen`: centered coordinates (tex 2711); `hrec`: (7.8)
between centers of one fiber (tex 2697–2708). `hΘm, hUfree, τd, hτd`: measurability, invariance
under the free directions, and the deck change of the time. -/
structure ChartFacts717E (η : Measure (unitAreaLocus A)) {B : Type} [MeasurableSpace B]
    (qc : I.G.Mt → B) {n w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt) where
  hΘm : ∀ f : C_c(ℝ × ℝ × (Fin n → ℝ), ℝ),
    Measurable fun p => ∫ z, f z ∂(theta77 φ (Ψ p) (lcOf I qc η (qc p)))
  hUfree : ∀ s : ℝ, ∀ᵐ p ∂(I.G.lift η), qc (SL2.uSL s • p) = qc p ∧
    ∃ (Au : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) (bu : ℝ × ℝ × (Fin n → ℝ) → Fin w → ℝ),
      LinearMap.det Au ≠ 0 ∧ Measurable bu ∧
      ∀ v u, Ψ p (v, u) = Ψ (SL2.uSL s • p) (v, Au u + bu v)
  τd : I.G.Γ → B ≃ᵐ B
  hτd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), qc (γ • p) = τd γ (qc p)
  hdeckN : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η),
    ∃ (gd : DPar (Fin n → ℝ)) (Ad : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ))
      (bd : ℝ × ℝ × (Fin n → ℝ) → Fin w → ℝ), LinearMap.det Ad ≠ 0 ∧ Measurable bd ∧
      ∀ v u, γ • Ψ p (v, u) = Ψ (γ • p) (dAct gd v, Ad u + bd v)
  hcen : ∀ᵐ p ∂(I.G.lift η), ∃ u, Ψ p (0, u) = p
  hrec : ∀ᵐ p ∂(I.G.lift η), ∀ᵐ p' ∂(lcOf I qc η (qc p)), Recentered (Ψ p) (Ψ p')

variable (I) in
/-- **Ray facts of Lemma 7.17, faithful form**: `hag1` and `hag0` are the slice agreements (both
proved for the coordinates (7.7)), and `hB` is asked under its premise `hker` (proved for
`ξ₀ = xi0Ray`, `hB_xi0Ray`). `hdataPos, hdataNeg`: the data of the steps `r = 1`. -/
structure RayFacts717E (hP : ProperModDeck I.G) (η : Measure (unitAreaLocus A)) {B : Type}
    [MeasurableSpace B] (qc : I.G.Mt → B) {n w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt)
    (ιQ : (Fin n → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)) where
  hag1 : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × (Fin n → ℝ), F.1 = 1 →
    F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) → SliceAgree1 I (Ψ p) F
  hdataPos : ∀ α : ℝ, 0 ≤ α → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin n → ℝ), Measurable Fv →
    (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) ∧
      prRA (Fv p) = (1, α) ∧
      ∀ F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))), prRA F = (1, α) → F = Fv p) →
    Nonempty (I.FieldOnePosDataD hP η α fun p => (Fv p).2.2.1)
  hdataNeg : ∀ α : ℝ, α < 0 → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin n → ℝ), Measurable Fv →
    (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) ∧
      prRA (Fv p) = (1, α) ∧
      ∀ F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))), prRA F = (1, α) → F = Fv p) →
    Nonempty (I.FieldOneNegDataD hP η α)
  hag0 : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × (Fin n → ℝ), F.1 = 0 → F.2.1 = 1 →
    F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) → SliceAgree0 I ιQ (Ψ p) F
  ξ0 : I.G.Mt → ℝ
  hξ0 : Measurable ξ0
  hB : ∀ᵐ p ∂(I.G.lift η), (∀ (b : ℝ) (d : Fin n → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) →
        b = 0 ∧ d = 0) →
    ∀ (b : ℝ) (d : Fin n → ℝ),
      (0, 1, b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) → b = ξ0 p

end Builder

end Ray717E
end Thm18
end RationalBilliards
