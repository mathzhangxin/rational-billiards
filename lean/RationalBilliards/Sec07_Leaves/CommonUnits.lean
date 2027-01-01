/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.CenteredOnStratum
import RationalBilliards.Sec07_Leaves.StageSubspaces

/-!
# Centred measures in common units, and the data of Lemma 7.16 at time zero

The deck matrices are not orthogonal, so the centred measure at a deck translate is the centred
measure in another unit of the scalar line (`SameUnits`: a map `(t, q) ↦ (c t, q)`, up to a
positive factor). In general there is no Borel choice of a unit, so the statements of Lemma 7.16
and Corollary 7.15 are proved to be invariant under the change of units (tex 2530–2570, 2634–2657).
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

/-! ## 1. The units ambiguity of the scalar coordinate -/

namespace Units2

open LabelMeas Centered

set_option linter.unusedSectionVars false

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- **Dilation (and reflection, `c < 0`) of the scalar coordinate** of `W⁺/W ≅ ℝ ⊕ Q`:
`(t, q) ↦ (c t, q)`.  A change of the unit of the scalar line ("in common units", tex 2570). -/
def dilS (c : ℝ) : ℝ × Q →ₗ[ℝ] ℝ × Q := LinearMap.prodMap (c • LinearMap.id) LinearMap.id

lemma dilS_apply (c : ℝ) (z : ℝ × Q) : dilS c z = (c * z.1, z.2) := by
  simp [dilS]

lemma dilS_dilS_inv {c : ℝ} (hc : c ≠ 0) (z : ℝ × Q) : dilS c (dilS c⁻¹ z) = z := by
  rw [dilS_apply, dilS_apply]
  ext
  · simp only; field_simp
  · rfl

lemma dilS_inv_dilS {c : ℝ} (hc : c ≠ 0) (z : ℝ × Q) : dilS c⁻¹ (dilS c z) = z := by
  have := dilS_dilS_inv (Q := Q) (inv_ne_zero hc) z
  rwa [inv_inv] at this

variable [MeasurableSpace Q] [BorelSpace Q]

lemma measurable_dilS (c : ℝ) : Measurable (dilS (Q := Q) c) := by
  have e : (dilS (Q := Q) c : ℝ × Q → ℝ × Q) = fun z => (c * z.1, z.2) :=
    funext fun z => dilS_apply c z
  rw [e]
  exact (measurable_fst.const_mul c).prodMk measurable_snd

/-- **Two centered measures expressed in two choices of the scalar unit**: `ν` is a positive
finite multiple of the image of `μ` under a dilation/reflection of the scalar coordinate. -/
def SameUnits (μ ν : Measure (ℝ × Q)) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ ∃ a : ℝ≥0∞, a ≠ 0 ∧ a ≠ ∞ ∧ ν = a • μ.map (dilS c)

lemma SameUnits.refl (μ : Measure (ℝ × Q)) : SameUnits μ μ := by
  refine ⟨1, one_ne_zero, 1, one_ne_zero, ENNReal.one_ne_top, ?_⟩
  have e : (dilS (Q := Q) 1 : ℝ × Q → ℝ × Q) = id := funext fun z => by
    rw [dilS_apply, one_mul]; rfl
  rw [e, Measure.map_id, one_smul]

lemma SameUnits.symm {μ ν : Measure (ℝ × Q)} (h : SameUnits μ ν) : SameUnits ν μ := by
  obtain ⟨c, hc, a, ha0, hat, rfl⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, a⁻¹, ENNReal.inv_ne_zero.2 hat, ENNReal.inv_ne_top.2 ha0, ?_⟩
  rw [Measure.map_smul _ (measurable_dilS _).aemeasurable,
    Measure.map_map (measurable_dilS _) (measurable_dilS _)]
  have e : (dilS (Q := Q) c⁻¹ ∘ dilS c : ℝ × Q → ℝ × Q) = id :=
    funext fun z => dilS_inv_dilS hc z
  rw [e, Measure.map_id, smul_smul, ENNReal.inv_mul_cancel ha0 hat, one_smul]

/-- the ray stabilizer of an image under an invertible additive map -/
lemma mem_rayStab_map_iff {L L' : ℝ × Q →ₗ[ℝ] ℝ × Q} (hL : Measurable L) (hL' : Measurable L')
    (h1 : ∀ z, L' (L z) = z) (h2 : ∀ z, L (L' z) = z) (μ : Measure (ℝ × Q)) (w : ℝ × Q) :
    w ∈ rayStab (ℝ × Q) (μ.map L) ↔ L' w ∈ rayStab (ℝ × Q) μ := by
  rw [mem_rayStab, mem_rayStab]
  simp only [PreservesRay, vadd_eq_add]
  have hcomp : (fun x => w + x) ∘ L = L ∘ fun x => L' w + x := funext fun x => by
    simp only [Function.comp, map_add, h2]
  constructor
  · rintro ⟨c, hc0, hct, hc⟩
    refine ⟨c, hc0, hct, ?_⟩
    have h : ((μ.map L).map (fun x => w + x)).map L' = (c • μ.map L).map L' := by rw [hc]
    rw [Measure.map_map (measurable_const_add w) hL, hcomp,
      ← Measure.map_map hL (measurable_const_add _), Measure.map_map hL' hL,
      Measure.map_smul _ hL'.aemeasurable, Measure.map_map hL' hL] at h
    have e : (L' ∘ L : ℝ × Q → ℝ × Q) = id := funext h1
    rwa [e, Measure.map_id, Measure.map_id] at h
  · rintro ⟨c, hc0, hct, hc⟩
    refine ⟨c, hc0, hct, ?_⟩
    rw [Measure.map_map (measurable_const_add w) hL, hcomp,
      ← Measure.map_map hL (measurable_const_add _), hc, Measure.map_smul _ hL.aemeasurable]

/-- **The group `J` in another unit**: `w ∈ J(ν)` iff `dilS c⁻¹ w ∈ J(μ)`. -/
lemma SameUnits.mem_rayStab_iff {μ ν : Measure (ℝ × Q)} {c : ℝ} (hc : c ≠ 0) {a : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ∞) (h : ν = a • μ.map (dilS c)) (w : ℝ × Q) :
    w ∈ rayStab (ℝ × Q) ν ↔ dilS c⁻¹ w ∈ rayStab (ℝ × Q) μ := by
  rw [h, mem_rayStab, preservesRay_smul_iff ha0 hat (by fun_prop), ← mem_rayStab]
  exact mem_rayStab_map_iff (measurable_dilS c) (measurable_dilS c⁻¹) (dilS_inv_dilS hc)
    (dilS_dilS_inv hc) μ w

lemma SameUnits.lineal_eq {μ ν : Measure (ℝ × Q)} {c : ℝ} (hc : c ≠ 0) {a : ℝ≥0∞}
    (ha0 : a ≠ 0) (hat : a ≠ ∞) (h : ν = a • μ.map (dilS c)) :
    lineal (rayStab (ℝ × Q) ν) = (lineal (rayStab (ℝ × Q) μ)).comap (dilS c⁻¹) := by
  ext v
  simp only [Submodule.mem_comap, mem_lineal]
  refine forall_congr' fun t => ?_
  rw [SameUnits.mem_rayStab_iff hc ha0 hat h, map_smul]

/-- the discrete case does not depend on the unit -/
lemma SameUnits.disc {μ ν : Measure (ℝ × Q)} (h : SameUnits μ ν)
    (hμ : lineal (rayStab (ℝ × Q) μ) = ⊥) : lineal (rayStab (ℝ × Q) ν) = ⊥ := by
  obtain ⟨c, hc, a, ha0, hat, hν⟩ := h
  rw [SameUnits.lineal_eq hc ha0 hat hν, hμ, Submodule.comap_bot, LinearMap.ker_eq_bot]
  intro x y hxy
  rw [← dilS_dilS_inv hc x, hxy, dilS_dilS_inv hc]

/-- the scalar case does not depend on the unit -/
lemma SameUnits.scal {μ ν : Measure (ℝ × Q)} (h : SameUnits μ ν)
    (hμ : lineal (rayStab (ℝ × Q) μ) = Submodule.span ℝ {((1 : ℝ), (0 : Q))}) :
    lineal (rayStab (ℝ × Q) ν) = Submodule.span ℝ {((1 : ℝ), (0 : Q))} := by
  obtain ⟨c, hc, a, ha0, hat, hν⟩ := h
  rw [SameUnits.lineal_eq hc ha0 hat hν, hμ]
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_span_singleton, dilS_apply]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨c * s, Prod.ext ?_ ?_⟩
    · have := congrArg Prod.fst hs
      simp only [Prod.smul_mk, smul_eq_mul, mul_one] at this ⊢
      rw [this]; field_simp
    · have := congrArg Prod.snd hs
      simpa using this
  · rintro ⟨s, rfl⟩
    exact ⟨c⁻¹ * s, by simp⟩

/-- the mixed case does not depend on the unit -/
lemma SameUnits.mix {μ ν : Measure (ℝ × Q)} (h : SameUnits μ ν)
    (hμ : ∃ q : Q, q ≠ 0 ∧ lineal (rayStab (ℝ × Q) μ) = Submodule.span ℝ {((1 : ℝ), q)}) :
    ∃ q : Q, q ≠ 0 ∧ lineal (rayStab (ℝ × Q) ν) = Submodule.span ℝ {((1 : ℝ), q)} := by
  obtain ⟨c, hc, a, ha0, hat, hν⟩ := h
  obtain ⟨q, hq, hμq⟩ := hμ
  refine ⟨c⁻¹ • q, smul_ne_zero (inv_ne_zero hc) hq, ?_⟩
  rw [SameUnits.lineal_eq hc ha0 hat hν, hμq]
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_span_singleton, dilS_apply]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨c * s, Prod.ext ?_ ?_⟩
    · have := congrArg Prod.fst hs
      simp only [Prod.smul_mk, smul_eq_mul, mul_one] at this ⊢
      rw [this]; field_simp
    · have := congrArg Prod.snd hs
      simp only [Prod.smul_mk] at this ⊢
      rw [← this, smul_smul]
      congr 1
      field_simp
  · rintro ⟨s, rfl⟩
    refine ⟨c⁻¹ * s, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_mk, smul_eq_mul, mul_one]
    · simp only [Prod.smul_mk, smul_smul, mul_comm]

end Units2

/-! ### Quotient measures under a change of coordinates of `W⁺` preserving `W` -/

namespace Units2

open Centered

set_option linter.unusedSectionVars false

section Quot

variable {G T : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G] [NormedAddCommGroup T] [MeasurableSpace T] [BorelSpace T]

/-- the quotient measure of a product with Haar measure is the second factor -/
lemma quotMeas_prod (μG : Measure G) [μG.IsAddHaarMeasure] (ν : Measure T) [SFinite ν] :
    quotMeas μG (μG.prod ν) = ν := by
  ext B hB
  rw [quotMeas, Measure.map_apply measurable_snd hB,
    withDensity_apply _ (measurable_snd hB)]
  have e : (Prod.snd ⁻¹' B : Set (G × T)) = univ ×ˢ B := by ext; simp
  have hr : (μG.prod ν).restrict (univ ×ˢ B) = μG.prod (ν.restrict B) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [e, hr]
  have h := lintegral_prod_mul (μ := μG) (ν := ν.restrict B) (f := bump μG) (g := fun _ => 1)
    (measurable_bump μG).aemeasurable aemeasurable_const
  simp only [mul_one, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    one_mul] at h
  rw [h, lintegral_bump, one_mul]

omit [BorelSpace T] in
/-- **Image of `Haar ⊗ ν` under a change of coordinates `(w, z) ↦ (N₁ w + N₂ z, D z)`** preserving
the subspace `W = G × 0`: a constant multiple of `Haar ⊗ D_* ν` (translation invariance of Haar
measure in each fiber, and its scaling under `N₁`). -/
lemma map_skew_prod (μG : Measure G) [μG.IsAddHaarMeasure] (ν : Measure T) [SFinite ν]
    (N₁ : G ≃ₗ[ℝ] G) {N₂ : T → G} (hN₂ : Measurable N₂) {D : T → T} (hD : Measurable D) :
    (μG.prod ν).map (fun p => (N₁ p.1 + N₂ p.2, D p.2)) =
      ENNReal.ofReal |(LinearMap.det (N₁ : G →ₗ[ℝ] G))⁻¹| • μG.prod (ν.map D) := by
  have hN₁ : Measurable (N₁ : G → G) :=
    (N₁ : G →ₗ[ℝ] G).continuous_of_finiteDimensional.measurable
  have hT : Measurable fun p : G × T => (N₁ p.1 + N₂ p.2, D p.2) :=
    ((hN₁.comp measurable_fst).add (hN₂.comp measurable_snd)).prodMk (hD.comp measurable_snd)
  have hdet : LinearMap.det (N₁ : G →ₗ[ℝ] G) ≠ 0 := (LinearEquiv.isUnit_det' N₁).ne_zero
  ext S hS
  rw [Measure.map_apply hT hS, _root_.smul_apply, smul_eq_mul, Measure.prod_apply_symm (hT hS),
    Measure.prod_apply_symm hS, lintegral_map (measurable_measure_prodMk_right hS) hD,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun z => ?_
  have e : (fun w => (w, z)) ⁻¹' ((fun p : G × T => (N₁ p.1 + N₂ p.2, D p.2)) ⁻¹' S) =
      (N₁ : G →ₗ[ℝ] G) ⁻¹' ((· + N₂ z) ⁻¹' ((fun w => (w, D z)) ⁻¹' S)) := by
    ext w; simp
  rw [e, MeasureTheory.Measure.addHaar_preimage_linearMap _ hdet, measure_preimage_add_right]

/-- **The quotient measure after a change of coordinates of `W⁺` preserving `W`**: if `θ` has
flat volume along `G` and is finite on products of balls, then
`quotMeas (θ.map N) = c • (quotMeas θ).map D` with `c = |det N₁|⁻¹`, for
`N (w, z) = (N₁ w + N₂ z, D z)` ("Dividing out free volume contributes only a scalar", proof of
Lemma 7.11, tex 2556). -/
lemma quotMeas_map_skew (μG : Measure G) [μG.IsAddHaarMeasure] (θ : Measure (G × T))
    (hinv : ∀ a : G, θ.map (fun p : G × T => (p.1 + a, p.2)) = θ)
    (hfin : ∀ n : ℕ, θ (Metric.closedBall (0 : G) n ×ˢ Metric.closedBall (0 : T) n) ≠ ∞)
    (N₁ : G ≃ₗ[ℝ] G) {N₂ : T → G} (hN₂ : Measurable N₂) {D : T → T} (hD : Measurable D) :
    quotMeas μG (θ.map fun p => (N₁ p.1 + N₂ p.2, D p.2)) =
      ENNReal.ofReal |(LinearMap.det (N₁ : G →ₗ[ℝ] G))⁻¹| • (quotMeas μG θ).map D := by
  obtain ⟨hσ, hθ⟩ := eq_haar_prod_of_translation_invariant μG θ hinv
    (fun n => Metric.closedBall (0 : T) n) (fun n => Metric.isClosed_closedBall.measurableSet)
    (fun i j hij => Metric.closedBall_subset_closedBall (by exact_mod_cast hij))
    (by
      refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, by simpa using hn⟩)
    hfin (bump μG) (measurable_bump μG) (lintegral_bump μG)
  change SigmaFinite (quotMeas μG θ) at hσ
  change θ = μG.prod (quotMeas μG θ) at hθ
  rw [hθ, map_skew_prod μG _ N₁ hN₂ hD, quotMeas, withDensity_smul_measure,
    Measure.map_smul _ measurable_snd.aemeasurable, ← quotMeas, quotMeas_prod, quotMeas_prod]

end Quot

end Units2

/-! ## 2. Corollary 7.15 with deck equivariance up to the unit -/

namespace Thm18

open Dynamics Moduli SectionToBox LabelMeas Centered Units2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

namespace StratumInputs

variable (I : StratumInputs 𝔐 μ)

/-- **An almost surely deck-invariant property of the centered measures, invariant under a change
of unit, is null or conull** ("These alternatives are invariant under horocycles, hence can be
treated on whole sets of ergodic labels"; "together with equivariance of the coordinates and of
the disintegrations", proof of Corollary 7.15).  The deck translates of a center carry the same
centered measure only up to the unit of the scalar line (`hdeckU`); the property `P` is invariant
under such a change (`hP`).  Proof: the deck-saturated core `⋂_γ γ⁻¹{P}` is exactly invariant under
the deck group and the horocycle flow and agrees with `{P}` almost everywhere (countable deck
group); then `lift_ae_or_of_invariant`. -/
theorem ae_or_of_sameUnits {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]
    (ζ : I.G.Mt → Measure (ℝ × Q)) (hζu : ∀ (s : ℝ) p, ζ (SL2.uSL s • p) = ζ p)
    (η : Measure (unitAreaLocus A)) [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hdeckU : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), SameUnits (ζ p) (ζ (γ • p)))
    (P : Measure (ℝ × Q) → Prop) (hP : ∀ μ' ν', SameUnits μ' ν' → P μ' → P ν')
    (hm : MeasurableSet {p | P (ζ p)}) :
    (∀ᵐ p ∂(I.G.lift η), P (ζ p)) ∨ (∀ᵐ p ∂(I.G.lift η), ¬ P (ζ p)) := by
  set T : Set I.G.Mt := {p | P (ζ p)} with hT
  set T' : Set I.G.Mt := ⋂ γ : I.G.Γ, (fun p => γ • p) ⁻¹' T with hT'
  have hmem : ∀ p, p ∈ T' ↔ ∀ γ : I.G.Γ, P (ζ (γ • p)) := fun p => by
    simp only [hT', hT, mem_iInter, mem_preimage, mem_ofPred_eq]
  have hT'm : MeasurableSet T' := MeasurableSet.iInter fun γ => (I.G.deck_cont γ).measurable hm
  have hdk : ∀ (δ : I.G.Γ) p, δ • p ∈ T' ↔ p ∈ T' := fun δ p => by
    rw [hmem, hmem]
    constructor
    · intro h γ
      have := h (γ * δ⁻¹)
      rwa [smul_smul, inv_mul_cancel_right] at this
    · intro h γ
      rw [smul_smul]
      exact h _
  have hu : ∀ (s : ℝ) p, SL2.uSL s • p ∈ T' ↔ p ∈ T' := fun s p => by
    rw [hmem, hmem]
    refine forall_congr' fun γ => ?_
    rw [I.G.deck_comm γ (SL2.uSL s) p, hζu]
  have hae : ∀ᵐ p ∂(I.G.lift η), p ∈ T' ↔ p ∈ T := by
    have h := ae_all_iff.2 fun γ : I.G.Γ => (hdeckU γ).and (hdeckU γ⁻¹)
    filter_upwards [h] with p hp
    rw [hmem]
    constructor
    · intro h1
      have := h1 1
      rwa [one_smul] at this
    · intro h1 γ
      exact hP _ _ (hp γ).1 h1
  rcases I.G.lift_ae_or_of_invariant η hgood hT'm hu hdk with h | h
  · left
    filter_upwards [h, hae] with p h1 h2 using h2.1 h1
  · right
    filter_upwards [h, hae] with p h1 h2 h3 using h1 (h2.2 h3)

/-- **Corollary 7.15 (Trichotomy) for one label, with the centered measures deck-equivariant only
up to the unit of the scalar line.**  the exact deck invariance `hζdeck` replaced by `hdeckU`: for
every deck map `γ`, at almost every center the centered measure at `γ p` is the centered measure at
`p` expressed in another unit (dilation or reflection of the scalar coordinate, up to a positive
scalar).  This is what the paper provides: "units depending only on the projected flags and the
second row" (tex 2559–2560) fix the scalar unit only up to a factor under the (non-orthogonal) deck
matrices, and `J_x` is "independent of the recentering in common units" (tex 2570).

Hypotheses: `hζm, hζfin, hζu` (D); `hdeckU` (see `CoordData.ae_sameUnits_deck`); `hgood`; `hJQ`
(Lemma 7.13). Proof: the three cases are invariant under a change of unit (`SameUnits.disc`,
`.scal`, `.mix`), so `ae_or_of_sameUnits` applies; then `trichotomy_cases` at almost every center.
-/
theorem trichotomy_label_units {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]
    (ζ : I.G.Mt → Measure (ℝ × Q)) (hζm : Measurable ζ)
    (hζfin : ∀ p, IsFiniteMeasureOnCompacts (ζ p))
    (hζu : ∀ (s : ℝ) p, ζ (SL2.uSL s • p) = ζ p)
    (η : Measure (unitAreaLocus A)) [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hdeckU : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), SameUnits (ζ p) (ζ (γ • p)))
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hJQ : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : Q, ((0 : ℝ), q) ∈ rayStab (ℝ × Q) (ζ p) → ‖q‖ < ε → q = 0) :
    I.CaseAt (I.DiscC ζ) η ∨ I.CaseAt (I.ScalC ζ) η ∨ I.CaseAt (I.MixC ζ) η := by
  obtain ⟨-, hmD, hmS, -⟩ := measurable_rayStab_translations hζm hζfin
  have hcase : ∀ p, (∃ ε : ℝ, 0 < ε ∧ ∀ q : Q, ((0 : ℝ), q) ∈ rayStab (ℝ × Q) (ζ p) →
      ‖q‖ < ε → q = 0) → I.DiscC ζ p ∨ I.ScalC ζ p ∨ I.MixC ζ p := fun p hp =>
    trichotomy_cases _ (isClosed_rayStab (Or.inr ⟨inferInstance, hζfin p⟩)) hp
  rcases I.ae_or_of_sameUnits ζ hζu η hgood hdeckU
      (fun ρ => lineal (rayStab (ℝ × Q) ρ) = ⊥) (fun _ _ h => h.disc) hmD with hD | hD
  · exact Or.inl (hD.mono fun p hp _ => hp)
  rcases I.ae_or_of_sameUnits ζ hζu η hgood hdeckU
      (fun ρ => lineal (rayStab (ℝ × Q) ρ) = Submodule.span ℝ {((1 : ℝ), (0 : Q))})
      (fun _ _ h => h.scal) hmS with hSc | hSc
  · exact Or.inr (Or.inl (hSc.mono fun p hp _ => hp))
  refine Or.inr (Or.inr ?_)
  filter_upwards [hJQ, hD, hSc] with p hp hpD hpS hpc
  rcases hcase p (hp hpc) with h | h | h
  · exact absurd h hpD
  · exact absurd h hpS
  · exact h

/-- **The negative stages (`Q = 0`)**, with deck equivariance up to the unit: discrete or scalar
case. -/
theorem dichotomy_label_units (ζ : I.G.Mt → Measure (ℝ × (Fin 0 → ℝ))) (hζm : Measurable ζ)
    (hζfin : ∀ p, IsFiniteMeasureOnCompacts (ζ p))
    (hζu : ∀ (s : ℝ) p, ζ (SL2.uSL s • p) = ζ p)
    (η : Measure (unitAreaLocus A)) [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hdeckU : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), SameUnits (ζ p) (ζ (γ • p)))
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good) :
    I.CaseAt (I.DiscC ζ) η ∨ I.CaseAt (I.ScalC ζ) η := by
  rcases I.trichotomy_label_units ζ hζm hζfin hζu η hdeckU hgood
    (Eventually.of_forall fun _ _ => ⟨1, one_pos, fun q _ _ => Subsingleton.elim q 0⟩)
    with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · refine Or.inl (h.mono fun p hp hpc => ?_)
    obtain ⟨q, hq, -⟩ := hp hpc
    exact absurd (Subsingleton.elim q 0) hq

/-- **The counting lift is deck invariant**: `lift η (γ⁻¹ E) = lift η E` (the counting formula
`lift_apply` and `pr ∘ γ = pr`). -/
theorem lift_preimage_deck (η : Measure (unitAreaLocus A)) (γ : I.G.Γ) {E : Set I.G.Mt}
    (hE : MeasurableSet E) : I.G.lift η ((fun p => γ • p) ⁻¹' E) = I.G.lift η E := by
  rw [I.G.lift_apply _ _ ((I.G.deck_cont γ).measurable hE), I.G.lift_apply _ _ hE]
  refine lintegral_congr fun x => ?_
  congr 1
  have hinj : Function.Injective fun p : I.G.Mt => γ • p := MulAction.injective γ
  rw [← hinj.encard_image]
  congr 1
  ext q
  constructor
  · rintro ⟨q₀, ⟨hq₀, hq₀E⟩, rfl⟩
    refine ⟨?_, hq₀E⟩
    simp only [mem_preimage, mem_singleton_iff] at hq₀ ⊢
    rw [I.G.pr_deck, hq₀]
  · rintro ⟨hq, hqE⟩
    refine ⟨γ⁻¹ • q, ⟨?_, ?_⟩, smul_inv_smul γ q⟩
    · simp only [mem_preimage, mem_singleton_iff] at hq ⊢
      rw [I.G.pr_deck, hq]
    · simpa only [mem_preimage, smul_inv_smul] using hqE

lemma ae_deck_of_ae (η : Measure (unitAreaLocus A)) (γ : I.G.Γ) {P : I.G.Mt → Prop}
    (h : ∀ᵐ p ∂(I.G.lift η), P p) : ∀ᵐ p ∂(I.G.lift η), P (γ • p) := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_)
    ((I.lift_preimage_deck η γ hNm).trans hN0))
  exact hNsub hp

/-! ## 3. The centered measures in common units -/

namespace CoordData

variable {I} {dw dq : ℕ} (D : CoordData I dw dq) (η : Measure (unitAreaLocus A))

/-- **The retained centers, in common units** (tex 2415–2419, 2700–2702, 2570): all deck
translates are good (the sum (7.3) is direct and the larger-coset leaf is Radon with flat volume
along `W`) and carry a centered measure finite on balls.  Unlike `Gset`, no exact equality of the
centered measures at deck translates is required: they agree only up to the unit of the scalar
line (`ae_sameUnits_deck`), which is all the paper uses ("independent of the recentering in common
units", tex 2570). -/
def GsetU : Set I.G.Mt :=
  {p | ∀ γ : I.G.Γ, D.Good η (γ • p) ∧ ∀ n : ℕ, D.ζ₀ η (γ • p) (Metric.closedBall 0 n) < ∞}

/-- **The centered measure `θ_x` in the units of the coordinate data** at the center `p`
(tex 2530–2541), the point mass at `0` at the discarded centers. -/
noncomputable def zetaU : I.G.Mt → Measure (Tq dq) :=
  haveI := Classical.decPred (· ∈ D.GsetU η)
  (D.GsetU η).piecewise (D.ζ₀ η) fun _ => Measure.dirac 0

lemma measurableSet_GsetU : MeasurableSet (D.GsetU η) := by
  have hB : ∀ n : ℕ, MeasurableSet (Metric.closedBall (0 : Tq dq) n) := fun n =>
    Metric.isClosed_closedBall.measurableSet
  have e : D.GsetU η = ⋂ γ : I.G.Γ, (fun p => γ • p) ⁻¹' ({p | D.Good η p} ∩
      ⋂ n : ℕ, {p | D.ζ₀ η p (Metric.closedBall 0 n) < ∞}) := by
    ext p
    simp only [GsetU, mem_iInter, mem_inter_iff, mem_preimage, mem_ofPred_eq]
  rw [e]
  exact MeasurableSet.iInter fun γ => (I.G.deck_cont γ).measurable
    ((D.measurableSet_Good η).inter (MeasurableSet.iInter fun n => measurableSet_lt
      ((Measure.measurable_coe (hB n)).comp (D.measurable_ζ₀ η)) measurable_const))

/-- `hζm` for the centered measures in common units -/
theorem measurable_zetaU : Measurable (D.zetaU η) :=
  Measurable.piecewise (D.measurableSet_GsetU η) (D.measurable_ζ₀ η) measurable_const

lemma zetaU_of_mem {p : I.G.Mt} (hp : p ∈ D.GsetU η) : D.zetaU η p = D.ζ₀ η p := by
  classical
  rw [zetaU, Set.piecewise_eq_of_mem _ _ _ hp]

lemma zetaU_of_not_mem {p : I.G.Mt} (hp : p ∉ D.GsetU η) : D.zetaU η p = Measure.dirac 0 := by
  classical
  rw [zetaU, Set.piecewise_eq_of_notMem _ _ _ hp]

lemma GoodU_one {p : I.G.Mt} (hp : p ∈ D.GsetU η) : D.Good η p := by
  simpa using (hp 1).1

/-- `hζfin` for the centered measures in common units -/
theorem isFiniteMeasureOnCompacts_zetaU (p : I.G.Mt) :
    IsFiniteMeasureOnCompacts (D.zetaU η p) := by
  by_cases hp : p ∈ D.GsetU η
  · have hfin : ∀ n : ℕ, D.ζ₀ η p (Metric.closedBall 0 n) < ∞ := by simpa using (hp 1).2
    rw [D.zetaU_of_mem η hp]
    refine ⟨fun K hK => ?_⟩
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact (measure_mono (hr.trans (Metric.closedBall_subset_closedBall hn))).trans_lt (hfin n)
  · rw [D.zetaU_of_not_mem η hp]
    infer_instance

lemma mem_GsetU_deck_iff (γ' : I.G.Γ) (p : I.G.Mt) : γ' • p ∈ D.GsetU η ↔ p ∈ D.GsetU η := by
  constructor
  · intro h γ
    have := h (γ * γ'⁻¹)
    rwa [smul_smul, inv_mul_cancel_right] at this
  · intro h γ
    rw [smul_smul]
    exact h _

lemma mem_GsetU_uSL {p : I.G.Mt} (hp : p ∈ D.GsetU η) (s : ℝ) : SL2.uSL s • p ∈ D.GsetU η := by
  intro γ
  obtain ⟨hg, hf⟩ := hp γ
  rw [I.G.deck_comm γ (SL2.uSL s) p, D.ζ₀_uSL η hg]
  exact ⟨D.Good_uSL η hg s, hf⟩

/-- `hζu` (exact) for the centered measures in common units -/
theorem zetaU_uSL (s : ℝ) (p : I.G.Mt) : D.zetaU η (SL2.uSL s • p) = D.zetaU η p := by
  by_cases hp : p ∈ D.GsetU η
  · rw [D.zetaU_of_mem η hp, D.zetaU_of_mem η (D.mem_GsetU_uSL η hp s)]
    exact D.ζ₀_uSL η (D.GoodU_one η hp) s
  · have hp' : SL2.uSL s • p ∉ D.GsetU η := fun h => hp (by
      simpa only [uSL_neg_smul_uSL] using D.mem_GsetU_uSL η h (-s))
    rw [D.zetaU_of_not_mem η hp, D.zetaU_of_not_mem η hp']

/-- At a good center the quotient measure is finite on balls (`θc = vol ⊗ quotMeas θc`). -/
lemma ζ₀_fin_of_good {p : I.G.Mt} (hp : D.Good η p) (n : ℕ) :
    D.ζ₀ η p (Metric.closedBall 0 n) < ∞ := by
  have hG := hp
  obtain ⟨-, hfin, -⟩ := hp
  have hinv : ∀ a : Ew dw, (D.θc η p).map (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) =
      D.θc η p := fun a => by
    have e : (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) = (· + (a, 0)) :=
      funext fun z => Prod.ext rfl (add_zero _).symm
    rw [e]; exact D.flat_all η hG a
  have hfin' : ∀ k : ℕ, D.θc η p (Metric.closedBall (0 : Ew dw) k ×ˢ
      Metric.closedBall (0 : Tq dq) k) ≠ ∞ := fun k => by
    rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hfin k).ne
  obtain ⟨hσ, hθ⟩ := eq_haar_prod_of_translation_invariant (volume : Measure (Ew dw)) (D.θc η p)
    hinv (fun n => Metric.closedBall (0 : Tq dq) n)
    (fun n => Metric.isClosed_closedBall.measurableSet)
    (fun i j hij => Metric.closedBall_subset_closedBall (by exact_mod_cast hij))
    (by
      refine eq_univ_of_forall fun z => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, by simpa using hn⟩)
    hfin' (bump volume) (measurable_bump volume) (lintegral_bump volume)
  change D.θc η p = (volume : Measure (Ew dw)).prod
    (quotMeas (volume : Measure (Ew dw)) (D.θc η p)) at hθ
  change SigmaFinite (quotMeas (volume : Measure (Ew dw)) (D.θc η p)) at hσ
  obtain ⟨a, -, hat, ha⟩ := normalize_eq (quotMeas (volume : Measure (Ew dw)) (D.θc η p))
  rw [ζ₀, ha, _root_.smul_apply, smul_eq_mul]
  refine ENNReal.mul_lt_top hat.lt_top ?_
  have hm : (n : ℝ) ≤ max (n : ℝ) 1 := le_max_left _ _
  obtain ⟨k, hk⟩ := exists_nat_ge (max (n : ℝ) 1)
  have h1 := hfin' k
  rw [hθ, Measure.prod_prod] at h1
  have hpos : (volume : Measure (Ew dw)) (Metric.closedBall 0 k) ≠ 0 :=
    (Metric.measure_closedBall_pos _ _ (by
      have : (1 : ℝ) ≤ k := (le_max_right _ _).trans hk
      linarith)).ne'
  have h2 : quotMeas (volume : Measure (Ew dw)) (D.θc η p) (Metric.closedBall 0 k) < ∞ := by
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.mul_top hpos] at h1
    exact h1 rfl
  exact (measure_mono (Metric.closedBall_subset_closedBall (hm.trans hk))).trans_lt h2

/-- **The retained centers in common units are conull** as soon as the good centers are: the
condition at the deck translates follows from the deck invariance of the counting lift
(countable deck group), and finiteness on balls from the product structure (`ζ₀_fin_of_good`).
Hypothesis `hgood` (Good centers a.e.: directness of (7.3), Radon leaves, flat volume along `W`;
see the notes for what discharges it). -/
theorem ae_mem_GsetU (hgood : ∀ᵐ p ∂(I.G.lift η), D.Good η p) :
    ∀ᵐ p ∂(I.G.lift η), p ∈ D.GsetU η := by
  have h := ae_all_iff.2 fun γ : I.G.Γ => I.ae_deck_of_ae η γ hgood
  filter_upwards [h] with p hp γ
  exact ⟨hp γ, fun n => D.ζ₀_fin_of_good η (hp γ) n⟩

/-- **`zetaU` is the paper's `θ_x` almost everywhere** (in the units of the coordinate data),
given that almost every center is good. -/
theorem ae_zetaU_eq (hgood : ∀ᵐ p ∂(I.G.lift η), D.Good η p) :
    ∀ᵐ p ∂(I.G.lift η), D.zetaU η p = normalize (quotMeas (volume : Measure (Ew dw))
      (D.θc η p)) := by
  filter_upwards [D.ae_mem_GsetU η hgood] with p hp
  rw [D.zetaU_of_mem η hp]
  rfl

/-- **Deck equivariance of the centered measures up to the unit** (proof of Corollary 7.15:
"equivariance of the coordinates and of the disintegrations"; Lemma 7.11: "Dividing out free volume
contributes only a scalar").  Hypothesis `hdeckθ` (D/G): at almost every retained center `p`, the
larger-coset leaf at `γ p`, read in the coordinates (7.3) at `γ p`, is a positive multiple of the
leaf at `p` read at `p`, pushed by a change of coordinates `(w, (t, q)) ↦ (N₁ w + N₂ (t, q),
(c t, q))`: deck maps preserve the counting lift and the larger cosets, the deck matrix `ρ(γ)`
carries `W⁺` and `W` at `p` to those at `γ p`, fixes `Q ⊂ K` pointwise ("The kernel `K` is fixed
in the labelled frames", tex 782, field `ρ_K`), and multiplies the scalar unit by some `c ≠ 0`
(deck matrices are not orthogonal, so the Euclidean unit is not preserved).  Conclusion: the
centered measures at `p` and `γ p` agree up to the unit (`SameUnits`).  Proof: `quotMeas_map_skew`
(flat volume along `W` at the good center) and `normalize_eq`. -/
theorem ae_sameUnits_deck
    (hdeckθ : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), p ∈ D.GsetU η →
      ∃ (r : ℝ≥0∞) (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw) (c : ℝ),
        r ≠ 0 ∧ r ≠ ∞ ∧ c ≠ 0 ∧ D.θc η (γ • p) =
          r • (D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2)))
    (γ : I.G.Γ) : ∀ᵐ p ∂(I.G.lift η), SameUnits (D.zetaU η p) (D.zetaU η (γ • p)) := by
  filter_upwards [hdeckθ γ] with p hp
  by_cases hpG : p ∈ D.GsetU η
  · have hγ : γ • p ∈ D.GsetU η := (D.mem_GsetU_deck_iff η γ p).2 hpG
    obtain ⟨r, N₁, N₂, c, hr0, hrt, hc, hθ⟩ := hp hpG
    rw [D.zetaU_of_mem η hpG, D.zetaU_of_mem η hγ, ζ₀, ζ₀, hθ]
    have hG := D.GoodU_one η hpG
    have hinv : ∀ a : Ew dw, (D.θc η p).map (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) =
        D.θc η p := fun a => by
      have e : (fun z : Ew dw × Tq dq => (z.1 + a, z.2)) = (· + (a, 0)) :=
        funext fun z => Prod.ext rfl (add_zero _).symm
      rw [e]; exact D.flat_all η hG a
    have hfin' : ∀ k : ℕ, D.θc η p (Metric.closedBall (0 : Ew dw) k ×ˢ
        Metric.closedBall (0 : Tq dq) k) ≠ ∞ := fun k => by
      rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hG.2.1 k).ne
    have hN₂ : Measurable (N₂ : Tq dq → Ew dw) := N₂.continuous_of_finiteDimensional.measurable
    have hq := quotMeas_map_skew (volume : Measure (Ew dw)) (D.θc η p) hinv hfin' N₁ hN₂
      (measurable_dilS c)
    have hsm : quotMeas (volume : Measure (Ew dw)) (r • (D.θc η p).map
        (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2))) = r • quotMeas (volume : Measure (Ew dw))
        ((D.θc η p).map (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2))) := by
      rw [quotMeas, withDensity_smul_measure, Measure.map_smul _ measurable_snd.aemeasurable,
        ← quotMeas]
    rw [hsm, hq]
    set q0 := quotMeas (volume : Measure (Ew dw)) (D.θc η p) with hq0
    set k : ℝ≥0∞ := ENNReal.ofReal |(LinearMap.det (N₁ : Ew dw →ₗ[ℝ] Ew dw))⁻¹| with hk
    have hdet : LinearMap.det (N₁ : Ew dw →ₗ[ℝ] Ew dw) ≠ 0 := (LinearEquiv.isUnit_det' N₁).ne_zero
    have hk0 : k ≠ 0 := by
      rw [hk, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.2 (inv_ne_zero hdet)
    have hkt : k ≠ ∞ := ENNReal.ofReal_ne_top
    obtain ⟨a, ha0, hat, ha⟩ := normalize_eq q0
    obtain ⟨a', ha0', hat', ha'⟩ := normalize_eq (r • (k • q0.map (dilS c)))
    refine ⟨c, hc, a' * r * k * a⁻¹, ?_, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha0' hr0) hk0) (ENNReal.inv_ne_zero.2 hat)
    · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top hat' hrt) hkt)
        (ENNReal.inv_ne_top.2 ha0)
    · rw [ha', ha, Measure.map_smul _ (measurable_dilS c).aemeasurable, smul_smul, smul_smul,
        smul_smul]
      congr 1
      rw [mul_assoc (a' * r * k), ENNReal.inv_mul_cancel ha0 hat, mul_one, mul_assoc]
  · have hγ : γ • p ∉ D.GsetU η := fun h => hpG ((D.mem_GsetU_deck_iff η γ p).1 h)
    rw [D.zetaU_of_not_mem η hpG, D.zetaU_of_not_mem η hγ]
    exact SameUnits.refl _

section CopyU

open MeasureTheory.Measure ProbabilityTheory

/-! ### Lemma 7.13: the reading of `J_x ∩ Q` on the larger-coset leaves -/

/-- **Definition 7.12 with (7.3) on the larger-coset leaf**: at a retained complete center `p`,
if the centered measure is moved by `(0, q) ∈ ℝ ⊕ Q` to a multiple of itself, then the relative
translation `R_{ι_Q q}` moves the larger-coset leaf through `p` to the same multiple of itself.
Proof: flat volume along `W` makes the leaf, read in the coordinates (7.3), the product of
volume on `W` and the quotient measure (`map_snd_add_eq_smul`); `R_{ι_Q q}` keeps the larger
coset and acts there as the translation by `(0, (0, q))` in these coordinates, which are
injective on the larger coset (`map_eq_smul_of_coords`). -/
theorem map_Rwc_eq_smulU (I7 : Sec7Inputs I.G) [IsFiniteMeasure η] (hιK : ∀ q, D.ιQ *ᵥ q ∈ I.G.V.K)
    {p : I.G.Mt} (hpc : I.G.comp p ∈ I.G.completeC) {q : Fin dq → ℝ}
    (hq : ((0 : ℝ), q) ∈ rayStab (Tq dq) (D.zetaU η p)) :
    ∃ c : ℝ≥0∞, ((D.dis η).2 (D.qc p)).map (I.G.Rwc (D.ιQ *ᵥ q)) =
      c • (D.dis η).2 (D.qc p) := by
  classical
  have := I7.standardBorel
  have := measurableEq_index I7
  have hdis := D.dis_spec η I7
  by_cases hp : p ∈ D.GsetU η
  swap
  · rw [zetaU, Set.piecewise_eq_of_notMem _ _ _ hp, mem_rayStab] at hq
    have h0 : ((0 : ℝ), q) = 0 := eq_zero_of_preservesRay_dirac (by
      simpa only [vadd_eq_add] using hq)
    have hq0 : q = 0 := congrArg Prod.snd h0
    refine ⟨1, ?_⟩
    rw [hq0, Matrix.mulVec_zero, I.G.Rwc_zero, Measure.map_id, one_smul]
  rw [zetaU, Set.piecewise_eq_of_mem _ _ _ hp, mem_rayStab] at hq
  have hG : D.Good η p := D.GoodU_one η hp
  have hF := hG.1
  have hfin := hG.2.1
  obtain ⟨a, ha0, hatop, hnorm⟩ := normalize_eq (quotMeas (volume : Measure (Ew dw)) (D.θc η p))
  have hq' : PreservesRay (quotMeas (volume : Measure (Ew dw)) (D.θc η p))
      (· + ((0 : ℝ), q)) := by
    have h1 := hq
    rw [ζ₀, hnorm, preservesRay_smul_iff ha0 hatop (by fun_prop)] at h1
    simpa only [vadd_eq_add, add_comm] using h1
  obtain ⟨c, -, -, hc⟩ := hq'
  have hprod := map_snd_add_eq_smul (volume : Measure (Ew dw)) (D.θc η p)
    (fun a' => by
      have e : (fun z : Ew dw × Tq dq => (z.1 + a', z.2)) = (· + (a', 0)) :=
        funext fun z => Prod.ext rfl (add_zero _).symm
      rw [e]; exact D.flat_all η hG a')
    (fun n => by
      rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hfin n).ne) hc
  -- the larger coset of `p`
  set S : Set I.G.Mt := D.qc ⁻¹' {D.qc p} with hSdef
  have hSm : MeasurableSet S := D.measurable_qc (measurableSet_singleton _)
  have hθS : (D.dis η).2 (D.qc p) Sᶜ = 0 := by
    rw [hSdef, ← preimage_compl]
    exact hdis.fiber (D.qc p) ({D.qc p}ᶜ) (measurableSet_singleton _).compl (by simp)
  have hcompS : ∀ p' ∈ S, I.G.comp p' = I.G.comp p := fun p' hp' => congrArg Prod.fst hp'
  have hMS : ∀ p' ∈ S, D.Mm p *ᵥ ((I.G.dev p').1 - (I.G.dev p).1) = 0 := fun p' hp' => by
    have h2 : D.Mm p' *ᵥ (I.G.dev p').1 = D.Mm p *ᵥ (I.G.dev p).1 := congrArg Prod.snd hp'
    rw [D.Mm_eq_of_comp (hcompS p' hp')] at h2
    rw [Matrix.mulVec_sub, h2, sub_self]
  have hinj : InjOn (fun p' => D.F (p, p')) S := by
    intro p₁ h₁ p₂ h₂ h12
    have e1 := D.eq_Z_of_Mm (hMS p₁ h₁)
    have e2 := D.eq_Z_of_Mm (hMS p₂ h₂)
    have hL : D.Lm p *ᵥ ((I.G.dev p₁).1 - (I.G.dev p).1) =
        D.Lm p *ᵥ ((I.G.dev p₂).1 - (I.G.dev p).1) := convL_injective dw dq h12
    rw [hL] at e1
    have hx : (I.G.dev p₁).1 = (I.G.dev p₂).1 := sub_left_inj.1 (e1.trans e2.symm)
    have hc2 : I.G.comp p₂ ∈ I.G.completeC := by rw [hcompS p₂ h₂]; exact hpc
    exact I.G.eq_of_dev_fst_eq hc2 ((hcompS p₁ h₁).trans (hcompS p₂ h₂).symm) hx
  have : Nonempty I.G.Mt := ⟨p⟩
  have hFm : Measurable fun p' => D.F (p, p') := D.measurable_F.comp measurable_prodMk_left
  obtain ⟨gi, hgi, hgiF⟩ := exists_leftInverse_on hSm hFm hinj
  set v := D.ιQ *ᵥ q with hv
  have hvK : v ∈ I.G.V.K := hιK q
  have hvZ : v = D.Z p *ᵥ cq q := (D.Z_cq p q).symm
  have hR : ∀ p' ∈ S, I.G.comp (I.G.Rwc v p') = I.G.comp p' ∧
      (I.G.dev (I.G.Rwc v p')).1 = (I.G.dev p').1 + v := fun p' hp' => by
    have hc' : I.G.comp p' ∈ I.G.completeC := by rw [hcompS p' hp']; exact hpc
    rw [I.G.Rwc_of_complete hc']
    obtain ⟨h1, h2⟩ := I.G.Rw_spec hc' hvK
    exact ⟨h1, by rw [h2]⟩
  have hRS : ∀ p' ∈ S, I.G.Rwc v p' ∈ S := fun p' hp' => by
    obtain ⟨h1, h2⟩ := hR p' hp'
    change D.qc (I.G.Rwc v p') = D.qc p
    rw [← (show D.qc p' = D.qc p from hp')]
    unfold qc
    rw [h1, D.Mm_eq_of_comp h1, h2, Matrix.mulVec_add, D.Mm_eq_of_comp (hcompS p' hp'), hvZ,
      D.Mm_Z_mulVec hF, add_zero]
  have hRF : ∀ p' ∈ S, D.F (p, I.G.Rwc v p') = D.F (p, p') + ((0 : Ew dw), ((0 : ℝ), q)) :=
    fun p' hp' => by
      obtain ⟨-, h2⟩ := hR p' hp'
      unfold F
      simp only
      rw [h2, show (I.G.dev p').1 + v - (I.G.dev p).1 = ((I.G.dev p').1 - (I.G.dev p).1) + v by
        abel, Matrix.mulVec_add, map_add, hvZ, D.Lm_Z_mulVec hF, convL_cq]
  refine ⟨c, map_eq_smul_of_coords hθS hFm hgi hgiF hRS hRF ?_⟩
  change (D.θc η p).map _ = c • D.θc η p
  rw [← hprod]
  congr 1
  funext z
  exact Prod.ext (add_zero _) rfl

/-- **`JQData` (Lemma 7.13, data part) on the stratum** for the centered measures `zetaU`: the
embedding `ι_Q` of `Q` (D: Definition 7.4, a frame of a complement of `S(η)` in `K`), the
disintegration of the counting lift over the larger cosets (D: tex 2470, 2407–2413), and the
reading of `J_x ∩ Q` on the larger-coset leaves, *proved* from (7.3) and Definition 7.12
(`map_Rwc_eq_smulU`).

Hypotheses: `I7` (G); `η` finite (D: a label is a probability measure); `hιinj`, `hιK`, `hιS`
(D: "`Q = K ⊖ S`, the orthogonal complement in fixed Euclidean coordinates", Definition 7.4; any
complement gives the same `W⁺/W`, `exists_ιQ`). -/
theorem jqDataU (I7 : Sec7Inputs I.G) [IsFiniteMeasure η]
    (hιinj : Function.Injective (Matrix.mulVecLin D.ιQ)) (hιK : ∀ q, D.ιQ *ᵥ q ∈ I.G.V.K)
    (hιS : LinearMap.range (Matrix.mulVecLin D.ιQ) ⊓ I.relStab η = ⊥) :
    I.JQData η (D.zetaU η) :=
  ⟨Matrix.mulVecLin D.ιQ, I.G.Cmp × (Fin I.G.V.dV → ℝ), inferInstance, D.qc, (D.dis η).1,
    (D.dis η).2, hιinj, fun q => hιK q, hιS, D.dis_spec η I7,
    ae_of_all _ fun _ hpc _ hq => D.map_Rwc_eq_smulU η I7 hιK hpc hq⟩

/-! ### The larger-coset data of `CosetData` (fields 1 and 2) -/

/-- At a retained center, a translation `u ∈ ℝ ⊕ Q` in the ray stabilizer of the centered
measure moves the larger-coset leaf in the coordinates (7.3) to a positive finite multiple of
itself (`J_x` read on the leaf, Definition 7.12 and (7.3)). -/
lemma exists_map_snd_of_rayStabU {p : I.G.Mt} (hp : p ∈ D.GsetU η) {u : Tq dq}
    (hu : u ∈ rayStab (Tq dq) (D.zetaU η p)) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (D.θc η p).map (fun z : Ew dw × Tq dq => (z.1, z.2 + u)) = c • D.θc η p := by
  classical
  rw [zetaU, Set.piecewise_eq_of_mem _ _ _ hp, mem_rayStab] at hu
  have hG : D.Good η p := D.GoodU_one η hp
  obtain ⟨a, ha0, hatop, hnorm⟩ := normalize_eq (quotMeas (volume : Measure (Ew dw)) (D.θc η p))
  have hu' : PreservesRay (quotMeas (volume : Measure (Ew dw)) (D.θc η p)) (· + u) := by
    have h1 := hu
    rw [ζ₀, hnorm, preservesRay_smul_iff ha0 hatop (by fun_prop)] at h1
    simpa only [vadd_eq_add, add_comm] using h1
  obtain ⟨c, hc0, hctop, hc⟩ := hu'
  refine ⟨c, hc0, hctop, map_snd_add_eq_smul (volume : Measure (Ew dw)) (D.θc η p)
    (fun a' => ?_) (fun n => ?_) hc⟩
  · have e : (fun z : Ew dw × Tq dq => (z.1 + a', z.2)) = (· + (a', 0)) :=
      funext fun z => Prod.ext rfl (add_zero _).symm
    rw [e]; exact D.flat_all η hG a'
  · rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hG.2.1 n).ne

lemma mem_GsetU_of_scal {p : I.G.Mt} (h : I.ScalC (D.zetaU η) p) : p ∈ D.GsetU η := by
  classical
  by_contra hp
  have h1 : ((1 : ℝ), (0 : Fin dq → ℝ)) ∈ lineal (rayStab (Tq dq) (D.zetaU η p)) := by
    have := h
    unfold ScalC at this
    rw [this]
    exact Submodule.mem_span_singleton_self _
  have h2 := lineal_le _ h1
  rw [zetaU, Set.piecewise_eq_of_notMem _ _ _ hp, SetLike.mem_coe, mem_rayStab] at h2
  have h3 := eq_zero_of_preservesRay_dirac (by simpa only [vadd_eq_add] using h2)
  simp at h3

/-- **The larger-coset leaves of one complete component, in section coordinates** (fields 1 and
2 of `CosetData`, tex 2470, 2407–2413, (7.3), Definition 7.12).  Let the leaf of the component
`b` be `r` times the canonical one, `κ_b = r ∫ lc(b, a) dνc(a | b)`.  The larger cosets in the
section coordinates of Lemma 7.2 are the fibers of a linear projection `qp` along
`ι_b⁻¹ W⁺`; the leaves `θ_a` are `r` times the canonical larger-coset leaves read in section
coordinates.  Field 2: if the centers of a nonzero leaf are almost surely in the scalar case,
pick one such center `p`; its centered measure is ray-invariant under the scalar line, so the
larger-coset leaf is moved by the translation along `e_b` to a positive multiple of itself
(`exists_map_snd_of_rayStabU`, flat volume along `W` and the injectivity of (7.3) on the larger
coset, `map_eq_smul_of_coords`).

Hypothesis `hce` (D): the scalar direction `e_b` of the stage lies in `W_{ℓ+1} = W + ℝe` of the
coordinate data ("`W⁺ = W + ℝe`", tex 2482; "the positive lift has zero `Q` coordinate",
tex 2477). -/
theorem cosetLeavesU (I7 : Sec7Inputs I.G) [IsFiniteMeasure η] {b : I.G.Cmp}
    (hbc : b ∈ I.G.completeC) (esec : Fin (I.G.V.dV - 1) → ℝ) (ce : IZ dw dq → ℝ)
    (hce0 : ∀ k, ce (Sum.inr (Sum.inr k)) = 0)
    (hce : I.G.secι b esec = D.Z (I.G.Φ b 0) *ᵥ ce) (r : ℝ≥0∞) :
    ∃ (qp : (Fin (I.G.V.dV - 1) → ℝ) → (Fin (I.G.V.dV - 1) → ℝ))
      (ν : Measure (Fin (I.G.V.dV - 1) → ℝ))
      (θa : (Fin (I.G.V.dV - 1) → ℝ) → Measure (Fin (I.G.V.dV - 1) → ℝ)),
      IsFiberDisintegration ((r • ((D.dis η).1.condKernel b).bind
        fun a => (D.dis η).2 (b, a)).comap (I.G.Φ b)) qp ν θa ∧
      (∀ a, θa a ≠ 0 → (∀ᵐ w ∂(θa a), I.G.Φ b w ∈ {p | I.ScalC (D.zetaU η) p}) →
        ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧
          (θa a).map (· + t • esec) = ENNReal.ofReal c • θa a) ∧
      (∀ a, ∃ (r' : ℝ≥0∞) (B : I.G.Cmp × (Fin I.G.V.dV → ℝ)),
        θa a = r' • ((D.dis η).2 B).comap (I.G.Φ b)) := by
  classical
  have := I7.standardBorel
  have := measurableEq_index I7
  have := D.isFiniteMeasure_dis η
  have hdis := D.dis_spec η I7
  set lc := (D.dis η).2 with hlc
  set K := (D.dis η).1.condKernel with hK
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  obtain ⟨hιinj, -, -, hdevΦ⟩ := I.G.sec_spec hbc
  set p₀ := I.G.Φ b 0 with hp₀
  set ι := I.G.secι b with hι
  set xb := I.G.secX b with hxb
  set Mb := D.Mm p₀ with hMb
  have hcompΦ : ∀ w, I.G.comp (I.G.Φ b w) = b := I.G.comp_Φ b hbc
  have hMΦ : ∀ w, D.Mm (I.G.Φ b w) = Mb := fun w =>
    D.Mm_eq_of_comp ((hcompΦ w).trans (hcompΦ 0).symm)
  set N : (Fin (I.G.V.dV - 1) → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) := Mb.mulVecLin ∘ₗ ι with hN
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl (LinearMap.ker N)
  set qp := C.projection (LinearMap.ker N) hC.symm with hqp
  have hqpC : ∀ w, qp w ∈ C := fun w => Submodule.projection_apply_mem _ _
  have hqp_self : ∀ c ∈ C, qp c = c := fun c hc =>
    Submodule.projection_apply_of_mem_left hC.symm hc
  have hqp_ker : ∀ w, w - qp w ∈ LinearMap.ker N := fun w => by
    rw [← Submodule.projection_apply_eq_zero_iff hC.symm, map_sub, sub_eq_zero]
    exact (hqp_self _ (hqpC w)).symm
  have hqp_eq : ∀ w w', w - w' ∈ LinearMap.ker N → qp w = qp w' := fun w w' h => by
    rw [← Submodule.projection_apply_eq_zero_iff hC.symm, map_sub, sub_eq_zero] at h
    exact h
  set τ : (Fin (I.G.V.dV - 1) → ℝ) → (Fin I.G.V.dV → ℝ) := fun w => Mb *ᵥ (xb + ι w) with hτ
  have hτN : ∀ w, τ w = Mb *ᵥ xb + N w := fun w => by
    simp only [hτ, hN, LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_add]
  have hqcΦ : ∀ w, D.qc (I.G.Φ b w) = (b, τ w) := fun w => by
    unfold qc
    rw [hcompΦ w, hMΦ w, hdevΦ w]
  have hτqp : ∀ w, τ (qp w) = τ w := fun w => by
    have h1 := hqp_ker w
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h1
    rw [hτN, hτN, h1]
  have hτeq : ∀ w w', τ w = τ w' → N (w - w') = 0 := fun w w' h => by
    rw [hτN, hτN, add_left_cancel_iff] at h
    rw [map_sub, h, sub_self]
  -- a left inverse of `N` on `C`
  have hNC : Function.Injective (N ∘ₗ C.subtype) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    have h1 : (c : Fin (I.G.V.dV - 1) → ℝ) ∈ LinearMap.ker N := hc
    have h3 : (c : Fin (I.G.V.dV - 1) → ℝ) = 0 := by
      have := hC.disjoint.le_bot ⟨h1, c.2⟩
      simpa using this
    simp [Subtype.ext_iff, h3]
  obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective (N ∘ₗ C.subtype)
    (LinearMap.ker_eq_bot.2 hNC)
  set σ : (Fin I.G.V.dV → ℝ) → (Fin (I.G.V.dV - 1) → ℝ) :=
    fun a' => (T (a' - Mb *ᵥ xb) : Fin (I.G.V.dV - 1) → ℝ) with hσ
  have hσC : ∀ a', σ a' ∈ C := fun a' => (T _).2
  have hστ : ∀ w, σ (τ w) = qp w := fun w => by
    have h1 : N w = (N ∘ₗ C.subtype) ⟨qp w, hqpC w⟩ := by
      have := hqp_ker w
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
      simpa using this
    simp only [hσ]
    rw [hτN, add_sub_cancel_left, h1, ← LinearMap.comp_apply T, hT, LinearMap.id_apply]
  have hσm : Measurable σ :=
    (continuous_subtypeVal.comp ((LinearMap.continuous_of_finiteDimensional T).comp
      (continuous_sub_right _))).measurable
  have hτm : Measurable τ := by
    have : τ = fun w => Mb *ᵥ xb + N w := funext hτN
    rw [this]
    exact measurable_const.add (LinearMap.continuous_of_finiteDimensional N).measurable
  set Im : Set (Fin I.G.V.dV → ℝ) := range τ with hIm
  have hImm : MeasurableSet Im := by
    have e : Im = (Homeomorph.addLeft (Mb *ᵥ xb)) '' (LinearMap.range N : Set _) := by
      ext v
      simp only [hIm, mem_range, mem_image, SetLike.mem_coe, LinearMap.mem_range,
        Homeomorph.coe_addLeft]
      constructor
      · rintro ⟨w, rfl⟩; exact ⟨N w, ⟨w, rfl⟩, (hτN w).symm⟩
      · rintro ⟨_, ⟨w, rfl⟩, rfl⟩; exact ⟨w, hτN w⟩
    rw [e]
    exact ((Homeomorph.addLeft _).isClosedMap _
      (LinearMap.range N).isClosed_of_finiteDimensional).measurableSet
  have hτσ : ∀ a' ∈ Im, τ (σ a') = a' := by
    rintro _ ⟨w, rfl⟩
    rw [hστ, hτqp]
  have hlc0 : ∀ a' ∉ Im, lc (b, a') = 0 := fun a' ha' => by
    have hf := hdis.fiber (b, a') {(b, a')}ᶜ (measurableSet_singleton _).compl (by simp)
    have e : D.qc ⁻¹' ({(b, a')}ᶜ : Set _) = univ := by
      ext p
      simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
      intro hp
      have hcp : I.G.comp p = b := congrArg Prod.fst hp
      obtain ⟨w, rfl⟩ := I.G.surj_Φ b hbc p hcp
      rw [hqcΦ] at hp
      exact ha' ⟨w, (Prod.mk.inj hp).2⟩
    rw [e] at hf
    exact Measure.measure_univ_eq_zero.1 hf
  have hlcm : Measurable fun a' => lc (b, a') :=
    hdis.measurable_kappa.comp measurable_prodMk_left
  -- the leaves and the transverse measure
  set θa : (Fin (I.G.V.dV - 1) → ℝ) → Measure (Fin (I.G.V.dV - 1) → ℝ) :=
    fun a => if a ∈ C then r • (lc (b, τ a)).comap (I.G.Φ b) else 0 with hθa
  set ν : Measure (Fin (I.G.V.dV - 1) → ℝ) := ((K b).restrict Im).map σ with hν
  have hCm : MeasurableSet (C : Set (Fin (I.G.V.dV - 1) → ℝ)) :=
    C.isClosed_of_finiteDimensional.measurableSet
  have hθaE : ∀ E, MeasurableSet E → ∀ a, θa a E =
      (C : Set (Fin (I.G.V.dV - 1) → ℝ)).indicator
        (fun a => r * lc (b, τ a) (I.G.Φ b '' E)) a := fun E hE a => by
    by_cases ha : a ∈ C
    · simp only [hθa, ha, ↓reduceIte, _root_.smul_apply, smul_eq_mul, hΦ.comap_apply,
        indicator_of_mem (show a ∈ (C : Set _) from ha)]
    · simp only [hθa, ha, ↓reduceIte, FunLike.coe_zero, Pi.zero_apply,
        indicator_of_notMem (show a ∉ (C : Set _) from ha)]
  have hθam : ∀ E, MeasurableSet E → Measurable fun a => θa a E := fun E hE => by
    simp_rw [hθaE E hE]
    exact (measurable_const.mul ((hdis.measurable_leaf _ (hΦ.measurableSet_image' hE)).comp
      (measurable_const.prodMk hτm))).indicator hCm
  refine ⟨qp, ν, θa, ⟨(LinearMap.continuous_of_finiteDimensional qp).measurable, hθam,
    fun E hE => ?_, fun a A hA ha => ?_⟩, fun a ha0 hscal t => ?_, fun a => ?_⟩
  · -- (7.1) for the larger cosets of the component
    rw [hΦ.comap_apply, _root_.smul_apply, smul_eq_mul,
      Measure.bind_apply (hΦ.measurableSet_image' hE) hlcm.aemeasurable,
      lintegral_map (hθam E hE) hσm, ← lintegral_const_mul r
        (show Measurable fun a' => lc (b, a') (I.G.Φ b '' E) from
          (hdis.measurable_leaf _ (hΦ.measurableSet_image' hE)).comp measurable_prodMk_left)]
    conv_lhs => rw [← lintegral_add_compl _ hImm]
    have h0 : ∫⁻ a' in Imᶜ, r * lc (b, a') (I.G.Φ b '' E) ∂(K b) = 0 := by
      rw [setLIntegral_congr_fun hImm.compl (g := fun _ => 0) (fun a' ha' => by
        simp [hlc0 a' ha'])]
      exact lintegral_zero
    rw [h0, add_zero]
    refine setLIntegral_congr_fun hImm fun a' ha' => ?_
    rw [hθaE E hE, indicator_of_mem (show σ a' ∈ (C : Set _) from hσC a'), hτσ a' ha']
  · -- the leaf of `a` is carried by the fiber of `qp` over `a`
    have hqpm : MeasurableSet (qp ⁻¹' A) :=
      (LinearMap.continuous_of_finiteDimensional qp).measurable hA
    rw [hθaE _ hqpm]
    by_cases haC : a ∈ C
    · rw [indicator_of_mem (show a ∈ (C : Set _) from haC)]
      have hsub : I.G.Φ b '' (qp ⁻¹' A) ⊆ D.qc ⁻¹' ({(b, τ a)}ᶜ : Set _) := by
        rintro _ ⟨w, hw, rfl⟩ hq
        simp only [mem_singleton_iff, hqcΦ, Prod.mk.injEq, true_and] at hq
        have h1 : qp w = qp a := hqp_eq w a (hτeq w a hq)
        rw [hqp_self a haC] at h1
        exact ha (h1 ▸ hw)
      rw [measure_mono_null hsub (hdis.fiber (b, τ a) ({(b, τ a)}ᶜ)
        (measurableSet_singleton _).compl (by simp)), mul_zero]
    · rw [indicator_of_notMem (show a ∉ (C : Set _) from haC)]
  · -- field 2: the scalar case moves the leaf along `e_b` to a multiple of itself
    have haC : a ∈ C := by
      by_contra h
      exact ha0 (by simp [hθa, h])
    set L := lc (b, τ a) with hL
    have hθa' : θa a = r • L.comap (I.G.Φ b) := by simp [hθa, haC, hL]
    have hcar : ∀ᵐ w ∂(θa a), D.qc (I.G.Φ b w) = (b, τ a) := by
      rw [hθa']
      refine Measure.ae_smul_measure ?_ r
      rw [ae_iff, hΦ.comap_apply]
      refine measure_mono_null ?_ (hdis.fiber (b, τ a) ({(b, τ a)}ᶜ)
        (measurableSet_singleton _).compl (by simp))
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    have : (ae (θa a)).NeBot := ae_neBot.2 ha0
    obtain ⟨w₀, hw₀S, hw₀q⟩ := (hscal.and hcar).exists
    set p := I.G.Φ b w₀ with hp
    have hpG : p ∈ D.GsetU η := D.mem_GsetU_of_scal η hw₀S
    have hG := D.GoodU_one η hpG
    have hZp : D.Z p = D.Z p₀ := D.Z_eq_of_comp ((hcompΦ w₀).trans (hcompΦ 0).symm)
    have hLe : D.Lm p *ᵥ ι esec = ce := by rw [hce, ← hZp, D.Lm_Z_mulVec hG.1]
    have hNe : N esec = 0 := by
      simp only [hN, LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecLin_apply]
      rw [hce, ← hZp, ← hMΦ w₀]
      exact D.Mm_Z_mulVec hG.1 ce
    set s' : ℝ := t * ce (Sum.inr (Sum.inl ())) with hs'
    have hscalp : ((s' : ℝ), (0 : Fin dq → ℝ)) ∈ rayStab (Tq dq) (D.zetaU η p) := by
      have h1 : ((1 : ℝ), (0 : Fin dq → ℝ)) ∈ lineal (rayStab (Tq dq) (D.zetaU η p)) := by
        have h2 := hw₀S
        simp only [mem_ofPred_eq] at h2
        unfold ScalC at h2
        rw [h2]
        exact Submodule.mem_span_singleton_self _
      have := (mem_lineal.1 h1) s'
      simpa using this
    obtain ⟨c, hc0, hctop, hcmap⟩ := D.exists_map_snd_of_rayStabU η hpG hscalp
    set v : Ew dw × Tq dq := t • convL dw dq ce with hv
    have hθv : (D.θc η p).map (· + v) = c • D.θc η p := by
      have e : (· + v) = (fun z : Ew dw × Tq dq => (z.1, z.2 + ((s' : ℝ), (0 : Fin dq → ℝ)))) ∘
          (· + (t • (convL dw dq ce).1, (0 : Tq dq))) := by
        have h0 : (t • fun j => ce (Sum.inr (Sum.inr j))) = (0 : Fin dq → ℝ) := by
          funext k; simp [hce0 k]
        funext z
        obtain ⟨z1, z2, z3⟩ := z
        simp only [Function.comp_apply, hv, convL_apply, Prod.smul_mk, Prod.mk_add_mk, add_zero,
          hs', smul_eq_mul, h0]
      rw [e, ← Measure.map_map (by fun_prop) (measurable_add_const _), D.flat_all η hG, hcmap]
    -- the transfer in section coordinates
    set θ := L.comap (I.G.Φ b) with hθ
    set F' : (Fin (I.G.V.dV - 1) → ℝ) → Ew dw × Tq dq := fun w' => D.F (p, I.G.Φ b w') with hF'
    have hF'm : Measurable F' := D.measurable_F.comp (measurable_const.prodMk (I.G.measurable_Φ b))
    set S : Set (Fin (I.G.V.dV - 1) → ℝ) := {w' | D.qc (I.G.Φ b w') = (b, τ a)} with hS
    have hSm : MeasurableSet S := (D.measurable_qc.comp (I.G.measurable_Φ b))
      (measurableSet_singleton _)
    have hθS : θ Sᶜ = 0 := by
      rw [hθ, hΦ.comap_apply]
      refine measure_mono_null ?_ (hdis.fiber (b, τ a) ({(b, τ a)}ᶜ)
        (measurableSet_singleton _).compl (by simp))
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    have hτw₀ : τ w₀ = τ a := by
      have := hw₀q
      rw [hqcΦ] at this
      exact (Prod.mk.inj this).2
    have hdevp : (I.G.dev p).1 = xb + ι w₀ := by rw [hp, hdevΦ w₀]
    have hF'eq : ∀ w', F' w' = convL dw dq (D.Lm p *ᵥ ι (w' - w₀)) := fun w' => by
      have h1 : (I.G.dev (I.G.Φ b w')).1 - (I.G.dev p).1 = ι (w' - w₀) := by
        rw [hdevΦ w', hdevp, map_sub, add_sub_add_left_eq_sub]
      show convL dw dq (D.Lm p *ᵥ ((I.G.dev (I.G.Φ b w')).1 - (I.G.dev p).1)) = _
      rw [h1]
    have hMp : D.Mm p = Mb := hMΦ w₀
    have hkS : ∀ w' ∈ S, D.Mm p *ᵥ ι (w' - w₀) = 0 := fun w' hw' => by
      have h1 : τ w' = τ a := by
        have h2 : D.qc (I.G.Φ b w') = (b, τ a) := hw'
        rw [hqcΦ] at h2
        exact (Prod.mk.inj h2).2
      have := hτeq w' w₀ (h1.trans hτw₀.symm)
      rw [hMp]
      exact this
    have hinj : InjOn F' S := by
      intro w₁ h₁ w₂ h₂ h12
      have e1 := D.eq_Z_of_Mm (hkS w₁ h₁)
      have e2 := D.eq_Z_of_Mm (hkS w₂ h₂)
      rw [hF'eq, hF'eq] at h12
      have hL12 := convL_injective dw dq h12
      rw [hL12, ← e2] at e1
      have := hιinj e1
      exact sub_left_inj.1 this
    have : Nonempty (Fin (I.G.V.dV - 1) → ℝ) := ⟨0⟩
    obtain ⟨gi, hgi, hgiF⟩ := exists_leftInverse_on hSm hF'm hinj
    have hRS : ∀ w' ∈ S, w' + t • esec ∈ S := fun w' hw' => by
      have h2 : D.qc (I.G.Φ b w') = (b, τ a) := hw'
      show D.qc (I.G.Φ b (w' + t • esec)) = (b, τ a)
      rw [hqcΦ] at h2 ⊢
      rw [← (Prod.mk.inj h2).2, hτN, hτN, map_add, map_smul, hNe, smul_zero, add_zero]
    have hRF : ∀ w' ∈ S, F' (w' + t • esec) = F' w' + v := fun w' _ => by
      rw [hF'eq, hF'eq, show w' + t • esec - w₀ = (w' - w₀) + t • esec by abel, map_add,
        map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hLe, map_add, map_smul]
    have hθF : θ.map F' = D.θc η p := by
      have hcarL : ∀ᵐ x ∂L, x ∈ range (I.G.Φ b) := by
        rw [I.G.range_Φ hbc, ae_iff]
        refine measure_mono_null ?_ (hdis.fiber (b, τ a) ({(b, τ a)}ᶜ)
          (measurableSet_singleton _).compl (by simp))
        intro x hx hq
        apply hx
        have hq2 : D.qc x = (b, τ a) := by simpa using hq
        exact congrArg Prod.fst hq2
      have e : F' = (fun x => D.F (p, x)) ∘ I.G.Φ b := rfl
      rw [e, ← Measure.map_map (show Measurable fun x => D.F (p, x) from
          D.measurable_F.comp measurable_prodMk_left) hΦ.measurable,
        hθ, hΦ.map_comap, Measure.restrict_eq_self_of_ae_mem hcarL]
      unfold θc
      rw [hw₀q]
    have key := map_eq_smul_of_coords hθS hF'm hgi hgiF hRS hRF (by rw [hθF]; exact hθv)
    refine ⟨c.toReal, ENNReal.toReal_pos hc0 hctop, ?_⟩
    rw [hθa', Measure.map_smul r (measurable_add_const _).aemeasurable, key, smul_smul,
      smul_smul, mul_comm, ENNReal.ofReal_toReal hctop]
  · -- field 3: the leaves are multiples of canonical larger-coset leaves
    by_cases haC : a ∈ C
    · exact ⟨r, (b, τ a), by simp [hθa, haC]⟩
    · exact ⟨0, (b, 0), by simp [hθa, haC]⟩

/-- **The first two fields of `CosetData` on the stratum**, for every disintegration (7.1) of
the counting lift over the components: for almost every complete component, a disintegration of
the section leaf over the larger cosets (field 1), the scalar case moving each larger-coset leaf
along `e_b` to a positive multiple of itself (field 2), and the leaves are multiples of the
canonical larger-coset leaves `lc` read in section coordinates (for the third field, Lemma 7.16).

Proof: the canonical disintegration over the larger cosets, coarsened to the components
(`IsFiberDisintegration.fst_condKernel`), has leaves proportional to those of the given one
almost everywhere (`ae_eq_smul_of_disint`); then `cosetLeavesU`.

Hypotheses: `I7` (G); `η` finite (D); `hlink` (D): at almost every complete center the scalar
direction `e_b` of the stage (`stageEpos`/`stageEneg`, in section coordinates) lies in
`W + ℝe` for the coordinate data, with zero `Q` coordinate ("the positive lift has zero `Q`
coordinate", tex 2477; "`W⁺ = W + ℝe`", tex 2482, 2492–2499). -/
theorem cosetFieldsU (I7 : Sec7Inputs I.G) [IsFiniteMeasure η]
    (esec : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hlink : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → ∃ ce : IZ dw dq → ℝ,
      (∀ k, ce (Sum.inr (Sum.inr k)) = 0) ∧
        I.G.secι (I.G.comp p) (esec (I.G.comp p)) = D.Z p *ᵥ ce)
    (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt)
    (hκ' : IsFiberDisintegration (I.G.lift η) I.G.comp β κ') :
    ∀ᵐ b ∂β, b ∈ I.G.completeC →
      ∃ (qp : (Fin (I.G.V.dV - 1) → ℝ) → (Fin (I.G.V.dV - 1) → ℝ))
        (ν : Measure (Fin (I.G.V.dV - 1) → ℝ))
        (θa : (Fin (I.G.V.dV - 1) → ℝ) → Measure (Fin (I.G.V.dV - 1) → ℝ)),
        IsFiberDisintegration (I.G.secLeaf κ' b) qp ν θa ∧
        (∀ a, θa a ≠ 0 → (∀ᵐ w ∂(θa a), I.G.Φ b w ∈ {p | I.ScalC (D.zetaU η) p}) →
          ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧
            (θa a).map (· + t • esec b) = ENNReal.ofReal c • θa a) ∧
        (∀ a, ∃ (r' : ℝ≥0∞) (B : I.G.Cmp × (Fin I.G.V.dV → ℝ)),
          θa a = r' • ((D.dis η).2 B).comap (I.G.Φ b)) := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := measurableEq_index I7
  have hdis := D.dis_spec η I7
  have h0 : IsFiberDisintegration (I.G.lift η) I.G.comp (D.dis η).1.fst
      (fun b => ((D.dis η).1.condKernel b).bind fun a => (D.dis η).2 (b, a)) :=
    hdis.fst_condKernel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨gw, hgw0, hgwm, hgwlt⟩ := exists_pos_lintegral_lt_of_sigmaFinite (I.G.lift η)
    (one_ne_zero (α := ℝ≥0∞))
  have hprop := ae_eq_smul_of_disint hκ' h0 (w := fun x => (gw x : ℝ≥0∞))
    hgwm.coe_nnreal_ennreal (fun x => by simpa using (hgw0 x).ne') (fun _ => ENNReal.coe_ne_top)
    (hgwlt.trans ENNReal.one_lt_top).ne
  have hlinkb : ∀ᵐ b ∂β, κ' b ≠ 0 → b ∈ I.G.completeC → ∃ ce : IZ dw dq → ℝ,
      (∀ k, ce (Sum.inr (Sum.inr k)) = 0) ∧ I.G.secι b (esec b) = D.Z (I.G.Φ b 0) *ᵥ ce := by
    obtain ⟨Nl, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hlink)
    have hb0 : ∀ᵐ b ∂β, κ' b Nl = 0 := by
      have h1 := hκ'.measure_eq Nl hNm
      rw [hN0] at h1
      exact (lintegral_eq_zero_iff (hκ'.measurable_leaf _ hNm)).1 h1.symm
    filter_upwards [hb0] with b hb hne hbc
    have hfib := hκ'.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp)
    have hex : ∃ p, I.G.comp p = b ∧ p ∉ Nl := by
      by_contra hcon
      push Not at hcon
      apply hne
      have hsub : univ ⊆ Nl ∪ I.G.comp ⁻¹' ({b}ᶜ : Set _) := fun p _ => by
        by_cases hp : I.G.comp p = b
        · exact Or.inl (hcon p hp)
        · exact Or.inr (by simpa using hp)
      exact Measure.measure_univ_eq_zero.1 (measure_mono_null hsub (measure_union_null hb hfib))
    obtain ⟨p, hpb, hpN⟩ := hex
    have hp : I.G.comp p ∈ I.G.completeC → ∃ ce : IZ dw dq → ℝ,
        (∀ k, ce (Sum.inr (Sum.inr k)) = 0) ∧
          I.G.secι (I.G.comp p) (esec (I.G.comp p)) = D.Z p *ᵥ ce := by
      by_contra h
      exact hpN (hNsub h)
    obtain ⟨ce, h1, h2⟩ := hp (hpb ▸ hbc)
    refine ⟨ce, h1, ?_⟩
    rw [hpb] at h2
    rw [h2, D.Z_eq_of_comp (hpb.trans (I.G.comp_Φ b hbc 0).symm)]
  filter_upwards [hprop, hlinkb] with b ⟨r, hr⟩ hlb hbc
  by_cases hκ0 : κ' b = 0
  · refine ⟨id, 0, fun _ => 0, ?_, fun a ha => absurd rfl ha, fun _ => ⟨0, (b, 0), by simp⟩⟩
    rw [Cover.secLeaf, hκ0, Measure.comap_zero]
    exact ⟨measurable_id, fun _ _ => measurable_const, fun E _ => by simp, fun _ _ _ _ => rfl⟩
  · obtain ⟨ce, hce0, hce⟩ := hlb hκ0 hbc
    obtain ⟨qp, ν, θa, h1, h2, h3⟩ := D.cosetLeavesU η I7 hbc (esec b) ce hce0 hce r
    refine ⟨qp, ν, θa, ?_, h2, h3⟩
    rw [Cover.secLeaf, hr]
    exact h1

end CopyU

end CoordData

/-! ## 4. The time-`0` data of Lemma 7.16 built from the stratum objects -/

section WP3

/-- positive finite mass of the ball of radius `n` -/
def GoodBall {B V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] (θ : B → Measure V)
    (b : B) (n : ℕ) : Prop :=
  0 < θ b (Metric.closedBall 0 n) ∧ θ b (Metric.closedBall 0 n) < ∞

/-- the first ball of positive finite mass (or `0`) -/
def PB {B V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] (θ : B → Measure V) (b : B)
    (n : ℕ) : Prop :=
  GoodBall θ b n ∨ (n = 0 ∧ ¬ ∃ k, GoodBall θ b k)

lemma exists_PB {B V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] (θ : B → Measure V)
    (b : B) : ∃ n, PB θ b n := by
  by_cases h : ∃ k, GoodBall θ b k
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, Or.inl hk⟩
  · exact ⟨0, Or.inr ⟨rfl, h⟩⟩

open Classical in
/-- the radius of the first ball of positive finite mass -/
noncomputable def radB {B V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (θ : B → Measure V) (b : B) : ℕ :=
  Nat.find (exists_PB θ b)

/-- **The absolute logarithmic multiplier per unit of the class `u b`** of the leaf `θ b` (tex
2636: "let `L_j` be the absolute logarithmic multiplier per unit of Euclidean quotient length in a
flat chart"): `|log θ_b(B - u_b) - log θ_b(B)|` on the first ball `B` of positive finite mass.  It
is defined for every family, measurable for a measurable family, and equals `|λ|` whenever
translation by `t u_b` multiplies `θ_b ≠ 0` by `e^{λt}` (`Lexp_eq`); so `L_0` is *constructed*, not
assumed. -/
noncomputable def Lexp {B V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (θ : B → Measure V) (u : B → V) (b : B) : ℝ :=
  |Real.log (θ b ((· + u b) ⁻¹' Metric.closedBall 0 (radB θ b))).toReal -
    Real.log (θ b (Metric.closedBall 0 (radB θ b))).toReal|

section LexpLemmas

variable {B V : Type*} [MeasurableSpace B] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [MeasurableSpace B] [FiniteDimensional ℝ V] in
lemma Lexp_eq {θ : B → Measure V} {u : B → V} {b : B} [ProperSpace V]
    (hloc : IsLocallyFiniteMeasure (θ b)) (h0 : θ b ≠ 0) {lam : ℝ}
    (hlam : ∀ t : ℝ, (θ b).map (· + t • u b) = ENNReal.ofReal (Real.exp (lam * t)) • θ b) :
    |lam| = Lexp θ u b := by
  classical
  have hex : ∃ k, GoodBall θ b k := by
    by_contra hcon
    push Not at hcon
    apply h0
    have hz : ∀ k : ℕ, θ b (Metric.closedBall 0 k) = 0 := fun k => by
      by_contra hk
      exact hcon k ⟨pos_iff_ne_zero.2 hk, measure_closedBall_lt_top⟩
    have hU : (univ : Set V) = ⋃ k : ℕ, Metric.closedBall 0 k := by
      refine (eq_univ_of_forall fun z => mem_iUnion.2 ?_).symm
      obtain ⟨n, hn⟩ := exists_nat_ge ‖z‖
      exact ⟨n, by simpa using hn⟩
    exact Measure.measure_univ_eq_zero.1 (by rw [hU]; exact measure_iUnion_null hz)
  have hP : PB θ b (radB θ b) := Nat.find_spec (exists_PB θ b)
  have hG : GoodBall θ b (radB θ b) := by
    rcases hP with h | ⟨-, h⟩
    · exact h
    · exact absurd hex h
  obtain ⟨hpos, hfin⟩ := hG
  set S := Metric.closedBall (0 : V) (radB θ b) with hS
  have h1 := congrArg (fun ρ : Measure V => ρ S) (hlam 1)
  simp only [one_smul, mul_one] at h1
  rw [Measure.map_apply (measurable_add_const _) Metric.isClosed_closedBall.measurableSet,
    _root_.smul_apply, smul_eq_mul] at h1
  unfold Lexp
  rw [← hS, h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos lam).le,
    Real.log_mul (Real.exp_pos lam).ne' (ENNReal.toReal_pos hpos.ne' hfin.ne).ne', Real.log_exp,
    add_sub_cancel_right]

end LexpLemmas

/-- the scalar case at almost every complete center, read at the centers of the Borel fundamental
domain of almost every point -/
lemma ae_scal_sec {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (hcase : I.CaseAt (I.ScalC (D.zetaU η)) η)
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) :
    ∀ᵐ x ∂η, I.ScalC (D.zetaU η) (I.G.sec x) := by
  have hSm : MeasurableSet {p | I.ScalC (D.zetaU η) p} :=
    (measurable_rayStab_translations (D.measurable_zetaU η)
      (D.isFiniteMeasureOnCompacts_zetaU η)).2.2.1
  set N : Set I.G.Mt := I.G.comp ⁻¹' I.G.completeC ∩ {p | I.ScalC (D.zetaU η) p}ᶜ with hN
  have hNm : MeasurableSet N :=
    (I.G.measurable_comp I.G.measurableSet_completeC).inter hSm.compl
  have hN0 : I.G.lift η N = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 (hcase.mono fun p hp hpN => hpN.2 (hp hpN.1))
  have hsupp : MeasurableSet (μ.support) := (Measure.isClosed_support (μ := μ)).measurableSet
  set M : Set (unitAreaLocus A) := μ.support ∩ I.G.sec ⁻¹' N with hM
  have hMm : MeasurableSet M := hsupp.inter (I.G.sec_meas hNm)
  have hM0 : η M = 0 := by
    refine le_antisymm ?_ zero_le
    rw [← hN0, I.G.lift_apply η N hNm, ← lintegral_indicator_one hMm]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ M
    · rw [indicator_of_mem hx, Pi.one_apply]
      have hmem : I.G.sec x ∈ I.G.pr ⁻¹' {x} ∩ N :=
        ⟨by simp [I.G.pr_sec x hx.1], hx.2⟩
      rw [← ENat.toENNReal_one, ENat.toENNReal_le]
      exact Set.one_le_encard_iff_nonempty.2 ⟨_, hmem⟩
    · rw [indicator_of_notMem hx]
      exact zero_le
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hM0, hgood, hcompl] with x hxM hxg hxc
  by_contra hS
  exact hxM ⟨hxg.2, hxc _ (I.G.pr_sec x hxg.2), hS⟩

/-- (D) the scalar direction `e_b` of the stage lies in `W + ℝe` of the coordinate data, with zero
`Q` coordinate ("the positive lift has zero `Q` coordinate", tex 2477; "`W⁺ = W + ℝe`", tex 2482) -/
def LinkE {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ) : Prop :=
  ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → ∃ ce : IZ dw dq → ℝ,
    (∀ k, ce (Sum.inr (Sum.inr k)) = 0) ∧
      I.G.secι (I.G.comp p) (e (I.G.comp p)) = D.Z p *ᵥ ce

end WP3

end StratumInputs

end Thm18

end RationalBilliards
