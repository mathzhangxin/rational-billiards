/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.IncidencePerVisit

/-!
# The density of the plaque data from a disintegration

"Disintegrating the restriction of `ρ_j` to the outer sections gives
`d𝔪_j(a, x) = L_j(da) ℓ_a(dx)`" … "Its normalizing volume lies between two positive patch
constants" (tex 2890–2896): Lebesgue measure on a section compared with the cone measure
(`volume_le_sectionMeasure`), and the density bound of Lemma 9.2 at one visit (`hdens_of_law`).
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat6Dens

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 Sat6Inc

variable {p : ℕ}

lemma measurable_tailE : Measurable (tailE : Ep p → Fin p → ℝ) :=
  Measurable.of_eval fun i => (EuclideanSpace.proj (Fin.succ i) :
    Ep p →L[ℝ] ℝ).continuous.measurable

/-- **Lebesgue measure on the section and the cone measure**: `dz ≤ (p + 1) · (cone measure)`
(an equality in fact; the cone over `B` has volume `∫_0^1 t^p dt |B|`) -/
theorem volume_le_sectionMeasure {B : Set (Fin p → ℝ)} (hB : MeasurableSet B) :
    (volume : Measure (Fin p → ℝ)) B ≤
      ((p + 1 : ℕ) : ℝ≥0∞) * sectionMeasure (volume : Measure (Ep p)) (lsec p)
        (SecE p ∩ tailE ⁻¹' B) := by
  have hBm : MeasurableSet (SecE p ∩ tailE ⁻¹' B) :=
    measurableSet_SecE.inter (measurable_tailE hB)
  rw [sectionMeasure_apply _ _ hBm]
  set T : Set (ℝ × (Fin p → ℝ)) := {q | q.1 ∈ Ioc (0 : ℝ) 1 ∧ q.1⁻¹ • q.2 ∈ B} with hT
  have hTm : MeasurableSet T :=
    (measurable_fst measurableSet_Ioc).inter
      ((measurable_fst.inv.smul measurable_snd) hB)
  have e1 : coneSet (lsec p) 1 (SecE p ∩ tailE ⁻¹' B) =
      (WithLp.ofLp : Ep p → Fin (p + 1) → ℝ) ⁻¹'
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0) ⁻¹' T) := by
    ext v
    have hv : lsec p v = v 0 := rfl
    simp only [coneSet, mem_ofPred_eq, mem_preimage, mem_inter_iff, SecE, hT, mem_Ioc]
    constructor
    · rintro ⟨h0, h1, -, h3⟩
      exact ⟨⟨h0, h1⟩, h3⟩
    · rintro ⟨⟨h0, h1⟩, h3⟩
      refine ⟨h0, h1, ?_, h3⟩
      have h0' : 0 < lsec p v := h0
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0'.ne']
  have e2 : (volume : Measure (Ep p)) (coneSet (lsec p) 1 (SecE p ∩ tailE ⁻¹' B)) =
      ((volume : Measure ℝ).prod (volume : Measure (Fin p → ℝ))) T := by
    rw [e1, (PiLp.volume_preserving_ofLp (Fin (p + 1))).measure_preimage
      ((MeasurableEquiv.measurable _ hTm).nullMeasurableSet)]
    exact (volume_preserving_piFinSuccAbove (fun _ : Fin (p + 1) => ℝ) 0).measure_preimage
      hTm.nullMeasurableSet
  have e3 : ∀ t : ℝ, (volume : Measure (Fin p → ℝ)) (Prod.mk t ⁻¹' T) =
      (Ioc (0 : ℝ) 1).indicator (fun t => ENNReal.ofReal (t ^ p) * volume B) t := by
    intro t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · rw [indicator_of_mem ht]
      have e : Prod.mk t ⁻¹' T = (fun z : Fin p → ℝ => t⁻¹ • z) ⁻¹' B := by
        ext z; simp only [hT, mem_preimage, mem_ofPred_eq, ht, true_and]
      rw [e, Measure.addHaar_preimage_smul _ (inv_ne_zero ht.1.ne')]
      congr 2
      rw [Module.finrank_fin_fun, inv_pow, inv_inv, abs_of_pos (pow_pos ht.1 _)]
    · rw [indicator_of_notMem ht]
      have e : Prod.mk t ⁻¹' T = ∅ := by
        ext z; simp only [hT, mem_preimage, mem_ofPred_eq, ht, false_and, mem_empty_iff_false]
      rw [e, measure_empty]
  have e4 : ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ p) = ENNReal.ofReal (1 / (p + 1)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [← intervalIntegral.integral_of_le zero_le_one, integral_pow]
      simp
    · exact (continuous_pow p).integrableOn_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact pow_nonneg ht.1.le _
  rw [e2, Measure.prod_apply hTm, lintegral_congr e3, lintegral_indicator measurableSet_Ioc,
    lintegral_mul_const _ (by fun_prop), e4, ← mul_assoc]
  refine le_of_eq ?_
  have : ((p + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / (p + 1)) = 1 := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    push_cast
    rw [mul_one_div_cancel (by positivity), ENNReal.ofReal_one]
  rw [this, one_mul]

section Law

variable {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {𝒜 : Type} [MeasurableSpace 𝒜]
  [StandardBorelSpace 𝒜] {d : ℕ}

/-- **The field `hdens` from the law of the plaque data** at one visit and one label: `c₀` bounds
the density of the law of `(a, z)` of the retained sources with respect to `L ⊗ dz` -/
theorem hdens_of_law [StandardBorelSpace S.X] {N j : ℕ} {pl : ℕ → S.X → 𝒜 × (Fin p → ℝ)}
    (hpl : Measurable (pl j)) (hinj : InjOn (pl j) (S.Ret N j)) (m : Measure S.X)
    (L : Measure 𝒜) [SFinite L] (c₀ : ℝ≥0∞)
    (hlaw : (m.restrict (S.Ret N j)).map (pl j) ≤ c₀ • L.prod volume)
    (Fs : Set S.X) (hFs : MeasurableSet Fs) :
    m (S.Ret N j ∩ Fs) ≤ ∫⁻ a, c₀ * ((p + 1 : ℕ) : ℝ≥0∞) *
      sectionMeasure volume (lsec p) (hitSec S N j pl Fs a) ∂L := by
  have hRF : MeasurableSet (S.Ret N j ∩ Fs) := (S.hRet N j).inter hFs
  set B := pl j '' (S.Ret N j ∩ Fs) with hBd
  have hB : MeasurableSet B := hRF.image_of_measurable_injOn hpl (hinj.mono inter_subset_left)
  have h1 : m (S.Ret N j ∩ Fs) ≤ (m.restrict (S.Ret N j)).map (pl j) B := by
    rw [Measure.map_apply hpl hB, Measure.restrict_apply (hpl hB)]
    exact measure_mono fun ω hω => ⟨mem_image_of_mem _ hω, hω.1⟩
  have h2 : ∀ a, hitSec S N j pl Fs a = SecE p ∩ tailE ⁻¹' (Prod.mk a ⁻¹' B) := fun a => rfl
  calc m (S.Ret N j ∩ Fs) ≤ (c₀ • L.prod volume) B := h1.trans (hlaw B)
    _ = c₀ * ∫⁻ a, volume (Prod.mk a ⁻¹' B) ∂L := by
        rw [smul_apply, smul_eq_mul, Measure.prod_apply hB]
    _ = ∫⁻ a, c₀ * volume (Prod.mk a ⁻¹' B) ∂L :=
        (lintegral_const_mul _ (measurable_measure_prodMk_left hB)).symm
    _ ≤ _ := by
        refine lintegral_mono fun a => ?_
        rw [h2, mul_assoc]
        exact mul_le_mul_right (volume_le_sectionMeasure (measurable_prodMk_left hB)) _

/-- **The incidence inputs from the disintegration of the plaque data** (tex 3658–3673).
Hypotheses:
* `hεγ, hrate, hCinc` (D, order of the constants), `hinj` (G; on the stage a theorem);
* `hplinj` (G): the source is determined by its plaque datum ("At a source `ω = (a,x)` the
  trajectory … is determined by transport to time zero", tex 2907; `injOn_earlyPt`);
* `hterm` (G): the terminal first rows of the retained hits are bounded (tex 3659);
* `hL, hlaw` (the disintegration of `ρ_j` along the outer sections, tex 2893–2899, with the
  conditional outer label subprobability measure given `η`, tex 3669–3671): for each visit `j` the
  law of the plaque data of the retained sources given the label is at most `c₀ L_j ⊗ dz`. -/
noncomputable def IncPinnedJ.ofLaw [StandardBorelSpace S.X] {N : ℕ} {Irt γ lam : ℝ}
    {pl : ℕ → S.X → 𝒜 × (Fin p → ℝ)} {F : 𝒜 → S.𝒯 → (Ep p →ₗ[ℝ] Vd d)} {ε C₁ : ℝ}
    (hεγ : ε ≤ γ) (hrate : Irt ≤ ((p + 1 : ℕ) : ℝ) + lam)
    (hinj : ∀ j, ∀ ω ∈ S.Ret N j, Function.Injective (F (pl j ω).1 (S.retMat j ω)))
    (hpl : ∀ j, Measurable (pl j)) (hplinj : ∀ j, InjOn (pl j) (S.Ret N j)) (R : ℝ)
    (hterm : ∀ j, ∀ ω ∈ S.Ret N j,
      ‖(Real.exp (-(j : ℝ)))⁻¹ • F (pl j ω).1 (S.retMat j ω) (cone1 (pl j ω).2)‖ ≤ R)
    (L : ℕ → S.Ξ → Measure 𝒜) [∀ j ζ, SFinite (L j ζ)] (hL : ∀ j, ∀ᵐ ζ ∂S.P, L j ζ univ ≤ 1)
    (c₀ : ℝ≥0∞) (hlaw : ∀ j, ∀ᵐ ζ ∂S.P,
      ((S.ρc ζ).restrict (S.Ret N j)).map (pl j) ≤ c₀ • (L j ζ).prod volume)
    (hCinc : c₀ * ((p + 1 : ℕ) : ℝ≥0∞) * volume (closedBall (0 : Ep p) R) * ENNReal.ofReal C₁ ≤
      ENNReal.ofReal K.Cinc) : IncPinnedJ S N Irt γ lam pl F ε C₁ where
  hεγ := hεγ
  hrate := hrate
  hinj := hinj
  R := R
  hterm := hterm
  cn := fun _ => c₀ * ((p + 1 : ℕ) : ℝ≥0∞)
  c := c₀ * ((p + 1 : ℕ) : ℝ≥0∞)
  hc := fun _ => le_rfl
  L := L
  hL := hL
  hdens := fun j => (hlaw j).mono fun ζ h Fs hFs =>
    hdens_of_law (hpl j) (hplinj j) (S.ρc ζ) (L j ζ) c₀ h Fs hFs
  hCinc := hCinc

end Law

section Stage

open Dynamics Moduli Thm18 StratumCharts StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}

/-- the hypothesis `hplinj` on the stage: on the hits, a source is determined by its timed
plaque datum -/
theorem injOn_earlyPt (P : PlaqueAtlas G Wf p) (j : ℕ) :
    InjOn (PlaqueAtlasT.earlyPt P j)
      (PlaqueAtlasT.earlyPt P j ⁻¹' PlaqueAtlasT.hitReg P j) :=
  LeftInvOn.injOn (f₁' := PlaqueAtlasT.toZero P j) fun ω hω => PlaqueAtlasT.toZero_earlyPt P j ω hω

end Stage

end Sat6Dens
end RationalBilliards
