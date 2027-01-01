/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec13_MarkedPoints.QuotientAbstract
import RationalBilliards.MarkedCover.CoverLifts
import Mathlib.Topology.TietzeExtension

/-!
# Measures on an orbit closure and their images (for Section 13.4)

General facts, for an action of `SL(2, ℝ)` on a Polish space `Y`:

* `Sec13.orbClAction`: the action on the orbit closure `M̃ = closure (SL(2, ℝ) y₀)`;
* `Sec13.onOrbCl μ`: a measure with support `M̃` as a measure on `M̃`; it is invariant and ergodic
  if `μ` is, has full support, and its integrals are those of `μ`;
* `Sec13.tendsto_circle_orbCl`: the circle limit for bounded continuous functions **on `M̃`** (tex
  5253–5261), from the circle limit on `Y`, by Tietze's extension theorem;
* `Sec13.hasOuterApproxClosed_of_deck`: a quotient of a metrizable space by a finite group separates
  closed sets by continuous functions, so that a finite measure on it is determined by the integrals
  of bounded continuous functions.
-/

open MeasureTheory Set Filter Topology
open scoped MatrixGroups BoundedContinuousFunction ENNReal NNReal

namespace RationalBilliards
namespace Sec13

/-! ## The orbit closure -/

section Orbit

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousConstSMul SL(2, ℝ) Y]

lemma smul_mem_orbCl {y₀ : Y} (h : SL(2, ℝ)) {y : Y}
    (hy : y ∈ closure (MulAction.orbit SL(2, ℝ) y₀)) :
    h • y ∈ closure (MulAction.orbit SL(2, ℝ) y₀) := by
  have hmaps : MapsTo (fun w : Y => h • w) (MulAction.orbit SL(2, ℝ) y₀)
      (MulAction.orbit SL(2, ℝ) y₀) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨h * k, by simp [mul_smul]⟩
  exact hmaps.closure (continuous_const_smul h) hy

/-- the orbit closure of `y₀` as a space -/
abbrev OrbCl (y₀ : Y) : Type _ := closure (MulAction.orbit SL(2, ℝ) y₀)

/-- the action on an orbit closure -/
instance orbClAction (y₀ : Y) : MulAction SL(2, ℝ) (OrbCl y₀) where
  smul h y := ⟨h • (y : Y), smul_mem_orbCl h y.2⟩
  one_smul y := Subtype.ext (one_smul _ (y : Y))
  mul_smul a b y := Subtype.ext (mul_smul a b (y : Y))

@[simp] lemma coe_smul_orbCl {y₀ : Y} (h : SL(2, ℝ)) (y : OrbCl y₀) :
    ((h • y : OrbCl y₀) : Y) = h • (y : Y) := rfl

instance (y₀ : Y) : ContinuousConstSMul SL(2, ℝ) (OrbCl y₀) :=
  ⟨fun h => ((continuous_const_smul h).comp continuous_subtypeVal).subtype_mk _⟩

/-- the base point -/
def base (y₀ : Y) : OrbCl y₀ := ⟨y₀, subset_closure (MulAction.mem_orbit_self _)⟩

lemma dense_orbit (y₀ : Y) : Dense (range fun h : SL(2, ℝ) => h • base y₀) := by
  rw [Topology.IsInducing.subtypeVal.dense_iff]
  intro y
  have : (Subtype.val '' range fun h : SL(2, ℝ) => h • base y₀) =
      MulAction.orbit SL(2, ℝ) y₀ := by
    ext z
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h, rfl⟩
    · rintro ⟨h, rfl⟩; exact ⟨h • base y₀, ⟨h, rfl⟩, rfl⟩
  rw [this]
  exact y.2

end Orbit

section Measure

variable {Y : Type*} [TopologicalSpace Y] [MulAction SL(2, ℝ) Y] [MeasurableSpace Y] [BorelSpace Y]

/-- a measure carried by the orbit closure, as a measure on it -/
noncomputable def onOrbCl (y₀ : Y) (μ : Measure Y) : Measure (OrbCl y₀) := μ.comap Subtype.val

variable {y₀ : Y} {μ : Measure Y}

lemma onOrbCl_map (h0 : μ (closure (MulAction.orbit SL(2, ℝ) y₀))ᶜ = 0) :
    (onOrbCl y₀ μ).map Subtype.val = μ := by
  rw [onOrbCl, map_comap_subtypeVal isClosed_closure.measurableSet]
  exact Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 h0)

lemma onOrbCl_apply {s : Set (OrbCl y₀)} (hs : MeasurableSet s) :
    onOrbCl y₀ μ s = μ (Subtype.val '' s) :=
  Measure.comap_apply _ Subtype.val_injective
    (fun _ h => isClosed_closure.measurableSet.subtype_image h) _ hs

lemma onOrbCl_preimage (h0 : μ (closure (MulAction.orbit SL(2, ℝ) y₀))ᶜ = 0) {s : Set Y}
    (hs : MeasurableSet s) : onOrbCl y₀ μ (Subtype.val ⁻¹' s) = μ s := by
  rw [← Measure.map_apply measurable_subtypeVal hs, onOrbCl_map h0]

omit [BorelSpace Y] in
/-- the measure of the complement of the orbit closure, from the support -/
lemma compl_null [SecondCountableTopology Y]
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) y₀)) :
    μ (closure (MulAction.orbit SL(2, ℝ) y₀))ᶜ = 0 := by
  rw [← hsupp]; exact Measure.measure_compl_support

lemma isProbabilityMeasure_onOrbCl [IsProbabilityMeasure μ]
    (h0 : μ (closure (MulAction.orbit SL(2, ℝ) y₀))ᶜ = 0) :
    IsProbabilityMeasure (onOrbCl y₀ μ) := by
  constructor
  rw [onOrbCl_apply MeasurableSet.univ, image_univ, Subtype.range_coe]
  exact (prob_compl_eq_zero_iff isClosed_closure.measurableSet).1 h0

/-- invariance and ergodicity on the orbit closure -/
theorem ergodicSMul_onOrbCl [ContinuousConstSMul SL(2, ℝ) Y]
    (h0 : μ (closure (MulAction.orbit SL(2, ℝ) y₀))ᶜ = 0)
    (herg : ErgodicSMul SL(2, ℝ) Y μ) : ErgodicSMul SL(2, ℝ) (OrbCl y₀) (onOrbCl y₀ μ) := by
  have key : ∀ s : Set Y, MeasurableSet s → onOrbCl y₀ μ (Subtype.val ⁻¹' s) = μ s :=
    fun s hs => onOrbCl_preimage h0 hs
  have hinv : SMulInvariantMeasure SL(2, ℝ) (OrbCl y₀) (onOrbCl y₀ μ) := by
    refine ⟨fun h s hs => ?_⟩
    obtain ⟨t, ht, rfl⟩ := hs
    have e : (fun y : OrbCl y₀ => h • y) ⁻¹' (Subtype.val ⁻¹' t) =
        Subtype.val ⁻¹' ((fun y : Y => h • y) ⁻¹' t) := rfl
    rw [e, key _ (measurable_const_smul h ht), key _ ht]
    exact herg.measure_preimage_smul h ht
  refine ⟨fun {s} hs hs' => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hs
  have hae : ∀ p : Y → Prop, MeasurableSet {y | p y} →
      ((∀ᵐ y : OrbCl y₀ ∂(onOrbCl y₀ μ), p y) ↔ ∀ᵐ y ∂μ, p y) := fun p hp => by
    conv_rhs => rw [← onOrbCl_map h0]
    rw [ae_map_iff measurable_subtypeVal.aemeasurable hp]
  have h1 := herg.aeconst_of_forall_preimage_smul_ae_eq ht fun h => by
    have h2 := (ae_eq_set.1 (hs' h))
    rw [ae_eq_set]
    have hd : MeasurableSet ((fun y : Y => h • y) ⁻¹' t) := measurable_const_smul h ht
    rw [← key _ (hd.diff ht), ← key _ (ht.diff hd)]
    exact h2
  rw [eventuallyEmptyOrUniv_iff'] at h1 ⊢
  refine h1.imp (fun h => ?_) (fun h => ?_)
  · exact ae_eq_empty.2 (measure_eq_zero_iff_ae_notMem.2
      ((hae (fun y => ¬ y ∈ t) ht.compl).2 (measure_eq_zero_iff_ae_notMem.1 (ae_eq_empty.1 h))))
  · exact ae_eq_univ.2 (mem_ae_iff.1 ((hae (fun y => y ∈ t) ht).2 (mem_ae_iff.2 (ae_eq_univ.1 h))))

/-- full support on the orbit closure ("`μ̃` has full support on `M̃`", tex 5241) -/
theorem isOpenPosMeasure_onOrbCl [SecondCountableTopology Y]
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) y₀)) :
    (onOrbCl y₀ μ).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨y, hy⟩ := hne
  have h1 : (y : Y) ∈ μ.support := by rw [hsupp]; exact y.2
  have h2 := (Measure.mem_support_iff_forall _).1 h1 V (hV.mem_nhds hy)
  rw [onOrbCl_preimage (compl_null hsupp) hV.measurableSet]
  exact h2.ne'

/-- **The circle limit on the orbit closure** (tex 231–238, 5253–5261): if the circle averages of
every bounded continuous function on `Y` converge to its mean, then so do those of every bounded
continuous function on the orbit closure -/
theorem tendsto_circle_orbCl [NormalSpace Y] [ContinuousSMul SL(2, ℝ) Y]
    [IsProbabilityMeasure μ] (h0 : μ (closure (MulAction.orbit SL(2, ℝ) y₀))ᶜ = 0)
    (hlim : ∀ φ : Y →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      φ ((SL2.aSL t * SL2.rSL θ) • y₀)) atTop (𝓝 (∫ y, φ y ∂μ))) (φ : OrbCl y₀ →ᵇ ℝ) :
    Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      φ ((SL2.aSL t * SL2.rSL θ) • base y₀)) atTop (𝓝 (∫ y, φ y ∂(onOrbCl y₀ μ))) := by
  obtain ⟨ψ, -, hψ⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding φ
    (isClosed_closure (s := MulAction.orbit SL(2, ℝ) y₀)).isClosedEmbedding_subtypeVal
  have h1 : ∀ y : OrbCl y₀, ψ y = φ y := fun y => congrFun hψ y
  have h2 : ∫ y, φ y ∂(onOrbCl y₀ μ) = ∫ y, ψ y ∂μ := by
    conv_rhs => rw [← onOrbCl_map h0]
    rw [integral_map measurable_subtypeVal.aemeasurable ψ.continuous.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun y => (h1 y).symm)
  rw [h2]
  refine (hlim ψ).congr fun t => ?_
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact h1 ((SL2.aSL t * SL2.rSL θ) • base y₀)

end Measure

/-! ## Quotients by a finite group -/

section Quot

variable {Y Q : Type*} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y]
  [TopologicalSpace Q] {Γ : Type*} [Group Γ] [Fintype Γ] [MulAction Γ Y] {pr : Y → Q}

/-- **continuous functions separate closed sets in a quotient of a metrizable space by a finite
group** -/
theorem hasOuterApproxClosed_of_deck (hpr : IsQuotientMap pr)
    (hc : ∀ γ : Γ, Continuous fun y : Y => γ • y)
    (hfib : ∀ x y, pr x = pr y ↔ ∃ γ : Γ, γ • x = y) : HasOuterApproxClosed Q := by
  classical
  have : Nonempty Γ := ⟨1⟩
  refine ⟨fun F hF => ?_⟩
  have hF' : IsClosed (pr ⁻¹' F) := hF.preimage hpr.continuous
  let f : ℕ → Y →ᵇ ℝ≥0 := hF'.apprSeq
  let k : ℕ → Y → ℝ≥0 := fun n y => Finset.univ.sup' Finset.univ_nonempty fun γ : Γ => f n (γ • y)
  have hk : ∀ n, Continuous (k n) := fun n =>
    Continuous.finset_sup'_apply _ fun γ _ => (f n).continuous.comp (hc γ)
  have hinv : ∀ n (γ : Γ) y, k n (γ • y) = k n y := fun n γ y => by
    refine le_antisymm (Finset.sup'_le _ _ fun δ _ => ?_) (Finset.sup'_le _ _ fun δ _ => ?_)
    · rw [smul_smul]
      exact Finset.le_sup' (fun δ : Γ => f n (δ • y)) (Finset.mem_univ _)
    · have h2 := Finset.le_sup' (fun δ : Γ => f n (δ • γ • y)) (Finset.mem_univ (δ * γ⁻¹))
      have h3 : (δ * γ⁻¹) • γ • y = δ • y := by rw [smul_smul, inv_mul_cancel_right]
      simp only [h3] at h2
      exact h2
  have h1 : ∀ n y, k n y ≤ 1 := fun n y =>
    Finset.sup'_le _ _ fun γ _ => HasOuterApproxClosed.apprSeq_apply_le_one hF' n _
  have hcl : ∀ n (a b : Y), pr a = pr b → k n a = k n b := fun n a b hab => by
    obtain ⟨γ, rfl⟩ := (hfib a b).1 hab; exact (hinv n γ a).symm
  let K : ℕ → Q → ℝ≥0 := fun n q => k n (Function.surjInv hpr.surjective q)
  have hK : ∀ n y, K n (pr y) = k n y := fun n y =>
    hcl n _ _ (Function.surjInv_eq hpr.surjective (pr y))
  have hKc : ∀ n, Continuous (K n) := fun n => by
    rw [hpr.continuous_iff]
    exact (hk n).congr fun y => (hK n y).symm
  have hK1 : ∀ n q, K n q ≤ 1 := fun n q => h1 n _
  refine ⟨fun n => BoundedContinuousFunction.mkOfBound ⟨K n, hKc n⟩ 1 fun p q => ?_, hK1,
    fun n q hq => ?_, ?_⟩
  · rw [NNReal.dist_eq, abs_le]
    have a1 : (K n p : ℝ) ≤ 1 := by exact_mod_cast hK1 n p
    have a2 : (K n q : ℝ) ≤ 1 := by exact_mod_cast hK1 n q
    have a3 := (K n p).coe_nonneg
    have a4 := (K n q).coe_nonneg
    constructor <;> · simp only [ContinuousMap.coe_mk]; linarith
  · obtain ⟨y, rfl⟩ := hpr.surjective q
    show 1 ≤ K n (pr y)
    rw [hK]
    refine le_trans ?_ (Finset.le_sup' (fun γ : Γ => f n (γ • y)) (Finset.mem_univ 1))
    rw [one_smul]
    exact (HasOuterApproxClosed.apprSeq_apply_eq_one hF' n hq).ge
  · rw [tendsto_pi_nhds]
    intro q
    obtain ⟨y, rfl⟩ := hpr.surjective q
    show Tendsto (fun n => K n (pr y)) atTop _
    simp only [hK]
    have h2 : ∀ γ : Γ, Tendsto (fun n => f n (γ • y)) atTop
        (𝓝 (indicator F (fun _ => (1 : ℝ≥0)) (pr y))) := fun γ => by
      have h3 := tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hF') (γ • y)
      have h4 : pr (γ • y) = pr y := ((hfib y (γ • y)).2 ⟨γ, rfl⟩).symm
      have h5 : indicator (pr ⁻¹' F) (fun _ => (1 : ℝ≥0)) (γ • y) =
          indicator F (fun _ => (1 : ℝ≥0)) (pr y) := by
        rw [indicator, indicator]; simp only [mem_preimage, h4]
      rwa [h5] at h3
    have h6 := Filter.Tendsto.finset_sup'_nhds_apply (Finset.univ_nonempty (α := Γ)) fun γ _ => h2 γ
    rwa [Finset.sup'_const] at h6

end Quot

end Sec13
end RationalBilliards
