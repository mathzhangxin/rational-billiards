/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec02_Criterion.CircleMeasure

/-!
# Theorem 1.10 (statement), Theorem 1.1 and Corollary 1.2

`backward_moment_criterionStatement` is the statement of **Theorem 1.10** (tex 461–480) on a finite
level cover of the stratum with labelled zeros. `circle_limit` derives **Theorem 1.1** from it as
in Section 2.3, with [EMM15, Proposition 2.13] and [NRW20, Theorem 2.3], for a point `x₀`, its
orbit closure `M` and the affine measure `μ` with support `M`; `tendsto_circleProb` is the same as
weak convergence. `theorem_1_10_family` is Theorem 1.10 for another family of loci and heights.
Theorem 1.10 is proved in `Sec12_Closing/BackwardCriterionStratum.lean`, and the statements of the
introduction are in `Main.lean`.
-/

open MeasureTheory Filter Topology Set Real BoundedContinuousFunction
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- The function `sys^{-p}` on the unit-area locus, with values in `[0, ∞]`. -/
noncomputable def SurfaceModel.sysInv (𝔐 : SurfaceModel g κ A) (p : ℝ) (y : unitAreaLocus A) :
    ℝ≥0∞ :=
  (ENNReal.ofReal (𝔐.sys y))⁻¹ ^ p

/-- `sys^{-p}` is lower semicontinuous (because `sys` is upper semicontinuous). -/
lemma SurfaceModel.lowerSemicontinuous_sysInv (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) {p : ℝ} (hp : 0 ≤ p) : LowerSemicontinuous (𝔐.sysInv p) := by
  have husc := Background.upperSemicontinuous_sys hg hκ 𝔐
  have hG : Continuous fun r : ℝ => (ENNReal.ofReal r)⁻¹ ^ p :=
    ENNReal.continuous_rpow_const.comp (continuous_inv.comp ENNReal.continuous_ofReal)
  have hanti : Antitone fun r : ℝ => (ENNReal.ofReal r)⁻¹ ^ p := fun r r' hrr' =>
    ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hrr')) hp
  exact hG.comp_upperSemicontinuous_antitone husc hanti

/-- **Theorem 1.10 (Backward moment criterion)**, the statement.  Let `ν` be a `U`-invariant
Borel probability measure on `M`, and put `ν_j = (a_{-j})_* ν` for integers `j ≥ 0`.  Suppose
that `sup_j ∫ sys^{-3/2} dν_j < ∞` and `sup_j ∫ f_N dν_j < ∞` for every `N ∈ 𝒜_M`.  Then
`ν = μ`.  (tex 460–480, 880–890.)

Conventions.  The statement is on the cover `X` of the stratum, for a surface model `𝔐`. The
heights `f_N` (`SurfaceModel.height`) are those of [EMM15, Proposition 2.13] only when `𝔐`
satisfies the (G) hypothesis `SurfaceModel.CoverFacts`; otherwise `f_N` is the constant `∞`, the
hypothesis on `f_∅` (`∅ ∈ 𝒜_M`) fails for every probability measure, and the statement is void.  So
this proposition is equivalent to "`𝔐.CoverFacts →` this proposition": it cannot be read with a
trivial height.

Labels.  The measure `ν` lives on the cover of the stratum with labelled zeros.  The loci and the
heights are those of the paper (tex 219–222, 461–469): the affine invariant submanifolds of the
stratum whose zeros have no names, and the functions of [EMM15, Proposition 2.13] there, regularized
and pulled back to the cover (tex 844–845).

Status: proved in `Sec12_Closing/BackwardCriterionStratum.lean` (`Sat19Com.theorem_1_10_of_class`)
from the cited axioms and
the finite normal level cover `Sat19Com.CoverGeom₁`. -/
def backward_moment_criterionStatement (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A)) : Prop :=
  IsAffineInvariantMeasure (abelianPeriodDim g m) A μ →
  ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ →
  μ.support = closure (MulAction.orbit SL(2, ℝ) x₀) →
  ∀ (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν],
    ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0 →
    (∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν) →
    (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) →
    (∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) →
    ν = μ

/-- **Theorem 1.1**, as weak convergence of the circle measures: for every point `x₀` of the
unit-area locus, the circle measures `(1/2π) ∫₀^{2π} δ_{a_t r_θ x₀} dθ` converge weakly, as
`t → ∞`, to the ergodic affine invariant probability measure `μ` whose support is the orbit closure
of `x₀`. `H18`: Theorem 1.10 (`backward_moment_criterionStatement`) for some surface model
satisfying the (G) hypothesis `SurfaceModel.CoverFacts` (used for the heights of Lemma 2.1); it is
proved (`theorem_1_10_unlabelled` in `Main.lean`). -/
theorem tendsto_circleProb (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (H18 : ∃ 𝔐 : SurfaceModel g κ A,
      𝔐.CoverFacts ∧ backward_moment_criterionStatement hg hκ 𝔐 x₀ μ) :
    Tendsto (fun t : ℝ => circleProb t x₀) atTop
      (𝓝 (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A))) := by
  obtain ⟨𝔐, hcov, H𝔐⟩ := H18
  -- the test functions: `sys^{-3/2}` and the heights of the loci in `𝒜_M`
  let Φ : Option (𝔐.excludedLoci x₀) → unitAreaLocus A → ℝ≥0∞ := fun i =>
    match i with
    | none => 𝔐.sysInv (3 / 2)
    | some N => 𝔐.height hg hκ N.1
  have hloc : ∀ N : 𝔐.excludedLoci x₀, (N : Set (unitAreaLocus A)) = ∅ ∨ 𝔐.IsLocus N.1 :=
    fun N => N.2.imp id And.left
  have hΦ : ∀ i, LowerSemicontinuous (Φ i) := by
    rintro (_ | N)
    · exact 𝔐.lowerSemicontinuous_sysInv hg hκ (by norm_num)
    · exact (𝔐.isRegularHeight_height hg hκ (hloc N)).lsc
  have hbound : ∀ i, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∃ T : ℝ, ∀ t : ℝ, T < t → circleAvg t (Φ i) x₀ ≤ C := by
    rintro (_ | N)
    · obtain ⟨C, hC, h⟩ := NRW20.systole_circle_moment hg hκ 𝔐 {x₀} isCompact_singleton (3 / 2)
        (by norm_num) (by norm_num)
      exact ⟨C, hC, 0, fun t ht => h x₀ rfl t ht⟩
    · have hreg := 𝔐.isRegularHeight_height hg hκ (hloc N)
      obtain ⟨b, hb, hcontr⟩ := hreg.contraction
      obtain ⟨t₀, -, hc⟩ := hcontr (1 / 2) (by norm_num) (by norm_num)
      have hx₀ : x₀ ∉ N.1 := SurfaceModel.not_mem_of_mem_excludedLoci N.2
      have hfin : 𝔐.height hg hκ N.1 x₀ ≠ ∞ := fun h => hx₀ ((hreg.eq_top_iff x₀).1 h)
      exact ⟨ENNReal.ofReal (1 / 2) * 𝔐.height hg hκ N.1 x₀ + b,
        ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin, hb⟩, t₀,
        fun t ht => hc x₀ hx₀ t ht⟩
  refine tendsto_circleMeasure_of_criterion x₀ _ (M := closure (MulAction.orbit SL(2, ℝ) x₀))
    isClosed_closure (fun h => subset_closure ⟨h, rfl⟩)
    (𝔐.isRegularHeight_height hg hκ (Or.inl rfl)) Φ hΦ hbound ?_
  intro ν hν hνM hU hmom
  exact H𝔐 hμ herg hsupp ν hνM hU (hmom none) (fun N hN => hmom (some ⟨N, hN⟩))

/-- **Theorem 1.1 (Individual circle limit).** For every `x₀` and every bounded continuous
function `φ`, `lim_{t → ∞} (1/2π) ∫₀^{2π} φ(a_t r_θ x₀) dθ = ∫ φ dμ`. `H18`: Theorem 1.10 for some
surface model (which is proved: `Main.lean`). -/
theorem circle_limit (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (H18 : ∃ 𝔐 : SurfaceModel g κ A,
      𝔐.CoverFacts ∧ backward_moment_criterionStatement hg hκ 𝔐 x₀ μ)
    (φ : unitAreaLocus A →ᵇ ℝ) :
    Tendsto (fun t : ℝ => (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • x₀))
      atTop (𝓝 (∫ x, φ x ∂μ)) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1
    (tendsto_circleProb hg hκ x₀ μ hμ herg hsupp H18) φ
  have hrw : ∀ t : ℝ, ∫ y, φ y ∂((circleProb t x₀ : ProbabilityMeasure (unitAreaLocus A)) :
      Measure (unitAreaLocus A)) =
      (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, φ ((SL2.aSL t * SL2.rSL θ) • x₀) :=
    fun t => integral_circleMeasure φ t x₀
  simp only [hrw] at h
  exact h

/-! ### Theorem 1.10 for another family of loci -/

variable {𝔐 : SurfaceModel g κ A}

/-- the model with the own family `o` -/
def SurfaceModel.withOwn (𝔐 : SurfaceModel g κ A) (o : Set (Set (unitAreaLocus A)) ×
    (Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞)) : SurfaceModel g κ A :=
  { 𝔐 with own := some o }

theorem SurfaceModel.OwnOK.withOwn {o : Set (Set (unitAreaLocus A)) ×
    (Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞)} (h : 𝔐.OwnOK o) :
    (𝔐.withOwn o).goodOwn = some o :=
  (𝔐.withOwn o).goodOwn_eq_some rfl
    ⟨h.countable, h.isClosed, h.smul_mem, h.height, h.equiv, h.cover⟩

/-- **Theorem 1.10 for the loci and the heights of a family `o`**, from Theorem 1.10 for every
surface model over the class with the facts of the level cover -/
theorem theorem_1_10_family (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (μ : Measure (unitAreaLocus A)) {o : Set (Set (unitAreaLocus A)) ×
      (Set (unitAreaLocus A) → unitAreaLocus A → ℝ≥0∞)} (ho : 𝔐.OwnOK o)
    [hc : (𝔐.withOwn o).CoverFacts]
    (H : backward_moment_criterionStatement hg hκ (𝔐.withOwn o) x₀ μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hN : ∀ N, N = ∅ ∨ (N ∈ o.1 ∧ x₀ ∉ N) → ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, o.2 N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) : ν = μ := by
  have e := ho.withOwn
  refine H hμ herg hsupp ν hM hU hsys fun N h => ?_
  have h' := (SurfaceModel.not_mem_of_mem_excludedLoci h)
  have h1 : N = ∅ ∨ N ∈ o.1 := h.imp id fun k => (SurfaceModel.isLocus_iff_of_some e).1 k.1
  rw [(𝔐.withOwn o).height_own hg hκ e h1]
  exact hN N (h1.imp id fun k => ⟨k, h'⟩)

end RationalBilliards
