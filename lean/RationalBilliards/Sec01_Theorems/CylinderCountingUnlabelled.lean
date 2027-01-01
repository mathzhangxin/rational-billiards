/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.StratumUnlabelledZeros
import RationalBilliards.Sec13_MarkedPoints.LiftOfMeasure
import RationalBilliards.Sec01_Theorems.CylinderCounting
import RationalBilliards.Sec14_Billiards.CylinderDescriptions
import RationalBilliards.Sec01_Theorems.SurfacesInStrata

/-!
# The measure `μ_X` and the count of cylinders without the names of the marked points

Paper v14, tex 269–292, 5088.  `Sat19.IsMuX` is the measure `μ_X` on the stratum `𝔐.Stratum`, whose
marked points are labelled.  In the paper they have orders and no names.  Here

* `forget`: the map from `𝔐.Stratum` to the stratum `UStr 𝔐`;
* `cylCount_perm`, `uN`: the number `N_Y(L)` of cylinders is a function on `UStr 𝔐`;
* `muX_forget`: the image of `μ_X` on `UStr 𝔐` has the properties of the paper (tex 270–286);
* `measurable_cylN`, `measurable_uN`: `N_Y(L)` is a Borel function of `Y`, on both strata;
* `cylAsymptotics_forget`, `ccyl_forget`: Theorem 1.3 on `UStr 𝔐`, with the same constant.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped ENNReal MatrixGroups Manifold BoundedContinuousFunction Dynamics

namespace RationalBilliards
namespace Sat21

open Moduli Sat20U Sat18 Sat18Cnt Sat19 Sec13

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α β : TranslationStructure S₀ p₀ κ} {σ : Equiv.Perm (Fin m)}

/-- an isomorphism that permutes the marked points carries geodesics to geodesics -/
lemma geo_perm {f : S₀ ≃ₜ S₀} (h : PermHomeo σ α β 1 f) {γ : ℝ → S₀} {c : ℂ}
    (hγ : Sat18.IsGeo α γ c) :
    Sat18.IsGeo β (fun t => f (γ t)) c := fun t => by
  refine (hγ t).map (h.mdifferentiableAt (hγ t).avoid) (h.notMem (hγ t).avoid) (fun c => c)
    fun v => ?_
  have h1 := h.form (γ t) (hγ t).avoid v
  rw [Matrix.one_mulVec] at h1
  exact Complex.ext (congrFun h1 0) (congrFun h1 1)

/-- **the number of cylinders does not depend on the names of the marked points** -/
theorem cylCount_perm (h : PIso σ α β) (L : ℝ) : cylCount α L = cylCount β L := by
  obtain ⟨f, h⟩ := h
  have h1 : GeoEquiv α β f (LinearEquiv.refl ℝ ℂ) :=
    ⟨fun _ _ hγ => geo_perm h hγ, fun _ _ hγ => geo_perm h.symm_one hγ⟩
  rw [cylCount_eq, cylCount_eq, ← h1.cylEquiv.injective.encard_image]
  have hn : ∀ C, ‖cvec (h1.cylEquiv C)‖ = ‖cvec C‖ := fun C => by
    rcases h1.cvec_cylEquiv C with h2 | h2
    · exact congrArg _ h2
    · exact (congrArg _ h2).trans (norm_neg _)
  congr 1
  ext C
  constructor
  · rintro ⟨C, hC, rfl⟩
    rw [mem_ofPred_eq, hn]; exact hC
  · intro hC
    refine ⟨h1.cylEquiv.symm C, ?_, Equiv.apply_symm_apply _ _⟩
    have h3 := hn (h1.cylEquiv.symm C)
    rw [Equiv.apply_symm_apply] at h3
    rw [mem_ofPred_eq, h3] at hC
    exact hC

end Surface

variable {g m : ℕ} {κ : Fin m → ℕ}

section Stratum

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  (𝔐 : SurfaceModel g κ A)

/-- (D) **`N_Y(L)` as a function of the point `Y` of the stratum** (tex 261–267) -/
noncomputable def uN (z : UStr 𝔐) (L : ℝ) : ℕ∞ :=
  Quotient.lift (fun x : unitAreaLocus A => cylCount (𝔐.α (x : X)) L)
    (fun _ _ h => by obtain ⟨_, h⟩ := h; exact cylCount_perm h L) z

lemma uN_forget (z : 𝔐.Stratum) (L : ℝ) : uN 𝔐 (forget 𝔐 z) L = cylN 𝔐 z L := by
  conv_lhs => rw [← proj_rep 𝔐 z]
  rfl

end Stratum

/-- **`μ_X` on the stratum of the paper** (tex 269–286): the image of `μ_X` under forgetting the
names of the marked points is an ergodic `SL(2, ℝ)`-invariant probability measure, its support is
the closure of the orbit of `X`, and if `X` is not a torus with one marked point it is the limit of
the circle averages of `X` -/
theorem muX_forget (P : StratumPt g κ) {ν : Measure P.𝔐.Stratum} (hν : IsMuX P ν) :
    IsProbabilityMeasure (ν.map (forget P.𝔐)) ∧
    ErgodicSMul SL(2, ℝ) (UStr P.𝔐) (ν.map (forget P.𝔐)) ∧
    (ν.map (forget P.𝔐)).support = closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) ∧
    (¬ IsTorusOne κ → ∀ φ : UStr P.𝔐 →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • uproj P.𝔐 P.x)) atTop
      (𝓝 (∫ z, φ z ∂(ν.map (forget P.𝔐))))) := by
  have hf := continuous_forget P.𝔐
  have i1 := hν.isProbabilityMeasure
  obtain ⟨h1, h2⟩ := hν.ergodic
  refine ⟨(Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).2 i1,
    ergodicSMul_map hf.measurable (forget_smul P.𝔐) fun h =>
      (continuous_const_smul h).measurable, ?_, fun ht φ => ?_⟩
  · have hS2 : SecondCountableTopology P.𝔐.Stratum :=
      (Sat20.isOpenQuotientMap P.cover.toCoverGeom.deckQuotient).secondCountableTopology
    refine subset_antisymm (Measure.support_subset_of_isClosed isClosed_closure ?_)
      (closure_minimal ?_ Measure.isClosed_support)
    · rw [mem_ae_map_iff hf.measurable.aemeasurable isClosed_closure.measurableSet]
      refine mem_of_superset Measure.support_mem_ae fun y hy => ?_
      rw [h2] at hy
      refine map_mem_closure hf hy ?_
      rintro _ ⟨h, rfl⟩
      exact ⟨h, rfl⟩
    · rintro _ ⟨h, rfl⟩
      rw [Measure.mem_support_iff_forall]
      intro V hV
      obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.1 hV
      refine lt_of_lt_of_le ?_ (measure_mono hWV)
      rw [Measure.map_apply hf.measurable hW.measurableSet]
      have h3 : h • P.pt ∈ ν.support := by rw [h2]; exact subset_closure ⟨h, rfl⟩
      exact (Measure.mem_support_iff_forall _).1 h3 _ ((hW.preimage hf).mem_nhds hxW)
  · rw [integral_map hf.measurable.aemeasurable φ.continuous.measurable.aestronglyMeasurable]
    exact hν.circle ht (φ.compContinuous ⟨forget P.𝔐, hf⟩)

/-! ### Theorem 1.3 without the names -/

/-- Theorem 1.3 holds at every point of the stratum -/
lemma exists_cylAsymptotics (P : StratumPt g κ) (w : P.𝔐.Stratum) :
    ∃ ν : Measure P.𝔐.Stratum, CylAsymptotics ν (cylN P.𝔐) w := by
  obtain ⟨x, rfl⟩ := P.𝔐.isQuotientMap_proj.surjective w
  let P' : StratumPt g κ := { P with x := x }
  obtain ⟨ν, hν⟩ := exists_isMuX strataFacts P'
  exact ⟨ν, hν.theorem_1_3⟩

/-- **`Y ↦ N_Y(L)` is a Borel function** on the stratum -/
theorem measurable_cylN (P : StratumPt g κ) (L : ℝ) :
    Measurable fun w : P.𝔐.Stratum => (cylN P.𝔐 w L : ℝ≥0∞) := by
  have hop : IsOpenMap P.𝔐.proj := fun s hs =>
    P.cover.toCoverGeom.deckQuotient.isOpen_image hs
  have hne : ∀ z, Nonempty (CylS P.𝔐 z) := fun z => by
    obtain ⟨ν, hν⟩ := exists_cylAsymptotics P z
    by_contra hE
    rw [not_nonempty_iff] at hE
    have h0 : ∀ L, cylN P.𝔐 z L = 0 := fun L => by
      rw [cylN, cylCount, encard_eq_zero]
      exact eq_empty_of_isEmpty _
    have h1 := hν.asymptotic
    simp only [h0, ENat.toNat_zero, Nat.cast_zero, zero_div] at h1
    have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
    have h3 := ENNReal.toReal_pos hν.pos.ne' hν.lt_top.ne
    exact (mul_pos Real.pi_pos h3).ne' h2
  have h1 := measurable_xiOn (M := univ)
    (fun w : P.𝔐.Stratum => Cylinder.vec (α := P.𝔐.α (rep P.𝔐 w : P.X))) isClosed_univ
    (fun w _ => persistAt_stratum P.𝔐 hop (fun z _ => hne z) w)
    (fun w _ L => by
      obtain ⟨ν, hν⟩ := exists_cylAsymptotics P w
      rw [← encard_lt_top_iff]
      exact hν.finite L) (Metric.closedBall 0 L) Metric.isClosed_closedBall.measurableSet
  convert h1 using 2 with w
  rw [xiOn, ite_eq_left (mem_univ w), xiM_closedBall]; rfl

/-- `Y ↦ N_Y(L)` is a Borel function on the stratum without names -/
theorem measurable_uN (P : StratumPt g κ) (L : ℝ) :
    Measurable fun w : UStr P.𝔐 => (uN P.𝔐 w L : ℝ≥0∞) := by
  have H := P.cover.toCoverGeom
  have := t2Space_uStr H
  have : Nonempty (unitAreaLocus P.A) := ⟨P.x⟩
  have : IsQuadraticConeScaling P.A := P.str.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus P.A) :=
    (isClosed_unitAreaLocus P.A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨s, hs, h1⟩ := exists_borel_section (isProperMap_uproj H)
  have h2 : (fun w : UStr P.𝔐 => (uN P.𝔐 w L : ℝ≥0∞)) =
      fun w => (cylN P.𝔐 (P.𝔐.proj (s w)) L : ℝ≥0∞) := funext fun w => by
    rw [← uN_forget, forget_proj, h1 w ((isQuotientMap_uproj P.𝔐).surjective w)]
  rw [h2]
  exact (measurable_cylN P L).comp (P.𝔐.measurable_proj.comp hs)

variable {P : StratumPt g κ} {ν : Measure P.𝔐.Stratum}

/-- the mean of `N_Y(L)` does not depend on the names -/
lemma lintegral_uN (ν : Measure P.𝔐.Stratum) (L : ℝ) :
    ∫⁻ y, (uN P.𝔐 y L : ℝ≥0∞) ∂(ν.map (forget P.𝔐)) = ∫⁻ y, (cylN P.𝔐 y L : ℝ≥0∞) ∂ν := by
  rw [lintegral_map (measurable_uN P L) (continuous_forget P.𝔐).measurable]
  simp only [uN_forget]

/-- **`c_cyl(μ_X)` does not depend on the names of the marked points** -/
theorem ccyl_forget (ν : Measure P.𝔐.Stratum) :
    ccyl (ν.map (forget P.𝔐)) (uN P.𝔐) = ccyl ν (cylN P.𝔐) := by
  rw [ccyl, ccyl, lintegral_uN]

/-- **Theorem 1.3 on the stratum of the paper** (tex 294–303), for the image of `μ_X` -/
theorem cylAsymptotics_forget (hν : IsMuX P ν) :
    CylAsymptotics (ν.map (forget P.𝔐)) (uN P.𝔐) (uproj P.𝔐 P.x) := by
  have h := hν.theorem_1_3
  have hN : ∀ L, uN P.𝔐 (uproj P.𝔐 P.x) L = cylN P.𝔐 P.pt L := fun L => uN_forget P.𝔐 P.pt L
  refine ⟨?_, ?_, fun L hL => ?_, fun L => ?_, ?_⟩
  · rw [ccyl_forget]; exact h.pos
  · rw [ccyl_forget]; exact h.lt_top
  · rw [ccyl_forget, lintegral_uN]; exact h.mean L hL
  · rw [hN]; exact h.finite L
  · simp only [ccyl_forget, hN]; exact h.asymptotic

end Sat21
end RationalBilliards
