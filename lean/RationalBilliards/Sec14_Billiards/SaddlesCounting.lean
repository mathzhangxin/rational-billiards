/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddlesFinite
import RationalBilliards.Sec14_Billiards.SaddlesOfTripleCover
import RationalBilliards.Sec14_Billiards.CountingConstants
import RationalBilliards.Sec13_MarkedPoints.LiftOfMeasure
import RationalBilliards.Sec13_MarkedPoints.SurfacesWithoutNames

/-!
# Counting saddle connections: the ordinary strata and the triple covers

The count `N^sc_Y(L)` of saddle connections in the two situations of Proposition 14.1 (tex
5300–5321).

* `sadN 𝔐 z L = N^sc_Y(L)` for a point `z = [Y]` of the stratum;
* `SaddleContinuity 𝔐`: (D) the saddle connections persist, and at almost every point of an affine
  measure those of bounded length converge to different saddle connections;
* `sad_zeros`: all marked points are zeros and the genus is at least two; from `prop141` as it
  stands, with `sadCount_le` and `nonempty_saddle`;
* `CylAsymptotics.of_third`, `lintegral_map_of_section`: the passage to a surface with regular
  marked points from its triple cover: `N^sc_X(L) = ⅓ N^sc_X̃(L/√3)`.  Continuity downstairs is not
  needed;
* **`sad_zeros_stratum`**, **`sad_marked`**: the count on the stratum, for the image of the affine
  measure and for `μ_X = q_* μ̃`.

`SaddleContinuity` is a hypothesis of the statements of this file; it is proved for every stratum in
`Sec14_Billiards/SaddleContinuity.lean`, `Sat19.saddleContinuity`.  No `sorry`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat18Cnt

open Dynamics Moduli Sec13 Sat13

/-! ### Measures and maps -/

/-- the integral over the image of a measure under a proper map: the function need only be
measurable after composition with the map -/
lemma lintegral_map_of_section {E : Type*} [TopologicalSpace E] [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {N : Type*} [TopologicalSpace N]
    [T2Space N] [MeasurableSpace N] [BorelSpace N] {q : E → N} (hq : IsProperMap q) [Nonempty E]
    {f : N → ℝ≥0∞} (hf : Measurable fun e => f (q e)) (μ : Measure E) :
    ∫⁻ y, f y ∂(μ.map q) = ∫⁻ e, f (q e) ∂μ := by
  obtain ⟨s, hs, hsq⟩ := Sat21.exists_borel_section hq
  have hcl : IsClosed (range q) := hq.isClosedMap.isClosed_range
  have h1 : ∀ᵐ y ∂(μ.map q), y ∈ range q :=
    (ae_map_iff hq.continuous.measurable.aemeasurable hcl.measurableSet).2
      (Eventually.of_forall fun e => mem_range_self e)
  have h2 : AEMeasurable f (μ.map q) := by
    refine ⟨fun y => f (q (s y)), hf.comp hs, ?_⟩
    filter_upwards [h1] with y hy
    rw [hsq y hy]
  exact lintegral_map' h2 hq.continuous.measurable.aemeasurable

section Abstract

variable {Y Y' : Type*} [MeasurableSpace Y] [MeasurableSpace Y'] {μ : Measure Y} {ν : Measure Y'}
  {N : Y → ℝ → ℕ∞} {N' : Y' → ℝ → ℕ∞} {x : Y} {x' : Y'}

/-- the statement depends only on the means and on the counts of one surface -/
lemma CylAsymptotics.of_eq (h : CylAsymptotics μ N x)
    (hint : ∀ L, ∫⁻ y, (N' y L : ℝ≥0∞) ∂ν = ∫⁻ y, (N y L : ℝ≥0∞) ∂μ)
    (hx : ∀ L, N' x' L = N x L) : CylAsymptotics ν N' x' ∧ ccyl ν N' = ccyl μ N := by
  have hc : ccyl ν N' = ccyl μ N := by rw [ccyl, ccyl, hint]
  refine ⟨⟨?_, ?_, fun L hL => ?_, fun L => ?_, ?_⟩, hc⟩
  · rw [hc]; exact h.pos
  · rw [hc]; exact h.lt_top
  · rw [hc, hint]; exact h.mean L hL
  · rw [hx]; exact h.finite L
  · simp only [hc, hx]; exact h.asymptotic

lemma sq_div_sqrt3 (L : ℝ) : (L / √3) ^ 2 = L ^ 2 / 3 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]

/-- **the count below from the count of the triple cover**: if `3 M(L) = N(L/√3)`, the statement
for `N` gives that for `M`, with a ninth of the constant -/
theorem CylAsymptotics.of_third {M : Y → ℝ → ℕ∞} (h : CylAsymptotics μ N x)
    (hM : ∀ y L, 3 * M y L = N y (L / √3)) :
    CylAsymptotics μ M x ∧ 9 * ccyl μ M = ccyl μ N := by
  have h30 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
  have h3t : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hM' : ∀ y L, 3 * (M y L : ℝ≥0∞) = N y (L / √3) := fun y L => by
    rw [← hM]; simp
  have hint : ∀ L : ℝ, 0 < L → 9 * ∫⁻ y, (M y L : ℝ≥0∞) ∂μ =
      ENNReal.ofReal (π * L ^ 2) * ccyl μ N := fun L hL => by
    have h1 : 3 * ∫⁻ y, (M y L : ℝ≥0∞) ∂μ = ENNReal.ofReal (π * (L / √3) ^ 2) * ccyl μ N := by
      rw [← lintegral_const_mul' _ _ h3t, ← h.mean _ (div_pos hL sqrt3_pos)]
      exact lintegral_congr fun y => hM' y L
    have h2 : ENNReal.ofReal (π * L ^ 2) = 3 * ENNReal.ofReal (π * (L / √3) ^ 2) := by
      rw [sq_div_sqrt3, show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1; ring
    rw [show (9 : ℝ≥0∞) = 3 * 3 by norm_num, mul_assoc, h1, h2, mul_assoc]
  have hπ : ENNReal.ofReal π ≠ 0 := (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have hc : 9 * ccyl μ M = ccyl μ N := by
    rw [ccyl, ← mul_div_assoc, hint 1 one_pos, one_pow, mul_one, mul_comm,
      ENNReal.mul_div_cancel_right hπ ENNReal.ofReal_ne_top]
  have h90 : (9 : ℝ≥0∞) ≠ 0 := by norm_num
  have h9t : (9 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  refine ⟨⟨?_, ?_, fun L hL => ?_, fun L => ?_, ?_⟩, hc⟩
  · refine pos_iff_ne_zero.2 fun h0 => h.pos.ne' ?_
    rw [← hc, h0, mul_zero]
  · refine lt_top_iff_ne_top.2 fun h0 => h.lt_top.ne ?_
    rw [← hc, h0, ENNReal.mul_top h90]
  · have h1 := hint L hL
    rw [← hc, mul_left_comm] at h1
    exact (ENNReal.mul_right_inj h90 h9t).1 h1
  · refine lt_top_iff_ne_top.2 fun h0 => (h.finite (L / √3)).ne ?_
    rw [← hM, h0]; rfl
  · have h1 : Tendsto (fun L : ℝ => L / √3) atTop atTop := tendsto_id.atTop_div_const sqrt3_pos
    have h2 := (h.asymptotic.comp h1).div_const 9
    have h3 : π * (ccyl μ N).toReal / 9 = π * (ccyl μ M).toReal := by
      rw [← hc, ENNReal.toReal_mul, ENNReal.toReal_ofNat]; ring
    rw [h3] at h2
    refine h2.congr fun L => ?_
    simp only [Function.comp_apply]
    rw [← hM, ENat.toNat_mul, sq_div_sqrt3]
    have : ((ENat.toNat 3 : ℕ) : ℝ) = 3 := by
      rw [show (3 : ℕ∞) = ((3 : ℕ) : ℕ∞) by rfl, ENat.toNat_natCast]; norm_num
    push_cast [this]
    field_simp
    ring

end Abstract

/-! ### The stratum -/

section Stratum

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- (D) **the continuity of the saddle connections**: distinct saddle connections persist
distinctly under convergence of the surfaces, and at almost every point of the support of an affine
measure saddle connections of bounded length converge to saddle connections, different ones to
different ones.  The marked points may be regular. -/
def SaddleContinuity : Prop :=
  (∀ (M : Set (unitAreaLocus A)) (z : unitAreaLocus A),
    PersistAt M (fun z : unitAreaLocus A => Saddle.vec (α := 𝔐.α (z : X))) z) ∧
  ∀ μ : Measure (unitAreaLocus A), IsAffineInvariantMeasure (abelianPeriodDim g m) A μ →
    ∀ᵐ z ∂μ, z ∈ μ.support →
      UpperAt μ.support (fun z : unitAreaLocus A => Saddle.vec (α := 𝔐.α (z : X))) z

/-- (D) **`N^sc_Y(L)` for a point `Y` of the stratum** -/
noncomputable def sadN (z : 𝔐.Stratum) (L : ℝ) : ℕ∞ := sadCount (𝔐.α (rep 𝔐 z : X)) L

/-- `N^sc` does not depend on the representative -/
lemma sadN_proj (y : unitAreaLocus A) (L : ℝ) : sadN 𝔐 (𝔐.proj y) L = sadCount (𝔐.α (y : X)) L :=
  (sadCount_congr (equiv_rep 𝔐 rfl) L).symm

variable {𝔐} in
/-- (D) **the constant `c_sc(ν)`**: `π c_sc(ν) = ∫ N^sc_Y(1) dν(Y)` -/
noncomputable abbrev csc (ν : Measure 𝔐.Stratum) : ℝ≥0∞ := ccyl ν (sadN 𝔐)

/-- saddle connections and the action on the stratum -/
lemma smul_sadS (z : 𝔐.Stratum) (g' : SL(2, ℝ)) :
    ∃ e : Saddle (𝔐.α (rep 𝔐 (g' • z) : X)) ≃ Saddle (𝔐.α (rep 𝔐 z : X)), ∀ i,
      i.vec = matAct g' (e i).vec ∨ i.vec = -matAct g' (e i).vec := by
  have h1 : 𝔐.proj (g' • rep 𝔐 z) = g' • z := by rw [𝔐.proj_smul, proj_rep]
  obtain ⟨e₁, h₁⟩ := exists_saddle_equiv (equiv_rep 𝔐 h1)
  obtain ⟨e₂, h₂⟩ := smul_saddles 𝔐 (rep 𝔐 z) g'
  refine ⟨e₁.symm.trans e₂, fun i => ?_⟩
  have h3 := h₁ (e₁.symm i)
  rw [e₁.apply_symm_apply] at h3
  rw [Equiv.trans_apply, ← h3]
  exact h₂ _

variable {𝔐}

/-- `z ↦ ξ^sc_z(E)` is a Borel function on the level cover -/
lemma measurable_xi_saddle (hC : SaddleContinuity 𝔐) {E : Set ℂ} (hE : MeasurableSet E) :
    Measurable fun z : unitAreaLocus A => xiM (Saddle.vec (α := 𝔐.α (z : X))) E := by
  have h1 := measurable_xiOn (M := univ)
    (fun z : unitAreaLocus A => Saddle.vec (α := 𝔐.α (z : X))) isClosed_univ
    (fun z _ => hC.1 univ z) (fun z _ L => finite_saddles 𝔐.spec.1 _ L) E hE
  convert h1 using 2 with z
  rw [xiOn, ite_eq_left (mem_univ z)]

/-- `z ↦ N^sc_z(L)` is a Borel function on the level cover -/
lemma measurable_sadCount (hC : SaddleContinuity 𝔐) (L : ℝ) :
    Measurable fun z : unitAreaLocus A => (sadCount (𝔐.α (z : X)) L : ℝ≥0∞) := by
  convert measurable_xi_saddle hC
    (isClosed_closedBall (x := (0 : ℂ)) (ε := L)).measurableSet using 2 with z
  rw [xiM_closedBall]; rfl

/-- **the count of saddle connections for surfaces of genus at least two marked at their zeros**, on
the level cover -/
theorem sad_zeros (hC : SaddleContinuity 𝔐) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hlim : Tendsto (fun t : ℝ => circleProb t x₀) atTop
      (𝓝 (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A)))) :
    CylAsymptotics μ (fun y L => sadCount (𝔐.α (y : X)) L) x₀ := by
  have hae : μ (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0 := by
    rw [← hsupp]; exact Measure.measure_compl_support
  obtain ⟨h1, h2, h3, h4, h5⟩ := prop141 hg hκ 𝔐 x₀ μ hμ hsupp herg hlim
    (fun z => Saddle (𝔐.α (z : X))) (fun z => Saddle.vec) (fun z i => i.vec_ne)
    (fun z _ g' => smul_saddles 𝔐 z g') (fun z _ => hC.1 _ z)
    (by
      filter_upwards [hC.2 μ hμ, measure_eq_zero_iff_ae_notMem.1 hae] with z h1 h2
      rw [notMem_compl_iff, ← hsupp] at h2
      have := h1 h2
      rwa [hsupp] at this)
    (fun L => ⟨L, ((m * (∑ i, κ i + 1) : ℕ) : ℝ≥0∞), ENNReal.natCast_ne_top _, fun z _ => by
      have h := sadCount_le 𝔐.spec.1 (𝔐.α (z : X)) L
      have h' := ENat.toENNReal_le.2 h
      rw [ENat.toENNReal_mul, mul_comm] at h'
      exact h'⟩) (fun z _ => nonempty_saddle 𝔐 (z : X))
  exact ⟨h1, h2, h3, h4, h5⟩

include hS in
variable (g κ A) in
/-- the area one locus is locally compact -/
lemma locallyCompact_unitArea : LocallyCompactSpace (unitAreaLocus A) :=
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace

/-- the stratum is a Hausdorff space -/
lemma t2Space_stratum (G : 𝔐.CoverGeom) : T2Space 𝔐.Stratum :=
  Sat21.t2Space_of_isProperMap G.deckQuotient.isProperMap 𝔐.isQuotientMap_proj.surjective

/-- **the count of saddle connections, all marked points zeros, on the stratum**: `μ_X` is the image
of the affine measure on the orbit closure of `X` -/
theorem sad_zeros_stratum (hC : SaddleContinuity 𝔐) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (G : 𝔐.CoverGeom) (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hlim : Tendsto (fun t : ℝ => circleProb t x₀) atTop
      (𝓝 (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A)))) :
    CylAsymptotics (μ.map 𝔐.proj) (sadN 𝔐) (𝔐.proj x₀) := by
  have : LocallyCompactSpace (unitAreaLocus A) := locallyCompact_unitArea g κ A
  have : T2Space 𝔐.Stratum := t2Space_stratum G
  have : Nonempty (unitAreaLocus A) := ⟨x₀⟩
  refine ((sad_zeros hC hg hκ x₀ μ hμ herg hsupp hlim).of_eq (fun L => ?_)
    fun L => sadN_proj 𝔐 x₀ L).1
  rw [lintegral_map_of_section G.deckQuotient.isProperMap (f := fun w => (sadN 𝔐 w L : ℝ≥0∞))]
  · simp only [sadN_proj]
  · simpa only [sadN_proj] using measurable_sadCount hC L

end Stratum

section Marked

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}
  {x' : unitAreaLocus A'} {x : unitAreaLocus A} {q : OrbCl x' → 𝔐.Stratum}
  {μ' : Measure (unitAreaLocus A')}

/-- a surface below a triple cover: `3 N^sc_X(L) = N^sc_X̃(L/√3)` -/
lemma three_mul_of_covers {z : unitAreaLocus A'} {y : unitAreaLocus A} (h : Covers 𝔐 𝔐' z y)
    (L : ℝ) : 3 * sadCount (𝔐.α (y : X)) L = sadCount (𝔐'.α (z : X')) (L / √3) := by
  obtain ⟨pr, τ, hc⟩ := h
  exact three_mul_sadCount hc L

/-- **the count of saddle connections for surfaces with at least two marked points**, regular ones
allowed: from the triple cover `X̃`, whose marked points are zeros, and `μ_X = q_* μ̃` -/
theorem sad_marked (hC : SaddleContinuity 𝔐') (hg : 1 ≤ g) (hm : 2 ≤ m) (G : 𝔐.CoverGeom)
    (hq : IsQuotMap 𝔐 𝔐' x' x q) (hprop : IsProperMap q)
    (hμ : IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ')
    (hlim : Tendsto (fun t : ℝ => circleProb t x') atTop
      (𝓝 (⟨μ', hμ.affine.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A')))) :
    CylAsymptotics (muX q μ') (sadN 𝔐) (𝔐.proj x) := by
  have hg' : 2 ≤ upGenus g m := by have := three_le_upGenus hg hm; omega
  have hκ' : ∀ i, 1 ≤ upOrder κ i := one_le_upOrder κ
  have : LocallyCompactSpace (unitAreaLocus A') :=
    locallyCompact_unitArea (upGenus g m) (upOrder κ) A'
  have : T2Space 𝔐.Stratum := t2Space_stratum G
  have : LocallyCompactSpace (OrbCl x') :=
    (isClosed_closure
      (s := MulAction.orbit SL(2, ℝ) x')).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : Nonempty (OrbCl x') := ⟨base x'⟩
  have hae := compl_null hμ.support
  have h1 := sad_zeros hC hg' hκ' x' μ' hμ.affine hμ.ergodic hμ.support hlim
  -- on the orbit closure
  have h2 : CylAsymptotics (onOrbCl x' μ') (fun v L => sadCount (𝔐'.α (v.1 : X')) L) (base x') := by
    refine (h1.of_eq (ν := onOrbCl x' μ') (x' := base x')
      (N' := fun (v : OrbCl x') L => sadCount (𝔐'.α (v.1 : X')) L) (fun L => ?_) fun L => rfl).1
    have e := (MeasurableEmbedding.subtypeVal (α := unitAreaLocus A') (isClosed_closure
      (s := MulAction.orbit SL(2, ℝ) x')).measurableSet).lintegral_map (μ := onOrbCl x' μ')
      (fun y : unitAreaLocus A' => (sadCount (𝔐'.α (y : X')) L : ℝ≥0∞))
    rw [onOrbCl_map hae] at e
    exact e.symm
  -- the count below
  have h3 : ∀ (v : OrbCl x') (L : ℝ), 3 * sadN 𝔐 (q v) L = sadCount (𝔐'.α (v.1 : X')) (L / √3) :=
    fun v L => by
      obtain ⟨y, hy, hqy⟩ := hq.quot v
      rw [hqy, sadN_proj]; exact three_mul_of_covers hy L
  have h4 := (h2.of_third (M := fun v L => sadN 𝔐 (q v) L) h3).1
  refine (h4.of_eq (fun L => ?_) fun L => by rw [hq.base]).1
  refine lintegral_map_of_section hprop (f := fun w => (sadN 𝔐 w L : ℝ≥0∞)) ?_ _
  have h5 : (fun v : OrbCl x' => (sadN 𝔐 (q v) L : ℝ≥0∞)) =
      fun v => 3⁻¹ * (sadCount (𝔐'.α (v.1 : X')) (L / √3) : ℝ≥0∞) := funext fun v => by
    rw [← h3, ENat.toENNReal_mul, ← mul_assoc]
    rw [show ((3 : ℕ∞) : ℝ≥0∞) = 3 by simp, ENNReal.inv_mul_cancel (by norm_num)
      ENNReal.ofNat_ne_top, one_mul]
  rw [h5]
  exact ((measurable_sadCount hC _).comp measurable_subtypeVal)
    |>.const_mul _

end Marked

end Sat18Cnt
end RationalBilliards
