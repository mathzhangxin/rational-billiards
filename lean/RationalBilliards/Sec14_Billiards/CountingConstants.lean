/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.RegularMarkedPoints
import RationalBilliards.Sec14_Billiards.ArcPeriodsLinear
import RationalBilliards.Sec13_MarkedPoints.QuotientProper
import RationalBilliards.Sec14_Billiards.SlitUnfolding

/-!
# Theorems 1.3 and 1.4 with their constants

Paper, Theorem 1.3 (tex 294–303), Theorem 1.4 (tex 324–331) and their proofs (tex 5504–5515,
5593–5601).

* `theorem_1_3_zeros_stratum`, `theorem_1_3_marked_X38`: Theorem 1.3 on the stratum `𝔐.Stratum`
  (`H₁(κ)` with labelled obstacles), for the measure `μ_X` of tex 268–291: the affine measure of
  the orbit closure when all obstacles are zeros and the genus is at least two, and `q_* μ̃` when
  there are at least two obstacles;
* `billiard_constant`: the arithmetic of the proof of Theorem 1.4 (tex 5593–5601);
* `theorem_1_4_constant`: `N_Q(R) ~ C_Q R²` with `C_Q = π c_cyl(μ_{X_Q}) / (|G_Q|² area Q)` and
  `0 < C_Q < ∞`.
-/

open MeasureTheory Set Filter Topology Metric
open scoped Manifold MatrixGroups ENNReal Real BoundedContinuousFunction

namespace RationalBilliards
namespace Sat18Cnt

open Dynamics Moduli Sec13 Sat13

section Zeros

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A] (𝔐 : SurfaceModel g κ A)

/-- **Theorem 1.3, all obstacles zeros, on the stratum** (tex 273–276, 294–303): `μ_X` is the image
of the affine measure on the orbit closure of `X` -/
theorem theorem_1_3_zeros_stratum (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : 𝔐.CoverGeom)
    (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hlim : Tendsto (fun t : ℝ => circleProb t x₀) atTop
      (𝓝 (⟨μ, hμ.isProbabilityMeasure⟩ : ProbabilityMeasure (unitAreaLocus A)))) :
    CylAsymptotics (μ.map 𝔐.proj) (cylN 𝔐) (𝔐.proj x₀) := by
  have hD := G.deckQuotient
  have hop : IsOpenMap 𝔐.proj := fun s hs => hD.isOpen_image hs
  have hcl : IsClosed (𝔐.proj '' μ.support) :=
    hD.isClosedMap _ (Measure.isClosed_support (μ := μ))
  have hne : ∀ z, Nonempty (CylS 𝔐 z) := fun z => nonempty_cylinder 𝔐 hg hκ _
  have hmeas : ∀ L, AEMeasurable (fun w => (cylN 𝔐 w L : ℝ≥0∞)) (μ.map 𝔐.proj) := by
    intro L
    have hm1 := measurable_xiOn (M := 𝔐.proj '' μ.support)
      (fun w : 𝔐.Stratum => Cylinder.vec (α := 𝔐.α (rep 𝔐 w : X))) hcl
      (fun w _ => persistAt_stratum 𝔐 hop (fun z _ => hne z) w)
      (by
        rintro w ⟨v, hv, rfl⟩ L
        rw [← encard_lt_top_iff]
        have h6 := cylCount_lt_top 𝔐 hg hκ hμ herg hv L
        rwa [← cylN_proj] at h6) (closedBall 0 L) isClosed_closedBall.measurableSet
    refine ⟨_, hm1, ?_⟩
    have h1 : ∀ᵐ w ∂(μ.map 𝔐.proj), w ∈ 𝔐.proj '' μ.support := by
      refine (ae_map_iff 𝔐.measurable_proj.aemeasurable hcl.measurableSet).2 ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Measure.measure_compl_support (μ := μ))]
        with v hv
      exact mem_image_of_mem _ (notMem_compl_iff.1 hv)
    filter_upwards [h1] with w hw
    rw [xiOn, ite_eq_left hw, xiM_closedBall]; rfl
  have hint : ∀ L, ∫⁻ w, (cylN 𝔐 w L : ℝ≥0∞) ∂(μ.map 𝔐.proj) =
      ∫⁻ y, (cylCount (𝔐.α (y : X)) L : ℝ≥0∞) ∂μ := fun L => by
    rw [lintegral_map' (hmeas L) 𝔐.measurable_proj.aemeasurable]
    exact lintegral_congr fun y => by rw [cylN_proj]
  obtain ⟨h1, h2, h3, h4, h5⟩ := theorem_1_3_zeros 𝔐 hg hκ (periodsLinear 𝔐) x₀ μ hμ herg hsupp hlim
  have hc : ccyl μ (fun y L => cylCount (𝔐.α (y : X)) L) = ccyl (μ.map 𝔐.proj) (cylN 𝔐) := by
    rw [ccyl, ccyl, hint 1]
  rw [hc] at h1 h2 h3 h5
  simp only [cylCount_congr (equiv_rep 𝔐 (y := x₀) rfl)] at h4 h5
  exact ⟨h1, h2, fun L hL => (hint L).trans (h3 L hL), h4, h5⟩

end Zeros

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
  {x' : unitAreaLocus A'} {x : unitAreaLocus A}

/-- **Theorem 1.3 for a surface `X` with at least two obstacles** (tex 279–284, 294–303,
5504–5514), with the construction of `μ_X` in Section 13 and the inputs of Theorem 1.1 at the
stratum of the triple cover `X̃`: there are the quotient map `q` and the affine measure `μ̃` of the
orbit closure of `X̃`; `μ_X = q_* μ̃` is ergodic, its support is the orbit closure of `X`, it is
the limit of the circle averages of `X`, and Theorem 1.3 holds for it.  Besides the inputs of
Theorem 1.1 the hypotheses are the triple cover (`h0`, tex 5095–5105) and the finite level cover of
the stratum (`G`). -/
theorem theorem_1_3_marked_X38 (hg : 1 ≤ g) (hm : 2 ≤ m) (h0 : Covers 𝔐 𝔐' x' x)
    (G : 𝔐.CoverGeom)
    (H : Thm11.AllInputs38X' (g := upGenus g m) (κ := upOrder κ) A') :
    ∃ (q : OrbCl x' → 𝔐.Stratum) (μ' : Measure (unitAreaLocus A')),
      IsQuotMap 𝔐 𝔐' x' x q ∧ IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ' ∧
      ErgodicSMul SL(2, ℝ) 𝔐.Stratum (muX q μ') ∧
      (muX q μ').support = closure (MulAction.orbit SL(2, ℝ) (𝔐.proj x)) ∧
      LocallyAffine (muX q μ') ∧
      (∀ φ : 𝔐.Stratum →ᵇ ℝ, Tendsto (fun t : ℝ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, φ ((SL2.aSL t * SL2.rSL θ) • 𝔐.proj x)) atTop
        (𝓝 (∫ z, φ z ∂(muX q μ')))) ∧
      CylAsymptotics (muX q μ') (cylN 𝔐) (𝔐.proj x) := by
  have hg' : 2 ≤ upGenus g m := by have := three_le_upGenus hg hm; omega
  have hκ' : ∀ i, 1 ≤ upOrder κ i := one_le_upOrder κ
  obtain ⟨μ', hμ, herg, hsupp⟩ := H.emm21 hg' hκ' x'
  have hO : IsOrbitMeasure (upGenus g m) (upOrder κ) x' μ' := ⟨hμ, herg, hsupp⟩
  have hlim := H.theorem11 hg' hκ' x' μ' hμ herg hsupp
  have hcirc : CircleLimit (upGenus g m) (upOrder κ) x' μ' := fun φ => by
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim φ).congr fun t => ?_
    exact integral_circleMeasure φ t x'
  obtain ⟨-, q, hq, -, h2, -, h4, h5, h6, h7⟩ := section13 h0 G hO hcirc
  exact ⟨q, μ', hq, hO, h4, h5, h6, h7, theorem_1_3_marked hg hm
    (fun s hs => G.deckQuotient.isOpen_image hs) (periodsLinear 𝔐') hq h2.proper hO hlim⟩

end Marked

/-! ### Theorem 1.4 -/

/-- (D) **the constant `C_Q`** of Theorem 1.4 (tex 327–328), from the constant
`c = c_cyl(μ_{X_Q})` -/
noncomputable def CQ (Q : Table) (c : ℝ≥0∞) : ℝ := π * c.toReal / ((Q.groupOrder : ℝ) ^ 2 * Q.area)

/-- the area of a polygonal domain is positive and finite -/
lemma area_pos {Q : Table} (hQ : Q.IsPolygonalDomain) : 0 < Q.area := by
  refine ENNReal.toReal_pos ?_ hQ.isBounded.measure_lt_top.ne
  exact (hQ.isOpen.measure_pos volume hQ.isConnected.nonempty).ne'

/-- **the last step of Theorem 1.4** (tex 5593–5601): Theorem 1.3 for `X_Q` at
`L = R / √A` in (14.3), divided by `R²`: `lim N_Q(R) / R² = π c_cyl(μ_{X_Q}) / (|G_Q| A)`,
`A = |G_Q| area(Q)` -/
theorem billiard_constant {f : ℝ → ℝ} {F : ℝ → ℕ} {N : ℝ → ℕ∞} {k a c K : ℝ} (hk : 0 < k)
    (ha : 0 < a) (hN : Tendsto (fun L : ℝ => ((N L).toNat : ℝ) / L ^ 2) atTop (𝓝 (π * c)))
    (hF : ∀ R, 0 < R → (F R : ℕ∞) = N (R / √(k * a))) (hf : ∀ R, |f R - (F R : ℝ) / k| ≤ K) :
    Tendsto (fun R => f R / R ^ 2) atTop (𝓝 (π * c / (k ^ 2 * a))) := by
  have hA : 0 < k * a := mul_pos hk ha
  have hs : 0 < √(k * a) := Real.sqrt_pos.2 hA
  have h1 : Tendsto (fun R : ℝ => R / √(k * a)) atTop atTop := tendsto_id.atTop_div_const hs
  have h2 : Tendsto (fun R => (F R : ℝ) / R ^ 2) atTop (𝓝 (π * c / (k * a))) := by
    refine ((hN.comp h1).div_const (k * a)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Function.comp_apply]
    rw [← hF R hR, ENat.toNat_natCast, div_pow, Real.sq_sqrt hA.le]
    field_simp
  have h3 := tendsto_div_sq_of_abs_sub_le hf h2
  rwa [show π * c / (k * a) / k = π * c / (k ^ 2 * a) by field_simp] at h3

/-- **Theorem 1.4 with its constant** (tex 324–331) for every rational polygonal domain, holes and
slits allowed (Remark 1.5 (1)):
if `X_Q`, the unfolding with lengths divided by `√A`, `A = |G_Q| area(Q)`, has the counting function
`N_{X_Q}` (`hcount`: the cylinders of `X_Q` of circumference at most `R / √A` are the cylinders of
the unfolding of length at most `R`) and Theorem 1.3 holds for `X_Q` and `μ_{X_Q}`, then
`N_Q(R) ~ C_Q R²`, `C_Q = π c_cyl(μ_{X_Q}) / (|G_Q|² area(Q))`, and `0 < C_Q`. -/
theorem theorem_1_4_constant (Q : Table) (hQ : Q.IsPolygonalDomain) (hrat : Q.IsRational)
    {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {N : Y → ℝ → ℕ∞} {x : Y}
    (H : CylAsymptotics μ N x)
    (hcount : ∀ R, 0 < R → (Q.unfolding.count R : ℕ∞) = N x (R / √(Q.groupOrder * Q.area))) :
    (∀ R, (Q.billiard.familiesUpTo R).Finite) ∧ 0 < CQ Q (ccyl μ N) ∧
      Tendsto (fun R => (Q.N R : ℝ) / R ^ 2) atTop (𝓝 (CQ Q (ccyl μ N))) := by
  obtain ⟨hfin, K, hK⟩ := Table.unfolding_identityG hQ hrat
  have : Finite Q.reflGroup := hrat.to_subtype
  have hG : (0 : ℝ) < Q.groupOrder := by
    have : 0 < Q.groupOrder := Nat.card_pos
    exact_mod_cast this
  have ha := area_pos hQ
  have hc : 0 < (ccyl μ N).toReal := ENNReal.toReal_pos H.pos.ne' H.lt_top.ne
  exact ⟨hfin, div_pos (mul_pos Real.pi_pos hc) (by positivity),
    billiard_constant hG ha H.asymptotic hcount hK⟩

end Sat18Cnt
end RationalBilliards
