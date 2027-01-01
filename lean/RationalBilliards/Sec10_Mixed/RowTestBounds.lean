/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GeneratorAndCoefficient

/-!
# The bounds of the row test and the small coefficient `α`

Paper, tex 4137–4150, 4343–4354, 4401–4404.

* `norm_M_sub`: `|v̂| = |α|` is the distance of the mixed vector `v̂ + z₀` of a label from `z₀`;
  `norm_mx_sub`: the normalized vector of the row test is at distance `O(|α|)` from `z₀`
  (tex 4350–4352);
* `exists_smallE`: off a set of small averaged loss `|α|` is small and the visit is late, from the
  smallness of `|α|` at the late visits ("We work at late retained hits, where `|α|` is arbitrarily
  small", tex 4149–4150).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat17Mix

open StageMixedV6 WitnessLimits StageChartsV2 StageGraphObjs LabelMeas MixedForecast MixedCase StratumMixed Dynamics Moduli
  StratumCharts StageCodingV3 StageIncV3 StratumSkel StratumDisc StratumDisc2 DiscreteAssembly
  Thm18 Thm18.StratumInputs StageTestsV4 StageGoodBlocks StageDiscV7 StageMixRelV9 Sat9Mix
  Sat10Mix Sat11Mix Sat14Mix Sat15Mix Sat16Mix Sat10Inc GeomAtlas GeomCoords CoordData Sat13Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **`v̂ + z₀` is at distance `|α|` from `z₀`** at every label of a complete component -/
theorem norm_M_sub (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (j : ℕ) (a : ℕ × (atl D Wf).𝒜)
    (ha : D.cmpOf a.2 ∈ I.G.completeC) :
    ‖(rowSet D Wf Pc.D (DmL Pc.D lq hlq Bq) hd a).M -
      (rowSet D Wf Pc.D (DmL Pc.D lq hlq Bq) hd a).z₀‖ = ofC D Wf Pc.D (αS Pc lq j) a := by
  have h2 : (Pc.D (D.lbl a.2)).e (I.G.Φ (I.G.comp (lbase D Wf a)) 0) =
      (Pc.D (D.lbl a.2)).e (lbase D Wf a) :=
    (Pc.D (D.lbl a.2)).const_e _ _ (I.G.comp_Φ _ (by rw [comp_lbase ha]; exact ha) _)
  have h3 : ‖(rowSet D Wf Pc.D (DmL Pc.D lq hlq Bq) hd a).M -
      (rowSet D Wf Pc.D (DmL Pc.D lq hlq Bq) hd a).z₀‖ =
      eucl (rowCast I.G hd (vecU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) a -
        zU (DmL Pc.D lq hlq Bq (D.lbl a.2)) (secC D Wf Pc.D a).2)) := by
    rw [eucl_eq_norm]; rfl
  rw [h3, eucl_rowCast7]
  show _ = eucl (unitS _ • (Pc.D (D.lbl a.2)).e (I.G.Φ (I.G.comp (lbase D Wf a)) 0))
  rw [h2]
  congr 1
  show unitS _ • (_ + _) - unitS _ • _ = _
  rw [smul_add]
  exact add_sub_cancel_right _ _

/-- **the vector of the row test is at distance `O(|α|)` from `z₀`** (tex 4350–4352) -/
theorem norm_mx_sub {n : ℕ} (R : RowSet n) (y : Fin n → ℝ) (x₀ : En n) {w XB yB α : ℝ}
    (hz : ∀ v, R.Ω R.z₀ v = 0) (hw : ‖R.Ω‖ ≤ w) (hx : ‖x₀‖ ≤ XB)
    (hy : ‖(WithLp.toLp 2 y : En n)‖ ≤ yB) (hM : ‖R.M - R.z₀‖ ≤ α) :
    ‖R.mx y x₀ - R.z₀‖ ≤ (1 + w * XB * yB) * α := by
  have h0 : 0 ≤ α := (norm_nonneg _).trans hM
  have e : R.mx y x₀ - R.z₀ = (R.M - R.z₀) + R.Ω (R.M - R.z₀) x₀ • WithLp.toLp 2 y := by
    rw [RowSet.mx, map_sub, sub_apply, hz, sub_zero]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  calc _ ≤ α + (w * α * XB) * yB := by
        have hw0 : 0 ≤ w := (norm_nonneg R.Ω).trans hw
        have hX0 : 0 ≤ XB := (norm_nonneg x₀).trans hx
        have := (R.Ω.le_opNorm₂ (R.M - R.z₀) x₀).trans
          (show ‖R.Ω‖ * ‖R.M - R.z₀‖ * ‖x₀‖ ≤ w * α * XB by gcongr)
        gcongr
    _ = _ := by ring

/-- **`|α|` is small and the visits are late off a set of small averaged loss** (tex 4149–4150,
4401–4404) -/
theorem exists_smallE {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y] (ρ : Measure Z)
    [IsProbabilityMeasure ρ] {τ : ℕ → Z → Y} (hτ : ∀ j, Measurable (τ j)) {al : Y → ℝ}
    (hal : Measurable al) (hsm : ∀ δ : ℝ, 0 < δ → ∀ ε : ℝ≥0∞, 0 < ε → ∃ j₁ : ℕ, ∀ j, j₁ ≤ j →
      ρ {ω | ¬ |al (τ j ω)| ≤ δ} ≤ ε) (j₀ : ℕ) {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) :
    ∃ E : ℕ → Set Y, (∀ j, MeasurableSet (E j)) ∧
      (∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
        ρ.map (τ j) (E j) ≤ N * ENNReal.ofReal m) ∧
      ∀ j y, y ∉ E j → δ⁻¹ ≤ j ∧ |al y| ≤ δ := by
  classical
  obtain ⟨j₁, hj₁⟩ := hsm δ hδ (ENNReal.ofReal (m / 2)) (by simpa using hm)
  set J := max j₁ ⌈δ⁻¹⌉₊ with hJ
  have hA : MeasurableSet {y : Y | ¬ |al y| ≤ δ} :=
    (measurableSet_le (continuous_abs.measurable.comp hal) measurable_const).compl
  refine ⟨fun j => if j < J then univ else {y | ¬ |al y| ≤ δ}, fun j => ?_, ?_, fun j y hy => ?_⟩
  · show MeasurableSet (if j < J then univ else {y | ¬ |al y| ≤ δ})
    split_ifs
    · exact MeasurableSet.univ
    · exact hA
  · have h1 : ∀ j, ρ.map (τ j) (if j < J then univ else {y | ¬ |al y| ≤ δ}) ≤
        (if j < J then 1 else 0) + ENNReal.ofReal (m / 2) := by
      intro j
      split_ifs with h
      · refine le_trans ?_ le_self_add
        rw [Measure.map_apply (hτ j) MeasurableSet.univ]; exact prob_le_one
      · rw [zero_add, Measure.map_apply (hτ j) hA]
        exact hj₁ j (by omega)
    filter_upwards [eventually_ge_atTop ⌈(J : ℝ) / (m / 2)⌉₊] with N hN
    have h2 : (J : ℝ≥0∞) ≤ N * ENNReal.ofReal (m / 2) := by
      rw [← ENNReal.ofReal_natCast J, ← ENNReal.ofReal_natCast N,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact (div_le_iff₀ (half_pos hm)).1 ((Nat.le_ceil _).trans (Nat.cast_le.2 hN))
    calc _ ≤ ∑ j ∈ Finset.Icc 1 N, ((if j < J then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (m / 2)) :=
          (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
            (Finset.sum_le_sum fun j _ => h1 j)
      _ ≤ J + N * ENNReal.ofReal (m / 2) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
          refine add_le_add ?_ (by simp)
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          refine Nat.cast_le.2 ((Finset.card_le_card (t := Finset.range J) fun j hj => ?_).trans
            (Finset.card_range J).le)
          exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
      _ ≤ N * ENNReal.ofReal (m / 2) + N * ENNReal.ofReal (m / 2) := add_le_add h2 le_rfl
      _ = _ := by
          rw [← mul_add, ← ENNReal.ofReal_add (half_pos hm).le (half_pos hm).le]
          congr 2; ring
  · have hy' : y ∉ (if j < J then univ else {y | ¬ |al y| ≤ δ}) := hy
    split_ifs at hy' with h
    · exact absurd (mem_univ _) hy'
    · refine ⟨?_, not_not.1 hy'⟩
      have h3 : ⌈δ⁻¹⌉₊ ≤ j := (le_max_right _ _).trans (not_lt.1 h)
      exact (Nat.le_ceil _).trans (Nat.cast_le.2 h3)

end Sat17Mix
end RationalBilliards
