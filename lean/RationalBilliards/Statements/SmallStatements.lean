/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec12_Closing.ProductBoxExists
import RationalBilliards.Sec03_Simplicity.MultiplicityOne

/-!
# Lemma 12.1, Remark 7.9, Convention 5.4 and the display (3.1)

* `lemma_12_1` (tex 5016–5024): equicontinuity of `F_t`, `t ≥ 0`, and
  `F_t → μ(f)` uniformly on every compact subset of `I`, for `f` of any sign and along real times.
* `remark_7_9` (tex 2447–2450): the normalized conditional measures cannot replace the centred ones
  in Lemma 7.8.
* `convention_5_4`, `convention_5_4_averages` (tex 1768–1773): a domination constant passes to
  limits of measures.
* `eq_3_1` (tex 1160–1181): the two projections of one measure on `ℙ(E^λ)` correspond under
  `T(F, F')`.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups Dynamics

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli

/-! ### Lemma 12.1 -/

section Lemma121

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

open Theorem18Top

/-- **Lemma 12.1** (tex 5016–5024).  Let `μ` be an ergodic affine invariant probability measure on
the area-one stratum, `B` a product box for it as in Section 12.2 (first rows `p ∈ O`, second rows
`y ∈ I`, points `Z(p, y)`, normalized section volumes `L_y`), and `f` a continuous function of
compact support, **of any sign**.  Put
`F_t(y) = ∫_O f(a_t Z(p, y)) dL_y(p)` for real `t ≥ 0` (`ProductBox.leafAvg`).  Then

1. the functions `F_t`, `t ≥ 0`, are equicontinuous on `I`: for `y ∈ I` and `ε > 0` there is one
   `δ > 0` for all real `t ≥ 0`;
2. `F_t → μ(f)` uniformly on each compact subset `K` of `I` as `t → ∞` through the **real** numbers.

The terminal-chart comparison of the paper's proof of 1 ("Compare `y, y'` at the same `p`", tex
5029–5039) is not proved here: it is the field `terminal` of `IsRegular`, a property of the box.  It
is proved, with the other properties, for the box of the next sentence.

A box with the properties `IsRegular` exists for the affine measure of every orbit closure:
`Setting.lemma_12_1_box`. -/
theorem lemma_12_1 {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    {B : ProductBox (unitAreaLocus A)} (hB : B.IsRegular μ) {f : unitAreaLocus A → ℝ}
    (hf : Continuous f) (hfs : HasCompactSupport f) :
    (∀ y ∈ B.I, ∀ ε > 0, ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → ∀ y' ∈ B.I, dist y y' < δ →
      |B.leafAvg f t y - B.leafAvg f t y'| < ε) ∧
    ∀ K : Set B.T, IsCompact K → K ⊆ B.I →
      TendstoUniformlyOn (fun (t : ℝ) y => B.leafAvg f t y) (fun _ => ∫ x, f x ∂μ) atTop K := by
  have hprob := hμ.isProbabilityMeasure
  have hmeas := measurable_smul_unit (A := A) (g := g) (κ := κ)
  obtain ⟨hcont, hergL⟩ := koopman_hyps μ hμ herg
  refine ⟨fun y hy ε hε => ?_, fun K hK hKI => ?_⟩
  · obtain ⟨δ, hδ, h⟩ := hB.equicontinuous_leafAvg hmeas hf hfs y hy ε hε
    refine ⟨δ, hδ, fun t ht y' hy' hd => ?_⟩
    simpa only [max_eq_left ht] using h t y' hy' hd
  have hfinm : IsFiniteMeasure (B.marg μ) := by unfold ProductBox.marg; infer_instance
  -- nonnegative functions
  have key : ∀ f : unitAreaLocus A → ℝ, Continuous f → HasCompactSupport f → (∀ x, 0 ≤ f x) →
      TendstoUniformlyOn (fun (t : ℝ) y => B.leafAvg f t y) (fun _ => ∫ x, f x ∂μ) atTop K := by
    intro f hf hfs hf0
    obtain ⟨M, hM⟩ := hf.bounded_above_of_compact_support hfs
    obtain ⟨D, hD⟩ := hB.abs_leafAvg_le hmeas hf.measurable (M := M) fun x => by
      have := hM x
      rwa [Real.norm_eq_abs] at this
    have hunif := tendstoUniformlyOn_of_equicontinuous_of_averages (B.marg μ)
      hB.transverse_support (fun t y => B.leafAvg f (max t 0) y) (∫ x, f x ∂μ)
      (fun t y _ r _ => by
        refine Integrable.of_bound
          (hB.measurable_leafAvg hmeas hf.measurable _).aestronglyMeasurable D
          (Eventually.of_forall fun z => ?_)
        rw [Real.norm_eq_abs]
        exact hD _ _)
      (hB.equicontinuous_leafAvg hmeas hf hfs)
      (fun y _ => ⟨1, one_pos, fun r _ _ => ⟨measure_ne_top _ _,
        hB.tendsto_setIntegral_leafAvg hmeas (map_uSL_of_ergodic μ) hcont hergL hf hfs hf0
          (measurableSet_ball.inter hB.isOpen_I.measurableSet)⟩⟩)
      hK hKI
    refine hunif.congr ?_
    filter_upwards [eventually_ge_atTop 0] with t ht y _
    simp only [max_eq_left ht]
  -- the general case, `f = f⁺ - f⁻`
  have hp : Continuous fun x => max (f x) 0 := hf.max continuous_const
  have hn : Continuous fun x => max (-f x) 0 := hf.neg.max continuous_const
  have hps : HasCompactSupport fun x => max (f x) 0 :=
    hfs.comp_left (g := fun r : ℝ => max r 0) (max_self 0)
  have hns : HasCompactSupport fun x => max (-f x) 0 :=
    hfs.comp_left (g := fun r : ℝ => max (-r) 0) (by simp)
  have hsplit : ∀ x, f x = max (f x) 0 - max (-f x) 0 := fun x => by
    rcases le_total 0 (f x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have h1 := (key _ hp hps fun x => le_max_right _ _).sub (key _ hn hns fun x => le_max_right _ _)
  have hint : ∀ (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (u : unitAreaLocus A → ℝ)
      (_ : Continuous u) (_ : HasCompactSupport u) (h : SL(2, ℝ)),
      Integrable (fun x => u (h • x)) ν := fun ν _ u hu hus h => by
    obtain ⟨M, hM⟩ := hu.bounded_above_of_compact_support hus
    exact Integrable.of_bound (hu.measurable.comp (hmeas h)).aestronglyMeasurable M
      (Eventually.of_forall fun x => hM _)
  have e1 : (∫ x, max (f x) 0 ∂μ) - ∫ x, max (-f x) 0 ∂μ = ∫ x, f x ∂μ := by
    have i1 := hint μ _ hp hps 1
    have i2 := hint μ _ hn hns 1
    simp only [one_smul] at i1 i2
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => (hsplit x).symm)
  have e2 : ∀ (t : ℝ) (y : B.T), B.leafAvg (fun x => max (f x) 0) t y -
      B.leafAvg (fun x => max (-f x) 0) t y = B.leafAvg f t y := by
    intro t y
    have := hB.isFiniteMeasure_L y
    unfold ProductBox.leafAvg
    rw [← integral_sub (hint _ _ hp hps _) (hint _ _ hn hns _)]
    exact integral_congr_ae (Eventually.of_forall fun x => (hsplit _).symm)
  refine (h1.congr (Eventually.of_forall fun t y _ => e2 t y)).congr_right ?_
  exact fun y _ => e1

end Lemma121

/-! ### Remark 7.9 -/

/-- **Remark 7.9** (tex 2447–2450): "Retaining `p_b` instead of `m_b` in Lemma 7.8 would be wrong,
even on the real line with Lebesgue measure and weight `e^{-|t|}/2`."

On the line `m_b` is Lebesgue measure and `p_b` is the probability measure `w dt` with the weight
`w(t) = e^{-|t|}/2`.  Lebesgue measure is invariant under every translation, as in Lemma 7.8; `p_b`
is a probability measure in the same measure class, and it is invariant under **no** translation
except the zero one. -/
theorem remark_7_9 :
    (∀ s : ℝ, (volume : Measure ℝ).map (fun t => t + s) = volume) ∧
    IsProbabilityMeasure
      ((volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (Real.exp (-|t|) / 2)) ∧
    ∀ s : ℝ, s ≠ 0 →
      ((volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (Real.exp (-|t|) / 2)).map
        (fun t => t + s) ≠
      (volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (Real.exp (-|t|) / 2) := by
  have hprob : IsProbabilityMeasure
      ((volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (Real.exp (-|t|) / 2)) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal ?_ (Eventually.of_forall fun t => by positivity)]
    · rw [integral_div, integral_comp_abs (f := fun t => Real.exp (-t)), integral_exp_neg_Ioi_zero]
      norm_num
    · refine Integrable.div_const ?_ 2
      have h1 : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Ioi 0) :=
        (integrableOn_exp_neg_Ioi 0).congr_fun (fun t ht => by
          simp only [abs_of_pos (mem_Ioi.1 ht)]) measurableSet_Ioi
      have h2 : IntegrableOn (fun t : ℝ => Real.exp (-|t|)) (Iic 0) :=
        (integrableOn_exp_Iic 0).congr_fun (fun t ht => by
          simp only [abs_of_nonpos (mem_Iic.1 ht), neg_neg]) measurableSet_Iic
      rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      exact h2.union h1
  refine ⟨fun s => map_add_right_eq_self _ s, hprob, fun s hs hinv => ?_⟩
  -- compare the masses of the two half-lines that end at `0` and at `s`
  set p := (volume : Measure ℝ).withDensity fun t => ENNReal.ofReal (Real.exp (-|t|) / 2) with hp
  have h1 : p (Iic s) = p (Iic 0) := by
    conv_lhs => rw [← hinv]
    rw [Measure.map_apply (measurable_add_const s) measurableSet_Iic]
    congr 1
    ext t
    simp
  have hpos : ∀ a b : ℝ, a < b → p (Ioc a b) ≠ 0 := by
    intro a b hab h0
    rw [hp, withDensity_apply _ measurableSet_Ioc,
      lintegral_eq_zero_iff (by fun_prop)] at h0
    have h2 : volume.restrict (Ioc a b) = 0 := by
      rw [← ae_eq_bot, ← Filter.eventually_false_iff_eq_bot]
      filter_upwards [h0] with t ht
      have : 0 < ENNReal.ofReal (Real.exp (-|t|) / 2) := ENNReal.ofReal_pos.2 (by positivity)
      exact this.ne' ht
    rw [Measure.restrict_eq_zero, Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h2
    linarith
  have hsum : ∀ a b : ℝ, a < b → p (Iic b) = p (Iic a) + p (Ioc a b) := by
    intro a b hab
    have hd : Disjoint (Iic a) (Ioc a b) :=
      disjoint_left.2 fun t (h1 : t ≤ a) (h2 : a < t ∧ t ≤ b) => not_lt.2 h1 h2.1
    rw [← measure_union hd measurableSet_Ioc, Iic_union_Ioc_eq_Iic hab.le]
  have hcan : ∀ x y : ℝ≥0∞, x ≠ ∞ → x + y = x → y = 0 := fun x y hx h => by
    have : x + y = x + 0 := by rw [h, add_zero]
    exact (ENNReal.add_right_inj hx).1 this
  rcases lt_or_gt_of_ne hs with h | h
  · refine hpos s 0 h (hcan (p (Iic s)) _ (measure_ne_top p _) ?_)
    rw [← hsum s 0 h, h1]
  · refine hpos 0 s h (hcan (p (Iic 0)) _ (measure_ne_top p _) ?_)
    rw [← hsum 0 s h, h1]

/-! ### Convention 5.4 -/

section Conv54

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
  [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Convention 5.4** (tex 1768–1773): "a fixed domination constant passes to limits, by testing
nonnegative continuous functions".

`ν_i`, `ρ_i` are finite measures (the restrictions, not normalized: "when their original mass is
retained", and the measures themselves) with `ν_i ≤ C ρ_i` eventually, and
`∫ f dν_i → ∫ f dν`, `∫ f dρ_i → ∫ f dρ` for every nonnegative continuous `f` of compact support
(weak convergence implies this).  Then `ν ≤ C ρ`.  For `C = 1` and `ν_i = ρ_i|_{E_i}` this is the
second sentence of the convention: "Restrictions have limits dominated by these same limits". -/
theorem convention_5_4 {ι : Type*} {l : Filter ι} [l.NeBot] {ν ρ : ι → Measure Y}
    {ν' ρ' : Measure Y} [IsFiniteMeasure ν'] [IsFiniteMeasure ρ']
    (C : ℝ≥0) (hfin : ∀ᶠ i in l, IsFiniteMeasure (ρ i)) (hdom : ∀ᶠ i in l, ν i ≤ C • ρ i)
    (hν : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun i => ∫ y, f y ∂(ν i)) l (𝓝 (∫ y, f y ∂ν')))
    (hρ : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun i => ∫ y, f y ∂(ρ i)) l (𝓝 (∫ y, f y ∂ρ'))) : ν' ≤ C • ρ' := by
  have h := smul_le_of_forall_integral_le ν' (C • ρ') 1 ENNReal.one_ne_top
    fun f hf hfs hf0 => ?_
  · rwa [one_smul] at h
  rw [ENNReal.toReal_one, one_mul, integral_smul_nnreal_measure]
  refine le_of_tendsto_of_tendsto (hν f hf hfs hf0) ((hρ f hf hfs hf0).const_smul C) ?_
  filter_upwards [hdom, hfin] with i hi hf1
  rw [← integral_smul_nnreal_measure]
  exact integral_mono_measure hi (Eventually.of_forall hf0)
    (hf.integrable_of_hasCompactSupport hfs)

/-- **Convention 5.4 for empirical limits** ("an *empirical limit* is a limit of averaged
measures"): if `ν_j ≤ C ρ_j` for all `j` and, along some choice of lengths `N_i`, the averages
`N⁻¹ ∑_{j<N} ν_j`, `N⁻¹ ∑_{j<N} ρ_j` converge to `ν'`, `ρ'` on nonnegative continuous functions of
compact support, then `ν' ≤ C ρ'`. -/
theorem convention_5_4_averages {ι : Type*} {l : Filter ι} [l.NeBot] {ν ρ : ℕ → Measure Y}
    [∀ j, IsFiniteMeasure (ρ j)] {ν' ρ' : Measure Y} [IsFiniteMeasure ν'] [IsFiniteMeasure ρ']
    (C : ℝ≥0) (hdom : ∀ j, ν j ≤ C • ρ j) (N : ι → ℕ)
    (hν : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun i => ∫ y, f y ∂((N i : ℝ≥0)⁻¹ • ∑ j ∈ Finset.range (N i), ν j)) l
        (𝓝 (∫ y, f y ∂ν')))
    (hρ : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f → (∀ y, 0 ≤ f y) →
      Tendsto (fun i => ∫ y, f y ∂((N i : ℝ≥0)⁻¹ • ∑ j ∈ Finset.range (N i), ρ j)) l
        (𝓝 (∫ y, f y ∂ρ'))) : ν' ≤ C • ρ' := by
  refine convention_5_4 C (Eventually.of_forall fun i => inferInstance)
    (Eventually.of_forall fun i => ?_) hν hρ
  have h : ∑ j ∈ Finset.range (N i), ν j ≤ C • ∑ j ∈ Finset.range (N i), ρ j := by
    rw [Finset.smul_sum]
    exact Finset.sum_le_sum fun j _ => hdom j
  rw [smul_comm]
  intro E
  exact mul_le_mul_right (h E) _

end Conv54

/-! ### (3.1) -/

section Eq31

variable {N m k : ℕ}

/-- **The identification `T(F, F')` through `E^λ`** (tex 1155–1167), linear algebra.  `Φ = (h | l)`
is a frame of the flag `H ⊂ L` and `Φ' = (h' | l')` one of `H' ⊂ L'`, `Ω(u, v) = uᵀ J v`, and the
pairing of `H` with `H'` is perfect.  Then `E = L ∩ (H')^⊥` has a frame `e = h Y + l` such that

* the projection `E → L/H` is the identity in the frames `e`, `l`;
* the projection `E → (L'/H')^*`, `v ↦ Ω(v, ·)`, has a matrix `M` with
  `det(hᵀ J h') • M = schurAdj J Φ Φ'ᵀ`, the matrix of `T(F, F')` used in Section 3. -/
theorem exists_frame_two_projections (J : Matrix (Fin N) (Fin N) ℝ)
    (Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (hΦ : Function.Injective Φ.mulVec)
    (ha : IsUnit (gram J Φ Φ').toBlocks₁₁.det) :
    ∃ (e : Matrix (Fin N) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) (M : Matrix (Fin k) (Fin k) ℝ),
      Function.Injective e.mulVec ∧
      (∀ v : Fin N → ℝ, (∃ c, v = e *ᵥ c) ↔
        (∃ w, v = Φ *ᵥ w) ∧ ∀ i : Fin m, v ⬝ᵥ J *ᵥ Φ'.col (Sum.inl i) = 0) ∧
      e = Φ * Matrix.fromRows Y 1 ∧
      (∀ (c : Fin k → ℝ) (j : Fin k), (M *ᵥ c) j = (e *ᵥ c) ⬝ᵥ J *ᵥ Φ'.col (Sum.inr j)) ∧
      (gram J Φ Φ').toBlocks₁₁.det • M = (schurAdj J Φ Φ').transpose := by
  set a := (gram J Φ Φ').toBlocks₁₁ with ha'
  set c := (gram J Φ Φ').toBlocks₁₂ with hc'
  set b := (gram J Φ Φ').toBlocks₂₁ with hb'
  set e₀ := (gram J Φ Φ').toBlocks₂₂ with he'
  have hG : gram J Φ Φ' = Matrix.fromBlocks a c b e₀ := (fromBlocks_toBlocks _).symm
  -- the pairing of a vector of `L` with a vector of the second frame
  have hpair : ∀ (w : Fin m ⊕ Fin k → ℝ) (i : Fin m ⊕ Fin k),
      (Φ *ᵥ w) ⬝ᵥ J *ᵥ Φ'.col i = (w ᵥ* gram J Φ Φ') i := by
    intro w i
    rw [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_single_one, gram, ← Matrix.mul_assoc]
    rfl
  have hw : ∀ w : Fin m ⊕ Fin k → ℝ, w ᵥ* gram J Φ Φ' = Sum.elim
      ((w ∘ Sum.inl) ᵥ* a + (w ∘ Sum.inr) ᵥ* b) ((w ∘ Sum.inl) ᵥ* c + (w ∘ Sum.inr) ᵥ* e₀) := by
    intro w; rw [hG, Matrix.vecMul_fromBlocks]
  set Y : Matrix (Fin m) (Fin k) ℝ := -(b * a⁻¹).transpose with hY
  have hcomp : ∀ u : Fin k → ℝ, (Φ * Matrix.fromRows Y 1) *ᵥ u = Φ *ᵥ Sum.elim (Y *ᵥ u) u := by
    intro u
    rw [← Matrix.mulVec_mulVec, Matrix.fromRows_mulVec, Matrix.one_mulVec]
  have hYa : ∀ u : Fin k → ℝ, (Y *ᵥ u) ᵥ* a + u ᵥ* b = 0 := by
    intro u
    rw [hY, Matrix.neg_mulVec, Matrix.mulVec_transpose, Matrix.neg_vecMul, Matrix.vecMul_vecMul,
      Matrix.nonsing_inv_mul_cancel_right _ _ ha, neg_add_cancel]
  refine ⟨Φ * Matrix.fromRows Y 1, Y, (e₀ - b * a⁻¹ * c).transpose, ?_, ?_, rfl, ?_, ?_⟩
  · intro u u' h
    have h1 : (Φ * Matrix.fromRows Y 1) *ᵥ u = (Φ * Matrix.fromRows Y 1) *ᵥ u' := h
    rw [hcomp, hcomp] at h1
    have h2 := hΦ h1
    funext i
    exact congrFun h2 (Sum.inr i)
  · intro v
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨⟨_, hcomp u⟩, fun i => ?_⟩
      rw [hcomp, hpair, hw]
      exact congrFun (hYa u) i
    · rintro ⟨⟨w, rfl⟩, h⟩
      refine ⟨w ∘ Sum.inr, ?_⟩
      rw [hcomp]
      congr 1
      have h1 : (w ∘ Sum.inl) ᵥ* a + (w ∘ Sum.inr) ᵥ* b = 0 := by
        funext i
        have := h i
        rw [hpair, hw] at this
        exact this
      have h2 : ((w ∘ Sum.inl) - Y *ᵥ (w ∘ Sum.inr)) ᵥ* a = 0 := by
        rw [Matrix.sub_vecMul, sub_eq_zero]
        exact (add_right_cancel (h1.trans (hYa _).symm))
      have h3 : (w ∘ Sum.inl) - Y *ᵥ (w ∘ Sum.inr) = 0 := by
        have := congrArg (fun z => z ᵥ* a⁻¹) h2
        simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv a ha, Matrix.vecMul_one,
          Matrix.zero_vecMul] using this
      rw [← sub_eq_zero.1 h3]
      exact (Sum.elim_comp_inl_inr w).symm
  · intro u j
    rw [hcomp, hpair, hw]
    change _ = ((Y *ᵥ u) ᵥ* c + u ᵥ* e₀) j
    rw [hY, Matrix.neg_mulVec, Matrix.mulVec_transpose, Matrix.neg_vecMul,
      Matrix.mulVec_transpose, Matrix.vecMul_vecMul, Matrix.vecMul_sub, sub_eq_neg_add]
  · rw [schurAdj_of_gram_eq hG, inv_def, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.transpose_smul, smul_sub, smul_smul, Ring.mul_inverse_cancel _ ha, one_smul]

/-- **(3.1)** (tex 1160–1181), `T(F_X, F'_X)_* κ_X = β_X`, in the setting of Section 3
(`SimplicitySetup`: an exponent `λ > 0` of multiplicity `k`, the backward flag `F = (H ⊂ L)` with
the frame `Φ = (h | l)`, the forward flag `F' = (H' ⊂ L')` with the frame `Φ' = (h' | l')`).

For almost every `X`: `E = L ∩ (H')^⊥`, which is the summand `E^λ`, has a frame `e` in which the
projection to `L/H` is the identity in the frame `l`; let `M` be the matrix of the projection
`E → (L'/H')^*`, `v ↦ Ω(v, ·)`.  Then **`κ_X` and `β_X` are the two projections of one probability
measure on `ℙ(E^λ)`**: this measure is, in the frame `e`, the measure `κ_X` (first projection, the
identity), and `β_X = M_* κ_X` (second projection).  The composition of the second projection with
the inverse of the first is `T(F_X, F'_X)`, whose matrix is `τ = schurAdj J Φ Φ'` up to
transposition and the factor `det(hᵀ J h')`; so `β_X = T(F_X, F'_X)_* κ_X`, which is (3.1).

Measures on a projective space are written as antipodally symmetric measures on the unit sphere;
`sphAct M` is the action of a matrix on the sphere.

A `SimplicitySetup` contains the hull property, from which Theorem 3.1 derives a contradiction for
`k ≥ 2`; so for `k ≥ 2` it has no instance.  The statement without the hull property, with an
instance for `k = 2`, is `eq_3_1_flagPair` (`Statements/Sec03_Display31_Lemma33.lean`). -/
theorem eq_3_1 {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
    (S : SimplicitySetup Ω N m k) :
    ∀ᵐ x ∂S.μ, ∃ (e : Matrix (Fin N) (Fin k) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ)
        (M : Matrix (Fin k) (Fin k) ℝ),
      Function.Injective e.mulVec ∧
      (∀ v : Fin N → ℝ, (∃ c, v = e *ᵥ c) ↔
        (∃ w, v = S.Φ x *ᵥ w) ∧ ∀ i : Fin m, v ⬝ᵥ S.J *ᵥ (S.Φ' x).col (Sum.inl i) = 0) ∧
      e = S.Φ x * Matrix.fromRows Y 1 ∧
      (∀ (c : Fin k → ℝ) (j : Fin k),
        (M *ᵥ c) j = (e *ᵥ c) ⬝ᵥ S.J *ᵥ (S.Φ' x).col (Sum.inr j)) ∧
      IsUnit M.det ∧
      (∃ c : ℝ, c ≠ 0 ∧ (S.τ x).transpose = c • M) ∧
      IsProbabilityMeasure (S.κ x) ∧
      S.β x = (S.κ x).map (sphAct M) ∧ S.β x = (S.κ x).map (sphAct (S.τ x).transpose) := by
  filter_upwards [S.transverse] with x hx
  obtain ⟨e, Y, M, h1, h2, h3, h4, h5⟩ :=
    exists_frame_two_projections S.J (S.Φ x) (S.Φ' x) (S.Φ_inj x) hx.1
  have hτ : (S.τ x).transpose = (gram S.J (S.Φ x) (S.Φ' x)).toBlocks₁₁.det • M := h5.symm
  have hM : IsUnit M.det := by
    have h6 := hx.2
    rw [← Matrix.det_transpose, ← h5, Matrix.det_smul] at h6
    exact isUnit_of_mul_isUnit_right h6
  refine ⟨e, Y, M, h1, h2, h3, h4, hM, ⟨_, hx.1.ne_zero, hτ⟩, inferInstance, ?_, rfl⟩
  rw [SimplicitySetup.β, hτ, map_sphAct_smul (S.κ_symm x) hx.1.ne_zero hM]

end Eq31

end Sat21
end RationalBilliards
