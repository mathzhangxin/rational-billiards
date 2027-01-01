/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C27_MasurVeech
import RationalBilliards.Sec02_Criterion.Heights

/-!
# Construction of a stratum, 28: finite volume from a height function

The theorem of Masur and Veech (the volume of the surfaces of area at most one is finite) follows
from the height function of [EMM15, Proposition 2.13] for `M = ∅` (which goes back to [EM01]; its
proof does not use the finiteness of the volume):

* **`finite_of_circleAvg`**: an `SL(2, ℝ)`-invariant measure `m` on a space with a function
  `F < ∞`, `A_t F ≤ F / 2 + b` for one `t`, `m {F ≤ ℓ} < ∞` for all `ℓ < ∞`, is finite.  The
  averages of `1_{F ≤ ℓ}` under the powers of the circle average have the lower limit `≥ 1 / 2`
  everywhere, and the integral `m {F ≤ ℓ}`; so `m / 2 ≤ m {F ≤ ℓ}` by Fatou's lemma;
* **`finiteVolume_of_height`**: so an integral period manifold with a height function on the
  surfaces of area one has finite volume.

No `sorry`, no axiom.
-/

open Set Filter Topology MeasureTheory
open scoped MatrixGroups ENNReal Pointwise

namespace RationalBilliards
namespace Sat20

open Dynamics Moduli

/-! ### The abstract statement -/

section Abstract

variable {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y]
  [BorelSpace Y] [MulAction SL(2, ℝ) Y] [ContinuousSMul SL(2, ℝ) Y]

lemma measurable_circle (t : ℝ) :
    Measurable fun q : Y × ℝ => (SL2.aSL t * SL2.rSL q.2) • q.1 :=
  ((continuous_const.mul (SL2.continuous_rSL.comp continuous_snd)).smul continuous_fst).measurable

omit [SecondCountableTopology Y] in
lemma measurable_circle' (t : ℝ) (y : Y) :
    Measurable fun θ : ℝ => (SL2.aSL t * SL2.rSL θ) • y :=
  ((continuous_const.mul SL2.continuous_rSL).smul continuous_const).measurable

lemma measurable_circleAvg {f : Y → ℝ≥0∞} (hf : Measurable f) (t : ℝ) :
    Measurable (circleAvg t f) := by
  have h1 : Measurable fun q : Y × ℝ => f ((SL2.aSL t * SL2.rSL q.2) • q.1) :=
    hf.comp (measurable_circle t)
  have h2 : Measurable fun y : Y => ∫⁻ θ in Ioc 0 (2 * Real.pi),
      f ((SL2.aSL t * SL2.rSL θ) • y) := h1.lintegral_prod_right'
  exact h2.const_mul _

omit [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
  [ContinuousSMul SL(2, ℝ) Y] in
lemma circleAvg_mono {f g : Y → ℝ≥0∞} (h : ∀ y, f y ≤ g y) (t : ℝ) (y : Y) :
    circleAvg t f y ≤ circleAvg t g y :=
  mul_le_mul_of_nonneg_left (lintegral_mono fun θ => h _) zero_le

lemma two_pi_pos' : ENNReal.ofReal (2 * Real.pi) ≠ 0 :=
  (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'

/-- the circle average of `c f + b` -/
lemma circleAvg_affine {f : Y → ℝ≥0∞} (hf : Measurable f) (c b : ℝ≥0∞) (t : ℝ) (y : Y) :
    circleAvg t (fun y => c * f y + b) y = c * circleAvg t f y + b := by
  have hm : Measurable fun θ : ℝ => f ((SL2.aSL t * SL2.rSL θ) • y) :=
    hf.comp (measurable_circle' t y)
  unfold circleAvg
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero, mul_add,
    mul_left_comm, mul_left_comm _ b, ENNReal.inv_mul_cancel two_pi_pos' ENNReal.ofReal_ne_top,
    mul_one]

/-- the circle averages preserve the integral for an invariant measure -/
lemma lintegral_circleAvg (m : Measure Y) [SFinite m]
    (hm : ∀ h : SL(2, ℝ), Measure.map (fun y : Y => h • y) m = m) {f : Y → ℝ≥0∞}
    (hf : Measurable f) (t : ℝ) : ∫⁻ y, circleAvg t f y ∂m = ∫⁻ y, f y ∂m := by
  unfold circleAvg
  have hF : Measurable fun q : Y × ℝ => f ((SL2.aSL t * SL2.rSL q.2) • q.1) :=
    hf.comp (measurable_circle t)
  rw [lintegral_const_mul _ (Measurable.lintegral_prod_right'
    (ν := volume.restrict (Ioc 0 (2 * Real.pi))) hF), lintegral_lintegral_swap hF.aemeasurable]
  have h1 : ∀ θ : ℝ, ∫⁻ y, f ((SL2.aSL t * SL2.rSL θ) • y) ∂m = ∫⁻ y, f y ∂m := fun θ => by
    conv_rhs => rw [← hm (SL2.aSL t * SL2.rSL θ)]
    rw [lintegral_map hf (continuous_const_smul _).measurable]
  simp only [h1]
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
    sub_zero, mul_left_comm, ENNReal.inv_mul_cancel two_pi_pos' ENNReal.ofReal_ne_top, mul_one]

/-- (D) the powers of the circle average -/
noncomputable def cPow (t : ℝ) (f : Y → ℝ≥0∞) : ℕ → Y → ℝ≥0∞
  | 0 => f
  | n + 1 => circleAvg t (cPow t f n)

lemma measurable_cPow {f : Y → ℝ≥0∞} (hf : Measurable f) (t : ℝ) (n : ℕ) :
    Measurable (cPow t f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact measurable_circleAvg ih t

lemma lintegral_cPow (m : Measure Y) [SFinite m]
    (hm : ∀ h : SL(2, ℝ), Measure.map (fun y : Y => h • y) m = m) {f : Y → ℝ≥0∞}
    (hf : Measurable f) (t : ℝ) (n : ℕ) : ∫⁻ y, cPow t f n y ∂m = ∫⁻ y, f y ∂m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ∫⁻ y, circleAvg t (cPow t f n) y ∂m = _
    rw [lintegral_circleAvg m hm (measurable_cPow hf t n), ih]

/-- the circle average of `g + c f` -/
lemma circleAvg_add_mul {f g : Y → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (c : ℝ≥0∞) (t : ℝ)
    (y : Y) : circleAvg t (fun y => g y + c * f y) y = circleAvg t g y + c * circleAvg t f y := by
  have hm : ∀ {f : Y → ℝ≥0∞}, Measurable f →
      Measurable fun θ : ℝ => f ((SL2.aSL t * SL2.rSL θ) • y) := fun hf =>
    hf.comp (measurable_circle' t y)
  unfold circleAvg
  rw [lintegral_add_right _ ((hm hf).const_mul c), lintegral_const_mul _ (hm hf), mul_add,
    mul_left_comm c]

lemma circleAvg_one (t : ℝ) (y : Y) : circleAvg t (fun _ : Y => (1 : ℝ≥0∞)) y = 1 := by
  unfold circleAvg
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
    sub_zero, one_mul, ENNReal.inv_mul_cancel two_pi_pos' ENNReal.ofReal_ne_top]

/-- the iterated estimate -/
lemma cPow_le {F : Y → ℝ≥0∞} (hF : Measurable F) {t : ℝ} {b : ℝ≥0∞}
    (hc : ∀ y, circleAvg t F y ≤ 2⁻¹ * F y + b) (n : ℕ) (y : Y) :
    cPow t F n y ≤ 2⁻¹ ^ n * F y + 2 * b := by
  have key : ∀ n y, cPow t F n y ≤ 2⁻¹ ^ n * F y + b * ∑ i ∈ Finset.range n, 2⁻¹ ^ i := by
    intro n
    induction n with
    | zero => intro y; change F y ≤ _; rw [pow_zero, one_mul]; exact le_self_add
    | succ n ih =>
      intro y
      change circleAvg t (cPow t F n) y ≤ _
      refine (circleAvg_mono ih t y).trans ?_
      rw [circleAvg_affine hF]
      calc 2⁻¹ ^ n * circleAvg t F y + b * ∑ i ∈ Finset.range n, 2⁻¹ ^ i
          ≤ 2⁻¹ ^ n * (2⁻¹ * F y + b) + b * ∑ i ∈ Finset.range n, 2⁻¹ ^ i := by gcongr; exact hc y
        _ = 2⁻¹ ^ (n + 1) * F y + b * ∑ i ∈ Finset.range (n + 1), 2⁻¹ ^ i := by
          rw [Finset.sum_range_succ, pow_succ]; ring
  refine (key n y).trans ?_
  have h1 : ∑ i ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ i ≤ 2 := by
    refine (ENNReal.sum_le_tsum _).trans (le_of_eq ?_)
    rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
  rw [mul_comm 2 b]
  gcongr

lemma cPow_compl {F g : Y → ℝ≥0∞} (hF : Measurable F) (hg : Measurable g) {t : ℝ} {c : ℝ≥0∞}
    (h : ∀ y, 1 ≤ g y + c * F y) (n : ℕ) (y : Y) : 1 ≤ cPow t g n y + c * cPow t F n y := by
  induction n generalizing y with
  | zero => exact h y
  | succ n ih =>
    change 1 ≤ circleAvg t (cPow t g n) y + c * circleAvg t (cPow t F n) y
    rw [← circleAvg_add_mul (measurable_cPow hF t n) (measurable_cPow hg t n), ← circleAvg_one t y]
    exact circleAvg_mono ih t y

/-- **an invariant measure with a height function is finite** -/
theorem finite_of_circleAvg (m : Measure Y) [SFinite m]
    (hm : ∀ h : SL(2, ℝ), Measure.map (fun y : Y => h • y) m = m) {F : Y → ℝ≥0∞}
    (hF : Measurable F) (hFt : ∀ y, F y ≠ ∞) {t : ℝ} {b : ℝ≥0∞} (hb : b ≠ ∞)
    (hc : ∀ y, circleAvg t F y ≤ 2⁻¹ * F y + b) (hK : ∀ ℓ : ℝ≥0∞, ℓ ≠ ∞ → m {y | F y ≤ ℓ} < ∞) :
    m univ < ∞ := by
  set B : ℝ≥0∞ := 1 + 2 * b with hB
  have hB1 : B ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top (by simp) hb⟩
  have hB0 : B ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
  set ℓ : ℝ≥0∞ := 4 * B with hℓ
  have hℓ1 : ℓ ≠ ∞ := ENNReal.mul_ne_top (by simp) hB1
  have hℓ0 : ℓ ≠ 0 := mul_ne_zero (by simp) hB0
  let K : Set Y := {y | F y ≤ ℓ}
  have hKm : MeasurableSet K := measurableSet_le hF measurable_const
  let g : Y → ℝ≥0∞ := K.indicator 1
  have hg : Measurable g := measurable_one.indicator hKm
  have h1 : ∀ y, 1 ≤ g y + ℓ⁻¹ * F y := fun y => by
    by_cases hy : y ∈ K
    · have : g y = 1 := indicator_of_mem hy _
      rw [this]; exact le_self_add
    · have h2 : ℓ ≤ F y := (not_le.1 hy).le
      calc 1 = ℓ⁻¹ * ℓ := (ENNReal.inv_mul_cancel hℓ0 hℓ1).symm
        _ ≤ ℓ⁻¹ * F y := by gcongr
        _ ≤ _ := le_add_self
  -- the lower limit
  have h2 : ∀ y, (2⁻¹ : ℝ≥0∞) ≤ liminf (fun n => cPow t g n y) atTop := by
    intro y
    refine le_liminf_of_le (by isBoundedDefault) ?_
    have h3 : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n * F y) atTop (𝓝 0) := by
      have h4 := ENNReal.Tendsto.mul_const (b := F y)
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := 2⁻¹) (by
          rw [ENNReal.inv_lt_one]; exact ENNReal.one_lt_two)) (Or.inr (hFt y))
      rwa [zero_mul] at h4
    filter_upwards [h3.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have h5 : cPow t F n y ≤ B := (cPow_le hF hc n y).trans (by rw [hB]; gcongr)
    have h6 : ℓ⁻¹ * cPow t F n y ≤ 4⁻¹ := by
      calc ℓ⁻¹ * cPow t F n y ≤ ℓ⁻¹ * B := by gcongr
        _ = 4⁻¹ := by
          rw [hℓ, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), mul_assoc,
            ENNReal.inv_mul_cancel hB0 hB1, mul_one]
    have h7 : 1 ≤ cPow t g n y + 4⁻¹ := (cPow_compl hF hg h1 n y).trans (by gcongr)
    by_contra hcon
    have h8 : cPow t g n y + 4⁻¹ < 2⁻¹ + 2⁻¹ := by
      refine ENNReal.add_lt_add_of_lt_of_le (by simp) (not_le.1 hcon) ?_
      exact ENNReal.inv_le_inv.2 (by norm_num)
    rw [ENNReal.inv_two_add_inv_two] at h8
    exact absurd h7 (not_le.2 h8)
  -- Fatou
  have h3 : 2⁻¹ * m univ ≤ m K := by
    calc 2⁻¹ * m univ = ∫⁻ _, 2⁻¹ ∂m := (lintegral_const _).symm
      _ ≤ ∫⁻ y, liminf (fun n => cPow t g n y) atTop ∂m := lintegral_mono h2
      _ ≤ liminf (fun n => ∫⁻ y, cPow t g n y ∂m) atTop :=
          lintegral_liminf_le fun n => measurable_cPow hg t n
      _ = m K := by
          simp only [lintegral_cPow m hm hg t]
          rw [liminf_const, lintegral_indicator_one hKm]
  by_contra hcon
  rw [not_lt, top_le_iff] at hcon
  rw [hcon, ENNReal.mul_top (by simp)] at h3
  exact absurd (hK ℓ hℓ1) (not_lt.2 h3)

end Abstract

/-! ### Period manifolds -/

section Period

variable {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace d) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- (X) **a height function on the surfaces of area one**: [EMM15, Proposition 2.13] for `M = ∅`,
as regularized in Lemma 2.1 of the paper -/
def HasHeight (d : ℕ) [ChartedSpace (PeriodSpace d) X] (A : X → ℝ)
    [hP : IsIntegralPeriodManifold d X A] : Prop :=
  let _ := unitAreaSpecialLinearAct A hP.area_sl2_invariant
  ∃ F : unitAreaLocus A → ℝ≥0∞, IsRegularHeight (∅ : Set (unitAreaLocus A)) F

/-- **finite volume from a height function** -/
theorem finiteVolume_of_height (hd : 1 ≤ d) [hP : IsIntegralPeriodManifold d X A]
    (h : HasHeight d A) : FiniteVolume d A := by
  have hQ : IsQuadraticConeScaling A := hP.isQuadraticConeScaling
  have hc1 : ContinuousSMul SL(2, ℝ) X := hP.continuousSMul_sl2
  have hc2 : ContinuousSMul {r : ℝ // 0 < r} X := hQ.continuousSMul
  let _ := unitAreaSpecialLinearAct A hP.area_sl2_invariant
  obtain ⟨F, hF⟩ := h
  obtain ⟨μ, hμ⟩ := exists_leb hP
  have hlf := hμ.locallyFinite
  refine ⟨μ, hμ, ?_⟩
  -- the shell
  let S : Set X := {x | 1 / 4 < A x ∧ A x ≤ 1}
  have hSm : MeasurableSet S := MeasurableSet.inter (s₁ := {x | 1 / 4 < A x}) (s₂ := {x | A x ≤ 1})
    (isOpen_lt continuous_const hQ.continuous_area).measurableSet
    (isClosed_le hQ.continuous_area continuous_const).measurableSet
  let nx : X → unitAreaLocus A := fun x => ((radialConeHomeomorph A).symm x).2
  have hnx : Continuous nx := continuous_snd.comp (radialConeHomeomorph A).symm.continuous
  have hnv : ∀ x, ((radialConeHomeomorph A).symm x).1 • (nx x : X) = x := fun x =>
    (radialConeHomeomorph A).apply_symm_apply x
  have hng : ∀ (g : SL(2, ℝ)) (x : X), nx (g • x) = g • nx x := fun g x => by
    have h1 : radialConeHomeomorph A (((radialConeHomeomorph A).symm x).1, g • nx x) = g • x := by
      change ((radialConeHomeomorph A).symm x).1 • (g • (nx x : X)) = g • x
      rw [← hP.smul_comm_posReal, hnv]
    have h2 := congrArg (radialConeHomeomorph A).symm h1
    rw [(radialConeHomeomorph A).symm_apply_apply] at h2
    exact (congrArg Prod.snd h2).symm
  obtain ⟨b, hb, hcon⟩ := hF.contraction
  obtain ⟨t₀, -, ht₀⟩ := hcon (1 / 2) (by norm_num) (by norm_num)
  have hinv : ∀ g : SL(2, ℝ), Measure.map (fun x : X => g • x) (μ.restrict S) = μ.restrict S := by
    intro g
    have hgm : Measurable fun x : X => g • x := (continuous_const_smul g).measurable
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply hgm hE, Measure.restrict_apply (hgm hE), Measure.restrict_apply hE]
    have h1 : (fun x : X => g • x) ⁻¹' E ∩ S = (fun x : X => g • x) ⁻¹' (E ∩ S) := by
      ext x
      simp only [S, mem_inter_iff, mem_preimage, mem_ofPred_eq, hP.area_sl2_invariant]
    rw [h1, ← Measure.map_apply hgm (hE.inter hSm), hμ.smul_sl hP]
  have hsf : SigmaFinite μ := inferInstance
  have hfin : (μ.restrict S) univ < ∞ := by
    refine finite_of_circleAvg (μ.restrict S) hinv (F := fun x => F (nx x)) (t := t₀ + 1) (b := b)
      (hF.lsc.measurable.comp hnx.measurable) (fun x h => ?_) hb (fun x => ?_) fun ℓ hℓ => ?_
    · exact (hF.eq_top_iff _).1 h
    · have h1 : circleAvg (t₀ + 1) (fun x => F (nx x)) x = circleAvg (t₀ + 1) F (nx x) := by
        simp only [circleAvg, hng]
      rw [h1]
      have h2 := ht₀ (nx x) (notMem_empty _) (t₀ + 1) (by linarith)
      rwa [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at h2
    · -- the sublevel sets lie in compact sets
      let I : Set {r : ℝ // 0 < r} := {r | 1 / 2 ≤ (r : ℝ) ∧ (r : ℝ) ≤ 1}
      have hI : IsCompact I := by
        rw [Subtype.isCompact_iff]
        have : Subtype.val '' I = Icc (1 / 2 : ℝ) 1 := by
          ext r
          constructor
          · rintro ⟨r, hr, rfl⟩; exact hr
          · intro hr; exact ⟨⟨r, by linarith [hr.1]⟩, hr, rfl⟩
        rw [this]; exact isCompact_Icc
      have hC := (hI.prod (hF.compact_sublevel ℓ hℓ).1).image (radialConeHomeomorph A).continuous
      refine lt_of_le_of_lt ?_ (hC.measure_lt_top (μ := μ))
      have hm : MeasurableSet {x : X | F (nx x) ≤ ℓ} :=
        measurableSet_le (hF.lsc.measurable.comp hnx.measurable) measurable_const
      rw [Measure.restrict_apply hm]
      refine measure_mono ?_
      rintro x ⟨h1, h2, h3⟩
      have hA := hQ.area_pos x
      have h4 : ((((radialConeHomeomorph A).symm x).1 : {r : ℝ // 0 < r}) : ℝ) = √(A x) := rfl
      refine ⟨(((radialConeHomeomorph A).symm x).1, nx x), ⟨⟨?_, ?_⟩, h1⟩, hnv x⟩
      · change 1 / 2 ≤ ((((radialConeHomeomorph A).symm x).1 : {r : ℝ // 0 < r}) : ℝ)
        rw [h4]
        exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
      · change ((((radialConeHomeomorph A).symm x).1 : {r : ℝ // 0 < r}) : ℝ) ≤ 1
        rw [h4]
        exact Real.sqrt_le_one.2 h3
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter] at hfin
  -- the dyadic decomposition
  let r : ℕ → {r : ℝ // 0 < r} := fun n => ⟨(1 / 2) ^ n, by positivity⟩
  have hcov : {x : X | A x ≤ 1} ⊆ ⋃ n, r n • S := by
    intro x hx
    have hA := hQ.area_pos x
    obtain ⟨n, h1, h2⟩ := exists_nat_pow_near_of_lt_one hA hx (y := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)
    refine mem_iUnion.2 ⟨n, mem_smul_set_iff_inv_smul_mem.2 ?_⟩
    have h3 : A ((r n)⁻¹ • x) = 4 ^ n * A x := by
      rw [hQ.area_smul]
      change (((1 / 2 : ℝ) ^ n)⁻¹) ^ 2 * A x = _
      congr 1
      rw [← inv_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
    have h4 : (4 : ℝ) ^ n * (1 / 4) ^ n = 1 := by rw [← mul_pow]; norm_num
    have h5 : (0 : ℝ) < 4 ^ n := by positivity
    refine ⟨?_, ?_⟩
    · rw [h3]
      calc (1 / 4 : ℝ) = 4 ^ n * (1 / 4) ^ (n + 1) := by rw [pow_succ, ← mul_assoc, h4, one_mul]
        _ < 4 ^ n * A x := mul_lt_mul_of_pos_left h1 h5
    · rw [h3]
      calc (4 : ℝ) ^ n * A x ≤ 4 ^ n * (1 / 4) ^ n := mul_le_mul_of_nonneg_left h2 h5.le
        _ = 1 := h4
  have h1 : ∀ n, μ (r n • S) ≤ 2⁻¹ ^ n * μ S := fun n => by
    rw [hμ.smul_pos hP (r n) hSm]
    gcongr
    have h2 : (((1 / 2 : ℝ) ^ n)) ^ (2 * d) ≤ (1 / 2) ^ n :=
      pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by omega)
    refine (ENNReal.ofReal_le_ofReal h2).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos two_pos,
      ENNReal.ofReal_ofNat]
  calc μ {x | A x ≤ 1} ≤ μ (⋃ n, r n • S) := measure_mono hcov
    _ ≤ ∑' n, μ (r n • S) := measure_iUnion_le _
    _ ≤ ∑' n : ℕ, 2⁻¹ ^ n * μ S := ENNReal.tsum_le_tsum h1
    _ = 2 * μ S := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
    _ < ∞ := ENNReal.mul_lt_top (by simp) hfin

end Period

end Sat20
end RationalBilliards
