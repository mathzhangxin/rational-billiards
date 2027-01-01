/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.ClosedSubgroup
import RationalBilliards.Sec07_Leaves.Trichotomy
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Topology.UrysohnsLemma
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# Local symmetries of the enlarged conditional measure (Lemma 7.17) and Lemma 7.13

Lemma 7.17: for almost every centre, every element near the identity of the group
`{(h, t, z) ↦ (h + r, a t + b, e^{-r} z + w) : a ≠ 0}` that preserves the ray of the measure `Θ` of
(7.7) fixes the origin. Here is its abstract part: the ray stabilizer is closed
(`preservesRay_gAct_of_tendsto`), and a field of its Lie algebra with `r = 1`
(`false_of_field_one_nonneg`, `false_of_field_one_neg`) or `r = 0` leads to a contradiction. Also
Lemma 7.13.
-/

open MeasureTheory Measure Set Filter Topology
open scoped ENNReal NNReal CompactlySupported

namespace RationalBilliards

/-! ### The function `f_p(L) = ∫_0^L e^{pv} dv` -/

/-- The function `f_p(L) = ∫_0^L e^{pv} dv` of the proof of Lemma 7.17. -/
noncomputable def fInt (p L : ℝ) : ℝ := ∫ v in (0 : ℝ)..L, Real.exp (p * v)

theorem hasDerivAt_fInt (p L : ℝ) : HasDerivAt (fInt p) (Real.exp (p * L)) L := by
  have hc : Continuous fun v : ℝ => Real.exp (p * v) := by fun_prop
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

@[simp] theorem fInt_zero_right (p : ℝ) : fInt p 0 = 0 := by simp [fInt]

@[simp] theorem fInt_zero_left (L : ℝ) : fInt 0 L = L := by simp [fInt]

/-- `p f_p(L) + 1 = e^{pL}`. -/
theorem mul_fInt_add_one (p L : ℝ) : p * fInt p L + 1 = Real.exp (p * L) := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x => p * fInt p x + 1 - Real.exp (p * x)) 0 x := by
    intro x
    have h := (((hasDerivAt_fInt p x).const_mul p).add_const 1).sub
      (((hasDerivAt_id x).const_mul p).exp)
    have h' : HasDerivAt (fun x => p * fInt p x + 1 - Real.exp (p * x))
        (p * Real.exp (p * x) - Real.exp (p * x) * (p * 1)) x := h
    convert h' using 1
    ring
  have h2 := is_const_of_deriv_eq_zero (fun x => (h1 x).differentiableAt)
    (fun x => (h1 x).deriv) L 0
  simp only [fInt_zero_right, mul_zero, zero_add, Real.exp_zero, sub_self] at h2
  linarith

theorem fInt_of_ne {p : ℝ} (hp : p ≠ 0) (L : ℝ) : fInt p L = (Real.exp (p * L) - 1) / p := by
  rw [← mul_fInt_add_one p L]
  field_simp
  ring

/-- `|f_p(L)| ≤ |L|` for `p ≥ 0` and `L ≤ 0`. -/
theorem abs_fInt_le_abs {p L : ℝ} (hp : 0 ≤ p) (hL : L ≤ 0) : |fInt p L| ≤ |L| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := L) (C := 1)
    (f := fun v : ℝ => Real.exp (p * v)) (fun x hx => by
      rw [uIoc_of_ge hL] at hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos hp hx.2)
  rw [Real.norm_eq_abs, one_mul, sub_zero] at h
  exact h

/-- `|f_1(L)| ≤ 1` for `L ≤ 0`. -/
theorem abs_fInt_one_le {L : ℝ} (hL : L ≤ 0) : |fInt 1 L| ≤ 1 := by
  rw [fInt_of_ne one_ne_zero, div_one, one_mul, abs_le]
  have h1 := Real.exp_pos L
  have h2 : Real.exp L ≤ 1 := Real.exp_le_one_iff.2 hL
  constructor <;> linarith

/-- `|f_{-1}(L)| ≤ e^{-L}` for `L ≤ 0`. -/
theorem abs_fInt_neg_one_le {L : ℝ} (hL : L ≤ 0) : |fInt (-1) L| ≤ Real.exp (-L) := by
  rw [fInt_of_ne (by norm_num : (-1 : ℝ) ≠ 0), neg_one_mul, div_neg, div_one, abs_neg, abs_le]
  have h2 : 1 ≤ Real.exp (-L) := Real.one_le_exp (by linarith)
  constructor <;> linarith

/-- `0 ≤ f_p(L) ≤ 1 / |p|` for `p < 0` and `L ≥ 0`. -/
theorem abs_fInt_le_inv {p L : ℝ} (hp : p < 0) (hL : 0 ≤ L) : |fInt p L| ≤ 1 / |p| := by
  rw [fInt_of_ne hp.ne, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg p)
  have h1 := Real.exp_pos (p * L)
  have h2 : Real.exp (p * L) ≤ 1 := Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hp.le hL)
  rw [abs_le]
  constructor <;> linarith

/-! ### The group `𝒢` and its linear representation -/

section Group

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- The element `(h, t, z) ↦ (h + r, a t + b, e^{-r} z + w)` of the group `𝒢` of Lemma 7.17, with
parameters `p = (r, a, b, w)`; it belongs to `𝒢` when `a ≠ 0`. -/
noncomputable def gAct (p : ℝ × ℝ × ℝ × Q) (x : ℝ × ℝ × Q) : ℝ × ℝ × Q :=
  (x.1 + p.1, p.2.1 * x.2.1 + p.2.2.1, Real.exp (-p.1) • x.2.2 + p.2.2.2)

/-- The parameters of the identity of `𝒢`. -/
def gOne : ℝ × ℝ × ℝ × Q := (0, 1, 0, 0)

/-- The parameters of the composition of two elements of `𝒢`. -/
noncomputable def gMul (p q : ℝ × ℝ × ℝ × Q) : ℝ × ℝ × ℝ × Q :=
  (p.1 + q.1, p.2.1 * q.2.1, p.2.1 * q.2.2.1 + p.2.2.1, Real.exp (-p.1) • q.2.2.2 + p.2.2.2)

/-- The parameters of the inverse of an element of `𝒢`. -/
noncomputable def gInv (p : ℝ × ℝ × ℝ × Q) : ℝ × ℝ × ℝ × Q :=
  (-p.1, p.2.1⁻¹, -(p.2.1⁻¹ * p.2.2.1), -(Real.exp p.1 • p.2.2.2))

@[simp] theorem gAct_gOne (x : ℝ × ℝ × Q) : gAct (gOne : ℝ × ℝ × ℝ × Q) x = x := by
  simp [gAct, gOne]

theorem gAct_gMul (p q : ℝ × ℝ × ℝ × Q) (x : ℝ × ℝ × Q) :
    gAct (gMul p q) x = gAct p (gAct q x) := by
  simp only [gAct, gMul, neg_add, Real.exp_add, smul_add, smul_smul, Prod.mk.injEq]
  refine ⟨by ring, by ring, ?_⟩
  rw [mul_comm (Real.exp (-p.1)), add_assoc]

theorem gAct_gInv {p : ℝ × ℝ × ℝ × Q} (ha : p.2.1 ≠ 0) (x : ℝ × ℝ × Q) :
    gAct (gInv p) (gAct p x) = x := by
  obtain ⟨h, t, z⟩ := x
  simp only [gAct, gInv, neg_neg, smul_add, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul, Prod.mk.injEq]
  refine ⟨by ring, by field_simp; ring, by abel⟩

theorem gAct_gAct_gInv {p : ℝ × ℝ × ℝ × Q} (ha : p.2.1 ≠ 0) (x : ℝ × ℝ × Q) :
    gAct p (gAct (gInv p) x) = x := by
  obtain ⟨h, t, z⟩ := x
  simp only [gAct, gInv, neg_neg, smul_add, smul_smul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_smul, smul_neg, Prod.mk.injEq]
  refine ⟨by ring, by field_simp; ring, by abel⟩

theorem continuous_gAct_uncurry :
    Continuous fun y : (ℝ × ℝ × ℝ × Q) × (ℝ × ℝ × Q) => gAct y.1 y.2 := by
  unfold gAct
  fun_prop

theorem continuous_gAct (p : ℝ × ℝ × ℝ × Q) : Continuous (gAct p) := by
  unfold gAct
  fun_prop

theorem continuousAt_gInv {p : ℝ × ℝ × ℝ × Q} (ha : p.2.1 ≠ 0) :
    ContinuousAt (gInv : ℝ × ℝ × ℝ × Q → ℝ × ℝ × ℝ × Q) p := by
  unfold gInv
  have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ × Q => p.2.1⁻¹) p :=
    (continuous_fst.comp continuous_snd).continuousAt.inv₀ ha
  refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.prodMk h1 (ContinuousAt.prodMk ?_ ?_))
  · exact (h1.mul (by fun_prop)).neg
  · fun_prop

/-- The homogeneous coordinates `(h, t, z, s)`: coordinate `h`. -/
private noncomputable def hL : (ℝ × ℝ × Q × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × Q × ℝ)

/-- coordinate `t` -/
private noncomputable def tL : (ℝ × ℝ × Q × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Q × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Q × ℝ))

/-- coordinate `z` -/
private noncomputable def zL : (ℝ × ℝ × Q × ℝ) →L[ℝ] Q :=
  (ContinuousLinearMap.fst ℝ Q ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Q × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Q × ℝ)))

/-- the homogeneous coordinate `s` -/
private noncomputable def sL : (ℝ × ℝ × Q × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ Q ℝ).comp
    ((ContinuousLinearMap.snd ℝ ℝ (Q × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Q × ℝ)))

/-- The linear map (matrix) of the affine map `gAct p` in homogeneous coordinates
`(h, t, z, s)`:
`(h, t, z, s) ↦ (h + r s, a t + b s, e^{-r} z + s w, s)`. -/
noncomputable def gLin (p : ℝ × ℝ × ℝ × Q) : (ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ) :=
  (hL + p.1 • sL).prod ((p.2.1 • tL + p.2.2.1 • sL).prod
    ((Real.exp (-p.1) • zL + sL.smulRight p.2.2.2).prod sL))

theorem gLin_apply (p : ℝ × ℝ × ℝ × Q) (v : ℝ × ℝ × Q × ℝ) :
    gLin p v = (v.1 + p.1 * v.2.2.2, p.2.1 * v.2.1 + p.2.2.1 * v.2.2.2,
      Real.exp (-p.1) • v.2.2.1 + v.2.2.2 • p.2.2.2, v.2.2.2) := rfl

theorem gLin_gOne : gLin (gOne : ℝ × ℝ × ℝ × Q) = 1 := by
  ext v <;> simp [gLin_apply, gOne]

theorem gLin_gMul (p q : ℝ × ℝ × ℝ × Q) : gLin (gMul p q) = gLin p * gLin q := by
  refine ContinuousLinearMap.ext fun v => ?_
  change gLin (gMul p q) v = gLin p (gLin q v)
  simp only [gLin_apply, gMul, neg_add, Real.exp_add, smul_add, smul_smul, Prod.mk.injEq,
    and_true]
  refine ⟨by ring, by ring, ?_⟩
  rw [mul_comm (Real.exp (-p.1)), add_assoc, mul_comm v.2.2.2]

theorem gLin_gInv_mul {p : ℝ × ℝ × ℝ × Q} (ha : p.2.1 ≠ 0) : gLin (gInv p) * gLin p = 1 := by
  rw [← gLin_gMul, ← gLin_gOne]
  congr 1
  simp only [gMul, gInv, gOne, neg_neg, Prod.mk.injEq]
  refine ⟨by ring, by field_simp, by ring, by abel⟩

/-- The parameters of an element of `𝒢` are read off continuously from its matrix. -/
noncomputable def gParam (M : (ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ)) : ℝ × ℝ × ℝ × Q :=
  ((M (0, 0, 0, 1)).1, (M (0, 1, 0, 0)).2.1, (M (0, 0, 0, 1)).2.1, (M (0, 0, 0, 1)).2.2.1)

@[simp] theorem gParam_gLin (p : ℝ × ℝ × ℝ × Q) : gParam (gLin p) = p := by
  simp [gParam, gLin_apply]

theorem gLin_injective : Function.Injective (gLin : ℝ × ℝ × ℝ × Q → _) := fun p q h => by
  rw [← gParam_gLin p, h, gParam_gLin]

theorem continuous_gParam :
    Continuous (gParam : ((ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ)) → ℝ × ℝ × ℝ × Q) := by
  unfold gParam
  fun_prop

theorem continuous_gLin [FiniteDimensional ℝ Q] :
    Continuous (gLin : ℝ × ℝ × ℝ × Q → _) := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [gLin_apply]
  fun_prop

/-! ### Vector fields and their flows -/

/-- The matrix, in homogeneous coordinates, of the vector field `(r, α t + B, -r z + D)` with
coefficients `F = (r, α, B, D)`. -/
noncomputable def fieldLin (F : ℝ × ℝ × ℝ × Q) : (ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ) :=
  (F.1 • sL).prod ((F.2.1 • tL + F.2.2.1 • sL).prod
    (((-F.1) • zL + sL.smulRight F.2.2.2).prod 0))

theorem fieldLin_apply (F : ℝ × ℝ × ℝ × Q) (v : ℝ × ℝ × Q × ℝ) :
    fieldLin F v = (F.1 * v.2.2.2, F.2.1 * v.2.1 + F.2.2.1 * v.2.2.2,
      (-F.1) • v.2.2.1 + v.2.2.2 • F.2.2.2, 0) := rfl

/-- The parameters of the time-`L` map `g_L` of the flow of the vector field
`F = (r, α, B, D)`:
`g_L (h, t, z) = (h + r L, e^{α L} t + f_α(L) B, e^{-r L} z + f_{-r}(L) D)`. -/
noncomputable def fieldFlow (F : ℝ × ℝ × ℝ × Q) (L : ℝ) : ℝ × ℝ × ℝ × Q :=
  (F.1 * L, Real.exp (F.2.1 * L), fInt F.2.1 L * F.2.2.1, fInt (-F.1) L • F.2.2.2)

/-- The explicit formula of the paper for the flow `g_L` of the field `(r, α t + B, -r z + D)`. -/
theorem gAct_fieldFlow (F : ℝ × ℝ × ℝ × Q) (L : ℝ) (x : ℝ × ℝ × Q) :
    gAct (fieldFlow F L) x = (x.1 + F.1 * L, Real.exp (F.2.1 * L) * x.2.1 + fInt F.2.1 L * F.2.2.1,
      Real.exp (-(F.1 * L)) • x.2.2 + fInt (-F.1) L • F.2.2.2) := rfl

theorem fieldFlow_zero (F : ℝ × ℝ × ℝ × Q) : fieldFlow F 0 = gOne := by
  simp [fieldFlow, gOne]

theorem fieldFlow_snd_fst_ne_zero (F : ℝ × ℝ × ℝ × Q) (L : ℝ) : (fieldFlow F L).2.1 ≠ 0 :=
  (Real.exp_pos _).ne'

private theorem hasDerivAt_gLin_fieldFlow (F : ℝ × ℝ × ℝ × Q) (v : ℝ × ℝ × Q × ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ => gLin (fieldFlow F u) v) (fieldLin F (gLin (fieldFlow F t) v)) t := by
  obtain ⟨r, α, B, D⟩ := F
  obtain ⟨h, τ, z, s⟩ := v
  have e1 := mul_fInt_add_one α t
  have e2 := mul_fInt_add_one (-r) t
  have c1 : HasDerivAt (fun u : ℝ => h + r * u * s) (r * s) t := by
    have h1 := (((hasDerivAt_id t).const_mul r).mul_const s).const_add h
    simpa using h1
  have c2 : HasDerivAt (fun u : ℝ => Real.exp (α * u) * τ + fInt α u * B * s)
      (α * (Real.exp (α * t) * τ + fInt α t * B * s) + B * s) t := by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (α * u)) (Real.exp (α * t) * α) t := by
      simpa using ((hasDerivAt_id t).const_mul α).exp
    have h2 := (h1.mul_const τ).add (((hasDerivAt_fInt α t).mul_const B).mul_const s)
    convert h2 using 1
    rw [← e1]
    ring
  have c3 : HasDerivAt (fun u : ℝ => Real.exp (-(r * u)) • z + s • (fInt (-r) u • D))
      ((-r) • (Real.exp (-(r * t)) • z + s • (fInt (-r) t • D)) + s • D) t := by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-(r * u))) (Real.exp (-(r * t)) * (-r)) t := by
      simpa using (((hasDerivAt_id t).const_mul r).neg).exp
    have h2 := (h1.smul_const z).add (((hasDerivAt_fInt (-r) t).smul_const D).const_smul s)
    convert h2 using 1
    have e3 : Real.exp (-r * t) = Real.exp (-(r * t)) := by rw [neg_mul]
    rw [e3] at e2 ⊢
    rw [← e2]
    module
  exact c1.prodMk (c2.prodMk (c3.prodMk (hasDerivAt_const t s)))

/-- **The flow of a field.**  The exponential of `L` times the matrix of the vector field
`(r, α t + B, -r z + D)` is the matrix of the map `g_L` given by the explicit formula of the
paper. -/
theorem exp_smul_fieldLin [CompleteSpace Q] (F : ℝ × ℝ × ℝ × Q) (L : ℝ) :
    NormedSpace.exp (L • fieldLin F) = gLin (fieldFlow F L) := by
  let +nondep : NormedAlgebra ℚ ((ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ)) :=
    .restrictScalars ℚ ℝ _
  obtain ⟨X, hX⟩ : ∃ X, X = fieldLin F := ⟨_, rfl⟩
  rw [← hX]
  refine ContinuousLinearMap.ext fun v => ?_
  have key : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => NormedSpace.exp (u • (-X)) (gLin (fieldFlow F u) v)) 0 t := by
    intro t
    have h1 := hasDerivAt_exp_smul_const (-X) t
    have h2 := hasDerivAt_gLin_fieldFlow F v t
    have h3 := h1.clm_apply h2
    convert h3 using 1
    rw [← hX]
    simp
  have hconst := is_const_of_deriv_eq_zero (fun t => (key t).differentiableAt)
    (fun t => (key t).deriv) L 0
  have h0 : gLin (fieldFlow F 0) v = v := by rw [fieldFlow_zero, gLin_gOne]; rfl
  simp only [zero_smul, NormedSpace.exp_zero, h0] at hconst
  have h4 : NormedSpace.exp (L • X) * NormedSpace.exp (L • (-X)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute ((Commute.refl X).neg_right.smul_left L |>.smul_right L),
      smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  calc NormedSpace.exp (L • X) v
      = (NormedSpace.exp (L • X) * NormedSpace.exp (L • (-X))) (gLin (fieldFlow F L) v) := by
        change _ = NormedSpace.exp (L • X) (NormedSpace.exp (L • (-X)) (gLin (fieldFlow F L) v))
        rw [hconst]
        rfl
    _ = gLin (fieldFlow F L) v := by rw [h4]; rfl

end Group

/-! ### The ray stabilizer is a closed group -/

/-- The map `g` sends the measure `Θ` to a positive finite multiple of itself: "`g` preserves the
ray of `Θ`". -/
def PreservesRay {X : Type*} [MeasurableSpace X] (Θ : Measure X) (g : X → X) : Prop :=
  ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ Θ.map g = c • Θ

theorem preservesRay_id {X : Type*} [MeasurableSpace X] (Θ : Measure X) :
    PreservesRay Θ (fun x => x) :=
  ⟨1, one_ne_zero, ENNReal.one_ne_top, by rw [one_smul]; exact Measure.map_id⟩

theorem PreservesRay.comp {X : Type*} [MeasurableSpace X] {Θ : Measure X} {g g' : X → X}
    (hg : PreservesRay Θ g) (hg' : PreservesRay Θ g') (hm : Measurable g) (hm' : Measurable g') :
    PreservesRay Θ (fun x => g (g' x)) := by
  obtain ⟨c, hc0, hct, hc⟩ := hg
  obtain ⟨c', hc0', hct', hc'⟩ := hg'
  refine ⟨c' * c, mul_ne_zero hc0' hc0, ENNReal.mul_ne_top hct' hct, ?_⟩
  have h1 : (fun x => g (g' x)) = g ∘ g' := rfl
  rw [h1, ← Measure.map_map hm hm', hc', Measure.map_smul _ hm.aemeasurable, hc, smul_smul]

theorem PreservesRay.of_leftInverse {X : Type*} [MeasurableSpace X] {Θ : Measure X}
    {g g' : X → X} (hg : PreservesRay Θ g) (hm : Measurable g) (hm' : Measurable g')
    (hinv : ∀ x, g' (g x) = x) : PreservesRay Θ g' := by
  obtain ⟨c, hc0, hct, hc⟩ := hg
  refine ⟨c⁻¹, ENNReal.inv_ne_zero.2 hct, ENNReal.inv_ne_top.2 hc0, ?_⟩
  have h1 : (Θ.map g).map g' = Θ := by
    rw [Measure.map_map hm' hm]
    have h2 : g' ∘ g = id := funext hinv
    rw [h2, Measure.map_id]
  rw [hc, Measure.map_smul _ hm'.aemeasurable] at h1
  calc Θ.map g' = c⁻¹ • (c • Θ.map g') := by
        rw [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
    _ = c⁻¹ • Θ := by rw [h1]

section Ray

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

/-- An element of `𝒢` as a homeomorphism. -/
noncomputable def gHomeo (p : ℝ × ℝ × ℝ × Q) (ha : p.2.1 ≠ 0) : (ℝ × ℝ × Q) ≃ₜ (ℝ × ℝ × Q) where
  toFun := gAct p
  invFun := gAct (gInv p)
  left_inv := gAct_gInv ha
  right_inv := gAct_gAct_gInv ha
  continuous_toFun := continuous_gAct p
  continuous_invFun := continuous_gAct _

theorem measurable_gAct (p : ℝ × ℝ × ℝ × Q) : Measurable (gAct p) :=
  (continuous_gAct p).measurable

private theorem integral_map_gAct (Θ : Measure (ℝ × ℝ × Q)) (p : ℝ × ℝ × ℝ × Q)
    {h : ℝ × ℝ × Q → ℝ} (hc : Continuous h) :
    ∫ x, h x ∂(Θ.map (gAct p)) = ∫ x, h (gAct p x) ∂Θ :=
  integral_map (measurable_gAct p).aemeasurable hc.aestronglyMeasurable

/-- **The ray stabilizer is closed** ("The ray stabilizer is a closed subgroup, by testing on
compactly supported functions"): if `p k → p₀` in `𝒢` and every `p k` preserves the ray of the
nonzero measure `Θ`, finite on compact sets, then so does `p₀`. -/
theorem preservesRay_gAct_of_tendsto (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ]
    (hΘ : Θ ≠ 0) {p : ℕ → ℝ × ℝ × ℝ × Q} {p₀ : ℝ × ℝ × ℝ × Q} (hp : Tendsto p atTop (𝓝 p₀))
    (ha₀ : p₀.2.1 ≠ 0) (ha : ∀ k, (p k).2.1 ≠ 0) (hray : ∀ k, PreservesRay Θ (gAct (p k))) :
    PreservesRay Θ (gAct p₀) := by
  -- integrals of compactly supported functions converge
  have hlim : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Tendsto (fun k => ∫ x, f (gAct (p k) x) ∂Θ) atTop
      (𝓝 (∫ x, f (gAct p₀ x) ∂Θ)) := by
    intro f
    have hinv : Tendsto (fun k => gInv (p k)) atTop (𝓝 (gInv p₀)) :=
      (continuousAt_gInv ha₀).tendsto.comp hp
    have hS : IsCompact (insert (gInv p₀) (range fun k => gInv (p k))) :=
      hinv.isCompact_insert_range
    obtain ⟨K, hK⟩ : ∃ K : Set (ℝ × ℝ × Q),
        K = (fun y : (ℝ × ℝ × ℝ × Q) × (ℝ × ℝ × Q) => gAct y.1 y.2) ''
          ((insert (gInv p₀) (range fun k => gInv (p k))) ×ˢ tsupport f) := ⟨_, rfl⟩
    have hKc : IsCompact K := by
      rw [hK]
      exact (hS.prod f.hasCompactSupport).image continuous_gAct_uncurry
    obtain ⟨C, hC⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
    refine tendsto_integral_of_dominated_convergence (K.indicator fun _ => C) ?_ ?_ ?_ ?_
    · intro k
      exact (f.continuous.comp (continuous_gAct _)).aestronglyMeasurable
    · exact (integrableOn_const hKc.measure_lt_top.ne).integrable_indicator hKc.measurableSet
    · intro k
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx]
        exact hC _
      · rw [indicator_of_notMem hx]
        have h0 : f (gAct (p k) x) = 0 := by
          by_contra hne
          apply hx
          rw [hK]
          exact ⟨(gInv (p k), gAct (p k) x),
            ⟨Or.inr ⟨k, rfl⟩, subset_tsupport _ hne⟩, gAct_gInv (ha k) x⟩
        simp [h0]
    · refine ae_of_all _ fun x => ?_
      have h1 : Continuous fun q : ℝ × ℝ × ℝ × Q => gAct q x :=
        continuous_gAct_uncurry.comp (continuous_id.prodMk continuous_const)
      exact (f.continuous.tendsto _).comp ((h1.tendsto p₀).comp hp)
  obtain ⟨h, hh⟩ : ∃ h : C_c(ℝ × ℝ × Q, ℝ), ∫ x, h x ∂Θ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hΘ (Measure.ext_of_integral_eq_on_compactlySupported fun f => by simp [hcon f])
  choose c _ _ hc using hray
  have hS : ∀ k, ∀ g : C_c(ℝ × ℝ × Q, ℝ),
      ∫ x, g (gAct (p k) x) ∂Θ = (c k).toReal * ∫ x, g x ∂Θ := by
    intro k g
    rw [← integral_map_gAct Θ (p k) (h := ⇑g) (map_continuous g), hc k,
      integral_smul_measure, smul_eq_mul]
  have h1 : ∀ g : C_c(ℝ × ℝ × Q, ℝ), (∫ x, g (gAct p₀ x) ∂Θ) * ∫ x, h x ∂Θ
      = (∫ x, h (gAct p₀ x) ∂Θ) * ∫ x, g x ∂Θ := by
    intro g
    have e : (fun k => (∫ x, g (gAct (p k) x) ∂Θ) * ∫ x, h x ∂Θ)
        = fun k => (∫ x, h (gAct (p k) x) ∂Θ) * ∫ x, g x ∂Θ := by
      funext k
      rw [hS k g, hS k h]
      ring
    have t1 := (hlim g).mul_const (∫ x, h x ∂Θ)
    rw [e] at t1
    exact tendsto_nhds_unique t1 ((hlim h).mul_const _)
  have h2 : 0 ≤ (∫ x, h (gAct p₀ x) ∂Θ) / ∫ x, h x ∂Θ := by
    refine ge_of_tendsto' ((hlim h).div_const _) fun k => ?_
    rw [hS k h, mul_div_assoc, div_self hh, mul_one]
    exact ENNReal.toReal_nonneg
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = (∫ x, h (gAct p₀ x) ∂Θ) / ∫ x, h x ∂Θ := ⟨_, rfl⟩
  rw [← hc₀] at h2
  have hreg : Regular (Θ.map (gAct p₀)) := Regular.map (gHomeo p₀ ha₀)
  have heq : Θ.map (gAct p₀) = c₀.toNNReal • Θ := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun g => ?_
    rw [integral_map_gAct Θ p₀ (h := ⇑g) (map_continuous g),
      integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ h2, smul_eq_mul, hc₀,
      div_mul_eq_mul_div, ← h1 g, mul_div_assoc, div_self hh, mul_one]
  refine ⟨(c₀.toNNReal : ℝ≥0∞), ?_, ENNReal.coe_ne_top, heq⟩
  intro h0
  have h0' : c₀.toNNReal = 0 := by exact_mod_cast h0
  rw [h0', zero_smul, Measure.map_eq_zero_iff (measurable_gAct _).aemeasurable] at heq
  exact hΘ heq

/-- The ray stabilizer of `Θ` in `𝒢`, as a set of matrices (linear maps in homogeneous
coordinates). -/
def rayGroup (Θ : Measure (ℝ × ℝ × Q)) : Set ((ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ)) :=
  {M | ∃ p : ℝ × ℝ × ℝ × Q, p.2.1 ≠ 0 ∧ PreservesRay Θ (gAct p) ∧ gLin p = M}

/-- The Lie algebra of the ray stabilizer of `Θ`, in coordinates: the vector fields
`F = (r, α, B, D)`, that is `(r, α t + B, -r z + D)`, all of whose flow maps `g_L` preserve the
ray of `Θ`. -/
def rayAlgebra (Θ : Measure (ℝ × ℝ × Q)) : Set (ℝ × ℝ × ℝ × Q) :=
  {F | ∀ L : ℝ, PreservesRay Θ (gAct (fieldFlow F L))}

/-- **The ray stabilizer is a closed subgroup** of `𝒢`, hence of the group of invertible
matrices. -/
theorem isClosedGroup_rayGroup (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ]
    (hΘ : Θ ≠ 0) : ClosedSubgroup.IsClosedGroup (rayGroup Θ) where
  one_mem := by
    have e : gAct (gOne : ℝ × ℝ × ℝ × Q) = fun x => x := funext gAct_gOne
    exact ⟨gOne, one_ne_zero, by rw [e]; exact preservesRay_id Θ, gLin_gOne⟩
  mul_mem := by
    rintro _ ⟨p, hpa, hp, rfl⟩ _ ⟨q, hqa, hq, rfl⟩
    refine ⟨gMul p q, mul_ne_zero hpa hqa, ?_, gLin_gMul p q⟩
    have h := hp.comp hq (measurable_gAct p) (measurable_gAct q)
    have e : gAct (gMul p q) = fun x => gAct p (gAct q x) := funext fun x => gAct_gMul p q x
    rw [e]
    exact h
  inv_mem := by
    rintro _ ⟨p, hpa, hp, rfl⟩
    exact ⟨gLin (gInv p), ⟨gInv p, inv_ne_zero hpa,
      hp.of_leftInverse (measurable_gAct p) (measurable_gAct _) (gAct_gInv hpa), rfl⟩,
      gLin_gInv_mul hpa⟩
  closed := by
    intro g hg hu
    obtain ⟨M, hM, hMg⟩ := mem_closure_iff_seq_limit.1 hg
    choose p hpa hp hpM using hM
    have hlim : Tendsto p atTop (𝓝 (gParam g)) := by
      have h1 := (continuous_gParam.tendsto g).comp hMg
      have e : (gParam ∘ M) = p := funext fun k => by
        rw [Function.comp_apply, ← hpM k, gParam_gLin]
      rwa [e] at h1
    have hg' : gLin (gParam g) = g := by
      have h1 := (continuous_gLin.tendsto (gParam g)).comp hlim
      have e : (gLin ∘ p) = M := funext fun k => hpM k
      rw [e] at h1
      exact tendsto_nhds_unique h1 hMg
    have ha₀ : (gParam g).2.1 ≠ 0 := by
      intro h0
      obtain ⟨u, hu'⟩ := hu
      have h1 : g (0, 1, 0, 0) = 0 := by
        rw [← hg', gLin_apply, h0]
        simp
      have h2 : (↑u⁻¹ * (u : (ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ))) (0, 1, 0, 0)
          = (0, 1, 0, 0) := by
        rw [Units.inv_mul]
        rfl
      rw [hu'] at h2
      change (↑u⁻¹ : (ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ)) (g (0, 1, 0, 0)) = _ at h2
      rw [h1, map_zero] at h2
      have h3 := congrArg (fun v : ℝ × ℝ × Q × ℝ => v.2.1) h2
      simp at h3
    exact ⟨gParam g, ha₀, preservesRay_gAct_of_tendsto Θ hΘ hlim ha₀ hpa hp, hg'⟩

omit [BorelSpace Q] in
/-- **The Lie algebra of the ray stabilizer consists of vector fields.**  If all the
exponentials `exp (t X)` of a matrix `X` lie in the ray stabilizer, then `X` is the matrix of a
vector field `(r, α t + B, -r z + D)` all of whose flow maps preserve the ray. -/
theorem exists_field_of_mem_lieAux (Θ : Measure (ℝ × ℝ × Q))
    {X : (ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ)} (hX : X ∈ ClosedSubgroup.lieAux (rayGroup Θ)) :
    ∃ F ∈ rayAlgebra Θ, X = fieldLin F := by
  have hQ : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  let +nondep : NormedAlgebra ℚ ((ℝ × ℝ × Q × ℝ) →L[ℝ] (ℝ × ℝ × Q × ℝ)) :=
    .restrictScalars ℚ ℝ _
  -- `exp (t X)` is the matrix of its own parameters
  have hfix : ∀ t : ℝ, gLin (gParam (NormedSpace.exp (t • X))) = NormedSpace.exp (t • X) := by
    intro t
    obtain ⟨p, -, -, hp⟩ := hX t
    rw [← hp, gParam_gLin]
  have hEv : ∀ v, HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X) v) (X v) 0 := by
    intro v
    have h1 := hasDerivAt_exp_smul_const X (0 : ℝ)
    have h2 := h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simpa using h2
  have key : ∀ v, X v = fieldLin (gParam X) v := by
    intro v
    obtain ⟨h, τ, z, s⟩ := v
    have hr := (hL (Q := Q)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hEv (0, 0, 0, 1))
    have ha := (tL (Q := Q)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hEv (0, 1, 0, 0))
    have hb := (tL (Q := Q)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hEv (0, 0, 0, 1))
    have hw := (zL (Q := Q)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hEv (0, 0, 0, 1))
    have c1 := ((hr.mul_const s).const_add h)
    have c2 := (ha.mul_const τ).add (hb.mul_const s)
    have c3 := ((hr.neg.exp).smul_const z).add (hw.const_smul s)
    have c := c1.prodMk (c2.prodMk (c3.prodMk (hasDerivAt_const (0 : ℝ) s)))
    have e : (fun t : ℝ => NormedSpace.exp (t • X) (h, τ, z, s)) = fun t : ℝ =>
        (h + (hL ∘ fun t : ℝ => NormedSpace.exp (t • X) (0, 0, 0, 1)) t * s,
          (tL ∘ fun t : ℝ => NormedSpace.exp (t • X) (0, 1, 0, 0)) t * τ
            + (tL ∘ fun t : ℝ => NormedSpace.exp (t • X) (0, 0, 0, 1)) t * s,
          Real.exp (-(hL ∘ fun t : ℝ => NormedSpace.exp (t • X) (0, 0, 0, 1)) t) • z
            + s • (zL ∘ fun t : ℝ => NormedSpace.exp (t • X) (0, 0, 0, 1)) t, s) := by
      funext t
      conv_lhs => rw [← hfix t, gLin_apply]
      rfl
    have h1 := hEv (h, τ, z, s)
    rw [e] at h1
    rw [h1.unique c]
    simp only [fieldLin_apply, gParam]
    simp [hL, tL, zL]
  refine ⟨gParam X, fun L => ?_, ContinuousLinearMap.ext key⟩
  obtain ⟨q, -, hq, hqL⟩ := hX L
  have h1 : NormedSpace.exp (L • X) = gLin (fieldFlow (gParam X) L) := by
    rw [← exp_smul_fieldLin]
    congr 2
    exact ContinuousLinearMap.ext key
  rw [h1] at hqL
  rw [← gLin_injective hqL]
  exact hq

omit [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q] in
theorem fieldLin_smul (c : ℝ) (F : ℝ × ℝ × ℝ × Q) : fieldLin (c • F) = c • fieldLin F := by
  refine ContinuousLinearMap.ext fun v => ?_
  change fieldLin (c • F) v = c • fieldLin F v
  simp only [fieldLin_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, mul_zero,
    smul_add, smul_smul, Prod.mk.injEq, and_true]
  refine ⟨by ring, by ring, ?_⟩
  congr 1
  · rw [mul_neg]
  · rw [mul_comm]

omit [MeasurableSpace Q] [BorelSpace Q] in
/-- Multiples of a field: the flow of `c F` at time `L` is the flow of `F` at time `L c`. -/
theorem fieldFlow_smul (c : ℝ) (F : ℝ × ℝ × ℝ × Q) (L : ℝ) :
    fieldFlow (c • F) L = fieldFlow F (L * c) := by
  have hQ : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  apply gLin_injective
  rw [← exp_smul_fieldLin, ← exp_smul_fieldLin, fieldLin_smul, smul_smul]

omit [BorelSpace Q] in
/-- The Lie algebra of the ray stabilizer is closed under multiplication by scalars. -/
theorem smul_mem_rayAlgebra {Θ : Measure (ℝ × ℝ × Q)} {F : ℝ × ℝ × ℝ × Q}
    (hF : F ∈ rayAlgebra Θ) (c : ℝ) : c • F ∈ rayAlgebra Θ := fun L => by
  rw [fieldFlow_smul]
  exact hF _

/-- **Reduction to the Lie algebra** (first paragraph of the proof of Lemma 7.17: "The ray
stabilizer is a closed subgroup, by testing on compactly supported functions.  By the closed
subgroup theorem it suffices to show that its Lie algebra has zero value at the center.").

`Θ` is a nonzero measure on the space of `(h, t, z)`, finite on compact sets.  If every vector
field `(r, α t + B, -r z + D)` whose flow preserves the ray of `Θ` vanishes at the origin, that
is `r = 0`, `B = 0`, `D = 0`, then every element of `𝒢` sufficiently close to the identity that
preserves the ray of `Θ` fixes the origin. -/
theorem exists_nhds_fix_origin_of_rayAlgebra (Θ : Measure (ℝ × ℝ × Q))
    [IsFiniteMeasureOnCompacts Θ] (hΘ : Θ ≠ 0)
    (hLie : ∀ F ∈ rayAlgebra Θ, F.1 = 0 ∧ F.2.2.1 = 0 ∧ F.2.2.2 = 0) :
    ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × Q), ∀ p ∈ U, p.2.1 ≠ 0 → PreservesRay Θ (gAct p) →
      gAct p 0 = 0 := by
  have hQ : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  obtain ⟨U', hU', h⟩ :=
    ClosedSubgroup.exists_nhds_subset_exp_lieAux (isClosedGroup_rayGroup Θ hΘ)
  refine ⟨gLin ⁻¹' U', ?_, fun p hpU hpa hp => ?_⟩
  · refine (continuous_gLin (Q := Q)).continuousAt.preimage_mem_nhds ?_
    rw [gLin_gOne]
    exact hU'
  · obtain ⟨X, hX, hXp⟩ := h (gLin p) ⟨⟨p, hpa, hp, rfl⟩, hpU⟩
    obtain ⟨F, hF, rfl⟩ := exists_field_of_mem_lieAux Θ hX
    obtain ⟨h1, h2, h3⟩ := hLie F hF
    have h4 := exp_smul_fieldLin F 1
    rw [one_smul, hXp] at h4
    rw [gLin_injective h4, gAct_fieldFlow, h1, h2, h3]
    simp

/-- **Lemma 7.17, conclusion** ("Only fields vanishing at the origin remain.  Their exponentials
generate a neighborhood of the identity in the stabilizer, as required."), assembling the steps
of the proof.

`Θ` is the centered measure of formula (7.7) at a center, a nonzero measure on the space of
`(h, t, z)` finite on compact sets ((D): "this gives a Radon measure up to scale"), and
`rayAlgebra Θ` is the Lie algebra of its ray stabilizer in `𝒢`, written in the coordinates
`F = (r, α, B, D)` of the vector field `(r, α t + B, -r z + D)`.  Hypotheses, each the
conclusion of a step of the proof of Lemma 7.17 at this center:

* `hker` (step "Structure of the algebra"; in abstract form): "The projection of the algebra to
  `(r, α)` is injective."
* `h01` (step "The field with `r = 0`, `α = 1`"): "Hence `ξ_0 = 0` almost surely. ...
  `ζ_0 ∈ S ∩ Q = 0`"; at the center `ξ_0 = B` and `ζ_0 = D`.
* `h1pos`, `h1neg` (steps "A field with `r = 1`, `α ≥ 0`" and "A field with `r = 1`, `α < 0`"):
  such fields do not exist.

Conclusion: "every element [of `𝒢`] sufficiently close to the identity that preserves this ray
fixes the origin".  The proof normalizes an arbitrary field of the algebra by a scalar to one of
the three cases, and applies `exists_nhds_fix_origin_of_rayAlgebra`. -/
theorem local_symmetries (Θ : Measure (ℝ × ℝ × Q)) [IsFiniteMeasureOnCompacts Θ] (hΘ : Θ ≠ 0)
    (hker : ∀ (B : ℝ) (D : Q), (0, 0, B, D) ∈ rayAlgebra Θ → B = 0 ∧ D = 0)
    (h01 : ∀ (B : ℝ) (D : Q), (0, 1, B, D) ∈ rayAlgebra Θ → B = 0 ∧ D = 0)
    (h1pos : ∀ (α B : ℝ) (D : Q), 0 ≤ α → (1, α, B, D) ∉ rayAlgebra Θ)
    (h1neg : ∀ (α B : ℝ) (D : Q), α < 0 → (1, α, B, D) ∉ rayAlgebra Θ) :
    ∃ U ∈ 𝓝 (gOne : ℝ × ℝ × ℝ × Q), ∀ p ∈ U, p.2.1 ≠ 0 → PreservesRay Θ (gAct p) →
      gAct p 0 = 0 := by
  refine exists_nhds_fix_origin_of_rayAlgebra Θ hΘ ?_
  rintro ⟨r, α, B, D⟩ hF
  by_cases hr : r = 0
  · subst hr
    by_cases hα : α = 0
    · subst hα
      exact ⟨rfl, hker B D hF⟩
    · have h1 := smul_mem_rayAlgebra hF α⁻¹
      have e : α⁻¹ • ((0 : ℝ), α, B, D) = (0, 1, α⁻¹ * B, α⁻¹ • D) := by
        simp [hα]
      rw [e] at h1
      obtain ⟨h2, h3⟩ := h01 _ _ h1
      refine ⟨rfl, ?_, ?_⟩
      · exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hα)
      · exact (smul_eq_zero.1 h3).resolve_left (inv_ne_zero hα)
  · exfalso
    have h1 := smul_mem_rayAlgebra hF r⁻¹
    have e : r⁻¹ • (r, α, B, D) = (1, r⁻¹ * α, r⁻¹ * B, r⁻¹ • D) := by
      simp [hr]
    rw [e] at h1
    rcases le_or_gt 0 (r⁻¹ * α) with h | h
    · exact h1pos _ _ _ h h1
    · exact h1neg _ _ _ h h1

end Ray

/-! ### The mass arguments -/

section Mass

/-- Continuity from above: a function which is nonzero cannot be small on a set of mass bounded
below, inside a set of finite mass. -/
private lemma exists_pos_measure_small_lt {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω)
    {O : Set Ω} (hO : MeasurableSet O) (hOfin : ν O ≠ ∞) {f : Ω → ℝ} (hf : Measurable f)
    {d : ℝ≥0∞} (hd : 0 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ν (O ∩ {y | f y ≠ 0 ∧ |f y| ≤ ε}) < d := by
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ → Set Ω,
      S = fun n : ℕ => O ∩ {y | f y ≠ 0 ∧ |f y| ≤ 1 / ((n : ℝ) + 1)} := ⟨_, rfl⟩
  have hS : ∀ n, MeasurableSet (S n) := fun n => by
    rw [hSdef]
    have h1 : MeasurableSet {y | f y ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl.preimage hf
    have h2 : MeasurableSet {y | |f y| ≤ 1 / ((n : ℝ) + 1)} :=
      measurableSet_le (continuous_abs.measurable.comp hf) measurable_const
    exact hO.inter (h1.inter h2)
  have hanti : Antitone S := by
    intro n k hnk y hy
    rw [hSdef] at hy ⊢
    refine ⟨hy.1, hy.2.1, hy.2.2.trans ?_⟩
    have h1 : (n : ℝ) ≤ k := by exact_mod_cast hnk
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hinter : ⋂ n, S n = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    rw [mem_iInter] at hy
    have hy0 : f y ≠ 0 := by
      have h := hy 0
      rw [hSdef] at h
      exact h.2.1
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hy0)
    have h := hy n
    rw [hSdef] at h
    exact absurd h.2.2 (not_le.2 hn)
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hS n).nullMeasurableSet) hanti
    ⟨0, ne_top_of_le_ne_top hOfin (measure_mono (by rw [hSdef]; exact inter_subset_left))⟩
  rw [hinter, measure_empty] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hd)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  have h : (ν ∘ S) n = ν (O ∩ {y | f y ≠ 0 ∧ |f y| ≤ 1 / ((n : ℝ) + 1)}) := by
    rw [hSdef]
    rfl
  rwa [h] at hn

/-- Splitting off the part of a set where a quantity is large. -/
private lemma le_add_of_split {Z : Type*} [MeasurableSpace Z] (ρ : Measure Z) {S T T' : Set Z}
    (hTT' : ∀ x ∈ S, x ∈ T ∨ x ∈ T') {m ε : ℝ≥0∞} (h1 : m ≤ ρ S) (h2 : ρ (S ∩ T') ≤ ε) :
    m ≤ ρ (S ∩ T) + ε := by
  refine h1.trans (((measure_mono ?_).trans (measure_union_le (S ∩ T) (S ∩ T'))).trans
    (add_le_add le_rfl h2))
  intro x hx
  rcases hTT' x hx with h | h
  · exact Or.inl ⟨hx, h⟩
  · exact Or.inr ⟨hx, h⟩

/-- **"The multiplier is trivial"** (third step of the proof of Lemma 7.17), abstract form of
the contradiction.

Roles of the data: `Z` is the marked cover, `ρ k` the counting lift `η̃_k` of `(a_{-k})_* η`;
`r` is the first coefficient of the field, `P L = a_{-rL} g_L`, and `χ` the logarithmic image
multiplier.  `I j ⊆ O j` are an inner sheet and its enlarged injective sheet at the return time
`j`, `A j` is the image at index `j` of an event of positive mass at index zero on which `χ` has
one sign bounded away from zero, and `disp L j` is the size of the horizontal displacement of
`g_L` at index `j`.

Hypotheses:

* `hO` (D): an injective sheet has mass at most one for every counting lift `η̃_k` of a
  probability measure ("more than unit mass into the enlarged injective sheet").
* `hmargin` (G): a point of the inner sheet whose displacement is smaller than the margin `δ`
  is mapped by `P_L` into the enlarged sheet.
* `hPL` (G), formula (7.10) of the paper: "For integer `L` with `j + rL ≥ 0` and a measurable
  source set `E` in an injective sheet, we have `η̃_{j+rL}(P_L E) = ∫_E e^{χL} dη̃_j`".
* `hχ`: "If `χ` had one sign bounded away from zero on the event" (`σ = 1` or `σ = -1` is the
  sign; "The multiplier is unchanged under recentering or transport" (G)).
* `hRet`, `hret` (Corollary 4.5, and G): "By the projected backward averages of `η` and properness
  of the finite cover, any event of positive mass at index zero has images with mass bounded below
  in some inner sheet along a subsequence of late returns.  This lower bound is independent of a
  subsequently fixed `L`."
* `hdisp` (G, from (5.3)): "At such returns the displacement for fixed `L` tends to zero in
  probability on the sheet."

Conclusion: contradiction ("a large fixed `L` of suitable sign would send more than unit mass
into the enlarged injective sheet, by (7.10).  Thus `χ = 0`."). -/
theorem false_of_multiplier_sign {Z : Type*} [MeasurableSpace Z]
    (ρ : ℤ → Measure Z) (r : ℤ) (P : ℤ → Z → Z) (χ : Z → ℝ) (I O A : ℕ → Set Z)
    (disp : ℤ → ℕ → Z → ℝ) (hI : ∀ j, MeasurableSet (I j)) (hA : ∀ j, MeasurableSet (A j))
    (hdm : ∀ L j, Measurable (disp L j)) {δ : ℝ}
    (hO : ∀ (k : ℤ) (j : ℕ), ρ k (O j) ≤ 1)
    (hmargin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I j, disp L j x < δ → P L x ∈ O j)
    (hPL : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + r * L → ∀ E : Set Z, MeasurableSet E → E ⊆ I j →
      ρ ((j : ℤ) + r * L) (P L '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂ρ j)
    {c : ℝ} (hc : 0 < c) (σ : ℤ) (hχ : ∀ j, ∀ x ∈ A j, c ≤ σ * χ x)
    (Ret : Set ℕ) (hRet : ∃ᶠ j in atTop, j ∈ Ret) {m₀ : ℝ≥0∞} (hm₀ : 0 < m₀)
    (hret : ∀ j ∈ Ret, m₀ ≤ ρ j (A j ∩ I j))
    (hdisp : ∀ L : ℤ, ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j : ℕ in atTop, j ∈ Ret →
      ρ j (A j ∩ I j ∩ {x | δ ≤ disp L j x}) ≤ ε) : False := by
  -- a finite positive lower bound `m`
  obtain ⟨m, hm0, hmle, hmtop⟩ : ∃ m : ℝ≥0∞, 0 < m ∧ m ≤ m₀ ∧ m ≠ ∞ :=
    ⟨min m₀ 1, lt_min hm₀ one_pos, min_le_left _ _,
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)⟩
  obtain ⟨e, he⟩ : ∃ e : ℝ≥0∞, e = m / 2 := ⟨_, rfl⟩
  have hhalf : 0 < e := he ▸ ENNReal.half_pos hm0.ne'
  have hhalftop : e ≠ ∞ := he ▸ (ENNReal.div_lt_top hmtop (by norm_num)).ne
  have hee : e + e = m := he ▸ ENNReal.add_halves m
  -- the large fixed `L = σ n`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 < ENNReal.ofReal (Real.exp (c * n)) * e := by
    have htend : Tendsto (fun n : ℕ => Real.exp (c * n)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
    have ht : 0 < e.toReal := ENNReal.toReal_pos hhalf.ne' hhalftop
    obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (1 / e.toReal)).exists
    refine ⟨n, ?_⟩
    have h1 : e = ENNReal.ofReal e.toReal := (ENNReal.ofReal_toReal hhalftop).symm
    rw [h1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    rwa [div_lt_iff₀ ht] at hn
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = σ * n := ⟨_, rfl⟩
  obtain ⟨j, hjR, hjloss, hjbig⟩ : ∃ j : ℕ, j ∈ Ret ∧
      ρ j (A j ∩ I j ∩ {x | δ ≤ disp L j x}) ≤ e ∧ 0 ≤ (j : ℤ) + r * L := by
    have h1 := hdisp L e hhalf
    have h2 : ∀ᶠ j : ℕ in atTop, 0 ≤ (j : ℤ) + r * L := by
      filter_upwards [eventually_ge_atTop (r * L).natAbs] with j hj
      have h3 : ((r * L).natAbs : ℤ) ≤ j := by exact_mod_cast hj
      have h4 : -(r * L) ≤ ((r * L).natAbs : ℤ) := by
        rw [Int.natCast_natAbs]
        exact neg_le_abs _
      linarith
    obtain ⟨j, hjR, hj⟩ := (hRet.and_eventually (h1.and h2)).exists
    exact ⟨j, hjR, hj.1 hjR, hj.2⟩
  obtain ⟨E, hE⟩ : ∃ E : Set Z, E = A j ∩ I j ∩ {x | disp L j x < δ} := ⟨_, rfl⟩
  have hEm : MeasurableSet E := by
    rw [hE]
    exact ((hA j).inter (hI j)).inter (measurableSet_lt (hdm L j) measurable_const)
  have hEmass : e ≤ ρ j E := by
    have h1 : m ≤ ρ j (A j ∩ I j ∩ {x | disp L j x < δ}) + e :=
      le_add_of_split (ρ j) (fun x _ => lt_or_ge (disp L j x) δ) (hmle.trans (hret j hjR)) hjloss
    rw [← hee, ← hE] at h1
    exact (ENNReal.add_le_add_iff_right hhalftop).1 h1
  have himg : P L '' E ⊆ O j := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hE] at hx
    exact hmargin L j x hx.1.2 hx.2
  have h1 : ρ ((j : ℤ) + r * L) (P L '' E) ≤ 1 := (measure_mono himg).trans (hO _ _)
  rw [hPL L j hjbig E hEm (fun x hx => by rw [hE] at hx; exact hx.1.2)] at h1
  have h2 : ENNReal.ofReal (Real.exp (c * n)) * ρ j E
      ≤ ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂ρ j := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hEm fun x hx => ?_
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [hE] at hx
    have h3 := hχ j x hx.1.1
    have h4 : χ x * (L : ℝ) = (σ * χ x) * n := by
      rw [hL]
      push_cast
      ring
    rw [h4]
    exact mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg n)
  have h5 : ENNReal.ofReal (Real.exp (c * n)) * e ≤ 1 :=
    (mul_le_mul_right hEmass _).trans (h2.trans h1)
  exact absurd hn (not_lt.2 h5)

private lemma tendsto_natCast_mul_exp_neg {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun j : ℕ => (j : ℝ) * Real.exp (-κ * j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => κ * (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hκ
  have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp h1
  have h3 := h2.const_mul κ⁻¹
  rw [mul_zero] at h3
  refine h3.congr fun j => ?_
  simp only [Function.comp_apply, pow_one]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hκ.ne', one_mul, neg_mul]

private lemma tendsto_const_mul_exp_neg (C : ℝ) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun j : ℕ => C * Real.exp (-κ * j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j : ℕ => -κ * (j : ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.2 hκ)
  have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul C
  rw [mul_zero] at h2
  exact h2

/-- **The field with `r = 0`, `α = 1`** (proof of Lemma 7.17), first part: abstract form of the
contradiction showing "`ξ_0 = 0` almost surely".

Roles of the data: `Z` is the marked cover with the counting lifts `ρ j = η̃_j`; `Ω` is the space
of the label `η` at index zero; `q j` is "project and return this image to index zero"; `P L`
is `P_L = g_L` (here `r = 0`); `ξ j`, `ζn j` are `ξ_j` and `‖ζ_j‖`; `ξ0` is `ξ_0`; `I j ⊆ O j`
are an inner sheet and its enlarged injective sheet at the return time `j`; `A j` is the image
at index `j` of an event of positive mass at index zero on which `ξ_0 ≠ 0` and `‖ζ_0‖ ≤ M`
("If `ξ_0 ≠ 0` on positive mass, bound `‖ζ_0‖` there"); `K` is the "fixed compact set" of
endpoints.

Hypotheses:

* `hAξ`, `hAζ` (D, G): on the transported event `ξ_j ≠ 0`, and `‖ζ_j‖ ≤ e^{-j} M` because
  "`ζ_j = e^{-j} ζ_0`".
* `hRet`, `hret`: "retain a fixed positive mass of late hits" (as in the step on the multiplier,
  from the backward averages and properness of the finite cover).
* `hdecay` (G, from (5.3)): "`|ξ_j|` decays exponentially at compact returns"; only its
  consequence that `|ξ_j| → 0` in probability along the returns is used here.
* `hmargin` (G): "The horizontal displacement is `f_α(L) ξ_j v + f_{-r}(L) ζ_j`", and a point of
  the inner sheet whose displacement is smaller than the margin `δ` is mapped into the enlarged
  sheet.
* `hPL`, `hPLξ` (G), formula (7.10) with `r = 0`, `α = 1` and `χ = 0` (the previous step):
  `η̃_j (P_L E) = η̃_j (E)` and `ξ_j (P_L Z) = e^L ξ_j (Z)`.
* `hproj` (D): "It projects injectively from the sheet, and the diagonal map is bijective."
* `hK`: "Restrict the endpoints to a fixed compact set at cost less than half this mass" (only
  `η Kᶜ < m₀` is needed).
* `hxi0` (G), formula (7.9): "In compact endpoint frames we also have
  `|ξ_0| ≤ C e^{2j} |ξ_j|`"; `hne` (G): the transport of the scalar class is injective.

The proof takes `L = -4j`: "The displacement is at most `|ξ_j| + 4 j e^{-j} ‖ζ_0‖` and fits in
the margin after vanishing loss.  The image in the same measure has `0 < |ξ_j| ≤ e^{-4j}`. ...
the fixed probability measure `η` would give mass bounded below to
`{0 < |ξ_0| ≤ C e^{-2j}}`, which is impossible." -/
theorem false_of_field_zero_one {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω]
    (ρ : ℕ → Measure Z) (η : Measure Ω) [IsFiniteMeasure η]
    (P : ℤ → Z → Z) (ξ ζn : ℕ → Z → ℝ) (q : ℕ → Z → Ω) (ξ0 : Ω → ℝ) (I O A : ℕ → Set Z)
    (K : Set Ω) (hI : ∀ j, MeasurableSet (I j)) (hA : ∀ j, MeasurableSet (A j))
    (hξm : ∀ j, Measurable (ξ j)) (hξ0 : Measurable ξ0)
    {δ M C : ℝ} (hδ : 0 < δ)
    (hAξ : ∀ j, ∀ x ∈ A j, ξ j x ≠ 0)
    (hAζ : ∀ j : ℕ, ∀ x ∈ A j, ζn j x ≤ Real.exp (-(j : ℝ)) * M)
    (Ret : Set ℕ) (hRet : ∃ᶠ j in atTop, j ∈ Ret) {m₀ : ℝ≥0∞}
    (hret : ∀ j ∈ Ret, m₀ ≤ ρ j (A j ∩ I j))
    (hdecay : ∀ δ' : ℝ, 0 < δ' → ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j : ℕ in atTop, j ∈ Ret →
      ρ j (A j ∩ I j ∩ {x | δ' < |ξ j x|}) ≤ ε)
    (hmargin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I j,
      |fInt 1 L| * |ξ j x| + |fInt 0 L| * ζn j x < δ → P L x ∈ O j)
    (hPL : ∀ (L : ℤ) (j : ℕ) (E : Set Z), MeasurableSet E → E ⊆ I j → ρ j (P L '' E) = ρ j E)
    (hPLξ : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I j, ξ j (P L x) = Real.exp L * ξ j x)
    (hproj : ∀ j, ∀ F ⊆ O j, ρ j F ≤ η (q j '' F))
    (hK : η Kᶜ < m₀)
    (hxi0 : ∀ j : ℕ, ∀ x ∈ O j, q j x ∈ K → |ξ0 (q j x)| ≤ C * Real.exp (2 * j) * |ξ j x|)
    (hne : ∀ j, ∀ x ∈ O j, ξ j x ≠ 0 → ξ0 (q j x) ≠ 0) : False := by
  obtain ⟨m, hKm, hmm₀⟩ := exists_between hK
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0∞, d = (m - η Kᶜ) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ ENNReal.half_pos (tsub_pos_of_lt hKm).ne'
  have hdm : η Kᶜ + (d + d) = m := by
    rw [hd, ENNReal.add_halves, add_tsub_cancel_of_le hKm.le]
  have hdtop : η Kᶜ + d ≠ ∞ := by
    refine ne_top_of_le_ne_top hmm₀.ne_top ?_
    rw [← hdm, ← add_assoc]
    exact le_self_add
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_pos_measure_small_lt η MeasurableSet.univ
    (measure_ne_top η univ) hξ0 hd0
  -- the return time
  obtain ⟨δ', hδ'⟩ : ∃ δ' : ℝ, δ' = min (δ / 2) 1 := ⟨_, rfl⟩
  have hδ'0 : 0 < δ' := hδ' ▸ lt_min (half_pos hδ) one_pos
  have hδ'1 : δ' ≤ δ / 2 := hδ' ▸ min_le_left _ _
  have hδ'2 : δ' ≤ 1 := hδ' ▸ min_le_right _ _
  have e2 : ∀ᶠ j : ℕ in atTop, (4 * M) * ((j : ℝ) * Real.exp (-1 * j)) < δ / 2 := by
    have h := (tendsto_natCast_mul_exp_neg one_pos).const_mul (4 * M)
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (half_pos hδ))
  have e3 : ∀ᶠ j : ℕ in atTop, |C| * Real.exp (-2 * j) < ε₀ :=
    (tendsto_const_mul_exp_neg |C| two_pos).eventually (gt_mem_nhds hε₀)
  obtain ⟨j, hjR, hj⟩ := (hRet.and_eventually ((hdecay δ' hδ'0 d hd0).and (e2.and e3))).exists
  obtain ⟨hloss, h2, h3⟩ := hj
  specialize hloss hjR
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = -4 * (j : ℤ) := ⟨_, rfl⟩
  have hLr : (L : ℝ) = -4 * (j : ℝ) := by rw [hL]; push_cast; ring
  have hL0 : (L : ℝ) ≤ 0 := by
    rw [hLr]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  obtain ⟨E, hE⟩ : ∃ E : Set Z,
      E = A j ∩ I j ∩ {x | |ξ j x| ≤ δ'} := ⟨_, rfl⟩
  have hEm : MeasurableSet E := by
    rw [hE]
    exact ((hA j).inter (hI j)).inter
      (measurableSet_le (continuous_abs.measurable.comp (hξm j)) measurable_const)
  have hEI : E ⊆ I j := fun x hx => by rw [hE] at hx; exact hx.1.2
  have hEmass : m ≤ ρ j E + d := by
    rw [hE]
    exact le_add_of_split (ρ j) (fun x _ => le_or_gt (|ξ j x|) δ')
      (hmm₀.le.trans (hret j hjR)) hloss
  have himg : P L '' E ⊆ O j := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hE] at hx
    refine hmargin L j x hx.1.2 ?_
    have a1 := abs_fInt_one_le hL0
    have a2 : |fInt 0 (L : ℝ)| = 4 * (j : ℝ) := by
      rw [fInt_zero_left, hLr, abs_of_nonpos (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
      ring
    have b1 : |ξ j x| ≤ δ / 2 := hx.2.trans hδ'1
    have b2 := hAζ j x hx.1.1
    have b3 : |fInt 1 (L : ℝ)| * |ξ j x| ≤ |ξ j x| :=
      mul_le_of_le_one_left (abs_nonneg _) a1
    have b4 : |fInt 0 (L : ℝ)| * ζn j x ≤ (4 * M) * ((j : ℝ) * Real.exp (-1 * j)) := by
      rw [a2]
      have : 4 * (j : ℝ) * ζn j x ≤ 4 * (j : ℝ) * (Real.exp (-(j : ℝ)) * M) :=
        mul_le_mul_of_nonneg_left b2 (by positivity)
      rw [neg_one_mul]
      linarith
    linarith
  have hmass : ρ j E ≤ η (q j '' (P L '' E)) := by
    rw [← hPL L j E hEm hEI]
    exact hproj j _ himg
  have hsub : q j '' (P L '' E) ∩ K ⊆ univ ∩ {y | ξ0 y ≠ 0 ∧ |ξ0 y| ≤ ε₀} := by
    rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hyK⟩
    have hPO : P L x ∈ O j := himg ⟨x, hx, rfl⟩
    have hξP : ξ j (P L x) = Real.exp L * ξ j x := hPLξ L j x (hEI hx)
    rw [hE] at hx
    refine ⟨mem_univ _, hne j _ hPO ?_, ?_⟩
    · rw [hξP]
      exact mul_ne_zero (Real.exp_pos _).ne' (hAξ j x hx.1.1)
    · have hx1 : |ξ j x| ≤ 1 := hx.2.trans hδ'2
      have hC : 0 ≤ |C| * Real.exp (2 * j) := by positivity
      calc |ξ0 (q j (P L x))| ≤ C * Real.exp (2 * j) * |ξ j (P L x)| := hxi0 j _ hPO hyK
        _ ≤ |C| * Real.exp (2 * j) * |ξ j (P L x)| :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) (abs_nonneg _)
        _ = |C| * Real.exp (2 * j) * (Real.exp L * |ξ j x|) := by
            rw [hξP, abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ |C| * Real.exp (2 * j) * (Real.exp L * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hx1 (Real.exp_pos _).le) hC
        _ = |C| * Real.exp (-2 * j) := by
            rw [mul_one, mul_assoc, ← Real.exp_add, hLr]
            congr 2
            ring
        _ ≤ ε₀ := h3.le
  have hfin : m < m := by
    calc m ≤ ρ j E + d := hEmass
      _ ≤ η (q j '' (P L '' E)) + d := add_le_add hmass le_rfl
      _ ≤ (η (q j '' (P L '' E) ∩ K) + η Kᶜ) + d := by
          refine add_le_add ((measure_le_inter_add_sdiff η _ K).trans
            (add_le_add le_rfl (measure_mono fun y hy => hy.2))) le_rfl
      _ ≤ (η (univ ∩ {y | ξ0 y ≠ 0 ∧ |ξ0 y| ≤ ε₀}) + η Kᶜ) + d :=
          add_le_add (add_le_add (measure_mono hsub) le_rfl) le_rfl
      _ = η (univ ∩ {y | ξ0 y ≠ 0 ∧ |ξ0 y| ≤ ε₀}) + (η Kᶜ + d) := add_assoc _ _ _
      _ < d + (η Kᶜ + d) := ENNReal.add_lt_add_right hdtop hsmall
      _ = m := by rw [← hdm]; ring
  exact lt_irrefl _ hfin

/-- **A field with `r = 1`, `α ≥ 0`** (proof of Lemma 7.17), abstract form of the contradiction.

Roles of the data: `ρ k = η̃_k`; `P L = a_{-L} g_L`; `ξ k`, `ζn k` are `ξ_k`, `‖ζ_k‖`; `I ⊆ O`
the selected inner sheet and its enlarged injective sheet; `A j` the image at index `j` of an
event of positive mass at index zero on which `‖ζ_0‖ ≤ M` ("Truncate `ζ_0` first"); `J` the
large fixed integer.

Hypotheses:

* `hAξ` (Lemma 7.5, and G): "Here `ξ_0 ≠ 0` almost surely.  Otherwise `g_1` at a generic center
  with `ξ_0 = 0` gives another generic point related by `a_1 R_z`, which was excluded in Lemma
  7.5"; `hAζ` (G): `ζ_j = e^{-j} ζ_0`.
* `hRet`, `hret`: mass bounded below in the selected inner sheet along late returns.
* `hdecay` (G, from (5.3)): "`|ξ_j|` decays exponentially at compact returns".
* `hJ`: "select the inner sheet and then choose `J` to fit its margin".
* `hmargin` (G): the displacement `f_α(L) ξ_j v + f_{-1}(L) ζ_j` and the margin `δ`.
* `hPL`, `hPLξ` (G), formula (7.10) with `r = 1` and `χ = 0`.
* `hOfin` (D): the injective sheet has finite mass (at most one) for `η̃_J`.

The proof takes `L = J - j`: "The displacement is at most `j |ξ_j| + e^{-J} ‖ζ_0‖`. ...  A
fixed positive mass reaches one sheet of `η̃_J` with `0 < |ξ_J| ≤ |ξ_j| → 0`, which is again
impossible." -/
theorem false_of_field_one_nonneg {Z : Type*} [MeasurableSpace Z]
    (ρ : ℤ → Measure Z) {α : ℝ} (hα : 0 ≤ α) (P : ℤ → Z → Z) (ξ ζn : ℤ → Z → ℝ)
    (I O : Set Z) (A : ℕ → Set Z) (J : ℕ)
    (hI : MeasurableSet I) (hOm : MeasurableSet O) (hA : ∀ j, MeasurableSet (A j))
    (hξm : ∀ k, Measurable (ξ k))
    {δ M Cξ κ : ℝ} (hκ : 0 < κ) (hM : 0 ≤ M)
    (hAξ : ∀ j : ℕ, ∀ x ∈ A j, ξ j x ≠ 0)
    (hAζ : ∀ j : ℕ, ∀ x ∈ A j, ζn j x ≤ Real.exp (-(j : ℝ)) * M)
    (Ret : Set ℕ) (hRet : ∃ᶠ j in atTop, j ∈ Ret) {m₀ : ℝ≥0∞} (hm₀ : 0 < m₀)
    (hret : ∀ j ∈ Ret, m₀ ≤ ρ j (A j ∩ I))
    (hdecay : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ j : ℕ in atTop, j ∈ Ret →
      ρ j (A j ∩ I ∩ {x | Cξ * Real.exp (-κ * j) < |ξ j x|}) ≤ ε)
    (hJ : Real.exp (-(J : ℝ)) * M < δ)
    (hmargin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
      |fInt α L| * |ξ j x| + |fInt (-1) L| * ζn j x < δ → P L x ∈ O)
    (hPL : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + L → ∀ E : Set Z, MeasurableSet E → E ⊆ I →
      ρ ((j : ℤ) + L) (P L '' E) = ρ j E)
    (hPLξ : ∀ (L : ℤ) (j : ℕ), 0 ≤ (j : ℤ) + L → ∀ x ∈ I,
      ξ ((j : ℤ) + L) (P L x) = Real.exp (α * L) * ξ j x)
    (hOfin : ρ J O ≠ ∞) : False := by
  obtain ⟨m, hm0, hmle, hmtop⟩ : ∃ m : ℝ≥0∞, 0 < m ∧ m ≤ m₀ ∧ m ≠ ∞ :=
    ⟨min m₀ 1, lt_min hm₀ one_pos, min_le_left _ _,
      ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0∞, d = m / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := hd ▸ ENNReal.half_pos hm0.ne'
  have hdtop : d ≠ ∞ := hd ▸ (ENNReal.div_lt_top hmtop (by norm_num)).ne
  have hdd : d + d = m := hd ▸ ENNReal.add_halves m
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_pos_measure_small_lt (ρ J) hOm hOfin (hξm J) hd0
  -- the return time
  have e1 : ∀ᶠ j : ℕ in atTop, Cξ * ((j : ℝ) * Real.exp (-κ * j))
      < δ - Real.exp (-(J : ℝ)) * M := by
    have h := (tendsto_natCast_mul_exp_neg hκ).const_mul Cξ
    rw [mul_zero] at h
    exact h.eventually (gt_mem_nhds (sub_pos.2 hJ))
  have e2 : ∀ᶠ j : ℕ in atTop, Cξ * Real.exp (-κ * j) < ε₀ :=
    (tendsto_const_mul_exp_neg Cξ hκ).eventually (gt_mem_nhds hε₀)
  obtain ⟨j, hjR, hj⟩ := (hRet.and_eventually
    ((hdecay d hd0).and (e1.and (e2.and (eventually_ge_atTop J))))).exists
  obtain ⟨hloss, h1, h2, hjJ⟩ := hj
  specialize hloss hjR
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = (J : ℤ) - (j : ℤ) := ⟨_, rfl⟩
  have hidx : (j : ℤ) + L = (J : ℤ) := by rw [hL]; ring
  have hidx0 : 0 ≤ (j : ℤ) + L := by rw [hidx]; exact Int.natCast_nonneg J
  have hLr : (L : ℝ) = (J : ℝ) - (j : ℝ) := by rw [hL]; push_cast; ring
  have hjJr : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hjJ
  have hL0 : (L : ℝ) ≤ 0 := by rw [hLr]; linarith
  obtain ⟨E, hE⟩ : ∃ E : Set Z,
      E = A j ∩ I ∩ {x | |ξ j x| ≤ Cξ * Real.exp (-κ * j)} := ⟨_, rfl⟩
  have hEm : MeasurableSet E := by
    rw [hE]
    exact ((hA j).inter hI).inter
      (measurableSet_le (continuous_abs.measurable.comp (hξm j)) measurable_const)
  have hEI : E ⊆ I := fun x hx => by rw [hE] at hx; exact hx.1.2
  have hEmass : m ≤ ρ j E + d := by
    rw [hE]
    exact le_add_of_split (ρ j) (fun x _ => le_or_gt (|ξ j x|) (Cξ * Real.exp (-κ * j)))
      (hmle.trans (hret j hjR)) hloss
  have himg : P L '' E ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hE] at hx
    refine hmargin L j x hx.1.2 ?_
    have a1 : |fInt α (L : ℝ)| ≤ (j : ℝ) := by
      refine (abs_fInt_le_abs hα hL0).trans ?_
      rw [abs_of_nonpos hL0, hLr]
      linarith [(Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
    have a2 : |fInt (-1) (L : ℝ)| ≤ Real.exp ((j : ℝ) - J) := by
      refine (abs_fInt_neg_one_le hL0).trans (le_of_eq ?_)
      rw [hLr]
      congr 1
      ring
    have b1 : |fInt α (L : ℝ)| * |ξ j x| ≤ (j : ℝ) * (Cξ * Real.exp (-κ * j)) :=
      mul_le_mul a1 hx.2 (abs_nonneg _) (Nat.cast_nonneg j)
    have b2 : |fInt (-1) (L : ℝ)| * ζn j x ≤ Real.exp (-(J : ℝ)) * M := by
      have c1 : |fInt (-1) (L : ℝ)| * ζn j x
          ≤ |fInt (-1) (L : ℝ)| * (Real.exp (-(j : ℝ)) * M) :=
        mul_le_mul_of_nonneg_left (hAζ j x hx.1.1) (abs_nonneg _)
      have c2 : |fInt (-1) (L : ℝ)| * (Real.exp (-(j : ℝ)) * M)
          ≤ Real.exp ((j : ℝ) - J) * (Real.exp (-(j : ℝ)) * M) :=
        mul_le_mul_of_nonneg_right a2 (mul_nonneg (Real.exp_pos _).le hM)
      have c3 : Real.exp ((j : ℝ) - J) * (Real.exp (-(j : ℝ)) * M)
          = Real.exp (-(J : ℝ)) * M := by
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring
      linarith
    have b3 : (j : ℝ) * (Cξ * Real.exp (-κ * j)) = Cξ * ((j : ℝ) * Real.exp (-κ * j)) := by
      ring
    linarith
  have hsub : P L '' E ⊆ O ∩ {y | ξ J y ≠ 0 ∧ |ξ J y| ≤ ε₀} := by
    rintro _ ⟨x, hx, rfl⟩
    have hPO : P L x ∈ O := himg ⟨x, hx, rfl⟩
    have hξP : ξ J (P L x) = Real.exp (α * L) * ξ j x := by
      rw [← hidx]
      exact hPLξ L j hidx0 x (hEI hx)
    rw [hE] at hx
    refine ⟨hPO, ?_, ?_⟩
    · rw [hξP]
      exact mul_ne_zero (Real.exp_pos _).ne' (hAξ j x hx.1.1)
    · rw [hξP, abs_mul, abs_of_pos (Real.exp_pos _)]
      have h3 : Real.exp (α * L) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hα hL0)
      calc Real.exp (α * L) * |ξ j x| ≤ 1 * |ξ j x| :=
            mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
        _ = |ξ j x| := one_mul _
        _ ≤ Cξ * Real.exp (-κ * j) := hx.2
        _ ≤ ε₀ := h2.le
  have hfin : m < m := by
    calc m ≤ ρ j E + d := hEmass
      _ = ρ J (P L '' E) + d := by rw [← hPL L j hidx0 E hEm hEI, hidx]
      _ ≤ ρ J (O ∩ {y | ξ J y ≠ 0 ∧ |ξ J y| ≤ ε₀}) + d := add_le_add (measure_mono hsub) le_rfl
      _ < d + d := ENNReal.add_lt_add_right hdtop hsmall
      _ = m := hdd
  exact lt_irrefl _ hfin

/-- **A field with `r = 1`, `α < 0`** (proof of Lemma 7.17), abstract form of the contradiction.

Roles of the data: `Z` is the marked cover with the counting lifts `ρ k = η̃_k`; `X` is the space
downstairs carrying the affine measure `μ` and the projections `ηX k` of `(a_{-k})_* η`;
`π : Z → X` is the projection; `P L = a_{-L} g_L` for the positive integers `L`; `ξ`, `ζn` are
`ξ_j` and `‖ζ_j‖` at the fixed late index `j`; `I ⊆ O` are the inner sheet and its enlarged
injective sheet; `E` is the "compact subset of positive mass on which this limit map is
continuous"; `qinf` is the projection of the limit map `(h, t, z, u) ↦ (h, -B/α, D, u)`; and
`N` is the projection of its compact image.

Hypotheses:

* `hE0`, `hEtop`, `hEδ`: "Fix a late `j` and positive inner mass where
  `|ξ_j| / |α| + ‖ζ_j‖` is smaller than the margin."
* `hmargin` (G): the displacement `f_α(L) ξ_j v + f_{-1}(L) ζ_j` and the margin `δ`.
* `hPL` (G), formula (7.10) with `r = 1`, `χ = 0`: `η̃_{j+L}(P_L F) = η̃_j(F)`.
* `hproj` (D): the counting lift restricted to an injective sheet projects to a measure
  dominated by the measure downstairs.
* `havg` (Corollary 4.5): "the projected backward averages of almost every label converge to `μ`"
  (here the averages over the indices `j + 1, ..., j + n`; "This last argument requires the label
  `η` to have been fixed first").
* `hlim` (G): "the images under `P_L` ... converge in fiber coordinates to `(h, -B/α, D, u)`".
* `hN`, `hNμ`, `hqN` (G): "Its image is null for the affine measure. ...  The compact image
  remains null on projection."

The proof: "For all positive integers `L` the images under `P_L` remain in the same enlarged
sheet ...  By (7.10) the measure at index `j + L` dominates the image of the restricted
measure.  Averaging nonnegative compactly supported test functions over `L` and using bounded
convergence would force `μ` to dominate a nonzero measure on that null compact set." -/
theorem false_of_field_one_neg {Z X : Type*} [MeasurableSpace Z] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ρ : ℕ → Measure Z) (μ : Measure X) [IsFiniteMeasure μ] [μ.OuterRegular]
    (ηX : ℕ → Measure X) [∀ k, IsFiniteMeasure (ηX k)]
    (π : Z → X) (hπ : Measurable π) {α : ℝ} (hα : α < 0)
    (P : ℕ → Z → Z) (hP : ∀ L, Measurable (P L)) (qinf : Z → X)
    (ξ ζn : Z → ℝ) (I O E : Set Z) (j : ℕ) (N : Set X) {δ : ℝ}
    (hζ : ∀ x, 0 ≤ ζn x)
    (hE : MeasurableSet E) (hEI : E ⊆ I) (hE0 : ρ j E ≠ 0) (hEtop : ρ j E ≠ ∞)
    (hEδ : ∀ x ∈ E, |ξ x| / |α| + ζn x < δ)
    (hmargin : ∀ L : ℕ, 1 ≤ L → ∀ x ∈ I,
      |fInt α L| * |ξ x| + |fInt (-1) L| * ζn x < δ → P L x ∈ O)
    (hPL : ∀ L : ℕ, 1 ≤ L → ∀ F : Set Z, MeasurableSet F → F ⊆ I →
      ρ (j + L) (P L '' F) = ρ j F)
    (hproj : ∀ k, ∀ B : Set X, MeasurableSet B → ρ k (O ∩ π ⁻¹' B) ≤ ηX k B)
    (havg : ∀ φ : C_c(X, ℝ), (∀ x, 0 ≤ φ x) → Tendsto (fun n : ℕ =>
      (n : ℝ)⁻¹ * ∑ L ∈ Finset.range n, ∫ x, φ x ∂(ηX (j + (L + 1)))) atTop (𝓝 (∫ x, φ x ∂μ)))
    (hlim : ∀ x ∈ E, Tendsto (fun L : ℕ => π (P L x)) atTop (𝓝 (qinf x)))
    (hN : IsCompact N) (hNμ : μ N = 0) (hqN : ∀ x ∈ E, qinf x ∈ N) : False := by
  obtain ⟨ν, hν⟩ : ∃ ν : Measure Z, ν = (ρ j).restrict E := ⟨_, rfl⟩
  have hνfin : IsFiniteMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply_univ]
    exact hEtop.lt_top⟩
  -- a test function equal to one on `N` with small integral
  obtain ⟨U, hNU, hUo, hUμ⟩ := N.exists_isOpen_lt_of_lt (ρ j E)
    (by rw [hNμ]; exact pos_iff_ne_zero.2 hE0)
  obtain ⟨f, hf1, hf0, hfc, hf01⟩ := exists_continuous_one_zero_of_isCompact hN
    hUo.isClosed_compl (disjoint_compl_right_iff_subset.2 hNU)
  obtain ⟨φ, hφ⟩ : ∃ φ : C_c(X, ℝ), ∀ x, φ x = f x := ⟨⟨f, hfc⟩, fun _ => rfl⟩
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => by rw [hφ]; exact (hf01 x).1
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => by rw [hφ]; exact (hf01 x).2
  have hφμ : ∫ x, φ x ∂μ < (ρ j E).toReal := by
    have h1 : ∫ x, φ x ∂μ ≤ ∫ x, U.indicator (1 : X → ℝ) x ∂μ := by
      refine integral_mono φ.integrable
        ((integrable_const (1 : ℝ)).indicator hUo.measurableSet) fun x => ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        exact hφ1 x
      · rw [indicator_of_notMem hx, hφ]
        exact (hf0 hx).le
    rw [integral_indicator_one hUo.measurableSet] at h1
    exact h1.trans_lt (ENNReal.toReal_strict_mono hEtop hUμ)
  -- the images stay in the enlarged sheet
  have himgO : ∀ L : ℕ, 1 ≤ L → ∀ x ∈ E, P L x ∈ O := by
    intro L _ x hx
    refine hmargin L ‹_› x (hEI hx) ?_
    have a1 : |fInt α (L : ℝ)| ≤ 1 / |α| := abs_fInt_le_inv hα (Nat.cast_nonneg L)
    have a2 : |fInt (-1) (L : ℝ)| ≤ 1 := by
      have h := abs_fInt_le_inv (p := -1) (by norm_num) (Nat.cast_nonneg L)
      simpa using h
    have b1 : |fInt α (L : ℝ)| * |ξ x| ≤ 1 / |α| * |ξ x| :=
      mul_le_mul_of_nonneg_right a1 (abs_nonneg _)
    have b2 : |fInt (-1) (L : ℝ)| * ζn x ≤ 1 * ζn x :=
      mul_le_mul_of_nonneg_right a2 (hζ x)
    have b3 : 1 / |α| * |ξ x| = |ξ x| / |α| := by ring
    linarith [hEδ x hx]
  -- the measure at index `j + L` dominates the image of the restricted measure
  have hdom : ∀ L : ℕ, 1 ≤ L → ν.map (fun x => π (P L x)) ≤ ηX (j + L) := by
    intro L hL
    have hm : Measurable fun x => π (P L x) := hπ.comp (hP L)
    refine Measure.le_iff.2 fun B hB => ?_
    rw [Measure.map_apply hm hB, hν, Measure.restrict_apply (hm hB)]
    have hF : MeasurableSet ((fun x => π (P L x)) ⁻¹' B ∩ E) := (hm hB).inter hE
    rw [← hPL L hL _ hF (fun x hx => hEI hx.2)]
    refine (measure_mono ?_).trans (hproj (j + L) B hB)
    rintro _ ⟨x, ⟨hxB, hxE⟩, rfl⟩
    exact ⟨himgO L hL x hxE, hxB⟩
  have hint : ∀ L : ℕ, 1 ≤ L → ∫ x, φ (π (P L x)) ∂ν ≤ ∫ x, φ x ∂(ηX (j + L)) := by
    intro L hL
    have h1 : ∫ y, φ y ∂(ν.map fun x => π (P L x)) = ∫ x, φ (π (P L x)) ∂ν :=
      integral_map (hπ.comp (hP L)).aemeasurable φ.continuous.aestronglyMeasurable
    rw [← h1]
    exact integral_mono_measure (hdom L hL) (ae_of_all _ hφ0) φ.integrable
  -- bounded convergence
  have hconv : Tendsto (fun L : ℕ => ∫ x, φ (π (P (L + 1) x)) ∂ν) atTop
      (𝓝 (ρ j E).toReal) := by
    have h1 : (ρ j E).toReal = ∫ _x, (1 : ℝ) ∂ν := by
      rw [integral_const, smul_eq_mul, mul_one, measureReal_def, hν,
        Measure.restrict_apply_univ]
    rw [h1]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · intro L
      exact (φ.continuous.measurable.comp (hπ.comp (hP (L + 1)))).aestronglyMeasurable
    · intro L
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ0 _)]
      exact hφ1 _
    · rw [hν]
      refine (ae_restrict_iff' hE).2 (ae_of_all _ fun x hx => ?_)
      have h2 : Tendsto (fun L : ℕ => π (P (L + 1) x)) atTop (𝓝 (qinf x)) :=
        (hlim x hx).comp (tendsto_add_atTop_nat 1)
      have h3 : Tendsto (fun L : ℕ => φ (π (P (L + 1) x))) atTop (𝓝 (φ (qinf x))) :=
        ((map_continuous φ).tendsto (qinf x)).comp h2
      have h4 : φ (qinf x) = 1 := by rw [hφ]; exact hf1 (hqN x hx)
      rw [h4] at h3
      exact h3
  have hle : ∀ n : ℕ, (n : ℝ)⁻¹ * ∑ L ∈ Finset.range n, ∫ x, φ (π (P (L + 1) x)) ∂ν
      ≤ (n : ℝ)⁻¹ * ∑ L ∈ Finset.range n, ∫ x, φ x ∂(ηX (j + (L + 1))) := fun n =>
    mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun L _ => hint (L + 1) (Nat.le_add_left 1 L))
      (inv_nonneg.2 (Nat.cast_nonneg n))
  have hfin := le_of_tendsto_of_tendsto' hconv.cesaro (havg φ hφ0) hle
  linarith

end Mass

/-! ### Lemma 7.13 and the relative stabilizer -/

section Stabilizer

open scoped BoundedContinuousFunction

variable {K Q : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

omit [FiniteDimensional ℝ K] [FiniteDimensional ℝ Q] in
/-- **The field with `r = 0`, `α = 1`**, second part ("For each rational `L` the flow at index
zero now acts at the given center by `R_{L ζ_0}`.  It preserves the measure class by (7.7).
Lemma 7.5 for all rational `L` gives `ζ_0 ∈ S ∩ Q = 0`"), abstract form.

`Γ` is the closed stabilizer of the label by relative translations, `S = lineal Γ` its identity
component, `ι : Q → K` the inclusion of `Q = K ⊖ S`. If all rational multiples of `ζ ∈ Q` stabilize
the label (Lemma 7.5), then `ζ = 0`. -/
theorem eq_zero_of_rat_smul_mem_stabilizer (Γ : AddSubgroup K) (hΓ : IsClosed (Γ : Set K))
    (ι : Q →L[ℝ] K) (hι : ∀ q : Q, ι q ∈ lineal Γ → q = 0) (ζ : Q)
    (hζ : ∀ L : ℚ, ι ((L : ℝ) • ζ) ∈ Γ) : ζ = 0 := by
  refine hι ζ (mem_lineal.2 fun t => ?_)
  have hcont : Continuous fun t : ℝ => t • ι ζ := by fun_prop
  have hcl := hΓ.preimage hcont
  refine hcl.closure_subset_iff.2 ?_ (Rat.denseRange_cast t)
  rintro _ ⟨L, rfl⟩
  have h1 := hζ L
  rwa [map_smul] at h1

end Stabilizer

end RationalBilliards
