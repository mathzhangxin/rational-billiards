/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.ClassesAsForms
import RationalBilliards.Hodge.ForniBound

/-!
# The second variation of the Hodge norm along the diagonal flow

For [Fi16a, Theorem 1.3].  At a point `p` of the marked cover, `cL` is the complex conjugation of
`L²` and `Kk C p w` is the component of `conj (FL C p w)` in the space of the harmonic forms (the
derivative of the Hodge norm, [Fo02]).

* `sum_low`: the sum of the Hodge norms at `a_t p`, `a_{-t} p`, `a_t r p`, `a_{-t} r p`, `r` the
  rotation by `π/4`, is at least `4 ‖w‖² + 8 t² ‖Kk w‖² - O(t³)`;
* `first`: the first order expansion at `a_t p` and `a_t r p`;
* `rot_norm`: rotations are isometric.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups Manifold ComplexConjugate

namespace RationalBilliards
namespace Sat19St

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface Sat19Com Sat17

section Conj

variable {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)

/-- the complex conjugation of `L²` -/
noncomputable def cL : Lp ℂ 2 ν →ₗ[ℝ] Lp ℂ 2 ν :=
  ((Complex.conjCLE : ℂ →L[ℝ] ℂ).compLpL 2 ν).toLinearMap

/-- the multiplication by `i` -/
noncomputable def iL : Lp ℂ 2 ν →ₗ[ℝ] Lp ℂ 2 ν := (Im1 ν).toLinearMap

variable {ν}

lemma iL_apply (x : Lp ℂ 2 ν) : iL ν x = Complex.I • x := rfl

lemma cL_ae (x : Lp ℂ 2 ν) : ∀ᵐ y ∂ν, cL ν x y = conj (x y) :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp x

lemma iL_ae (x : Lp ℂ 2 ν) : ∀ᵐ y ∂ν, iL ν x y = Complex.I * x y := by
  filter_upwards [Lp.coeFn_smul Complex.I x] with y hy
  exact hy

lemma cj : CJ (cL ν) (iL ν) where
  c2 x := by
    refine Lp.ext ?_
    filter_upwards [cL_ae (cL ν x), cL_ae x] with y h1 h2
    rw [h1, h2, Complex.conj_conj]
  cs x z := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cL_ae x, cL_ae z] with y h1 h2
    rw [h1, h2, Complex.inner, Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  J2 x := by
    rw [iL_apply, iL_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  Js x z := by
    rw [L2.inner_def, L2.inner_def, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [iL_ae x, iL_ae z] with y h1 h2
    rw [h1, h2, Complex.inner, Complex.inner]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.I_re,
      Complex.I_im]; ring
  cJ x := by
    refine Lp.ext ?_
    filter_upwards [cL_ae (iL ν x), iL_ae x, iL_ae (cL ν x), cL_ae x, Lp.coeFn_neg (iL ν (cL ν x))]
      with y h1 h2 h3 h4 h5
    rw [h1, h2, h5, Pi.neg_apply, h3, h4, map_mul, Complex.conj_I]; ring

lemma int_sq (x : Lp ℂ 2 ν) : Integrable (fun y => ‖x y‖ ^ 2) ν ∧ ∫ y, ‖x y‖ ^ 2 ∂ν = ‖x‖ ^ 2 := by
  refine ⟨(Lp.memLp x).integrable_norm_pow (by norm_num), ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun y => (real_inner_self_eq_norm_sq _).symm)

/-- the energy along the diagonal flow, with a quadratic form -/
lemma en_int {c : Lp ℂ 2 ν →ₗ[ℝ] Lp ℂ 2 ν} (x : Lp ℂ 2 ν) (t : ℝ) (k' : ℂ → ℂ)
    (hn : ∀ z, ‖k' z‖ ^ 2 = ‖z‖ ^ 2) (hc : ∀ᵐ y ∂ν, inner ℝ (c x y) (x y) = (k' (x y) ^ 2).re) :
    ∫ y, ‖tw ((SL2.aSL t)⁻¹).val (k' (x y))‖ ^ 2 ∂ν = en c t x := by
  obtain ⟨i1, e1⟩ := int_sq x
  have i2 : Integrable (fun y => inner ℝ (c x y) (x y)) ν := L2.integrable_inner _ _
  have e2 : ∫ y, inner ℝ (c x y) (x y) ∂ν = inner ℝ (c x) x := (L2.inner_def _ _).symm
  unfold en
  rw [← e1, ← e2, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (i1.const_mul _) (i2.const_mul _)]
  refine integral_congr_ae ?_
  filter_upwards [hc] with y hy
  rw [hy, norm_tw_aSL, ← hn (x y), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq (k' _),
    Complex.mul_re, Real.cosh_eq, Real.sinh_eq]
  ring

end Conj

/-! ### The matrices -/

lemma tw_unique {B : Matrix (Fin 2) (Fin 2) ℝ} {k w : ℂ}
    (h : ∀ v, (k * matC B v).re = (w * v).re) : tw B k = w := by
  have h1 : ∀ v, (tw B k * v).re = (w * v).re := fun v => (tw_spec B k v).symm.trans (h v)
  have a := h1 1
  have b := h1 Complex.I
  simp only [mul_one, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub,
      neg_inj] at a b
  exact Complex.ext a b

lemma matC_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ) : matC (A * B) v = matC A (matC B v) := by
  have h1 : ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (v : ℂ),
      ![(matC B v).re, (matC B v).im] = B.mulVec ![v.re, v.im] := fun B v => by
    let w : ℂ := ⟨B.mulVec ![v.re, v.im] 0, B.mulVec ![v.re, v.im] 1⟩
    have h2 : matC B v = w := matC_apply B (by ext i; fin_cases i <;> rfl)
    rw [h2]; ext i; fin_cases i <;> rfl
  refine matC_apply _ ?_
  rw [h1, h1, Matrix.mulVec_mulVec]

lemma tw_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℂ) : tw (A * B) k = tw B (tw A k) :=
  tw_unique fun v => by rw [matC_mul, tw_spec, tw_spec]

lemma tw_rSL (θ : ℝ) (k : ℂ) : tw ((SL2.rSL θ)⁻¹).val k = Complex.exp (-(θ * Complex.I)) * k := by
  have h1 : ((SL2.rSL θ)⁻¹).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [SL2.rSL, SL2.r]
  have h2 : Complex.exp (-(θ * Complex.I)) = ⟨Real.cos θ, -Real.sin θ⟩ := by
    rw [← neg_mul, ← Complex.ofReal_neg]
    refine Complex.ext ?_ ?_
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  refine tw_unique fun v => ?_
  have h3 : matC ((SL2.rSL θ)⁻¹).val v = Complex.exp (-(θ * Complex.I)) * v := by
    refine matC_apply _ ?_
    rw [h1, h2]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]
    ring
  rw [h3]; congr 1; ring

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

/-- **rotations are isometric** -/
theorem rot_norm (θ : ℝ) (p : C.mc.Mt) (w : Wd g m) :
    ‖FL C (SL2.rSL θ • p) w‖ ^ 2 = ‖FL C p w‖ ^ 2 := by
  have h1 : ∀ (θ : ℝ) (p : C.mc.Mt), ‖FL C (SL2.rSL θ • p) w‖ ^ 2 ≤ ‖FL C p w‖ ^ 2 := fun θ p => by
    refine (FL_move C (SL2.rSL θ) p w 0 (Submodule.zero_mem _)).trans (le_of_eq ?_)
    rw [add_zero, ← (int_sq (FL C p w)).2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [tw_rSL, norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  refine le_antisymm (h1 θ p) ?_
  have h2 := h1 (-θ) (SL2.rSL θ • p)
  rw [smul_smul, SL2.rSL_mul, neg_add_cancel] at h2
  have h3 : SL2.rSL 0 = 1 := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [SL2.rSL, SL2.r]
  rwa [h3, one_smul] at h2

/-- the rotation by `π/4` -/
noncomputable def r₀ : SL(2, ℝ) := SL2.rSL (Real.pi / 4)

lemma r0_sq (z : ℂ) : (Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I)) * z) ^ 2 =
    -Complex.I * z ^ 2 := by
  rw [mul_pow, ← Complex.exp_natCast_mul]
  have : ((2 : ℕ) : ℂ) * -((Real.pi / 4 : ℝ) * Complex.I) = -(Real.pi / 2 * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- the bound at `a_t p` -/
theorem move1 (t : ℝ) (p : C.mc.Mt) (w : Wd g m) {x : Lp ℂ 2 (nu C p)}
    (hx : x ∈ exF (nu_spec C p)) :
    ‖FL C (SL2.aSL t • p) w‖ ^ 2 ≤ en (cL (nu C p)) t (FL C p w + x) := by
  refine (FL_move C (SL2.aSL t) p w x hx).trans (le_of_eq ?_)
  refine en_int (FL C p w + x) t (fun z => z) (fun z => rfl) ?_
  filter_upwards [cL_ae (FL C p w + x)] with y hy
  rw [hy, Complex.inner, Complex.conj_conj, sq]

/-- the bound at `a_t r₀ p` -/
theorem move2 (t : ℝ) (p : C.mc.Mt) (w : Wd g m) {x : Lp ℂ 2 (nu C p)}
    (hx : x ∈ exF (nu_spec C p)) :
    ‖FL C (SL2.aSL t • r₀ • p) w‖ ^ 2 ≤
      en (iL (nu C p) ∘ₗ cL (nu C p)) t (FL C p w + x) := by
  have h0 := FL_move C (SL2.aSL t * r₀) p w x hx
  rw [mul_smul] at h0
  refine h0.trans (le_of_eq ?_)
  have h1 : ∀ z, tw ((SL2.aSL t * r₀)⁻¹).val z = tw ((SL2.aSL t)⁻¹).val
      (Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I)) * z) := fun z => by
    rw [_root_.mul_inv_rev, Matrix.SpecialLinearGroup.coe_mul, tw_mul, r₀, tw_rSL]
  simp only [h1]
  refine en_int (FL C p w + x) t
    (fun z => Complex.exp (-((Real.pi / 4 : ℝ) * Complex.I)) * z) (fun z => ?_) ?_
  · rw [norm_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul]
  · filter_upwards [iL_ae (cL (nu C p) (FL C p w + x)), cL_ae (FL C p w + x)] with y h2 h3
    rw [r0_sq]
    show inner ℝ (iL (nu C p) (cL (nu C p) (FL C p w + x)) y) _ = _
    rw [h2, h3, Complex.inner, map_mul, Complex.conj_conj, Complex.conj_I, sq]
    congr 1; ring

noncomputable instance exComplete (p : C.mc.Mt) : CompleteSpace (exF (nu_spec C p)) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- **the harmonic component of the conjugate** -/
noncomputable def Kk (p : C.mc.Mt) (w : Wd g m) : Lp ℂ 2 (nu C p) :=
  cL (nu C p) (FL C p w) - pE (exF (nu_spec C p)) (cL (nu C p) (FL C p w)) +
    iL (nu C p) (pE (exF (nu_spec C p)) (iL (nu C p) (cL (nu C p) (FL C p w))))

lemma ex_ort (p : C.mc.Mt) : ∀ x ∈ exF (nu_spec C p), ∀ z ∈ exF (nu_spec C p),
    inner ℝ x (iL (nu C p) z) = 0 := by
  have hA := area_frame_mt (mkData 𝔐) p.2
  exact ex_coex (cht 𝔐 p.1.base) ((mkData 𝔐).gm_spec p.1.base)
    (Ω := (stdOm (g := g) hS.admissible.2.1).compl₁₂ (gl _ ((mkData 𝔐).T p.1)).toLinearMap
      (gl _ ((mkData 𝔐).T p.1)).toLinearMap) hA (nu_spec C p)

/-! ### The expansions -/

section Expand

lemma dual_le (q : C.mc.Mt) (v w : Wd g m) :
    2 * Om (hS := hS) v w - ‖FL C q w‖ ^ 2 ≤ ‖FL C q v‖ ^ 2 := by
  rw [FL_om C q]
  have h1 := norm_sub_sq_real (FL C q v) (Complex.I • FL C q w)
  have h2 : ‖Complex.I • FL C q w‖ = ‖FL C q w‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  rw [h2] at h1
  nlinarith [sq_nonneg ‖FL C q v - Complex.I • FL C q w‖]

variable {p q : C.mc.Mt} {t : ℝ} {c : Lp ℂ 2 (nu C p) →ₗ[ℝ] Lp ℂ 2 (nu C p)}
  (hc : CJ c (iL (nu C p)))
  (hM : ∀ w, ∀ x ∈ exF (nu_spec C p), ‖FL C q w‖ ^ 2 ≤ en c t (FL C p w + x))

include hc hM

/-- the upper bound -/
theorem exp_up (ht : |t| ≤ 1 / 2) (v : Wd g m) : ‖FL C q v‖ ^ 2 ≤ ‖FL C p v‖ ^ 2 -
    2 * t * inner ℝ (c (FL C p v)) (FL C p v) + 2 * t ^ 2 * ‖FL C p v‖ ^ 2 -
      4 * t ^ 2 * ‖pE (exF (nu_spec C p)) (c (FL C p v))‖ ^ 2 + 24 * |t| ^ 3 * ‖FL C p v‖ ^ 2 :=
  (hM v _ (Submodule.smul_mem _ _ (pE_mem _ _))).trans
    (ub hc (exF (nu_spec C p)) ht fun z hz => (FL_perp C p v z hz).1)

/-- the lower bound -/
theorem exp_low (ht : |t| ≤ 1 / 2) (v : Wd g m) {k : Lp ℂ 2 (nu C p)}
    (hk : k = c (FL C p v) - pE (exF (nu_spec C p)) (c (FL C p v)) +
      iL (nu C p) (pE (exF (nu_spec C p)) (iL (nu C p) (c (FL C p v))))) :
    ‖FL C p v‖ ^ 2 - 2 * t * inner ℝ (c (FL C p v)) (FL C p v) +
      t ^ 2 * (4 * ‖k‖ ^ 2 + 4 * ‖pE (exF (nu_spec C p)) (iL (nu C p) (c (FL C p v)))‖ ^ 2 -
        2 * ‖FL C p v‖ ^ 2) - 132 * |t| ^ 3 * ‖FL C p v‖ ^ 2 ≤ ‖FL C q v‖ ^ 2 := by
  obtain ⟨h1, h2, -⟩ := Kf_props hc (exF (nu_spec C p)) (FL C p v) (ex_ort C p)
  obtain ⟨u, hu⟩ := FL_surj C p h1 h2
  rw [← hk] at hu
  set y := v - (2 * t) • u with hy
  have hFy : FL C p y = FL C p v - (2 * t) • k := by rw [hy, map_sub, map_smul, hu]
  have hFw : FL C p (st C y p) = -iL (nu C p) (FL C p y) := by
    rw [FL_st, neg_smul]; rfl
  refine lb hc (exF (nu_spec C p)) ht (ex_ort C p) (fun z hz => (FL_perp C p v z hz).1)
    (fun z hz => (FL_perp C p v z hz).2) hk hFy (Hw := ‖FL C q (st C y p)‖ ^ 2) ?_ ?_
  · have := hM (st C y p) _ (Submodule.smul_mem _ (2 * t)
      (pE_mem (exF (nu_spec C p)) (c (-iL (nu C p) (FL C p y)))))
    rwa [hFw] at this
  · have := dual_le C q v (st C y p)
    rwa [om_st C p] at this

/-- **the first order expansion** -/
theorem exp_first (ht : |t| ≤ 1 / 2) (v : Wd g m) :
    |‖FL C q v‖ ^ 2 - ‖FL C p v‖ ^ 2 + 2 * t * inner ℝ (c (FL C p v)) (FL C p v)| ≤
      68 * t ^ 2 * ‖FL C p v‖ ^ 2 := by
  have h1 := exp_up C hc hM ht v
  have h2 := exp_low C hc hM ht v rfl
  set a := ‖FL C p v‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hT : |t| ^ 3 * a ≤ 1 / 2 * t ^ 2 * a := by
    have : |t| ^ 3 = |t| * t ^ 2 := by rw [← sq_abs t]; ring
    rw [this]
    have h3 : |t| * t ^ 2 ≤ 1 / 2 * t ^ 2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right h3 ha
  have h4 : 0 ≤ t ^ 2 * a := by positivity
  rw [abs_le]
  constructor
  · have h5 : 0 ≤ t ^ 2 * (4 * ‖c (FL C p v) - pE (exF (nu_spec C p)) (c (FL C p v)) +
      iL (nu C p) (pE (exF (nu_spec C p)) (iL (nu C p) (c (FL C p v))))‖ ^ 2 +
      4 * ‖pE (exF (nu_spec C p)) (iL (nu C p) (c (FL C p v)))‖ ^ 2) := by positivity
    linarith
  · have h5 : 0 ≤ 4 * t ^ 2 * ‖pE (exF (nu_spec C p)) (c (FL C p v))‖ ^ 2 := by positivity
    linarith

end Expand

lemma cj2 (p : C.mc.Mt) : CJ (iL (nu C p) ∘ₗ cL (nu C p)) (iL (nu C p)) := cj.rot

/-- the first order expansion at `a_t p` -/
theorem first1 {t : ℝ} (ht : |t| ≤ 1 / 2) (p : C.mc.Mt) (v : Wd g m) :
    |‖FL C (SL2.aSL t • p) v‖ ^ 2 - ‖FL C p v‖ ^ 2 +
      2 * t * inner ℝ (cL (nu C p) (FL C p v)) (FL C p v)| ≤ 68 * t ^ 2 * ‖FL C p v‖ ^ 2 :=
  exp_first C cj (fun w _ hx => move1 C t p w hx) ht v

/-- the first order expansion at `a_t r₀ p` -/
theorem first2 {t : ℝ} (ht : |t| ≤ 1 / 2) (p : C.mc.Mt) (v : Wd g m) :
    |‖FL C (SL2.aSL t • r₀ • p) v‖ ^ 2 - ‖FL C p v‖ ^ 2 +
      2 * t * inner ℝ (iL (nu C p) (cL (nu C p) (FL C p v))) (FL C p v)| ≤
        68 * t ^ 2 * ‖FL C p v‖ ^ 2 :=
  exp_first C (cj2 C p) (fun w _ hx => move2 C t p w hx) ht v

/-- **the second order lower bound**: the average over four directions -/
theorem sum_low {t : ℝ} (ht : |t| ≤ 1 / 2) (p : C.mc.Mt) (v : Wd g m) :
    4 * ‖FL C p v‖ ^ 2 + 8 * t ^ 2 * ‖Kk C p v‖ ^ 2 - 528 * |t| ^ 3 * ‖FL C p v‖ ^ 2 ≤
      ‖FL C (SL2.aSL t • p) v‖ ^ 2 + ‖FL C (SL2.aSL (-t) • p) v‖ ^ 2 +
      (‖FL C (SL2.aSL t • r₀ • p) v‖ ^ 2 + ‖FL C (SL2.aSL (-t) • r₀ • p) v‖ ^ 2) := by
  have ht' : |-t| ≤ 1 / 2 := by rwa [abs_neg]
  have a1 := exp_low C cj (fun w _ hx => move1 C t p w hx) ht v (k := Kk C p v) rfl
  have a2 := exp_low C cj (fun w _ hx => move1 C (-t) p w hx) ht' v (k := Kk C p v) rfl
  have hk : iL (nu C p) (Kk C p v) = (iL (nu C p) ∘ₗ cL (nu C p)) (FL C p v) -
      pE (exF (nu_spec C p)) ((iL (nu C p) ∘ₗ cL (nu C p)) (FL C p v)) +
      iL (nu C p) (pE (exF (nu_spec C p)) (iL (nu C p)
        ((iL (nu C p) ∘ₗ cL (nu C p)) (FL C p v)))) := by
    show _ = iL (nu C p) (cL (nu C p) (FL C p v)) - pE _ (iL (nu C p) (cL (nu C p) (FL C p v))) +
      iL (nu C p) (pE _ (iL (nu C p) (iL (nu C p) (cL (nu C p) (FL C p v)))))
    rw [(cj (ν := nu C p)).J2, pE_neg, map_neg, Kk, map_add, map_sub, (cj (ν := nu C p)).J2]
    abel
  have b1 := exp_low C (cj2 C p) (fun w _ hx => move2 C t p w hx) ht v hk
  have b2 := exp_low C (cj2 C p) (fun w _ hx => move2 C (-t) p w hx) ht' v hk
  have e1 : ‖iL (nu C p) (Kk C p v)‖ ^ 2 = ‖Kk C p v‖ ^ 2 := (cj (ν := nu C p)).norm_J _
  have e2 : iL (nu C p) ((iL (nu C p) ∘ₗ cL (nu C p)) (FL C p v)) = -cL (nu C p) (FL C p v) :=
    (cj (ν := nu C p)).J2 _
  rw [e1, e2, pE_neg, norm_neg] at b1 b2
  obtain ⟨-, -, h3⟩ := Kf_props cj (exF (nu_spec C p)) (FL C p v) (ex_ort C p)
  have h3' : ‖Kk C p v‖ ^ 2 + ‖pE (exF (nu_spec C p)) (cL (nu C p) (FL C p v))‖ ^ 2 +
      ‖pE (exF (nu_spec C p)) (iL (nu C p) (cL (nu C p) (FL C p v)))‖ ^ 2 = ‖FL C p v‖ ^ 2 := h3
  rw [abs_neg] at a2 b2
  have h4 := congrArg (fun z => t ^ 2 * z) h3'
  beta_reduce at h4
  nlinarith [a1, a2, b1, b2, h4]

end Sat19St
end RationalBilliards
