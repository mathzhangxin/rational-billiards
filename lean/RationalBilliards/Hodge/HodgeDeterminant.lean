/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.SecondVariation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The determinant of the Hodge norm on `𝒱_a`

`ph C p` is the logarithm of the determinant of the Hodge norm on `𝒱_a`, in flat coordinates.
`Sat19St.det_low`: the average of its increments over the four points `a_{±t} p`, `a_{±t} r₀ p` is,
up to `O(|t|³)`, at least `t²` times a defect that vanishes only when the harmonic components of
the conjugates of `𝒱_a` lie in `𝒱_a`, together with their stars. Used in `Hodge/StarFlat.lean` (tex
801–804).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups Manifold ComplexConjugate

namespace RationalBilliards
namespace Sat19St

section Mat

variable {N : ℕ}

lemma log_low {x : ℝ} (hx : |x| ≤ 1 / 2) : x - x ^ 2 / 2 - 2 * |x| ^ 3 ≤ Real.log (1 + x) := by
  have h1 : |-x| < 1 := by rw [abs_neg]; linarith
  have h := Real.abs_log_sub_add_sum_range_le h1 2
  rw [abs_neg, sub_neg_eq_add] at h
  have h2 : ∑ i ∈ Finset.range 2, (-x) ^ (i + 1) / ((i : ℝ) + 1) = -x + x ^ 2 / 2 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [h2] at h
  have h3 : |x| ^ (2 + 1) / (1 - |x|) ≤ 2 * |x| ^ 3 := by
    rw [div_le_iff₀ (by linarith)]
    have h5 := mul_nonneg (pow_nonneg (abs_nonneg x) 3) (by linarith : 0 ≤ 1 - 2 * |x|)
    have h6 : |x| ^ (2 + 1) = |x| ^ 3 := rfl
    rw [h6]
    linarith
  have h4 := (abs_le.1 (h.trans h3)).1
  linarith

/-- **the logarithm of a determinant near the identity** -/
theorem logdet_low {X : Matrix (Fin N) (Fin N) ℝ} (hX : Xᵀ = X) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ i j, |X i j| ≤ ε) (hN : N * ε ≤ 1 / 2) : 0 < (1 + X).det ∧
      ∑ i, X i i - (∑ i, ∑ j, X i j ^ 2) / 2 - 2 * N * (N * ε) ^ 3 ≤ Real.log (1 + X).det := by
  have hH : X.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hX
  set U : Matrix (Fin N) (Fin N) ℝ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ) with hU
  have u1 : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have u2 : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  set l := hH.eigenvalues with hl
  have hs : X = U * diagonal l * star U := by
    have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have e1 : ∑ i, X i i = ∑ k, l k := by
    have h1 : X.trace = (diagonal l).trace := by
      conv_lhs => rw [hs]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, u1, Matrix.one_mul]
    rw [Matrix.trace_diagonal] at h1
    exact h1
  have e2 : ∑ i, ∑ j, X i j ^ 2 = ∑ k, l k ^ 2 := by
    have h1 : (X * X).trace = (diagonal l * diagonal l).trace := by
      conv_lhs => rw [hs]
      have : U * diagonal l * star U * (U * diagonal l * star U) =
          U * (diagonal l * diagonal l) * star U := by
        calc _ = U * diagonal l * (star U * U) * diagonal l * star U := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [u1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, u1, Matrix.one_mul]
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal] at h1
    have h2 : (X * X).trace = ∑ i, ∑ j, X i j ^ 2 := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : X j i = X i j := congrFun (congrFun hX i) j
      rw [this, sq]
    rw [← h2, h1]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  have e3 : (1 + X).det = ∏ k, (1 + l k) := by
    have h1 : 1 + X = U * diagonal (fun k => 1 + l k) * star U := by
      have h2 : diagonal (fun k => 1 + l k) = 1 + diagonal l := by
        rw [← Matrix.diagonal_one, Matrix.diagonal_add]
      rw [h2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, u2, ← hs]
    rw [h1, Matrix.det_mul, mul_comm, ← Matrix.det_mul, ← Matrix.mul_assoc, u1, Matrix.one_mul,
      Matrix.det_diagonal]
  have e4 : ∀ k, |l k| ≤ N * ε := fun k => by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc l k ^ 2 ≤ ∑ k, l k ^ 2 :=
          Finset.single_le_sum (f := fun k => l k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      _ = ∑ i, ∑ j, X i j ^ 2 := e2.symm
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, ε ^ 2 := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i j) 2
      _ = (N * ε) ^ 2 := by simp; ring
  have e5 : ∀ k, 0 < 1 + l k := fun k => by
    have := (abs_le.1 (e4 k)).1; linarith
  refine ⟨e3 ▸ Finset.prod_pos fun k _ => e5 k, ?_⟩
  rw [e1, e2, e3, Real.log_prod fun k _ => (e5 k).ne']
  have e6 : ∀ k, l k - l k ^ 2 / 2 - 2 * (N * ε) ^ 3 ≤ Real.log (1 + l k) := fun k => by
    refine le_trans ?_ (log_low ((e4 k).trans hN))
    have := pow_le_pow_left₀ (abs_nonneg _) (e4 k) 3
    linarith
  have e7 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e6 k
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div] at e7
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e7
  linarith

/-- the determinant with a first order term -/
theorem mat_low {Y B : Matrix (Fin N) (Fin N) ℝ} (hYs : Yᵀ = Y) {t : ℝ} (ht : |t| ≤ 1 / 2)
    (y2 : ∀ i j, |Y i j + 2 * t * B i j| ≤ 68 * t ^ 2) (y3 : ∀ i j, |B i j| ≤ 1)
    (hN : N * (36 * |t|) ≤ 1 / 2) : 0 < (1 + Y).det ∧
    ∑ i, Y i i - 2 * t ^ 2 * ∑ i, ∑ j, B i j ^ 2 -
      (1292 * N ^ 2 + 2 * N * (36 * N) ^ 3) * |t| ^ 3 ≤ Real.log (1 + Y).det := by
  have t2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  have ht0 := abs_nonneg t
  have t3 : t ^ 2 ≤ |t| / 2 := by rw [t2]; nlinarith
  have y4 : ∀ i j, |Y i j| ≤ 36 * |t| := fun i j => by
    have h1 : Y i j = (Y i j + 2 * t * B i j) - 2 * t * B i j := by ring
    rw [h1]
    refine (abs_sub _ _).trans ?_
    have h2 : |2 * t * B i j| ≤ 2 * |t| := by
      rw [abs_mul, abs_mul, abs_two]
      nlinarith [y3 i j, abs_nonneg t]
    linarith [y2 i j]
  have y5 : ∀ i j, Y i j ^ 2 ≤ 4 * t ^ 2 * B i j ^ 2 + 2584 * |t| ^ 3 := fun i j => by
    set r := Y i j + 2 * t * B i j with hr
    set s := B i j
    have h1 : Y i j = r - 2 * t * s := by rw [hr]; ring
    have h2 := y2 i j
    have h3 := y3 i j
    rw [h1]
    have h4 : (r - 2 * t * s) ^ 2 = 4 * t ^ 2 * s ^ 2 + (r ^ 2 - 4 * (t * s * r)) := by ring
    have h5 : |t * s * r| ≤ |t| * (68 * t ^ 2) := by
      rw [abs_mul, abs_mul]
      refine mul_le_mul ?_ h2 (abs_nonneg _) ht0
      nlinarith
    have h6 : r ^ 2 ≤ (68 * t ^ 2) ^ 2 := by
      rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h7 := (abs_le.1 h5).1
    have h8 : |t| ^ 4 ≤ |t| ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left ht (pow_nonneg ht0 3)
      calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
        _ ≤ _ := by linarith
    have h9 : (68 * t ^ 2) ^ 2 = 4624 * |t| ^ 4 := by rw [t2]; ring
    have h10 : |t| * (68 * t ^ 2) = 68 * |t| ^ 3 := by rw [t2]; ring
    rw [h9] at h6; rw [h10] at h7
    rw [h4]; linarith
  obtain ⟨d1, d2⟩ := logdet_low hYs (by positivity) y4 hN
  refine ⟨d1, le_trans ?_ d2⟩
  have s2 : ∑ i, ∑ j, Y i j ^ 2 ≤
      4 * t ^ 2 * ∑ i, ∑ j, B i j ^ 2 + N ^ 2 * (2584 * |t| ^ 3) := by
    calc _ ≤ ∑ i : Fin N, ∑ j : Fin N, (4 * t ^ 2 * B i j ^ 2 + 2584 * |t| ^ 3) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => y5 i j
      _ = _ := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  have s3 : 2 * (N : ℝ) * (N * (36 * |t|)) ^ 3 = 2 * N * (36 * N) ^ 3 * |t| ^ 3 := by ring
  rw [s3]
  linarith

end Mat

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface Sat19Com Sat17

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

/-- the classes of `𝒱_a` -/
noncomputable def Va : (Fin C.mc.V₀.N → ℝ) →ₗ[ℝ] Wd g m where
  toFun a := C.inc (C.mc.V₀.vec a 0)
  map_add' a b := by
    rw [Sat18Com.VModel₁.vec, Sat18Com.VModel₁.vec, Sat18Com.VModel₁.vec, ← map_add, ← map_add,
      Prod.mk_add_mk, add_zero]
  map_smul' r a := by
    rw [Sat18Com.VModel₁.vec, Sat18Com.VModel₁.vec, RingHom.id_apply, ← map_smul, ← map_smul,
      Prod.smul_mk, smul_zero]

lemma Va_inj (p : C.mc.Mt) {a : Fin C.mc.V₀.N → ℝ} (h : FL C p (Va C a) = 0) : a = 0 :=
  (C.inc_K_iff a 0).1 ((FL_ker C p _).1 h)

/-- the Gram matrix of the Hodge norm on `𝒱_a` -/
noncomputable def Gm (p : C.mc.Mt) : Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ :=
  Matrix.of fun i j => inner ℝ (FL C p (Va C (Pi.single i 1))) (FL C p (Va C (Pi.single j 1)))

/-- the logarithm of its determinant -/
noncomputable def ph (p : C.mc.Mt) : ℝ := Real.log (Gm C p).det

lemma Gm_form (p : C.mc.Mt) (a b : Fin C.mc.V₀.N → ℝ) :
    a ⬝ᵥ (Gm C p *ᵥ b) = inner ℝ (FL C p (Va C a)) (FL C p (Va C b)) := by
  have h : ∀ a : Fin C.mc.V₀.N → ℝ, FL C p (Va C a) =
      ∑ i, a i • FL C p (Va C (Pi.single i 1)) := fun a => by
    conv_lhs => rw [pi_eq_sum_univ' a]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul]
  rw [h a, h b, sum_inner]
  simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct, mulVec, Gm,
    Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma Gm_cont : Continuous (Gm C) :=
  continuous_matrix fun _ _ => FL_cont C _ _

/-- the Gram matrix in another basis -/
lemma Gm_basis (p : C.mc.Mt) (M : Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ) (i j) :
    (Mᵀ * Gm C p * M) i j = inner ℝ (FL C p (Va C (Mᵀ i))) (FL C p (Va C (Mᵀ j))) := by
  rw [← Gm_form]
  simp only [Matrix.mul_apply, dotProduct, mulVec, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- an orthonormal basis of `𝒱_a` at `p` -/
theorem ex_basis (p : C.mc.Mt) : ∃ M : Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ,
    Orthonormal ℝ (fun i => FL C p (Va C (Mᵀ i))) ∧ IsUnit M.det := by
  let Φ : (Fin C.mc.V₀.N → ℝ) →ₗ[ℝ] Lp ℂ 2 (nu C p) := FL C p ∘ₗ Va C
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun a h => Va_inj C p h
  have hd : Module.finrank ℝ (LinearMap.range Φ) = C.mc.V₀.N := by
    rw [LinearMap.finrank_range_of_inj hΦ, Module.finrank_fin_fun]
  let b := (stdOrthonormalBasis ℝ (LinearMap.range Φ)).reindex (finCongr hd)
  choose a ha using fun i => (b i).2
  have h1 : Orthonormal ℝ fun i => FL C p (Va C (a i)) := by
    have h2 := b.orthonormal.comp_linearIsometry (LinearMap.range Φ).subtypeₗᵢ
    have h3 : (fun i => FL C p (Va C (a i))) = (LinearMap.range Φ).subtypeₗᵢ ∘ b :=
      funext fun i => ha i
    rw [h3]; exact h2
  refine ⟨(Matrix.of a)ᵀ, h1, ?_⟩
  have h2 : ((Matrix.of a)ᵀ)ᵀ * Gm C p * (Matrix.of a)ᵀ = 1 := by
    ext i j
    rw [Gm_basis, Matrix.one_apply]
    exact (orthonormal_iff_ite.1 h1) i j
  exact Matrix.isUnit_det_of_left_inverse h2

/-- the increments of `ph` in an orthonormal basis -/
theorem ph_sub (p q : C.mc.Mt) {M : Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ}
    (hM : Orthonormal ℝ (fun i => FL C p (Va C (Mᵀ i)))) (hu : IsUnit M.det)
    (h : 0 < (Mᵀ * Gm C q * M).det) : ph C q - ph C p = Real.log (Mᵀ * Gm C q * M).det := by
  have h2 : Mᵀ * Gm C p * M = 1 := by
    ext i j
    rw [Gm_basis, Matrix.one_apply]
    exact (orthonormal_iff_ite.1 hM) i j
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at h ⊢
  have hn := hu.ne_zero
  have hp : (Gm C p).det ≠ 0 := fun h0 => by rw [h0] at h3; simp at h3
  have hq : (Gm C q).det ≠ 0 := fun h0 => by rw [h0] at h; simp at h
  have h4 := congrArg Real.log h3
  rw [Real.log_mul (mul_ne_zero hn hp) hn, Real.log_mul hn hp, Real.log_one] at h4
  rw [Real.log_mul (mul_ne_zero hn hq) hn, Real.log_mul hn hq]
  unfold ph
  linarith

/-! ### The second variation of the determinant -/

section Second

variable {p : C.mc.Mt} {t : ℝ} {c : Lp ℂ 2 (nu C p) →ₗ[ℝ] Lp ℂ 2 (nu C p)}

/-- polarization of the first order expansion -/
lemma polar (hc : CJ c (iL (nu C p))) {q : C.mc.Mt}
    (h : ∀ v, |‖FL C q v‖ ^ 2 - ‖FL C p v‖ ^ 2 + 2 * t * inner ℝ (c (FL C p v)) (FL C p v)| ≤
      68 * t ^ 2 * ‖FL C p v‖ ^ 2) {u v : Wd g m} (hu : ‖FL C p u‖ = 1) (hv : ‖FL C p v‖ = 1) :
    |inner ℝ (FL C q u) (FL C q v) - inner ℝ (FL C p u) (FL C p v) +
      2 * t * inner ℝ (c (FL C p u)) (FL C p v)| ≤ 68 * t ^ 2 := by
  have h1 := h (u + v)
  have h2 := h (u - v)
  have hs : inner ℝ (c (FL C p v)) (FL C p u) = inner ℝ (c (FL C p u)) (FL C p v) := by
    rw [hc.cs, real_inner_comm]
  simp only [map_add, map_sub, norm_add_sq_real, norm_sub_sq_real, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, hu, hv, hs] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- the determinant at a neighbouring point -/
theorem det_one (hc : CJ c (iL (nu C p))) (hi : ∀ x, ‖c x‖ ≤ ‖x‖) {q : C.mc.Mt}
    (ht : |t| ≤ 1 / 2)
    (h : ∀ v, |‖FL C q v‖ ^ 2 - ‖FL C p v‖ ^ 2 + 2 * t * inner ℝ (c (FL C p v)) (FL C p v)| ≤
      68 * t ^ 2 * ‖FL C p v‖ ^ 2) {M : Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ}
    (hM : Orthonormal ℝ (fun i => FL C p (Va C (Mᵀ i)))) (hu : IsUnit M.det)
    (hN : C.mc.V₀.N * (36 * |t|) ≤ 1 / 2) :
    ∑ i, (‖FL C q (Va C (Mᵀ i))‖ ^ 2 - 1) -
      2 * t ^ 2 * ∑ i, ∑ j, inner ℝ (c (FL C p (Va C (Mᵀ i)))) (FL C p (Va C (Mᵀ j))) ^ 2 -
      (1292 * C.mc.V₀.N ^ 2 + 2 * C.mc.V₀.N * (36 * C.mc.V₀.N) ^ 3) * |t| ^ 3 ≤
        ph C q - ph C p := by
  have ho := orthonormal_iff_ite.1 hM
  have y1 : ∀ i j, (Mᵀ * Gm C q * M - 1) i j =
      inner ℝ (FL C q (Va C (Mᵀ i))) (FL C q (Va C (Mᵀ j))) -
        inner ℝ (FL C p (Va C (Mᵀ i))) (FL C p (Va C (Mᵀ j))) := fun i j => by
    rw [Matrix.sub_apply, Gm_basis, Matrix.one_apply, ho i j]
  have hYs : (Mᵀ * Gm C q * M - 1)ᵀ = Mᵀ * Gm C q * M - 1 := by
    ext i j
    rw [Matrix.transpose_apply, y1, y1, real_inner_comm,
      real_inner_comm (FL C p (Va C (Mᵀ i)))]
  obtain ⟨d1, d2⟩ := mat_low hYs
    (B := Matrix.of fun i j => inner ℝ (c (FL C p (Va C (Mᵀ i)))) (FL C p (Va C (Mᵀ j)))) ht
    (fun i j => by rw [y1]; exact polar C hc h (hM.1 i) (hM.1 j))
    (fun i j => by
      refine (abs_real_inner_le_norm (c (FL C p (Va C (Mᵀ i))))
        (FL C p (Va C (Mᵀ j)))).trans ?_
      have h1 := hi (FL C p (Va C (Mᵀ i)))
      have h2 : ‖FL C p (Va C (Mᵀ i))‖ = 1 := hM.1 i
      have h3 : ‖FL C p (Va C (Mᵀ j))‖ = 1 := hM.1 j
      rw [h2] at h1; rw [h3, mul_one]; exact h1) hN
  rw [add_sub_cancel] at d1 d2
  rw [ph_sub C p q hM hu d1]
  refine le_trans (le_of_eq ?_) d2
  have s1 : ∑ i, (Mᵀ * Gm C q * M - 1) i i = ∑ i, (‖FL C q (Va C (Mᵀ i))‖ ^ 2 - 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [y1, ho i i, real_inner_self_eq_norm_sq]; simp
  rw [s1]; rfl

end Second

/-- the constant of the second variation -/
noncomputable def cN (N : ℕ) : ℝ :=
  528 * N + 4 * (1292 * N ^ 2 + 2 * N * (36 * N) ^ 3)

/-- the defect of the bound of Bessel -/
noncomputable def bes (p : C.mc.Mt) (M : Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ)
    (k : Lp ℂ 2 (nu C p)) : ℝ := ‖k‖ ^ 2 - ∑ j, inner ℝ k (FL C p (Va C (Mᵀ j))) ^ 2

lemma bes_eq (p : C.mc.Mt) {M : Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ}
    (hM : Orthonormal ℝ (fun i => FL C p (Va C (Mᵀ i)))) (k : Lp ℂ 2 (nu C p)) :
    bes C p M k = ‖k - ∑ j, inner ℝ k (FL C p (Va C (Mᵀ j))) • FL C p (Va C (Mᵀ j))‖ ^ 2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq
    (∑ j, inner ℝ k (FL C p (Va C (Mᵀ j))) • FL C p (Va C (Mᵀ j))), hM.inner_sum]
  simp only [inner_sum, real_inner_smul_right, bes, RCLike.conj_to_real]
  simp only [← sq]
  ring

/-- no defect: the vector is in the span of `𝒱_a` -/
lemma bes_zero (p : C.mc.Mt) {M : Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ}
    (hM : Orthonormal ℝ (fun i => FL C p (Va C (Mᵀ i)))) {k : Lp ℂ 2 (nu C p)}
    (h : bes C p M k ≤ 0) : ∃ b, k = FL C p (Va C b) := by
  rw [bes_eq C p hM] at h
  have h1 : k - ∑ j, inner ℝ k (FL C p (Va C (Mᵀ j))) • FL C p (Va C (Mᵀ j)) = 0 := by
    have := pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h (sq_nonneg _))
    exact norm_eq_zero.1 this
  refine ⟨∑ j, inner ℝ k (FL C p (Va C (Mᵀ j))) • Mᵀ j, ?_⟩
  simp only [map_sum, map_smul]
  exact sub_eq_zero.1 h1

/-- **the second variation of the determinant of the Hodge norm** along the four directions
`a_{± t}`, `a_{± t} r_{π/4}` -/
theorem det_low (p : C.mc.Mt) {M : Matrix (Fin C.mc.V₀.N) (Fin C.mc.V₀.N) ℝ}
    (hM : Orthonormal ℝ (fun i => FL C p (Va C (Mᵀ i)))) (hu : IsUnit M.det) {t : ℝ}
    (ht : |t| ≤ 1 / 2) (hN : C.mc.V₀.N * (36 * |t|) ≤ 1 / 2) :
    4 * t ^ 2 * ∑ i, (bes C p M (Kk C p (Va C (Mᵀ i))) +
      bes C p M (iL (nu C p) (Kk C p (Va C (Mᵀ i))))) - cN C.mc.V₀.N * |t| ^ 3 ≤
      ph C (SL2.aSL t • p) + ph C (SL2.aSL (-t) • p) + ph C (SL2.aSL t • r₀ • p) +
        ph C (SL2.aSL (-t) • r₀ • p) - 4 * ph C p := by
  have ht' : |-t| ≤ 1 / 2 := by rwa [abs_neg]
  have hN' : C.mc.V₀.N * (36 * |-t|) ≤ 1 / 2 := by rwa [abs_neg]
  have hc1 : ∀ x, ‖cL (nu C p) x‖ ≤ ‖x‖ := fun x =>
    abs_le_of_sq_le_sq' (cj.norm_c x).le (norm_nonneg _) |>.2
  have hc2 : ∀ x, ‖(iL (nu C p) ∘ₗ cL (nu C p)) x‖ ≤ ‖x‖ := fun x =>
    abs_le_of_sq_le_sq' ((cj2 C p).norm_c x).le (norm_nonneg _) |>.2
  have d1 := det_one C cj hc1 ht (first1 C ht p) hM hu hN
  have d2 := det_one C cj hc1 ht' (first1 C ht' p) hM hu hN'
  have d3 := det_one C (cj2 C p) hc2 ht (first2 C ht p) hM hu hN
  have d4 := det_one C (cj2 C p) hc2 ht' (first2 C ht' p) hM hu hN'
  rw [abs_neg, neg_sq] at d2 d4
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => sum_low C ht p (Va C (Mᵀ i))
  have hn : ∀ i, ‖FL C p (Va C (Mᵀ i))‖ = 1 := hM.1
  have k1 : ∀ i j, inner ℝ (cL (nu C p) (FL C p (Va C (Mᵀ i)))) (FL C p (Va C (Mᵀ j))) =
      inner ℝ (Kk C p (Va C (Mᵀ i))) (FL C p (Va C (Mᵀ j))) := fun i j => by
    have h1 := FL_perp C p (Va C (Mᵀ j)) _ (pE_mem (exF (nu_spec C p))
      (cL (nu C p) (FL C p (Va C (Mᵀ i)))))
    have h2 := FL_perp C p (Va C (Mᵀ j)) _ (pE_mem (exF (nu_spec C p))
      (iL (nu C p) (cL (nu C p) (FL C p (Va C (Mᵀ i))))))
    have h1a := (real_inner_comm _ _).trans h1.1; have h2a := (real_inner_comm _ _).trans h2.2
    rw [Kk, inner_add_left, inner_sub_left, h1a, iL_apply (pE _ _), h2a]
    ring
  have k2 : ∀ i j, inner ℝ ((iL (nu C p) ∘ₗ cL (nu C p)) (FL C p (Va C (Mᵀ i))))
      (FL C p (Va C (Mᵀ j))) =
      inner ℝ (iL (nu C p) (Kk C p (Va C (Mᵀ i)))) (FL C p (Va C (Mᵀ j))) := fun i j => by
    have h1 := FL_perp C p (Va C (Mᵀ j)) _ (pE_mem (exF (nu_spec C p))
      (cL (nu C p) (FL C p (Va C (Mᵀ i)))))
    have h2 := FL_perp C p (Va C (Mᵀ j)) _ (pE_mem (exF (nu_spec C p))
      (iL (nu C p) (cL (nu C p) (FL C p (Va C (Mᵀ i))))))
    have h1a := (real_inner_comm _ _).trans h1.2; have h2a := (real_inner_comm _ _).trans h2.1
    rw [Kk, map_add, map_sub, (cj (ν := nu C p)).J2, inner_add_left, inner_sub_left, inner_neg_left,
      h2a, iL_apply (pE _ _), h1a]
    simp
  simp only [k1] at d1 d2
  simp only [k2] at d3 d4
  simp only [bes, (cj (ν := nu C p)).norm_J, hn, one_pow, mul_one, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hs d1 d2 d3 d4 ⊢
  unfold cN
  linarith

end Sat19St
end RationalBilliards
