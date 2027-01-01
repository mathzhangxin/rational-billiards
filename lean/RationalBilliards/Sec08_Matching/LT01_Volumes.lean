/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.HyperplaneVolumes
import RationalBilliards.Sec11_Relative.Forecast
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# The length test of Lemmas 8.8 and 10.2, I: the volumes

Paper, tex 3518–3535. A `(k-1)`-vector of the `k`-plane `F` is written as the contraction of a
volume wedge with a covector `c` of `F`; in a frame of `F` its squared norm after transport is
`hypVolSq (T E) c`, `E` the frame, `T` the matrix of the transport. This file proves (algebra):

* `volG`: the same number as a function of the Gram matrix `S = (TE)ᵀ (TE)` (the pull-back of the
  terminal Hodge norm to the frame), continuous in `S` and `c` (`continuous_volG`), with the change
  of frame `volG_conj`;
* `sqrt_hypVolSq_expansion`: "In the expansion for `𝖡x` replace `v_*` by `q_j` in the volume wedge"
  (tex 3526–3532): `‖Λ^{k-1}T ι_c(q ∧ p_G)‖ ≤ |c(q)| ‖Λ^{k-1}T‖ ‖p_G‖ + ‖T q‖ ‖Λ^{k-2}T‖ ‖c -
  c(q)ω‖`;
* `upper_of_bounds`: the display tex 3528–3533, `‖𝒯_R 𝖡x‖ ≤ C e^{Λ_{k-1}R}(ζ e^{εR} +
  e^{-(λ_{k-1}-λ_k-2ε)R})`, from the prefix bound for `q_j` and the exterior bounds of degrees
  `k-1`, `k-2` at time `R`.

Everything here is proved for arbitrary matrices; no hypothesis on a stratum enters.
-/

open Matrix Set

namespace RationalBilliards
namespace Thm18.Sat9Len

open MixedCase RelDirections

variable {d k : ℕ}

/-! ### The Gram form -/

/-- the squared norm of the `(k-1)`-vector dual to the covector `φ` in the inner product with Gram
matrix `S` on the frame -/
def volG (S : Matrix (Fin k) (Fin k) ℝ) (φ : Fin k → ℝ) : ℝ := φ ⬝ᵥ S.adjugate *ᵥ φ

lemma hypVolSq_eq_volG (X : Matrix (Fin d) (Fin k) ℝ) (φ : Fin k → ℝ) :
    hypVolSq X φ = volG (X.transpose * X) φ := rfl

lemma continuous_volG :
    Continuous fun p : Matrix (Fin k) (Fin k) ℝ × (Fin k → ℝ) => volG p.1 p.2 := by
  unfold volG
  exact continuous_snd.dotProduct (continuous_fst.matrix_adjugate.matrix_mulVec continuous_snd)

/-- change of the frame of the plane: `volG (gᵀ S g) (gᵀ φ) = det(g)² volG S φ` -/
theorem volG_conj (S g : Matrix (Fin k) (Fin k) ℝ) (φ : Fin k → ℝ) :
    volG (g.transpose * S * g) (g.transpose *ᵥ φ) = g.det ^ 2 * volG S φ := by
  have h1 : g * g.adjugate = g.det • (1 : Matrix (Fin k) (Fin k) ℝ) := Matrix.mul_adjugate g
  have h2 : g.transpose.adjugate * g.transpose = g.det • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    rw [Matrix.adjugate_mul, Matrix.det_transpose]
  unfold volG
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h1]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  ring

/-- transport of a hyperplane volume in an arbitrary frame: at most the exterior norm of degree
`k-1` -/
theorem hypVolSq_mul_le {l : ℕ} (hkl : l + 1 = k) (T : Matrix (Fin d) (Fin d) ℝ)
    (E : Matrix (Fin d) (Fin k) ℝ) (φ : Fin k → ℝ) :
    hypVolSq (T * E) φ ≤ extNormSq l T * hypVolSq E φ := by
  by_cases hφ : φ = 0
  · rw [hφ, hypVolSq_zero, hypVolSq_zero, mul_zero]
  obtain ⟨i, hi⟩ : ∃ i, φ i ≠ 0 := by
    by_contra h
    exact hφ (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  have hφφ : 0 < φ ⬝ᵥ φ := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (φ i))
    fun h => hφ (dotProduct_self_eq_zero.1 h.symm)
  have hg : 0 < gramDet (hypFrame hkl φ i) := by
    rw [gramDet_hypFrame hkl φ i hi]
    exact div_pos hφφ (by positivity)
  have h1 := hypVolSq_mul_gramDet hkl (T * E) φ _ (vecMul_hypFrame hkl φ i hi)
  have h2 := hypVolSq_mul_gramDet hkl E φ _ (vecMul_hypFrame hkl φ i hi)
  have h3 := gramDet_mul_le_extNormSq T (E * hypFrame hkl φ i)
  rw [Matrix.mul_assoc] at h1
  refine le_of_mul_le_mul_right ?_ hg
  rw [h1, mul_assoc, h2]
  calc φ ⬝ᵥ φ * gramDet (T * (E * hypFrame hkl φ i))
      ≤ φ ⬝ᵥ φ * (extNormSq l T * gramDet (E * hypFrame hkl φ i)) :=
        mul_le_mul_of_nonneg_left h3 hφφ.le
    _ = _ := by ring

/-! ### Replacing the quotient representative in the volume wedge -/

/-- `m` orthonormal vectors of `ℝ^{m+2}` orthogonal to two given ones -/
theorem exists_orthonormal_perp {m : ℕ} (q ψ : Fin (m + 2) → ℝ) :
    ∃ H : Matrix (Fin (m + 2)) (Fin m) ℝ, H.transpose * H = 1 ∧ H.transpose *ᵥ q = 0 ∧
      H.transpose *ᵥ ψ = 0 := by
  set W : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 2))) :=
    Submodule.span ℝ {WithLp.toLp 2 q, WithLp.toLp 2 ψ} with hW
  have h1 : Module.finrank ℝ W ≤ 2 := by
    have h := finrank_span_finset_le_card (R := ℝ)
      ({WithLp.toLp 2 q, WithLp.toLp 2 ψ} : Finset (EuclideanSpace ℝ (Fin (m + 2))))
    rw [Finset.coe_insert, Finset.coe_singleton] at h
    exact h.trans Finset.card_le_two
  have h2 : m ≤ Module.finrank ℝ Wᗮ := by
    have h := W.finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin] at h
    omega
  obtain ⟨b, hb1, hb2⟩ : ∃ b : Fin m → EuclideanSpace ℝ (Fin (m + 2)),
      (∀ i j, inner ℝ (b i) (b j) = if i = j then (1 : ℝ) else 0) ∧
      ∀ v ∈ W, ∀ j, inner ℝ v (b j) = (0 : ℝ) := by
    refine ⟨fun j => (stdOrthonormalBasis ℝ Wᗮ (Fin.castLE h2 j) : EuclideanSpace ℝ _),
      fun i j => ?_, fun v hv j => (Submodule.mem_orthogonal W _).1 (Subtype.prop _) v hv⟩
    have h := orthonormal_iff_ite.1 (stdOrthonormalBasis ℝ Wᗮ).orthonormal (Fin.castLE h2 i)
      (Fin.castLE h2 j)
    rw [Submodule.coe_inner] at h
    simpa only [(Fin.castLE_injective h2).eq_iff] using h
  have hin : ∀ x y : EuclideanSpace ℝ (Fin (m + 2)), inner ℝ x y = ∑ i, y i * x i := fun x y => by
    simp [PiLp.inner_apply]
  refine ⟨Matrix.of fun i j => b j i, ?_, ?_, ?_⟩
  · ext i j
    have h := hb1 j i
    rw [hin] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [h]
    simp only [eq_comm]
  · funext j
    have h := hb2 _ (Submodule.subset_span (Set.mem_insert _ _)) j
    rw [hin] at h
    exact h
  · funext j
    have h := hb2 _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)) j
    rw [hin] at h
    exact h

/-- **the term containing `q_j` as a factor**: if the covector `ψ` vanishes on `q`, the
`(k-1)`-vector dual to `ψ` is `q ∧ (a (k-2)`-vector), and its transport is at most `‖T q‖
‖Λ^{k-2}T‖` -/
theorem hypVolSq_le_of_dot_eq_zero {m : ℕ} (T : Matrix (Fin d) (Fin d) ℝ)
    (E : Matrix (Fin d) (Fin (m + 2)) ℝ) (q ψ : Fin (m + 2) → ℝ) (h0 : ψ ⬝ᵥ q = 0) {Ce : ℝ}
    (hE : ∀ H : Matrix (Fin (m + 2)) (Fin m) ℝ, H.transpose * H = 1 → gramDet (E * H) ≤ Ce) :
    hypVolSq (T * E) ψ * (q ⬝ᵥ q) ≤
      (ψ ⬝ᵥ ψ) * (extNormSq m T * Ce * ((T *ᵥ (E *ᵥ q)) ⬝ᵥ (T *ᵥ (E *ᵥ q)))) := by
  obtain ⟨H, hH, hHq, hHψ⟩ := exists_orthonormal_perp q ψ
  have hψψ : 0 ≤ ψ ⬝ᵥ ψ := Finset.sum_nonneg fun i _ => mul_self_nonneg (ψ i)
  have hK : Matrix.vecMul ψ (snocCol H q) = 0 := by
    funext j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [Matrix.vecMul, dotProduct] using h0
    · have h := congrFun hHψ j
      simpa [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using h
  have hgH : gramDet H = 1 := by rw [gramDet, hH, Matrix.det_one]
  have h1 := hypVolSq_mul_gramDet (l := m + 1) rfl (T * E) ψ _ hK
  have h2 : T * E * snocCol H q = snocCol (T * (E * H)) (T *ᵥ (E *ᵥ q)) := by
    ext a j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [snocCol_last, Matrix.mulVec_mulVec]
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
    · rw [snocCol_castSucc, ← Matrix.mul_assoc]
      simp [Matrix.mul_apply]
  rw [gramDet_snocCol_of_orth H q hHq, hgH, one_mul, h2] at h1
  rw [h1]
  refine mul_le_mul_of_nonneg_left ((gramDet_snocCol_le _ _).trans ?_) hψψ
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
  exact (gramDet_mul_le_extNormSq T (E * H)).trans
    (mul_le_mul_of_nonneg_left (hE H hH) (extNormSq_nonneg T))

/-- **"In the expansion for `𝖡x` replace `v_*` by `q_j` in the volume wedge"** (tex 3526–3532). `ω`
is the covector annihilating `G` with `ω(v_*) = 1`; since `q ≡ ± v_*` modulo `G`, `|ω(q)| = 1`; `c`
is the covector contracted with `q ∧ p_G`. -/
theorem sqrt_hypVolSq_expansion {m : ℕ} (T : Matrix (Fin d) (Fin d) ℝ)
    (E : Matrix (Fin d) (Fin (m + 2)) ℝ) (q ω c : Fin (m + 2) → ℝ) (hωq : |ω ⬝ᵥ q| = 1) {Ce : ℝ}
    (hE : ∀ H : Matrix (Fin (m + 2)) (Fin m) ℝ, H.transpose * H = 1 → gramDet (E * H) ≤ Ce) :
    Real.sqrt (hypVolSq (T * E) c) ≤
      |c ⬝ᵥ q| * (Real.sqrt (extNormSq (m + 1) T) * Real.sqrt (hypVolSq E ω)) +
      (eucl c + |c ⬝ᵥ q| * eucl ω) * eucl ω *
        (Real.sqrt (extNormSq m T) * Real.sqrt Ce * eucl (T *ᵥ (E *ᵥ q))) := by
  have hsq : (ω ⬝ᵥ q) * (ω ⬝ᵥ q) = 1 := by rw [← abs_mul_abs_self, hωq, one_mul]
  set a : ℝ := (c ⬝ᵥ q) * (ω ⬝ᵥ q) with ha
  have haa : |a| = |c ⬝ᵥ q| := by rw [ha, abs_mul, hωq, mul_one]
  set ψ : Fin (m + 2) → ℝ := c - a • ω with hψ
  have h0 : ψ ⬝ᵥ q = 0 := by
    rw [hψ, sub_dotProduct, smul_dotProduct, smul_eq_mul, ha, mul_assoc, hsq, mul_one, sub_self]
  have hc : c = a • ω + ψ := by rw [hψ]; abel
  have hωω : 1 ≤ eucl ω ^ 2 * (q ⬝ᵥ q) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ω q
    rw [eucl_sq]
    have e1 : ∑ i, ω i ^ 2 = ω ⬝ᵥ ω := Finset.sum_congr rfl fun i _ => by ring
    have e2 : ∑ i, q i ^ 2 = q ⬝ᵥ q := Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2] at h
    calc (1 : ℝ) = (ω ⬝ᵥ q) ^ 2 := by rw [sq, hsq]
      _ ≤ _ := h
  -- the first term
  have hT1 : Real.sqrt (hypVolSq (T * E) (a • ω)) ≤
      |c ⬝ᵥ q| * (Real.sqrt (extNormSq (m + 1) T) * Real.sqrt (hypVolSq E ω)) := by
    rw [hypVolSq_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, haa]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.sqrt_mul (extNormSq_nonneg T)]
    exact Real.sqrt_le_sqrt (hypVolSq_mul_le rfl T E ω)
  -- the second term
  have hψn : eucl ψ ≤ eucl c + |c ⬝ᵥ q| * eucl ω := by
    rw [hψ, sub_eq_add_neg, ← haa, ← eucl_smul, ← eucl_neg (a • ω)]
    exact eucl_add_le _ _
  have hCe : 0 ≤ Ce := by
    obtain ⟨H, hH, -⟩ := exists_orthonormal_perp q ψ
    exact (gramDet_nonneg _).trans (hE H hH)
  have hT2 : Real.sqrt (hypVolSq (T * E) ψ) ≤ eucl ψ * eucl ω *
      (Real.sqrt (extNormSq m T) * Real.sqrt Ce * eucl (T *ᵥ (E *ᵥ q))) := by
    have hx := extNormSq_nonneg (l := m) T
    refine Real.sqrt_le_iff.2 ⟨by have := eucl_nonneg ψ; have := eucl_nonneg ω;
                                  have := eucl_nonneg (T *ᵥ (E *ᵥ q)); positivity, ?_⟩
    have h := hypVolSq_le_of_dot_eq_zero T E q ψ h0 hE
    have hv := hypVolSq_nonneg (T * E) ψ
    calc hypVolSq (T * E) ψ ≤ hypVolSq (T * E) ψ * (eucl ω ^ 2 * (q ⬝ᵥ q)) :=
          le_mul_of_one_le_right hv hωω
      _ = eucl ω ^ 2 * (hypVolSq (T * E) ψ * (q ⬝ᵥ q)) := by ring
      _ ≤ eucl ω ^ 2 * ((ψ ⬝ᵥ ψ) *
          (extNormSq m T * Ce * ((T *ᵥ (E *ᵥ q)) ⬝ᵥ (T *ᵥ (E *ᵥ q))))) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hCe, eucl_sq ψ,
            eucl_sq (T *ᵥ (E *ᵥ q))]
          ring
  calc Real.sqrt (hypVolSq (T * E) c)
      ≤ Real.sqrt (hypVolSq (T * E) (a • ω)) + Real.sqrt (hypVolSq (T * E) ψ) := by
        conv_lhs => rw [hc]
        exact sqrt_hypVolSq_add_le _ _ _
    _ ≤ _ := by
        refine add_le_add hT1 (hT2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hψn (eucl_nonneg _)) ?_))
        have := eucl_nonneg (T *ᵥ (E *ᵥ q))
        positivity

/-- **The upper bound at a row with a witness** (tex 3528–3533): with the scalar residual `|c(q_j)|
≤ ζ ≤ 1`, the prefix bound `‖T_R q_j‖ ≤ C_q e^{(λ_k+ε)R}` (Corollary 5.9, tex 2067–2072) and the
exterior bounds `‖Λ^{k-1}T_R‖ ≤ e^{(Λ_{k-1}+ε)R}`, `‖Λ^{k-2}T_R‖ ≤ e^{(Λ_{k-2}+ε)R}`, `Λ_{k-1} =
Λ_{k-2} + λ_{k-1}`, and bounds `W, Cω, Cc` of the compact frame data, `‖𝒯_R 𝖡x‖ ≤ C e^{Λ_{k-1}R}(ζ
e^{εR} + e^{-(λ_{k-1}-λ_k-2ε)R})`. -/
theorem upper_of_bounds {m : ℕ} (T : Matrix (Fin d) (Fin d) ℝ)
    (E : Matrix (Fin d) (Fin (m + 2)) ℝ) (q ω c : Fin (m + 2) → ℝ) (hωq : |ω ⬝ᵥ q| = 1)
    {Ce W Cω Cc Cq ζ R ε Λ₁ Λ₂ lam₁ lam : ℝ}
    (hE : ∀ H : Matrix (Fin (m + 2)) (Fin m) ℝ, H.transpose * H = 1 → gramDet (E * H) ≤ Ce)
    (hW : Real.sqrt (hypVolSq E ω) ≤ W) (hCω : eucl ω ≤ Cω) (hCc : eucl c ≤ Cc)
    (hζ : |c ⬝ᵥ q| ≤ ζ) (hζ1 : ζ ≤ 1) (hΛ : Λ₁ = Λ₂ + lam₁) (hCq : 0 ≤ Cq)
    (hq : eucl (T *ᵥ (E *ᵥ q)) ≤ Cq * Real.exp ((lam + ε) * R))
    (h1 : extNormSq (m + 1) T ≤ Real.exp ((Λ₁ + ε) * R) ^ 2)
    (h2 : extNormSq m T ≤ Real.exp ((Λ₂ + ε) * R) ^ 2) :
    Real.sqrt (hypVolSq (T * E) c) ≤
      (W + (Cc + Cω) * Cω * (Real.sqrt Ce * Cq)) * Real.exp (Λ₁ * R) *
        (ζ * Real.exp (ε * R) + Real.exp (-((lam₁ - lam - 2 * ε) * R))) := by
  have hζ0 : 0 ≤ ζ := (abs_nonneg _).trans hζ
  have hW0 : 0 ≤ W := (Real.sqrt_nonneg _).trans hW
  have hω0 : 0 ≤ Cω := (eucl_nonneg _).trans hCω
  have hc0 : 0 ≤ Cc := (eucl_nonneg _).trans hCc
  have s1 : Real.sqrt (extNormSq (m + 1) T) ≤ Real.exp ((Λ₁ + ε) * R) :=
    Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, h1⟩
  have s2 : Real.sqrt (extNormSq m T) ≤ Real.exp ((Λ₂ + ε) * R) :=
    Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, h2⟩
  have e1 : Real.exp ((Λ₁ + ε) * R) = Real.exp (Λ₁ * R) * Real.exp (ε * R) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp ((Λ₂ + ε) * R) * Real.exp ((lam + ε) * R) =
      Real.exp (Λ₁ * R) * Real.exp (-((lam₁ - lam - 2 * ε) * R)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hΛ]; ring
  have t1 : |c ⬝ᵥ q| * (Real.sqrt (extNormSq (m + 1) T) * Real.sqrt (hypVolSq E ω)) ≤
      ζ * (Real.exp ((Λ₁ + ε) * R) * W) :=
    mul_le_mul hζ (mul_le_mul s1 hW (Real.sqrt_nonneg _) (Real.exp_pos _).le)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hζ0
  have t2 : (eucl c + |c ⬝ᵥ q| * eucl ω) * eucl ω *
        (Real.sqrt (extNormSq m T) * Real.sqrt Ce * eucl (T *ᵥ (E *ᵥ q))) ≤
      (Cc + Cω) * Cω * (Real.exp ((Λ₂ + ε) * R) * Real.sqrt Ce *
        (Cq * Real.exp ((lam + ε) * R))) := by
    have hr0 := eucl_nonneg (T *ᵥ (E *ᵥ q))
    have ho0 := eucl_nonneg ω
    have i1 : eucl c + |c ⬝ᵥ q| * eucl ω ≤ Cc + Cω := by
      have : |c ⬝ᵥ q| * eucl ω ≤ 1 * Cω :=
        mul_le_mul (hζ.trans hζ1) hCω ho0 zero_le_one
      linarith
    refine mul_le_mul (mul_le_mul i1 hCω ho0 (by positivity)) ?_ (by positivity) (by positivity)
    exact mul_le_mul (mul_le_mul_of_nonneg_right s2 (Real.sqrt_nonneg _)) hq hr0 (by positivity)
  refine (sqrt_hypVolSq_expansion T E q ω c hωq hE).trans ((add_le_add t1 t2).trans ?_)
  set X := Real.exp (Λ₁ * R)
  set Y := Real.exp (ε * R)
  set V := Real.exp (-((lam₁ - lam - 2 * ε) * R))
  have hB0 : 0 ≤ (Cc + Cω) * Cω * (Real.sqrt Ce * Cq) := by positivity
  have hX : 0 < X := Real.exp_pos _
  have hY : 0 < Y := Real.exp_pos _
  have hV : 0 < V := Real.exp_pos _
  calc ζ * (Real.exp ((Λ₁ + ε) * R) * W) + (Cc + Cω) * Cω * (Real.exp ((Λ₂ + ε) * R) *
        Real.sqrt Ce * (Cq * Real.exp ((lam + ε) * R)))
      = W * X * (ζ * Y) + (Cc + Cω) * Cω * (Real.sqrt Ce * Cq) *
          (Real.exp ((Λ₂ + ε) * R) * Real.exp ((lam + ε) * R)) := by rw [e1]; ring
    _ = W * X * (ζ * Y) + (Cc + Cω) * Cω * (Real.sqrt Ce * Cq) * (X * V) := by rw [e2]
    _ ≤ _ := by
        have p1 : 0 ≤ W * X * V := by positivity
        have p2 : 0 ≤ (Cc + Cω) * Cω * (Real.sqrt Ce * Cq) * X * (ζ * Y) := by positivity
        nlinarith

end Thm18.Sat9Len
end RationalBilliards
