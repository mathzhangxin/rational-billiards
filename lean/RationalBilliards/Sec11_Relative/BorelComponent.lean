/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GraphTestObjects

/-!
# A Borel component along `Q`

Paper, tex 4783-4788, 4799-4801.  At a retained source `V = D ⊕ C_j ⊕ Q`, and the displacement
`z ∈ Q` of a row is the component of `H x / d` along `D ⊕ C_j`.  The list model needs `z` as a Borel
function of the row.  Here it is given by a formula in the matrices of `D`, `C_j` and of the
orthogonal projection to `K`:
* `pin T v`: the solution of the normal equations `Tᵀ T y = Tᵀ v` in the range of `Tᵀ T`, the
limit of `(Tᵀ T + ε)⁻¹ Tᵀ v`; it is Borel in `(T, v)` (`measurable_pin`);
* `prW S`: the matrix of the orthogonal projection to the range of `S`;
* `qComp S Pk v`: the component along `W = range S` in `K ⊖ S₀`, `S₀ = W ∩ K` (`qComp_spec`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal Topology InnerProductSpace
namespace RationalBilliards
namespace Sat15Rel

open StageRelV6 StageGraphObjs DiscreteAssembly

variable {d : ℕ}

lemma mCLM_mul (M N : Matrix (Fin d) (Fin d) ℝ) (v : En d) :
    mCLM (M * N) v = mCLM M (mCLM N v) := by
  rw [mCLM_apply, mCLM_apply, mCLM_apply, Matrix.mulVec_mulVec]

lemma mCLM_add (M N : Matrix (Fin d) (Fin d) ℝ) (v : En d) :
    mCLM (M + N) v = mCLM M v + mCLM N v := by
  rw [mCLM_apply, mCLM_apply, mCLM_apply, Matrix.add_mulVec]; rfl

lemma mCLM_one (v : En d) : mCLM (1 : Matrix (Fin d) (Fin d) ℝ) v = v := by
  rw [mCLM_apply, Matrix.one_mulVec]

lemma mCLM_sub (M N : Matrix (Fin d) (Fin d) ℝ) (v : En d) :
    mCLM (M - N) v = mCLM M v - mCLM N v := by
  rw [mCLM_apply, mCLM_apply, mCLM_apply, Matrix.sub_mulVec]; rfl

lemma inner_mCLM (M : Matrix (Fin d) (Fin d) ℝ) (x y : En d) :
    ⟪mCLM M x, y⟫_ℝ = ⟪x, mCLM M.transpose y⟫_ℝ := by
  rw [mCLM_apply, mCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

lemma inner_gram (T : Matrix (Fin d) (Fin d) ℝ) (x y : En d) :
    ⟪mCLM (T.transpose * T) x, y⟫_ℝ = ⟪mCLM T x, mCLM T y⟫_ℝ := by
  rw [mCLM_mul, inner_mCLM, Matrix.transpose_transpose]

lemma gram_eq_zero {T : Matrix (Fin d) (Fin d) ℝ} {x : En d}
    (h : mCLM (T.transpose * T) x = 0) : mCLM T x = 0 := by
  have h1 := inner_gram T x x
  rw [h, inner_zero_left] at h1
  exact inner_self_eq_zero.1 h1.symm

/-- the normal equations are solvable in the range of `Tᵀ T` -/
lemma exists_normal (T : Matrix (Fin d) (Fin d) ℝ) (v : En d) :
    ∃ w : En d, mCLM (T.transpose * T) (mCLM (T.transpose * T) w) = mCLM T.transpose v := by
  -- the part of `v` in the range of `T`
  have key : ∀ (S : Matrix (Fin d) (Fin d) ℝ) (v : En d), ∃ y : En d,
      mCLM S.transpose (mCLM S y) = mCLM S.transpose v := fun S v => by
    obtain ⟨a, ha, r, hr, rfl⟩ :=
      Submodule.exists_add_mem_mem_orthogonal
        (K := LinearMap.range (mCLM S).toLinearMap) v
    obtain ⟨y, rfl⟩ := ha
    refine ⟨y, ?_⟩
    have h0 : mCLM S.transpose r = 0 := by
      refine (inner_self_eq_zero (𝕜 := ℝ)).1 ?_
      rw [inner_mCLM, Matrix.transpose_transpose, real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 hr _ ⟨_, rfl⟩
    rw [map_add, h0, add_zero]; rfl
  obtain ⟨y, hy⟩ := key T v
  obtain ⟨w, hw⟩ := key (T.transpose * T) y
  have hs : (T.transpose * T).transpose = T.transpose * T := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hs] at hw
  exact ⟨w, by rw [hw, mCLM_mul, hy]⟩

/-- the approximate solutions -/
noncomputable def tikN (T : Matrix (Fin d) (Fin d) ℝ) (v : En d) (n : ℕ) : En d :=
  mCLM (T.transpose * T + ((n : ℝ) + 1)⁻¹ • 1)⁻¹ (mCLM T.transpose v)

lemma tikN_eq (T : Matrix (Fin d) (Fin d) ℝ) (v : En d) (n : ℕ) :
    mCLM (T.transpose * T) (tikN T v n) + ((n : ℝ) + 1)⁻¹ • tikN T v n = mCLM T.transpose v := by
  have hε : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  have hu : IsUnit (T.transpose * T + ((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).det := by
    rw [← Matrix.isUnit_iff_isUnit_det]
    refine Matrix.isUnit_iff_isUnit_det _ |>.2 ?_
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : mCLM (T.transpose * T) (WithLp.toLp 2 x) + ((n : ℝ) + 1)⁻¹ • WithLp.toLp 2 x =
        (0 : En d) := by
      have h2 : mCLM (T.transpose * T + ((n : ℝ) + 1)⁻¹ • 1) (WithLp.toLp 2 x) = 0 := by
        rw [mCLM_apply]; simp only [hx]; rfl
      rw [mCLM_add, mCLM_smul, smul_apply, mCLM_one] at h2
      exact h2
    have h3 : ⟪mCLM (T.transpose * T) (WithLp.toLp 2 x) + ((n : ℝ) + 1)⁻¹ • WithLp.toLp 2 x,
        (WithLp.toLp 2 x : En d)⟫_ℝ = 0 := by rw [h1, inner_zero_left]
    rw [inner_add_left, inner_gram, inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h3
    have h4 : ‖(WithLp.toLp 2 x : En d)‖ ^ 2 = 0 := by
      have h5 : ((n : ℝ) + 1)⁻¹ * ‖(WithLp.toLp 2 x : En d)‖ ^ 2 ≤ 0 := by
        have : (starRingEnd ℝ) ((n : ℝ) + 1)⁻¹ = ((n : ℝ) + 1)⁻¹ := rfl
        rw [this] at h3
        nlinarith [sq_nonneg ‖mCLM T (WithLp.toLp 2 x)‖]
      nlinarith [sq_nonneg ‖(WithLp.toLp 2 x : En d)‖]
    have h5 : (WithLp.toLp 2 x : En d) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
    exact hx0 (congrArg WithLp.ofLp h5)
  have h1 : mCLM (T.transpose * T + ((n : ℝ) + 1)⁻¹ • 1) (tikN T v n) = mCLM T.transpose v := by
    rw [tikN, ← mCLM_mul, Matrix.mul_nonsing_inv _ hu, mCLM_one]
  rw [← h1, mCLM_add, mCLM_smul, smul_apply, mCLM_one]

lemma tik_tendsto (T : Matrix (Fin d) (Fin d) ℝ) (v : En d) :
    ∃ w, mCLM (T.transpose * T) (mCLM (T.transpose * T) w) = mCLM T.transpose v ∧
      Tendsto (tikN T v) atTop (𝓝 (mCLM (T.transpose * T) w)) := by
  obtain ⟨w, hw⟩ := exists_normal T v
  refine ⟨w, hw, ?_⟩
  set S := T.transpose * T with hS
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ n : ℕ, ‖tikN T v n - mCLM S w‖ ^ 2 ≤ ((n : ℝ) + 1)⁻¹ * ‖mCLM T w‖ ^ 2 := by
    intro n
    set e := ((n : ℝ) + 1)⁻¹ with he
    have he0 : 0 < e := by positivity
    set D := tikN T v n - mCLM S w with hD
    have h1 := tikN_eq T v n
    rw [← hw] at h1
    have h2 : mCLM S D + e • D = -(e • mCLM S w) := by
      have : mCLM S (tikN T v n) = mCLM S (mCLM S w) - e • tikN T v n := eq_sub_of_add_eq h1
      rw [hD, map_sub, this, smul_sub]; abel
    have h3 : ⟪mCLM S D + e • D, D⟫_ℝ = -(e * ⟪mCLM T w, mCLM T D⟫_ℝ) := by
      rw [h2, inner_neg_left, inner_smul_left, inner_gram]; rfl
    rw [inner_add_left, inner_gram, inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at h3
    have h4 : (starRingEnd ℝ) e = e := rfl
    rw [h4] at h3
    have h5 : -⟪mCLM T w, mCLM T D⟫_ℝ ≤ ‖mCLM T w‖ * ‖mCLM T D‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h6 : e * ‖D‖ ^ 2 ≤ e * (e * ‖mCLM T w‖ ^ 2) := by
      nlinarith [sq_nonneg (‖mCLM T D‖ - e * ‖mCLM T w‖), sq_nonneg (‖mCLM T D‖),
        mul_le_mul_of_nonneg_left h5 he0.le, sq_nonneg (e * ‖mCLM T w‖)]
    exact le_of_mul_le_mul_left h6 he0
  have h7 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ‖mCLM T w‖ ^ 2) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (‖mCLM T w‖ ^ 2)
    simpa [one_div] using this
  have h8 := squeeze_zero (fun n => sq_nonneg _) hb h7
  have h9 := h8.sqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using h9

/-- the solution of the normal equations in the range of `Tᵀ T` -/
noncomputable def pin (T : Matrix (Fin d) (Fin d) ℝ) (v : En d) : En d :=
  limUnder atTop (tikN T v)

lemma pin_tendsto (T : Matrix (Fin d) (Fin d) ℝ) (v : En d) :
    Tendsto (tikN T v) atTop (𝓝 (pin T v)) := by
  obtain ⟨w, -, h⟩ := tik_tendsto T v
  exact tendsto_nhds_limUnder ⟨_, h⟩

theorem pin_spec (T : Matrix (Fin d) (Fin d) ℝ) (v : En d) :
    (∃ w, pin T v = mCLM (T.transpose * T) w) ∧
      mCLM (T.transpose * T) (pin T v) = mCLM T.transpose v := by
  obtain ⟨w, h1, h⟩ := tik_tendsto T v
  have h2 := tendsto_nhds_unique (pin_tendsto T v) h
  exact ⟨⟨w, h2⟩, by rw [h2, h1]⟩

section Meas

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_mCLM {M : Ω → Matrix (Fin d) (Fin d) ℝ} (hM : Measurable M) {v : Ω → En d}
    (hv : Measurable v) : Measurable fun ω => mCLM (M ω) (v ω) := by
  have hc : Continuous fun x : Matrix (Fin d) (Fin d) ℝ × En d =>
      (WithLp.toLp 2 (x.1 *ᵥ WithLp.ofLp x.2) : En d) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))
  exact hc.measurable.comp (hM.prodMk hv)

lemma measurable_pin {T : Ω → Matrix (Fin d) (Fin d) ℝ} (hT : Measurable T) {v : Ω → En d}
    (hv : Measurable v) : Measurable fun ω => pin (T ω) (v ω) := by
  refine measurable_of_tendsto_metrizable (f := fun n ω => tikN (T ω) (v ω) n) (fun n => ?_)
    (tendsto_pi_nhds.2 fun ω => pin_tendsto _ _)
  have hTt : Measurable fun ω => (T ω).transpose :=
    (continuous_id.matrix_transpose).measurable.comp hT
  have h1 : Measurable fun ω => (T ω).transpose * T ω + ((n : ℝ) + 1)⁻¹ • 1 := by
    have hc : Continuous fun M : Matrix (Fin d) (Fin d) ℝ =>
        M.transpose * M + ((n : ℝ) + 1)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) :=
      ((continuous_id.matrix_transpose).matrix_mul continuous_id).add continuous_const
    exact hc.measurable.comp hT
  exact measurable_mCLM (StageTestsV4.measurable_matrix_inv.comp h1) (measurable_mCLM hTt hv)

end Meas

/-! ## The projection to the range -/

/-- the matrix of the orthogonal projection to the range of `S` -/
noncomputable def prW (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i k => WithLp.ofLp (mCLM S (pin S (EuclideanSpace.single k 1))) i

lemma mCLM_pin_eq (S : Matrix (Fin d) (Fin d) ℝ) (v : En d) :
    mCLM S (pin S v) = (LinearMap.range (mCLM S).toLinearMap).starProjection v := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (show mCLM S (pin S v) ∈ LinearMap.range (mCLM S).toLinearMap from ⟨pin S v, rfl⟩) ?_).symm
  refine (Submodule.mem_orthogonal _ _).2 ?_
  rintro _ ⟨u, rfl⟩
  show ⟪mCLM S u, v - mCLM S (pin S v)⟫_ℝ = 0
  rw [inner_mCLM, map_sub, ← mCLM_mul, (pin_spec S v).2, sub_self, inner_zero_right]

lemma mCLM_prW (S : Matrix (Fin d) (Fin d) ℝ) (v : En d) :
    mCLM (prW S) v = (LinearMap.range (mCLM S).toLinearMap).starProjection v := by
  have h : (mCLM (prW S)).toLinearMap =
      ((LinearMap.range (mCLM S).toLinearMap).starProjection : En d →L[ℝ] En d).toLinearMap := by
    refine (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext fun k => ?_
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    show mCLM (prW S) (EuclideanSpace.single k 1) = (LinearMap.range
      (mCLM S).toLinearMap).starProjection (EuclideanSpace.single k 1)
    rw [← mCLM_pin_eq, mCLM_apply]
    ext i
    simp [prW]
  exact congrArg (fun L : En d →ₗ[ℝ] En d => L v) h

lemma measurable_prW {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hS : Measurable S) : Measurable fun ω => prW (S ω) :=
  Measurable.of_eval_matrix _ fun i k => (measurable_pi_apply i).comp
    ((PiLp.continuous_ofLp 2 _).measurable.comp
      (measurable_mCLM hS (measurable_pin hS measurable_const)))

/-! ## The component -/

/-- the component of `v` along the range of `S`, in the range of the projection `Pk` -/
noncomputable def qComp (S Pk : Matrix (Fin d) (Fin d) ℝ) (v : En d) : En d :=
  pin ((1 - prW S) * Pk) v

theorem qComp_spec (S Pk : Matrix (Fin d) (Fin d) ℝ) {K S₀ : Submodule ℝ (En d)}
    (hK : ∀ v, mCLM Pk v = K.starProjection v) (hPt : Pk.transpose = Pk) (hSK : S₀ ≤ K)
    (hSW : S₀ ≤ LinearMap.range (mCLM S).toLinearMap) {v w q : En d}
    (hw : w ∈ LinearMap.range (mCLM S).toLinearMap) (hq : q ∈ K) (hv : v = w + q) :
    qComp S Pk v ∈ S₀ᗮ ⊓ K ∧ v - qComp S Pk v ∈ LinearMap.range (mCLM S).toLinearMap := by
  set W := LinearMap.range (mCLM S).toLinearMap with hW
  set T := (1 - prW S) * Pk with hT
  have hTa : ∀ x, mCLM T x = K.starProjection x - W.starProjection (K.starProjection x) :=
    fun x => by rw [hT, mCLM_mul, mCLM_sub, mCLM_one, mCLM_prW, hK]
  have hWs : (prW S).transpose = prW S := by
    have h1 : ∀ x y : En d, ⟪mCLM (prW S).transpose x, y⟫_ℝ = ⟪mCLM (prW S) x, y⟫_ℝ := fun x y => by
      rw [inner_mCLM, Matrix.transpose_transpose, mCLM_prW, mCLM_prW]
      exact (Submodule.inner_starProjection_left_eq_right _ _ _).symm
    have h2 : ∀ x, mCLM (prW S).transpose x = mCLM (prW S) x := fun x =>
      ext_inner_right ℝ (h1 x)
    ext i k
    have h3 := congrArg (fun u : En d => WithLp.ofLp u i) (h2 (EuclideanSpace.single k 1))
    simpa [mCLM_apply, Matrix.mulVec_single_one] using h3
  have hTt : ∀ x, mCLM T.transpose x = K.starProjection (x - W.starProjection x) := fun x => by
    rw [hT, Matrix.transpose_mul, hPt, Matrix.transpose_sub, Matrix.transpose_one, hWs, mCLM_mul,
      mCLM_sub, mCLM_one, mCLM_prW, hK]
  have hWW : ∀ x, x ∈ W → W.starProjection x = x := fun x hx =>
    Submodule.starProjection_eq_self_iff.2 hx
  have hKK : ∀ x, x ∈ K → K.starProjection x = x := fun x hx =>
    Submodule.starProjection_eq_self_iff.2 hx
  obtain ⟨⟨u, hu⟩, h2⟩ := pin_spec T v
  have hzK : pin T v ∈ K := by
    rw [hu, mCLM_mul, hTt]; exact Submodule.starProjection_apply_mem _ _
  have hz : qComp S Pk v = pin T v := rfl
  rw [hz]
  refine ⟨⟨(Submodule.mem_orthogonal _ _).2 fun s hs => ?_, hzK⟩, ?_⟩
  · rw [hu, real_inner_comm, inner_gram, hTa s, hKK s (hSK hs), hWW s (hSW hs), sub_self,
      inner_zero_right]
  · have h3 : mCLM (T.transpose * T) (pin T v - q) = 0 := by
      rw [map_sub, h2, mCLM_mul, hTt, hTt, hTa, hKK q hq, hv, ← map_sub]
      have e1 : W.starProjection (W.starProjection q) = W.starProjection q :=
        hWW _ (Submodule.starProjection_apply_mem _ _)
      have e2 : w + q - W.starProjection (w + q) - (q - W.starProjection q -
          W.starProjection (q - W.starProjection q)) = 0 := by
        rw [map_add, map_sub, hWW w hw, e1]; abel
      rw [e2, map_zero]
    have h4 := gram_eq_zero h3
    rw [hTa, hKK _ (K.sub_mem hzK hq), sub_eq_zero] at h4
    have h5 : pin T v - q ∈ W := by rw [h4]; exact Submodule.starProjection_apply_mem _ _
    have e : v - pin T v = w - (pin T v - q) := by rw [hv]; abel
    rw [e]; exact W.sub_mem hw h5

lemma measurable_qComp {Ω : Type*} [MeasurableSpace Ω] {S : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hS : Measurable S) (Pk : Matrix (Fin d) (Fin d) ℝ) {v : Ω → En d} (hv : Measurable v) :
    Measurable fun ω => qComp (S ω) Pk (v ω) := by
  refine measurable_pin ?_ hv
  have hc : Continuous fun M : Matrix (Fin d) (Fin d) ℝ => (1 - M) * Pk :=
    (continuous_const.sub continuous_id).matrix_mul continuous_const
  exact hc.measurable.comp (measurable_prW hS)

/-! ## The sum of two column spaces -/

/-- the matrix `A Aᵀ + B Bᵀ` -/
noncomputable def sumM {k l : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (B : Matrix (Fin d) (Fin l) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := A * A.transpose + B * B.transpose

/-- its range is the sum of the column spaces -/
theorem range_sumM {k l : ℕ} (A : Matrix (Fin d) (Fin k) ℝ) (B : Matrix (Fin d) (Fin l) ℝ) :
    LinearMap.range (mCLM (sumM A B)).toLinearMap = colSp A ⊔ colSp B := by
  have hs : (sumM A B).transpose = sumM A B := by
    rw [sumM, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose]
  have hle : LinearMap.range (mCLM (sumM A B)).toLinearMap ≤ colSp A ⊔ colSp B := by
    rintro _ ⟨x, rfl⟩
    show mCLM (sumM A B) x ∈ _
    rw [sumM, mCLM_add]
    refine Submodule.add_mem_sup (mem_colSp.2 ⟨A.transpose *ᵥ WithLp.ofLp x, ?_⟩)
      (mem_colSp.2 ⟨B.transpose *ᵥ WithLp.ofLp x, ?_⟩) <;>
    rw [mCLM_apply, Matrix.mulVec_mulVec]
  refine le_antisymm hle ?_
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (mCLM (sumM A B)).toLinearMap),
    Submodule.le_orthogonal_iff_le_orthogonal]
  intro x hx
  have h0 : mCLM (sumM A B) x = 0 := by
    refine ext_inner_right ℝ fun y => ?_
    rw [inner_mCLM, hs, inner_zero_left, real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 hx _ ⟨y, rfl⟩
  have h1 : WithLp.ofLp x ⬝ᵥ (sumM A B *ᵥ WithLp.ofLp x) = 0 := by
    have : sumM A B *ᵥ WithLp.ofLp x = 0 := congrArg WithLp.ofLp h0
    rw [this, dotProduct_zero]
  have h2 : ∀ {n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ), WithLp.ofLp x ⬝ᵥ ((M * M.transpose) *ᵥ
      WithLp.ofLp x) = (M.transpose *ᵥ WithLp.ofLp x) ⬝ᵥ (M.transpose *ᵥ WithLp.ofLp x) :=
    fun M => by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [sumM, Matrix.add_mulVec, dotProduct_add, h2, h2] at h1
  have hnn : ∀ {n : ℕ} (u : Fin n → ℝ), 0 ≤ u ⬝ᵥ u := fun u =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hA := hnn (A.transpose *ᵥ WithLp.ofLp x)
  have hB := hnn (B.transpose *ᵥ WithLp.ofLp x)
  have hA0 : A.transpose *ᵥ WithLp.ofLp x = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have hB0 : B.transpose *ᵥ WithLp.ofLp x = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have h3 : ∀ {n : ℕ} (M : Matrix (Fin d) (Fin n) ℝ), M.transpose *ᵥ WithLp.ofLp x = 0 →
      x ∈ (colSp M)ᗮ := fun M hM => (Submodule.mem_orthogonal _ _).2 fun u hu => by
    obtain ⟨c, hc⟩ := mem_colSp.1 hu
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hc, dotProduct_comm,
      ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, hM, dotProduct_zero]
  exact (Submodule.inf_orthogonal _ _).le ⟨h3 A hA0, h3 B hB0⟩

lemma measurable_sumM {Ω : Type*} [MeasurableSpace Ω] {k l : ℕ}
    {F : Ω → Matrix (Fin d) (Fin k) ℝ} (hF : Measurable F) {B : Ω → Matrix (Fin d) (Fin l) ℝ}
    (hB : Measurable B) : Measurable fun ω => sumM (F ω) (B ω) := by
  have hc : ∀ n : ℕ, Continuous fun M : Matrix (Fin d) (Fin n) ℝ => M * M.transpose := fun n =>
    continuous_id.matrix_mul continuous_id.matrix_transpose
  exact ((hc k).measurable.comp hF).add ((hc l).measurable.comp hB)

end Sat15Rel
end RationalBilliards
