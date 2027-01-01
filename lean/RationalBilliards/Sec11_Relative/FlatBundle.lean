/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.StarNorm
import RationalBilliards.Sec11_Relative.ContractingSpace

/-!
# The flat bundle of `d₀`-planes of the relative space

`RelBundle` is `(M̃ × Gr_d(V)) / Γ`, planes of the full relative space ("For estimates one can work
in the entire relative bundle", tex 1642), with the action of `SL(2, ℝ)`. On it: the star norm of
Lemma 11.4 (`RelFlat.star`), Lemma 11.4 for every `ε` (`RelFlat.l114_of_flat`) and the exceptional
set of Lemma 11.5 (`Exc115In.toExc`).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace RelFlat

/-! ## 1. A submultiplicative size on `SL(2, ℝ)` -/

section Size

/-- the larger of the maximal row sum and the maximal column sum of a `2 × 2` matrix -/
noncomputable def szM (g : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  max (max (|g 0 0| + |g 0 1|) (|g 1 0| + |g 1 1|)) (max (|g 0 0| + |g 1 0|) (|g 0 1| + |g 1 1|))

/-- **the size `‖g‖` used in the star norm**: an operator norm of `g` (the larger of the
`ℓ¹` and `ℓ^∞` operator norms); it dominates the Euclidean operator norm, so the paper's
bounds stated with `‖g‖` imply those stated with `sz g` -/
noncomputable def sz (g : SL(2, ℝ)) : ℝ := szM g.val

private lemma row_le (a b c d e f : ℝ) :
    |a * c + b * e| + |a * d + b * f| ≤ (|a| + |b|) * max (|c| + |d|) (|e| + |f|) := by
  have h1 : |a * c + b * e| ≤ |a| * |c| + |b| * |e| := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  have h2 : |a * d + b * f| ≤ |a| * |d| + |b| * |f| := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
  have hm1 : |c| + |d| ≤ max (|c| + |d|) (|e| + |f|) := le_max_left _ _
  have hm2 : |e| + |f| ≤ max (|c| + |d|) (|e| + |f|) := le_max_right _ _
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  nlinarith [mul_le_mul_of_nonneg_left hm1 ha, mul_le_mul_of_nonneg_left hm2 hb]

private lemma szM_mul (g h : Matrix (Fin 2) (Fin 2) ℝ) : szM (g * h) ≤ szM g * szM h := by
  have e : ∀ i j, (g * h) i j = g i 0 * h 0 j + g i 1 * h 1 j := fun i j => by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [szM, e]
  set Rg := max (|g 0 0| + |g 0 1|) (|g 1 0| + |g 1 1|)
  set Rh := max (|h 0 0| + |h 0 1|) (|h 1 0| + |h 1 1|)
  set Cg := max (|g 0 0| + |g 1 0|) (|g 0 1| + |g 1 1|)
  set Ch := max (|h 0 0| + |h 1 0|) (|h 0 1| + |h 1 1|)
  have hRg : 0 ≤ Rg := le_trans (by positivity) (le_max_left _ _)
  have hCh : 0 ≤ Ch := le_trans (by positivity) (le_max_left _ _)
  have r0 := row_le (g 0 0) (g 0 1) (h 0 0) (h 0 1) (h 1 0) (h 1 1)
  have r1 := row_le (g 1 0) (g 1 1) (h 0 0) (h 0 1) (h 1 0) (h 1 1)
  -- columns: transpose roles
  have c0 : |g 0 0 * h 0 0 + g 0 1 * h 1 0| + |g 1 0 * h 0 0 + g 1 1 * h 1 0| ≤
      (|h 0 0| + |h 1 0|) * Cg := by
    have := row_le (h 0 0) (h 1 0) (g 0 0) (g 1 0) (g 0 1) (g 1 1)
    calc _ = |h 0 0 * g 0 0 + h 1 0 * g 0 1| + |h 0 0 * g 1 0 + h 1 0 * g 1 1| := by ring_nf
      _ ≤ _ := this
  have c1 : |g 0 0 * h 0 1 + g 0 1 * h 1 1| + |g 1 0 * h 0 1 + g 1 1 * h 1 1| ≤
      (|h 0 1| + |h 1 1|) * Cg := by
    have := row_le (h 0 1) (h 1 1) (g 0 0) (g 1 0) (g 0 1) (g 1 1)
    calc _ = |h 0 1 * g 0 0 + h 1 1 * g 0 1| + |h 0 1 * g 1 0 + h 1 1 * g 1 1| := by ring_nf
      _ ≤ _ := this
  have hR : max (|g 0 0 * h 0 0 + g 0 1 * h 1 0| + |g 0 0 * h 0 1 + g 0 1 * h 1 1|)
      (|g 1 0 * h 0 0 + g 1 1 * h 1 0| + |g 1 0 * h 0 1 + g 1 1 * h 1 1|) ≤ Rg * Rh :=
    max_le (r0.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (le_trans (by positivity) (le_max_left _ _))))
      (r1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (le_trans (by positivity) (le_max_left _ _))))
  have hC : max (|g 0 0 * h 0 0 + g 0 1 * h 1 0| + |g 1 0 * h 0 0 + g 1 1 * h 1 0|)
      (|g 0 0 * h 0 1 + g 0 1 * h 1 1| + |g 1 0 * h 0 1 + g 1 1 * h 1 1|) ≤ Cg * Ch := by
    refine max_le (c0.trans ?_) (c1.trans ?_)
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_left _ _)
        (le_trans (by positivity) (le_max_left _ _))
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _)
        (le_trans (by positivity) (le_max_left _ _))
  refine max_le (hR.trans ?_) (hC.trans ?_)
  · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (le_trans (by positivity)
      (le_max_left _ _)) (le_trans hRg (le_max_left _ _))
  · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) hCh
      (le_trans (le_trans (by positivity) (le_max_left _ _)) (le_max_right _ _))

lemma sz_mul (g h : SL(2, ℝ)) : sz (g * h) ≤ sz g * sz h := szM_mul g.val h.val

lemma sz_one : sz 1 = 1 := by
  simp [sz, szM]

lemma one_le_sz (g : SL(2, ℝ)) : 1 ≤ sz g := by
  have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
    have := g.2; rwa [Matrix.det_fin_two] at this
  have h1 : 1 ≤ |g.val 0 0| * |g.val 1 1| + |g.val 0 1| * |g.val 1 0| := by
    rw [← abs_mul, ← abs_mul]
    calc (1 : ℝ) = |g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0| := by rw [hdet, abs_one]
      _ ≤ _ := abs_sub _ _
  have hr0 : |g.val 0 0| + |g.val 0 1| ≤ sz g :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hr1 : |g.val 1 0| + |g.val 1 1| ≤ sz g :=
    (le_max_right _ _).trans (le_max_left _ _)
  have a1 := abs_nonneg (g.val 0 0)
  have a2 := abs_nonneg (g.val 0 1)
  have a3 := abs_nonneg (g.val 1 0)
  have a4 := abs_nonneg (g.val 1 1)
  by_contra hcon
  push Not at hcon
  nlinarith [mul_le_mul hr0 hr1 (by positivity) (by linarith)]

lemma sz_inv (g : SL(2, ℝ)) : sz g⁻¹ = sz g := by
  have e : (g⁻¹ : SL(2, ℝ)).val = !![g.val 1 1, -g.val 0 1; -g.val 1 0, g.val 0 0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  simp only [sz, szM, e, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, abs_neg]
  rw [max_comm (max _ _) (max _ _)]
  congr 1
  · rw [max_comm, add_comm (|g.val 1 1|), add_comm (|g.val 0 1|)]
  · rw [max_comm, add_comm (|g.val 1 1|), add_comm (|g.val 1 0|)]

lemma sz_uSL (s : ℝ) : sz (SL2.uSL s) = 1 + |s| := by
  simp only [sz, szM, SL2.uSL, SL2.u, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, abs_one, abs_zero]
  have h := abs_nonneg s
  rw [zero_add, add_zero, max_eq_left (by linarith : (1 : ℝ) ≤ 1 + |s|),
    max_eq_right (by linarith : (1 : ℝ) ≤ |s| + 1), add_comm |s| 1, max_self]

lemma sz_aSL (t : ℝ) : sz (SL2.aSL t) = max (Real.exp t) (Real.exp (-t)) := by
  simp only [sz, szM, SL2.aSL, SL2.a, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    abs_zero, add_zero, zero_add, abs_of_pos (Real.exp_pos _), max_self]

lemma log_sz_aSL_le (t : ℝ) : Real.log (sz (SL2.aSL t)) ≤ |t| := by
  rw [sz_aSL]
  rcases le_total (Real.exp t) (Real.exp (-t)) with h | h
  · rw [max_eq_right h, Real.log_exp]; exact neg_le_abs t
  · rw [max_eq_left h, Real.log_exp]; exact le_abs_self t

lemma log_sz_uSL_le {s : ℝ} (hs : s ∈ Icc (-2 : ℝ) 2) : Real.log (sz (SL2.uSL s)) ≤ Real.log 3 := by
  rw [sz_uSL]
  have h := abs_le.2 hs
  exact Real.log_le_log (by positivity) (by linarith)

end Size

/-! ## 2. The star norm along a flat orbit (transport = identity) -/

section Star

variable {Y : Type*} [MulAction SL(2, ℝ) Y]

/-- **the star norm of a fixed flat wedge along the orbit**: in flat coordinates of the marked
cover the transport is the identity, so `‖w‖_{*,p} = sup_g ‖w‖_{J, g p} / ‖g‖^k` (tex 4643:
"`‖w‖_{*,Z} = sup_{g ∈ SL} ‖∧^{d₀} A(g, Z) w‖_{J, gZ} / ‖g‖^{4 d₀}`") -/
noncomputable def star (v : Y → ℝ) (k : ℕ) (p : Y) : ℝ := ⨆ g : SL(2, ℝ), v (g • p) / sz g ^ k

private lemma star_eq (v : Y → ℝ) (k : ℕ) (p : Y) :
    star v k p = RelDirections.starNorm (fun (_ : SL(2, ℝ)) (_ : Y) => (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      (fun y (t : ℝ) => |t| * v y) sz k p 1 := by
  simp [star, RelDirections.starNorm]

variable {v : Y → ℝ} {k : ℕ} {Cz : Y → ℝ}

private lemma growth_abs (hg : ∀ g p, v (g • p) ≤ Cz p * sz g ^ k * v p) :
    ∀ (g : SL(2, ℝ)) (p : Y) (t : ℝ),
      |(LinearMap.id : ℝ →ₗ[ℝ] ℝ) t| * v (g • p) ≤ Cz p * sz g ^ k * (|t| * v p) := by
  intro g p t
  have := mul_le_mul_of_nonneg_left (hg g p) (abs_nonneg t)
  simp only [LinearMap.id_apply]
  linarith [show |t| * (Cz p * sz g ^ k * v p) = Cz p * sz g ^ k * (|t| * v p) by ring]

/-- `‖w‖_J ≤ ‖w‖_*` -/
lemma le_star (hg : ∀ g p, v (g • p) ≤ Cz p * sz g ^ k * v p) (p : Y) :
    v p ≤ star v k p := by
  rw [star_eq]
  have := RelDirections.nrm_le_starNorm (fun (_ : SL(2, ℝ)) (_ : Y) =>
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (fun y (t : ℝ) => |t| * v y) sz k one_le_sz sz_one
    (fun _ => rfl) (growth_abs hg) p 1
  simpa using this

/-- `‖w‖_* ≤ C_Z ‖w‖_J` -/
lemma star_le (hg : ∀ g p, v (g • p) ≤ Cz p * sz g ^ k * v p) (p : Y) :
    star v k p ≤ Cz p * v p := by
  rw [star_eq]
  have := RelDirections.starNorm_le (fun (_ : SL(2, ℝ)) (_ : Y) =>
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (fun y (t : ℝ) => |t| * v y) sz k one_le_sz
    (growth_abs hg) p 1
  simpa using this

lemma star_pos (hv : ∀ p, 0 < v p) (hg : ∀ g p, v (g • p) ≤ Cz p * sz g ^ k * v p) (p : Y) :
    0 < star v k p :=
  lt_of_lt_of_le (hv p) (le_star hg p)

/-- **bounded increments**: `|log ‖w‖_{*,hp} − log ‖w‖_{*,p}| ≤ k log ‖h‖` (tex 4651–4652) -/
lemma abs_log_star_sub_le (hv : ∀ p, 0 < v p)
    (hg : ∀ g p, v (g • p) ≤ Cz p * sz g ^ k * v p) (h : SL(2, ℝ)) (p : Y) :
    |Real.log (star v k (h • p)) - Real.log (star v k p)| ≤ k * Real.log (sz h) := by
  rw [star_eq, star_eq]
  have := RelDirections.abs_log_starNorm_cocycle_le (fun (_ : SL(2, ℝ)) (_ : Y) =>
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (fun y (t : ℝ) => |t| * v y) sz k one_le_sz
    (fun y t => mul_nonneg (abs_nonneg t) (hv y).le) sz_one (fun _ => rfl) sz_mul sz_inv
    (fun _ _ _ => rfl)
    (growth_abs hg) h p 1 (by simpa using hv p)
  simpa using this

end Star

/-! ## 3. Linear algebra: orthogonal projections, volumes and frames -/

section LinAlg

open FlatGr

variable {N : ℕ}

/-- `vᵀ (Xᵀ Y X) v = (X v)ᵀ Y (X v)` -/
lemma dot_conj {m : Type*} [Fintype m] (X : Matrix m (Fin N) ℝ) (Y : Matrix m m ℝ)
    (v : Fin N → ℝ) : v ⬝ᵥ ((Xᵀ * Y * X) *ᵥ v) = (X *ᵥ v) ⬝ᵥ (Y *ᵥ (X *ᵥ v)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

/-- **an orthogonal projection is determined by its range** -/
theorem orthProj_eq_of_range_eq {P Q : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P)
    (hQ : IsOrthProj Q) (h : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) :
    P = Q := by
  have fix : ∀ {P Q : Matrix (Fin N) (Fin N) ℝ}, IsOrthProj P →
      LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin → P * Q = Q := by
    intro P Q hP hle
    refine FlatGr.mat_ext_mulVec fun v => ?_
    obtain ⟨w, hw⟩ := hle ⟨v, rfl⟩
    simp only [Matrix.mulVecLin_apply] at hw
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, hP.idem]
  have h1 := fix hP h.ge
  have h2 := fix hQ h.le
  calc P = Pᵀ := hP.symm.symm
    _ = (Q * P)ᵀ := by rw [h2]
    _ = P * Q := by rw [transpose_mul, hP.symm, hQ.symm]
    _ = Q := h1

/-- **The squared volume of a plane through any of its frames**: for a frame `F` of `range P`
(independent columns), `volSq H P · gramDet F = det (Fᵀ H F)` (Sylvester's determinant
identity). -/
theorem volSq_projOf_mul {d : ℕ} (H : Matrix (Fin N) (Fin N) ℝ) {F : Matrix (Fin N) (Fin d) ℝ}
    (hF : 0 < gramDet F) :
    volSq H (projOf F) * gramDet F = (Fᵀ * H * F).det := by
  set S := (Fᵀ * F)⁻¹ with hS
  have hu : IsUnit (Fᵀ * F).det := isUnit_iff_ne_zero.2 hF.ne'
  have hSF : S * (Fᵀ * F) = 1 := Matrix.nonsing_inv_mul _ hu
  have e : volMat H (projOf F) = 1 + F * (S * Fᵀ * H * F * S * Fᵀ - S * Fᵀ) := by
    simp only [volMat, projOf, ← hS]
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have e2 : (S * Fᵀ * H * F * S * Fᵀ - S * Fᵀ) * F = S * (Fᵀ * H * F) - 1 := by
    rw [Matrix.sub_mul]
    congr 1
    · rw [Matrix.mul_assoc (S * Fᵀ * H * F * S) Fᵀ F, Matrix.mul_assoc (S * Fᵀ * H * F) S,
        hSF, Matrix.mul_one]
      simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, hSF]
  unfold volSq
  rw [e, Matrix.det_one_add_mul_comm, e2, add_sub_cancel, Matrix.det_mul, gramDet,
    Matrix.det_nonsing_inv, mul_comm, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]

/-- `volMat H P` is positive definite when `H` is (it is `H` on `range P`, `1` on `ker P`) -/
theorem volSq_pos {H P : Matrix (Fin N) (Fin N) ℝ} (hH : Hᵀ = H)
    (hpos : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (H *ᵥ v)) (hP : IsOrthProj P) : 0 < volSq H P := by
  refine Matrix.PosDef.det_pos (Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact volMat_transpose hH hP
  · simp only [star_trivial]
    have e : x ⬝ᵥ (volMat H P *ᵥ x) =
        (P *ᵥ x) ⬝ᵥ (H *ᵥ (P *ᵥ x)) + ((1 - P) *ᵥ x) ⬝ᵥ ((1 - P) *ᵥ x) := by
      have h1 : x ⬝ᵥ ((P * H * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (H *ᵥ (P *ᵥ x)) := by
        have := dot_conj P H x
        rwa [hP.symm] at this
      have h2 : x ⬝ᵥ ((1 - P) *ᵥ x) = ((1 - P) *ᵥ x) ⬝ᵥ ((1 - P) *ᵥ x) := by
        have := FlatGr.dot_mulVec_gram (1 - P) x
        rwa [hP.compl_symm, hP.compl_idem] at this
      rw [volMat, Matrix.add_mulVec, dotProduct_add, h1, h2]
    rw [e]
    by_cases hPx : P *ᵥ x = 0
    · have hx' : (1 - P) *ᵥ x = x := by rw [Matrix.sub_mulVec, hPx, sub_zero, Matrix.one_mulVec]
      rw [hPx, Matrix.mulVec_zero, dotProduct_zero, zero_add, hx']
      exact Matrix.dotProduct_self_star_pos_iff.2 hx |>.trans_eq' (by simp)
    · exact add_pos_of_pos_of_nonneg (hpos _ hPx) (FlatGr.dot_self_nonneg' _)

end LinAlg

lemma dot_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  Matrix.dotProduct_self_star_pos_iff.2 hv |>.trans_eq' (by simp)

/-! ## 4. The `J` norm on the relative space `V` of the marked cover -/

section JGram

open Dynamics Moduli Thm18 FlatGr

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- the kernel coordinate of a vector of `V` (coordinates `V ≅ ℝ^N × ℝ^r`) -/
def kerP : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.r → ℝ) :=
  LinearMap.snd ℝ _ _ ∘ₗ G.V.adapt.toLinearMap

lemma kerP_vec (a : Fin G.V.N → ℝ) (z : Fin G.V.r → ℝ) : kerP G (G.V.vec a z) = z := by
  simp [kerP, VModel.vec]

lemma vec_absP_kerP (v : Fin G.V.dV → ℝ) : G.V.vec (G.V.absP v) (kerP G v) = v := by
  simp [kerP, VModel.vec, VModel.absP]

/-- the kernel residual of `v` at `p`: kernel coordinate minus that of the harmonic lift of the
absolute part ("We use the harmonic splitting", tex 1645) -/
def jres (p : G.Mt) (v : Fin G.V.dV → ℝ) : Fin G.V.r → ℝ := kerP G v - G.hs p *ᵥ G.V.absP v

/-- **the squared `J` norm on `V` at `p`**: Hodge norm of the absolute part plus the Euclidean
norm of the kernel part in the harmonic splitting ("For estimates one can work in the entire
relative bundle. We use the harmonic splitting", tex 1642–1646) -/
def jq (p : G.Mt) (v : Fin G.V.dV → ℝ) : ℝ :=
  G.V.absP v ⬝ᵥ (G.hodgeG p *ᵥ G.V.absP v) + jres G p v ⬝ᵥ jres G p v

/-- the matrix of `π` -/
noncomputable def Ma : Matrix (Fin G.V.N) (Fin G.V.dV) ℝ := LinearMap.toMatrix' G.V.absP

/-- the matrix of the kernel coordinate -/
noncomputable def Mk : Matrix (Fin G.V.r) (Fin G.V.dV) ℝ := LinearMap.toMatrix' (kerP G)

/-- **the Gram matrix of the `J` norm on `V` at `p`** -/
noncomputable def HJ (p : G.Mt) : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ :=
  (Ma G)ᵀ * G.hodgeG p * Ma G + (Mk G - G.hs p * Ma G)ᵀ * (Mk G - G.hs p * Ma G)

lemma res_mulVec (p : G.Mt) (v : Fin G.V.dV → ℝ) :
    (Mk G - G.hs p * Ma G) *ᵥ v = jres G p v := by
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Mk, Ma, LinearMap.toMatrix'_mulVec,
    LinearMap.toMatrix'_mulVec]
  rfl

lemma quad_HJ (p : G.Mt) (v : Fin G.V.dV → ℝ) : v ⬝ᵥ (HJ G p *ᵥ v) = jq G p v := by
  rw [HJ, Matrix.add_mulVec, dotProduct_add, dot_conj, FlatGr.dot_mulVec_gram, res_mulVec, Ma,
    LinearMap.toMatrix'_mulVec]
  rfl

lemma HJ_symm (p : G.Mt) : (HJ G p)ᵀ = HJ G p := by
  rw [HJ, transpose_add, transpose_mul, transpose_mul, transpose_mul, transpose_transpose,
    transpose_transpose, G.hodgeG_symm, Matrix.mul_assoc]

lemma continuous_HJ : Continuous (HJ G) := by
  have h1 : Continuous fun p => (Ma G)ᵀ * G.hodgeG p * Ma G :=
    (continuous_const.matrix_mul G.hodgeG_cont).matrix_mul continuous_const
  have h2 : Continuous fun p => Mk G - G.hs p * Ma G :=
    continuous_const.sub (G.hs_cont.matrix_mul continuous_const)
  exact h1.add (h2.matrix_transpose.matrix_mul h2)

lemma hodge_quad_pos (p : G.Mt) {a : Fin G.V.N → ℝ} (ha : a ≠ 0) :
    0 < a ⬝ᵥ (G.hodgeG p *ᵥ a) := by
  have e := G.quad_hodge p a
  rw [G.quad_incl] at e
  rw [e]
  refine dot_self_pos fun h0 => ha ?_
  have := congrArg ((G.hL p)⁻¹ *ᵥ ·) h0
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (G.isUnit_hL p), Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact this

lemma jq_pos (p : G.Mt) {v : Fin G.V.dV → ℝ} (hv : v ≠ 0) : 0 < jq G p v := by
  by_cases ha : G.V.absP v = 0
  · have hk : kerP G v ≠ 0 := by
      intro hk
      apply hv
      rw [← vec_absP_kerP G v, ha, hk]
      simp [VModel.vec]
    have hr : jres G p v = kerP G v := by rw [jres, ha, Matrix.mulVec_zero, sub_zero]
    rw [jq, hr, ha, Matrix.mulVec_zero, dotProduct_zero, zero_add]
    exact dot_self_pos hk
  · exact add_pos_of_pos_of_nonneg (hodge_quad_pos G p ha) (FlatGr.dot_self_nonneg' _)

lemma HJ_pos (p : G.Mt) {v : Fin G.V.dV → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ (HJ G p *ᵥ v) := by
  rw [quad_HJ]; exact jq_pos G p hv

/-- the matrix of a deck transformation on `V` -/
noncomputable def ρV (γ : G.Γ) : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ :=
  LinearMap.toMatrix' (G.ρ γ).toLinearMap

lemma ρV_mulVec (γ : G.Γ) (v : Fin G.V.dV → ℝ) : ρV G γ *ᵥ v = G.ρ γ v := by
  rw [ρV, LinearMap.toMatrix'_mulVec]; rfl

lemma ρV_mul (γ γ' : G.Γ) : ρV G (γ * γ') = ρV G γ * ρV G γ' := by
  refine FlatGr.mat_ext_mulVec fun v => ?_
  rw [← Matrix.mulVec_mulVec, ρV_mulVec, ρV_mulVec, ρV_mulVec, map_mul]; rfl

lemma ρV_one : ρV G 1 = 1 := by
  refine FlatGr.mat_ext_mulVec fun v => ?_
  rw [ρV_mulVec, map_one, Matrix.one_mulVec]; rfl

lemma isUnit_ρV (γ : G.Γ) : IsUnit (ρV G γ).det :=
  Matrix.isUnit_det_of_right_inverse (B := ρV G γ⁻¹)
    (by rw [← ρV_mul, mul_inv_cancel, ρV_one])

/-- **the `J` norm is a function of the surface**: deck transformations are `J`-isometries
(from the deck invariance of the Hodge norm `hodge_deck`, the naturality of the harmonic
splitting `hs_deck` and the triviality of the deck action on `K`, `ρ_K`) -/
lemma jq_deck (γ : G.Γ) (p : G.Mt) (v : Fin G.V.dV → ℝ) :
    jq G (γ • p) (G.ρ γ v) = jq G p v := by
  set a := G.V.absP v
  set z := jres G p v
  have hv : v = G.V.vec a (G.hs p *ᵥ a + z) := by
    conv_lhs => rw [← vec_absP_kerP G v]
    simp only [z, jres, a]
    congr 1
    abel
  have hρ : G.ρ γ v = G.V.vec (G.ρabs γ *ᵥ a) (G.hs (γ • p) *ᵥ (G.ρabs γ *ᵥ a) + z) := by
    rw [hv, G.ρ_vec_add, G.hs_deck_apply, G.vec_add_vec, add_zero]
  have h1 : G.V.absP (G.ρ γ v) = G.ρabs γ *ᵥ a := by rw [hρ, G.V.absP_vec]
  have h2 : jres G (γ • p) (G.ρ γ v) = z := by
    rw [jres, h1, hρ, kerP_vec, add_sub_cancel_left]
  have h3 : (G.ρabs γ *ᵥ a) ⬝ᵥ (G.hodgeG (γ • p) *ᵥ (G.ρabs γ *ᵥ a)) =
      a ⬝ᵥ (G.hodgeG p *ᵥ a) := by
    rw [G.hodgeG_deck γ p, dot_conj]
  rw [jq, jq, h1, h2, h3]

/-- the Gram matrices of deck-related points are related by the deck matrix -/
lemma HJ_deck (γ : G.Γ) (p : G.Mt) : HJ G p = (ρV G γ)ᵀ * HJ G (γ • p) * ρV G γ := by
  refine FlatGr.eq_of_quad_eq (HJ_symm G p) (by
    rw [transpose_mul, transpose_mul, transpose_transpose, HJ_symm, Matrix.mul_assoc])
    fun v => ?_
  rw [dot_conj, quad_HJ, quad_HJ, ρV_mulVec, jq_deck]

/-- the squared `J`-volume of a plane is positive -/
lemma volSq_HJ_pos (p : G.Mt) {P : Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ} (hP : IsOrthProj P) :
    0 < volSq (HJ G p) P :=
  volSq_pos (HJ_symm G p) (fun _ hv => HJ_pos G p hv) hP

end JGram

/-! ## 5. The relative flat bundle `(M̃ × Gr_d(V)) / Γ` -/

section Bundle

open Dynamics Moduli Thm18 FlatGr Thm18.Cover

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the Grassmannian of `d`-planes of the relative space `V` (orthogonal projections) -/
abbrev GrV (G : Cover (g := g) (κ := κ) μ) (d : ℕ) := Gr G.V.dV d

variable (G : Cover (g := g) (κ := κ) μ)

/-- the deck group acts on planes of `V` through the deck matrices -/
noncomputable instance instMulActionGrV (d : ℕ) : MulAction G.Γ (GrV G d) where
  smul γ P := ⟨push (ρV G γ) P.1, isOrthProj_push (isUnit_ρV G γ) P.2.1,
    by rw [trace_push (isUnit_ρV G γ) P.2.1, P.2.2]⟩
  one_smul P := Subtype.ext (by
    change push (ρV G 1) P.1 = P.1
    rw [ρV_one, push_one P.2.1])
  mul_smul γ γ' P := Subtype.ext (by
    change push (ρV G (γ * γ')) P.1 = push (ρV G γ) (push (ρV G γ') P.1)
    rw [ρV_mul, push_mul (isUnit_ρV G γ) (isUnit_ρV G γ') P.2.1])

lemma smul_grV_val {d : ℕ} (γ : G.Γ) (P : GrV G d) : (γ • P).1 = push (ρV G γ) P.1 := rfl

instance instContinuousConstSMulGrV (d : ℕ) : ContinuousConstSMul G.Γ (GrV G d) :=
  ⟨fun γ => (continuous_push (isUnit_ρV G γ) d).subtype_mk _⟩

/-- the `J`-volume of a Euclidean-orthonormal frame of the plane `P` at `p` -/
noncomputable def vJ {d : ℕ} (p : G.Mt) (P : GrV G d) : ℝ := Real.sqrt (volSq (HJ G p) P.1)

lemma vJ_pos {d : ℕ} (p : G.Mt) (P : GrV G d) : 0 < vJ G p P :=
  Real.sqrt_pos.2 (volSq_HJ_pos G p P.2.1)

/-- the factor by which a deck transformation changes `J`-volumes of `P` (independent of the
point) -/
noncomputable def cdeck {d : ℕ} (γ : G.Γ) (P : GrV G d) : ℝ :=
  (P.1 + (1 - P.1) * ((ρV G γ)ᵀ * (1 - push (ρV G γ) P.1) * ρV G γ) * (1 - P.1)).det /
    (ρV G γ * P.1 + (1 - push (ρV G γ) P.1) * ρV G γ * (1 - P.1)).det ^ 2

lemma volSq_deck {d : ℕ} (γ : G.Γ) (P : GrV G d) (q : G.Mt) :
    volSq (HJ G (γ • q)) (γ • P).1 = volSq (HJ G q) P.1 * cdeck G γ P := by
  have e := volSq_conj (isUnit_ρV G γ) P.2.1 (HJ G (γ • q))
  rw [← HJ_deck] at e
  have hE := det_conjA_ne_zero (isUnit_ρV G γ) P.2.1
  rw [smul_grV_val, cdeck, mul_div_assoc', eq_div_iff (pow_ne_zero 2 hE), e, mul_comm]

lemma vJ_deck {d : ℕ} (γ : G.Γ) (P : GrV G d) (q : G.Mt) :
    vJ G (γ • q) (γ • P) = Real.sqrt (cdeck G γ P) * vJ G q P := by
  rw [vJ, vJ, volSq_deck, Real.sqrt_mul (volSq_HJ_pos G q P.2.1).le, mul_comm]

lemma sqrt_cdeck_pos {d : ℕ} (γ : G.Γ) (P : GrV G d) (q : G.Mt) :
    0 < Real.sqrt (cdeck G γ P) := by
  have h1 := vJ_pos G (γ • q) (γ • P)
  rw [vJ_deck] at h1
  exact pos_of_mul_pos_left h1 (vJ_pos G q P).le

/-- **the star norm of the plane `P` at `p`** (`k = 4 d`, tex 4643) -/
noncomputable def starJ {d : ℕ} (p : G.Mt) (P : GrV G d) : ℝ :=
  star (fun q => vJ G q P) (4 * d) p

lemma starJ_deck {d : ℕ} (γ : G.Γ) (P : GrV G d) (p : G.Mt) :
    starJ G (γ • p) (γ • P) = Real.sqrt (cdeck G γ P) * starJ G p P := by
  simp only [starJ, star]
  rw [Real.mul_iSup_of_nonneg (Real.sqrt_nonneg _)]
  refine iSup_congr fun h => ?_
  rw [← G.deck_comm, vJ_deck, mul_div_assoc]

/-- **(G) The geometric inputs of the star norm in degree `d`** (Section 11.2, "Bounded
increments for relative volumes", tex 4640–4654).
* `Cz`, `growth`: "By Lemma 5.2, `r_{gZ} ≥ r_Z/‖g‖` and the `J`-operator norm of `A(g, Z)` is at
  most `C r_Z^{-2} ‖g‖^3`" (tex 4645–4646); in degree `d` the `J`-volume of a plane grows at most
  by the `d`-th power, so with `C_Z = C^d r_Z^{-2d}` (a function of the surface `pr p`) and
  `‖g‖^{3d} ≤ ‖g‖^{4d}` (`‖g‖ ≥ 1`).  In flat coordinates of the marked cover the transport is
  the identity, so the transported plane is `P` itself, measured at `g p`.  The size `sz`
  dominates the Euclidean operator norm, so this is implied by the paper's bound.
* `cont`: "Thus the supremum is continuous, by locally uniform decay at infinity" (tex
  4647–4648), the continuity of the star norm on the bundle (from the continuity of the Hodge
  norm and of the harmonic splitting, `hodgeG_cont`, `hs_cont`, and the locally uniform bound
  of Lemma 5.2). -/
structure StarInputs (d : ℕ) where
  Cz : unitAreaLocus A → ℝ
  growth : ∀ (h : SL(2, ℝ)) (p : G.Mt) (P : GrV G d),
    vJ G (h • p) P ≤ Cz (G.pr p) * sz h ^ (4 * d) * vJ G p P
  cont : Continuous fun q : G.Mt × GrV G d => starJ G q.1 q.2

variable {G}

lemma starJ_pos {d : ℕ} (SI : StarInputs G d) (p : G.Mt) (P : GrV G d) : 0 < starJ G p P :=
  star_pos (fun q => vJ_pos G q P) (fun h q => SI.growth h q P) p

lemma vJ_le_starJ {d : ℕ} (SI : StarInputs G d) (p : G.Mt) (P : GrV G d) :
    vJ G p P ≤ starJ G p P :=
  le_star (fun h q => SI.growth h q P) p

lemma starJ_le {d : ℕ} (SI : StarInputs G d) (p : G.Mt) (P : GrV G d) :
    starJ G p P ≤ SI.Cz (G.pr p) * vJ G p P :=
  star_le (Cz := fun q => SI.Cz (G.pr q)) (fun h q => SI.growth h q P) p

/-- the star-norm increment on representatives -/
noncomputable def cR {d : ℕ} (h : SL(2, ℝ)) (z : G.Mt × GrV G d) : ℝ :=
  Real.log (starJ G (h • z.1) z.2) - Real.log (starJ G z.1 z.2)

lemma cR_smul {d : ℕ} (SI : StarInputs G d) (h : SL(2, ℝ)) (γ : G.Γ) (z : G.Mt × GrV G d) :
    cR h (γ • z) = cR h z := by
  obtain ⟨p, P⟩ := z
  change Real.log (starJ G (h • γ • p) (γ • P)) - Real.log (starJ G (γ • p) (γ • P)) = _
  rw [← G.deck_comm, starJ_deck, starJ_deck]
  have hc := sqrt_cdeck_pos G γ P p
  rw [Real.log_mul hc.ne' (starJ_pos SI _ P).ne', Real.log_mul hc.ne' (starJ_pos SI _ P).ne']
  simp only [cR]
  ring

lemma cR_mul {d : ℕ} (h h' : SL(2, ℝ)) (z : G.Mt × GrV G d) :
    cR (h * h') z = cR h (h' • z.1, z.2) + cR h' z := by
  simp only [cR, mul_smul]
  ring

lemma abs_cR_le {d : ℕ} (SI : StarInputs G d) (h : SL(2, ℝ)) (z : G.Mt × GrV G d) :
    |cR h z| ≤ (4 * d : ℕ) * Real.log (sz h) :=
  abs_log_star_sub_le (v := fun q => vJ G q z.2) (Cz := fun q => SI.Cz (G.pr q))
    (fun q => vJ_pos G q z.2) (fun h q => SI.growth h q z.2) h z.1

lemma continuous_cR_comp {d : ℕ} (SI : StarInputs G d) {Y : Type*} [TopologicalSpace Y]
    {φ : Y → SL(2, ℝ)} (hφ : Continuous φ) {w : Y → G.Mt × GrV G d} (hw : Continuous w) :
    Continuous fun y => cR (φ y) (w y) := by
  have hv : ∀ f : Y → G.Mt, Continuous f →
      Continuous fun y => Real.log (starJ G (f y) (w y).2) := fun f hf =>
    (SI.cont.comp (hf.prodMk (continuous_snd.comp hw))).log fun y => (starJ_pos SI _ _).ne'
  exact (hv _ (hφ.smul (continuous_fst.comp hw))).sub (hv _ (continuous_fst.comp hw))

variable (G)

/-- **The relative flat bundle of `d`-planes**: `(M̃ × Gr_d(V)) / Γ`, `γ (p, P) = (γ p, ρ(γ) P)`,
the planes of the full relative space `V` ("For estimates one can work in the entire relative
bundle", tex 1642), with `SL(2, ℝ)` acting by `h [p, P] = [h p, P]` (flat transport is the
identity of `V` in the marked cover, tex 2202–2203). -/
def RelBundle (_I : FlatInputs G) (d : ℕ) : Type :=
  Quotient (MulAction.orbitRel G.Γ (G.Mt × GrV G d))

namespace RelBundle

variable {G} (I : FlatInputs G) (d : ℕ)

instance : TopologicalSpace (RelBundle G I d) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel G.Γ (G.Mt × GrV G d))))

/-- the class of a pair -/
noncomputable def mk : G.Mt × GrV G d → RelBundle G I d := Quotient.mk _

lemma isOpenQuotientMap_mk : IsOpenQuotientMap (mk I d) :=
  MulAction.isOpenQuotientMap_quotientMk

lemma continuous_mk : Continuous (mk I d) := (isOpenQuotientMap_mk I d).continuous

lemma mk_smul (γ : G.Γ) (z : G.Mt × GrV G d) : mk I d (γ • z) = mk I d z :=
  Quotient.sound ⟨γ, rfl⟩

lemma mk_surjective : Function.Surjective (mk I d) := Quotient.mk_surjective

instance : T2Space (RelBundle G I d) := by
  have := I.properDisc
  have : ProperlyDiscontinuousSMul G.Γ (G.Mt × GrV G d) := properlyDiscontinuousSMul_prod
  exact t2Space_of_properlyDiscontinuousSMul_of_t2Space

instance : SecondCountableTopology (RelBundle G I d) :=
  ContinuousConstSMul.secondCountableTopology

instance : LocallyCompactSpace (RelBundle G I d) :=
  (isOpenQuotientMap_mk I d).locallyCompactSpace

/-- the relative flat bundle is metrizable -/
noncomputable instance instMetricSpace : MetricSpace (RelBundle G I d) :=
  TopologicalSpace.metrizableSpaceMetric _

instance : MeasurableSpace (RelBundle G I d) := borel _

instance : BorelSpace (RelBundle G I d) := ⟨rfl⟩

/-- `h · [p, P] = [h p, P]` -/
noncomputable instance : MulAction SL(2, ℝ) (RelBundle G I d) where
  smul h := Quotient.map' (fun z : G.Mt × GrV G d => (h • z.1, z.2)) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    refine ⟨γ, ?_⟩
    rw [← hγ]
    change (γ • h • b.1, γ • b.2) = (h • (γ • b.1), γ • b.2)
    rw [G.deck_comm]
  one_smul := by
    rintro ⟨z⟩
    change mk I d ((1 : SL(2, ℝ)) • z.1, z.2) = mk I d z
    rw [one_smul]
  mul_smul h h' := by
    rintro ⟨z⟩
    change mk I d ((h * h') • z.1, z.2) = mk I d (h • h' • z.1, z.2)
    rw [mul_smul]

instance : ContinuousSMul SL(2, ℝ) (RelBundle G I d) := by
  refine ⟨?_⟩
  have hq := (IsOpenQuotientMap.id (X := SL(2, ℝ))).prodMap (isOpenQuotientMap_mk I d)
  rw [← hq.continuous_comp_iff]
  exact (continuous_mk I d).comp ((G.act_cont.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk (continuous_snd.comp continuous_snd))

/-- the projection `[p, P] ↦ pr p ∈ M` -/
noncomputable def proj : RelBundle G I d → unitAreaLocus A :=
  Quotient.lift (fun z : G.Mt × GrV G d => G.pr z.1) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    rw [← hγ]
    exact G.pr_deck γ b.1

lemma proj_mk (z : G.Mt × GrV G d) : proj I d (mk I d z) = G.pr z.1 := rfl

lemma continuous_proj : Continuous (proj I d) :=
  G.pr_cont.comp continuous_fst |>.quotient_lift _

lemma proj_smul (h : SL(2, ℝ)) (z : RelBundle G I d) : proj I d (h • z) = h • proj I d z := by
  obtain ⟨z, rfl⟩ := mk_surjective I d z
  exact G.pr_smul h z.1

/-- the projection is proper -/
theorem isCompact_preimage_proj {K : Set (unitAreaLocus A)} (hK : IsCompact K) :
    IsCompact (proj I d ⁻¹' K) := by
  obtain ⟨L, hL, hLK⟩ := I.proper K hK
  have hc : IsCompact (mk I d '' (L ×ˢ Set.univ)) :=
    (hL.prod isCompact_univ).image (continuous_mk I d)
  refine hc.of_isClosed_subset (hK.isClosed.preimage (continuous_proj I d)) fun z hz => ?_
  obtain ⟨z, rfl⟩ := mk_surjective I d z
  obtain ⟨γ, hγ⟩ := hLK z.1 hz
  exact ⟨γ • z, ⟨hγ, Set.mem_univ _⟩, mk_smul I d γ z⟩

variable {I d}

/-- **the star-norm increment on the relative flat bundle** (well defined: deck transformations
rescale the star norm of a plane by a factor independent of the point) -/
noncomputable def c (SI : StarInputs G d) (h : SL(2, ℝ)) : RelBundle G I d → ℝ :=
  Quotient.lift (cR h) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    rw [← hγ]
    exact cR_smul SI h γ b

lemma c_mk (SI : StarInputs G d) (h : SL(2, ℝ)) (z : G.Mt × GrV G d) :
    c SI h (mk I d z) = cR h z := rfl

lemma c_mul (SI : StarInputs G d) (h h' : SL(2, ℝ)) (z : RelBundle G I d) :
    c SI (h * h') z = c SI h (h' • z) + c SI h' z := by
  obtain ⟨z, rfl⟩ := mk_surjective I d z
  exact cR_mul h h' z

lemma continuous_c (SI : StarInputs G d) (h : SL(2, ℝ)) : Continuous (c (I := I) SI h) :=
  (continuous_cR_comp SI continuous_const continuous_id).quotient_lift _

lemma continuous_c_u (SI : StarInputs G d) :
    Continuous fun q : ℝ × RelBundle G I d => c SI (SL2.uSL q.1) q.2 := by
  have hq := (IsOpenQuotientMap.id (X := ℝ)).prodMap (isOpenQuotientMap_mk I d)
  rw [← hq.continuous_comp_iff]
  exact continuous_cR_comp SI (SL2.continuous_uSL.comp continuous_fst) continuous_snd

lemma abs_c_le (SI : StarInputs G d) (h : SL(2, ℝ)) (z : RelBundle G I d) :
    |c SI h z| ≤ (4 * d : ℕ) * Real.log (sz h) := by
  obtain ⟨z, rfl⟩ := mk_surjective I d z
  exact abs_cR_le SI h z

lemma one_le_log_three : 1 ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

/-- Regularized heights on `M` pull back to regularized heights on the relative flat bundle. -/
theorem isRegularHeight_comp {Nset : Set (unitAreaLocus A)} {F : unitAreaLocus A → ℝ≥0∞}
    (hF : IsRegularHeight Nset F) :
    IsRegularHeight (proj I d ⁻¹' Nset) fun z => F (proj I d z) where
  lsc := hF.lsc.comp (continuous_proj I d)
  one_le z := hF.one_le _
  rot θ z := by rw [proj_smul]; exact hF.rot θ _
  eq_top_iff z := hF.eq_top_iff _
  compact_sublevel ℓ hℓ := ⟨isCompact_preimage_proj I d (hF.compact_sublevel ℓ hℓ).1,
    (hF.compact_sublevel ℓ hℓ).2.preimage (proj I d)⟩
  contraction := by
    obtain ⟨b, hb, hc⟩ := hF.contraction
    refine ⟨b, hb, fun c hc0 hc1 => ?_⟩
    obtain ⟨t₀, ht₀, h⟩ := hc c hc0 hc1
    refine ⟨t₀, ht₀, fun z hz t ht => ?_⟩
    have h' := h (proj I d z) hz t ht
    simpa only [circleAvg, proj_smul] using h'
  distortion := by
    obtain ⟨σ, h1, h2, h3⟩ := hF.distortion
    exact ⟨σ, h1, h2, h3.mono fun h hh z => by rw [proj_smul]; exact hh _⟩

variable (I d)

/-- **The `GrowthSetup` on the relative flat bundle of `d`-planes**: the walk of Lemma 11.4 with
the logarithmic increment of the star norm ("Run the forward walk on `d₀`-planes in `𝓑` with
the logarithmic increment of the norm `‖·‖_*`", tex 4673–4674).  Continuity of the action and
of the increment, the bound `4 d log 3` on the steps ("the increment in the new norm is
continuous and uniformly bounded on the step set", tex 4675–4676; from
`abs_log_star_sub_le`), proper heights pulled back from `M` (Lemma 2.1) and their drift. -/
noncomputable def growthSetup (SI : StarInputs G d) {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι) :
    GrowthSetup (RelBundle G I d) ι where
  act_cont h := continuous_const_smul h
  act_cont_u := (SL2.continuous_uSL.comp continuous_fst).smul continuous_snd
  c := c SI
  c_mul := c_mul SI
  c_cont := continuous_c SI
  c_cont_u := continuous_c_u SI
  Cc := (4 * d : ℕ) * Real.log 3
  c_bdd_u s hs z := (abs_c_le SI _ z).trans
    (mul_le_mul_of_nonneg_left (log_sz_uSL_le hs) (Nat.cast_nonneg _))
  c_bdd_a z := (abs_c_le SI _ z).trans (mul_le_mul_of_nonneg_left
    ((log_sz_aSL_le 1).trans (by rw [abs_one]; exact one_le_log_three)) (Nat.cast_nonneg _))
  f a z := F a (proj I d z)
  f_lsc a L := (isRegularHeight_comp (hF a)).lsc.isOpen_preimage L
  a₀ := a₀
  f_proper L hL := ((isRegularHeight_comp (hF a₀)).compact_sublevel L hL).1
  drift := drift_of_isRegularHeight fun a => isRegularHeight_comp (hF a)

end RelBundle

end Bundle

/-! ## 6. Planes of `𝓑 = π⁻¹ B` and the coordinates of the relative cocycle -/

section Coords

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StageRelV6 StageRelV7

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- the plane `P` at `p` lies in `𝓑_p = π⁻¹ B_p` -/
def planeInBR {d : ℕ} (z : G.Mt × GrV G d) : Prop := ∀ v, G.inB z.1 (G.V.absP (z.2.1 *ᵥ v))

lemma planeInBR_deck {d : ℕ} (γ : G.Γ) (z : G.Mt × GrV G d) :
    planeInBR G (γ • z) ↔ planeInBR G z := by
  obtain ⟨p, P⟩ := z
  have hρ := isUnit_ρV G γ
  change (∀ v, G.inB (γ • p) (G.V.absP (push (ρV G γ) P.1 *ᵥ v))) ↔
    ∀ v, G.inB p (G.V.absP (P.1 *ᵥ v))
  constructor
  · intro h v
    have h1 := h (ρV G γ *ᵥ (P.1 *ᵥ v))
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      push_mul_self hρ P.2.1, ← Matrix.mulVec_mulVec, ρV_mulVec, G.absP_ρ] at h1
    exact (G.inB_deck_iff γ p _).1 h1
  · intro h v
    rw [push_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ρV_mulVec, G.absP_ρ]
    exact (G.inB_deck_iff γ p _).2 (h _)

lemma planeInBR_smul {d : ℕ} (h : SL(2, ℝ)) (p : G.Mt) (P : GrV G d) :
    planeInBR G (h • p, P) ↔ planeInBR G (p, P) := by
  refine ⟨fun H v => ?_, fun H v => G.inB_smul (H v)⟩
  have := G.inB_smul (h := h⁻¹) (H v)
  rwa [inv_smul_smul] at this

lemma isClosed_planeInBR (d : ℕ) : IsClosed {z : G.Mt × GrV G d | planeInBR G z} := by
  have ha := G.V.absP.continuous_of_finiteDimensional
  have hP : ∀ v, Continuous fun z : G.Mt × GrV G d => G.V.J *ᵥ G.V.absP (z.2.1 *ᵥ v) :=
    fun v => continuous_const.matrix_mulVec (ha.comp
      ((continuous_subtypeVal.comp continuous_snd).matrix_mulVec continuous_const))
  have e : {z : G.Mt × GrV G d | planeInBR G z} = ⋂ v : Fin G.V.dV → ℝ,
      ({z | G.V.absP (G.dev z.1).1 ⬝ᵥ (G.V.J *ᵥ G.V.absP (z.2.1 *ᵥ v)) = 0} ∩
        {z | G.V.absP (G.dev z.1).2 ⬝ᵥ (G.V.J *ᵥ G.V.absP (z.2.1 *ᵥ v)) = 0}) := by
    ext z
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq, planeInBR, inB]
  rw [e]
  refine isClosed_iInter fun v => (isClosed_eq ?_ continuous_const).inter
    (isClosed_eq ?_ continuous_const)
  · exact (ha.comp (continuous_fst.comp (G.dev_cont.comp continuous_fst))).dotProduct (hP v)
  · exact (ha.comp (continuous_snd.comp (G.dev_cont.comp continuous_fst))).dotProduct (hP v)

/-- the absolute (balanced) coordinates of `w ∈ ℝ^{N-2} × ℝ^r` -/
def wa : Vrel G →ₗ[ℝ] (Fin (G.V.N - 2) → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.castAdd G.V.r)

/-- the kernel coordinates of `w ∈ ℝ^{N-2} × ℝ^r` -/
def wz : Vrel G →ₗ[ℝ] (Fin G.V.r → ℝ) := LinearMap.funLeft ℝ ℝ (Fin.natAdd (G.V.N - 2))

/-- **the coordinates of the relative cocycle at `q`**: `(α, z) ↦` the vector of `V` with
absolute part `Ψ_B(q) α` and kernel part `z` in the harmonic splitting at `q` (tex 1645–1652,
1782–1790; `Cover.transport_harmonic`) -/
noncomputable def psiL (q : G.Mt) : Vrel G →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  G.V.adapt.symm.toLinearMap ∘ₗ LinearMap.prod ((G.bframe q).mulVecLin ∘ₗ wa G)
    ((G.hs q).mulVecLin ∘ₗ (G.bframe q).mulVecLin ∘ₗ wa G + wz G)

lemma psiL_apply (q : G.Mt) (w : Vrel G) :
    psiL G q w = G.V.vec (G.bframe q *ᵥ wa G w) (G.hs q *ᵥ (G.bframe q *ᵥ wa G w) + wz G w) :=
  rfl

/-- the matrix of `psiL` -/
noncomputable def Psi (q : G.Mt) : Matrix (Fin G.V.dV) (Fin (G.V.N - 2 + G.V.r)) ℝ :=
  LinearMap.toMatrix' (psiL G q)

lemma Psi_mulVec (q : G.Mt) (w : Vrel G) : Psi G q *ᵥ w = psiL G q w := by
  rw [Psi, LinearMap.toMatrix'_mulVec]

lemma dot_split (w : Vrel G) : w ⬝ᵥ w = wa G w ⬝ᵥ wa G w + wz G w ⬝ᵥ wz G w := by
  simp only [dotProduct, Fin.sum_univ_add]
  rfl

lemma jq_psiL (q : G.Mt) (w : Vrel G) : jq G q (psiL G q w) = w ⬝ᵥ w := by
  have h1 : G.V.absP (psiL G q w) = G.bframe q *ᵥ wa G w := by rw [psiL_apply, G.V.absP_vec]
  have h2 : jres G q (psiL G q w) = wz G w := by
    rw [jres, h1, psiL_apply, kerP_vec, add_sub_cancel_left]
  have h3 : (G.bframe q *ᵥ wa G w) ⬝ᵥ (G.hodgeG q *ᵥ (G.bframe q *ᵥ wa G w)) =
      wa G w ⬝ᵥ wa G w := by
    rw [← dot_conj, G.bframe_orth, Matrix.one_mulVec]
  rw [jq, h1, h2, h3, dot_split]

/-- **the coordinates are `J`-orthonormal**: `Ψ(q)ᵀ H_J(q) Ψ(q) = 1` -/
lemma Psi_isom (q : G.Mt) : (Psi G q)ᵀ * HJ G q * Psi G q = 1 := by
  refine FlatGr.eq_of_quad_eq (by
    rw [transpose_mul, transpose_mul, transpose_transpose, HJ_symm, Matrix.mul_assoc])
    (transpose_one) fun w => ?_
  rw [dot_conj, quad_HJ, Psi_mulVec, jq_psiL, Matrix.one_mulVec]

lemma psiL_injective (q : G.Mt) : Function.Injective (psiL G q) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have h := jq_psiL G q w
  rw [hw, jq, jres, map_zero, map_zero] at h
  simp only [Matrix.mulVec_zero, sub_zero, dotProduct_zero, zero_add] at h
  by_contra hne
  exact (dot_self_pos hne).ne' h.symm

/-- **the coordinates parametrize `𝓑_q`** -/
lemma mem_range_psiL (q : G.Mt) (v : Fin G.V.dV → ℝ) :
    v ∈ LinearMap.range (psiL G q) ↔ G.inB q (G.V.absP v) := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [psiL_apply, G.V.absP_vec]
    exact G.bframe_perp q _
  · intro hv
    have hk : G.V.absP v ∈ LinearMap.ker (G.bPair q) := (G.mem_ker_bPair q _).2 hv
    rw [← G.range_bframe q] at hk
    obtain ⟨α, hα⟩ := hk
    simp only [Matrix.mulVecLin_apply] at hα
    refine ⟨Fin.append α (kerP G v - G.hs q *ᵥ G.V.absP v), ?_⟩
    have e1 : wa G (Fin.append α (kerP G v - G.hs q *ᵥ G.V.absP v)) = α := by
      funext i; simp [wa, LinearMap.funLeft]
    have e2 : wz G (Fin.append α (kerP G v - G.hs q *ᵥ G.V.absP v)) =
        kerP G v - G.hs q *ᵥ G.V.absP v := by
      funext i; simp [wz, LinearMap.funLeft]
    rw [psiL_apply, e1, e2, hα, add_sub_cancel, vec_absP_kerP]

lemma wa_wz_append (w : Vrel G) : Fin.append (wa G w) (wz G w) = w :=
  Fin.append_castAdd_natAdd

lemma relM_mulVec (h : SL(2, ℝ)) (x : unitAreaLocus A) (w : Vrel G) :
    G.relCocycle.M h x *ᵥ w =
      Fin.append (G.balCocycle h x *ᵥ wa G w) (G.shearB h x *ᵥ wa G w + wz G w) := by
  conv_lhs => rw [← wa_wz_append G w]
  rw [RelCocycle.M, relCocycle_A, relCocycle_C, extMat_mulVec]

/-- **the relative cocycle is flat transport in these coordinates** (matrix form of
`Cover.transport_harmonic`) -/
lemma transport_Psi (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∈ G.good) :
    ρV G (G.deckElt h x)⁻¹ * Psi G (G.sec x) = Psi G (G.sec (h • x)) * G.relCocycle.M h x := by
  refine FlatGr.mat_ext_mulVec fun w => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Psi_mulVec, Psi_mulVec, ρV_mulVec,
    relM_mulVec]
  have e1 : wa G (Fin.append (G.balCocycle h x *ᵥ wa G w) (G.shearB h x *ᵥ wa G w + wz G w)) =
      G.balCocycle h x *ᵥ wa G w := by funext i; simp [wa, LinearMap.funLeft]
  have e2 : wz G (Fin.append (G.balCocycle h x *ᵥ wa G w) (G.shearB h x *ᵥ wa G w + wz G w)) =
      G.shearB h x *ᵥ wa G w + wz G w := by funext i; simp [wz, LinearMap.funLeft]
  rw [psiL_apply, psiL_apply, e1, e2, G.transport_harmonic h hx, add_comm (wz G w)]

/-- off the good locus the relative cocycle is the identity -/
lemma relArel_of_not_good (h : SL(2, ℝ)) {x : unitAreaLocus A} (hx : x ∉ G.good) :
    (relArel G h x : Vrel G →ₗ[ℝ] Vrel G) = LinearMap.id := by
  have hM : G.relCocycle.M h x = 1 := by
    have h1 : G.balCocycle h x = 1 := by simp [Cover.balCocycle, hx]
    have h2 : G.shearB h x = 0 := by simp [Cover.shearB, hx]
    rw [RelCocycle.M, relCocycle_A, relCocycle_C, h1, h2, extMat_one]
  refine LinearMap.ext fun v => ?_
  rw [LinearEquiv.coe_toLinearMap, relArel_apply, hM, Matrix.one_mulVec, LinearMap.id_apply]

end Coords

/-! ## 7. Reading a plane of the bundle in the coordinates of the relative cocycle -/

section Reading

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StageRelV6 StageRelV7

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

lemma range_push {N : ℕ} {ρ Q : Matrix (Fin N) (Fin N) ℝ} (hρ : IsUnit ρ.det)
    (hQ : IsOrthProj Q) :
    LinearMap.range (push ρ Q).mulVecLin = (LinearMap.range Q.mulVecLin).map ρ.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨Q *ᵥ (pushX ρ Q *ᵥ v), ⟨_, rfl⟩, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, push_eq, Matrix.mul_assoc]
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine ⟨ρ *ᵥ (Q *ᵥ v), ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [push_mul_self hρ hQ]

/-- `comap ψ' (ρ R) = M (comap ψ R)` when `ρ ψ = ψ' M`, `ψ'` injective, `R ⊆ range ψ` -/
lemma comap_map_transport {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (ψ ψ' : E →ₗ[ℝ] F) (ρ : F →ₗ[ℝ] F) (M : E →ₗ[ℝ] E)
    (hcomm : ρ ∘ₗ ψ = ψ' ∘ₗ M) (hψ' : Function.Injective ψ') (R : Submodule ℝ F)
    (hR : R ≤ LinearMap.range ψ) :
    (R.map ρ).comap ψ' = (R.comap ψ).map M := by
  have hc : ∀ w, ρ (ψ w) = ψ' (M w) := fun w => LinearMap.congr_fun hcomm w
  apply le_antisymm
  · rintro w' ⟨r, hr, hrw⟩
    obtain ⟨w, rfl⟩ := hR hr
    refine ⟨w, hr, hψ' ?_⟩
    rw [← hc, hrw]
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨ψ w, hw, hc w⟩

lemma deck_unique {p : G.Mt} {γ γ' : G.Γ} (h : γ • p = γ' • p) : γ = γ' := by
  have h1 : (γ'⁻¹ * γ) • p = p := by rw [mul_smul, h, inv_smul_smul]
  have := G.deck_free _ _ h1
  rwa [inv_mul_eq_one, eq_comm] at this

open Classical in
/-- the deck element carrying `p` to the fundamental domain `s(pr p)` (over the good locus;
`1` elsewhere) -/
noncomputable def dk (p : G.Mt) : G.Γ :=
  if hx : G.pr p ∈ G.good then
    (G.fiber p (G.sec (G.pr p)) (G.pr_sec _ hx.2).symm hx.1).choose
  else 1

lemma dk_spec {p : G.Mt} (hx : G.pr p ∈ G.good) : dk G p • p = G.sec (G.pr p) := by
  simp only [dk, hx, ↓reduceDIte]
  exact (G.fiber p (G.sec (G.pr p)) (G.pr_sec _ hx.2).symm hx.1).choose_spec

lemma dk_deck {p : G.Mt} (hx : G.pr p ∈ G.good) (γ : G.Γ) : dk G (γ • p) = dk G p * γ⁻¹ := by
  have hx' : G.pr (γ • p) ∈ G.good := by rwa [G.pr_deck]
  refine deck_unique G (p := γ • p) ?_
  rw [dk_spec G hx', mul_smul, inv_smul_smul, dk_spec G hx, G.pr_deck]

lemma dk_smul {p : G.Mt} (hx : G.pr p ∈ G.good) (h : SL(2, ℝ)) :
    dk G (h • p) = (G.deckElt h (G.pr p))⁻¹ * dk G p := by
  have hx' : G.pr (h • p) ∈ G.good := by rw [G.pr_smul]; exact (G.smul_mem_good_iff h _).2 hx
  refine deck_unique G (p := h • p) ?_
  rw [dk_spec G hx', mul_smul, G.deck_comm, dk_spec G hx, ← G.deckElt_spec h hx, inv_smul_smul,
    G.pr_smul]

/-- a fixed `d`-dimensional subspace of `ℝ^{N-2} × ℝ^r` (the convention off the good locus) -/
noncomputable def P0 (d : ℕ) : Submodule ℝ (Vrel G) :=
  open Classical in
  if hd : d ≤ G.V.N - 2 + G.V.r then
    Submodule.span ℝ (Set.range (exists_linearIndependent_of_le_finrank (R := ℝ) (M := Vrel G)
      (le_of_le_of_eq hd (Module.finrank_fin_fun ℝ).symm)).choose)
  else ⊥

lemma finrank_P0 {d : ℕ} (hd : d ≤ G.V.N - 2 + G.V.r) : Module.finrank ℝ (P0 G d) = d := by
  have hd' : d ≤ Module.finrank ℝ (Vrel G) := le_of_le_of_eq hd (Module.finrank_fin_fun ℝ).symm
  have e : P0 G d = Submodule.span ℝ (Set.range (exists_linearIndependent_of_le_finrank
      (R := ℝ) (M := Vrel G) hd').choose) := by simp only [P0, hd, ↓reduceDIte]
  rw [e, finrank_span_eq_card (exists_linearIndependent_of_le_finrank (R := ℝ) (M := Vrel G)
    hd').choose_spec, Fintype.card_fin]

open Classical in
/-- **the plane of a point of the bundle in the coordinates of the relative cocycle**: over a
good point `x = pr p`, transport `P` by the deck element to the fundamental domain `s(x)` and
read it in the coordinates `Ψ(s(x))` (tex 4537: "Run the forward walk on `d₀`-planes in
`𝓑`"); off the good locus (a null, invariant set, "Its multiple-branch set can be discarded on
every limit considered here", tex 1008) a fixed plane. -/
noncomputable def readR {d : ℕ} (z : G.Mt × GrV G d) : Submodule ℝ (Vrel G) :=
  if G.pr z.1 ∈ G.good then
    (LinearMap.range (dk G z.1 • z.2).1.mulVecLin).comap (psiL G (G.sec (G.pr z.1)))
  else P0 G d

lemma readR_good {d : ℕ} {z : G.Mt × GrV G d} (hx : G.pr z.1 ∈ G.good) :
    readR G z = (LinearMap.range (dk G z.1 • z.2).1.mulVecLin).comap (psiL G (G.sec (G.pr z.1))) :=
  by simp only [readR, hx, ↓reduceIte]

lemma readR_deck {d : ℕ} (γ : G.Γ) (z : G.Mt × GrV G d) : readR G (γ • z) = readR G z := by
  obtain ⟨p, P⟩ := z
  change readR G (γ • p, γ • P) = readR G (p, P)
  by_cases hx : G.pr p ∈ G.good
  · have hx' : G.pr (γ • p) ∈ G.good := by rwa [G.pr_deck]
    rw [readR_good G (z := (p, P)) hx, readR_good G (z := (γ • p, γ • P)) hx']
    simp only
    rw [dk_deck G hx, mul_smul, inv_smul_smul, G.pr_deck]
  · have hx' : G.pr (γ • p) ∉ G.good := by rwa [G.pr_deck]
    simp only [readR, hx, hx', ite_false]

/-- the transported plane lies in `𝓑` at the fundamental domain -/
lemma range_dk_le {d : ℕ} {z : G.Mt × GrV G d} (hz : planeInBR G z) (hx : G.pr z.1 ∈ G.good) :
    LinearMap.range (dk G z.1 • z.2).1.mulVecLin ≤ LinearMap.range (psiL G (G.sec (G.pr z.1))) := by
  have h := (planeInBR_deck G (dk G z.1) z).2 hz
  rintro _ ⟨v, rfl⟩
  rw [mem_range_psiL, ← dk_spec G hx]
  exact h v

/-- **the reading is equivariant**: `plane(h z) = M(h, x) plane(z)` for planes of `𝓑` -/
lemma readR_smul {d : ℕ} {z : G.Mt × GrV G d} (hz : planeInBR G z) (h : SL(2, ℝ)) :
    readR G (h • z.1, z.2) = (readR G z).map (relArel G h (G.pr z.1) : Vrel G →ₗ[ℝ] Vrel G) := by
  obtain ⟨p, P⟩ := z
  by_cases hx : G.pr p ∈ G.good
  · have hx' : G.pr (h • p) ∈ G.good := by rw [G.pr_smul]; exact (G.smul_mem_good_iff h _).2 hx
    rw [readR_good G (z := (p, P)) hx, readR_good G (z := (h • p, P)) hx']
    simp only
    rw [dk_smul G hx, mul_smul, smul_grV_val, range_push (isUnit_ρV G _) (dk G p • P).2.1,
      G.pr_smul]
    have hcomm : (ρV G (G.deckElt h (G.pr p))⁻¹).mulVecLin ∘ₗ psiL G (G.sec (G.pr p)) =
        psiL G (G.sec (h • G.pr p)) ∘ₗ (relArel G h (G.pr p) : Vrel G →ₗ[ℝ] Vrel G) := by
      refine LinearMap.ext fun w => ?_
      have := congrArg (· *ᵥ w) (transport_Psi G h hx)
      simp only [← Matrix.mulVec_mulVec, Psi_mulVec] at this
      simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearEquiv.coe_toLinearMap,
        relArel_apply]
      exact this
    have hR : LinearMap.range (dk G p • P).1.mulVecLin ≤
        LinearMap.range (psiL G (G.sec (G.pr p))) := range_dk_le G (z := (p, P)) hz hx
    exact comap_map_transport _ _ _ _ hcomm (psiL_injective G _) _ hR
  · have hx' : G.pr (h • p) ∉ G.good := by
      rw [G.pr_smul]; exact fun h' => hx ((G.smul_mem_good_iff h _).1 h')
    simp only [readR, hx, hx', ite_false]
    rw [relArel_of_not_good G h hx, Submodule.map_id]

lemma finrank_readR {d : ℕ} {z : G.Mt × GrV G d} (hz : planeInBR G z)
    (hd : d ≤ G.V.N - 2 + G.V.r) : Module.finrank ℝ (readR G z) = d := by
  by_cases hx : G.pr z.1 ∈ G.good
  · rw [readR_good G hx]
    set R := LinearMap.range (dk G z.1 • z.2).1.mulVecLin
    have hR := range_dk_le G hz hx
    have e := (Submodule.equivMapOfInjective _ (psiL_injective G (G.sec (G.pr z.1)))
      (R.comap (psiL G (G.sec (G.pr z.1))))).finrank_eq
    rw [e, Submodule.map_comap_eq_self hR]
    exact finrank_range_of_isOrthProj (dk G z.1 • z.2).2.1 (dk G z.1 • z.2).2.2
  · have e : readR G z = P0 G d := by simp only [readR, hx, ↓reduceIte]
    rw [e]
    exact finrank_P0 G hd

end Reading

/-! ## 8. The volume bridge: `J`-volumes in the bundle are Gram determinants of the cocycle -/

section Bridge

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StageRelV6 StageRelV7

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

lemma range_projOf {N k : ℕ} {M : Matrix (Fin N) (Fin k) ℝ} (hM : 0 < gramDet M) :
    LinearMap.range (projOf M).mulVecLin = LinearMap.range M.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨(M.transpose * M)⁻¹ *ᵥ (M.transpose *ᵥ v), by
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, projOf, Matrix.mul_assoc]⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨M *ᵥ v, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, projOf_mul_self hM]

lemma range_mulVecLin_eq_colSpan {n k : ℕ} (F : Matrix (Fin n) (Fin k) ℝ) :
    LinearMap.range F.mulVecLin = colSpan F := Matrix.range_mulVecLin F

/-- **The volume bridge.**  Over a good point `x = pr p`, for a plane `P` of `𝓑_p` read in the
coordinates of the relative cocycle as the column span of `F` (`readR`), the `J`-volume ratio
of `P` between `h p` and `p` (flat transport is the identity in the marked cover) equals the
Gram ratio of `M(h, x) F` and `F`:
`volSq(H_J(h p), P) · gramDet F = volSq(H_J(p), P) · gramDet(M(h, x) F)`.
Proof: deck transformations rescale both volumes by the same factor (`volSq_deck`); at the
fundamental domain `P` is the projection onto `Ψ(s x) F` (`orthProj_eq_of_range_eq`); volumes
through frames (`volSq_projOf_mul`); `Ψ` is `J`-orthonormal (`Psi_isom`) and conjugates flat
transport to the cocycle (`transport_Psi`). -/
theorem volSq_bridge {d : ℕ} {p : G.Mt} {P : GrV G d} (hz : planeInBR G (p, P))
    (hx : G.pr p ∈ G.good) (h : SL(2, ℝ)) {F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin d) ℝ}
    (hF : 0 < gramDet F) (hFs : colSpan F = readR G (p, P)) :
    volSq (HJ G (h • p)) P.1 * gramDet F =
      volSq (HJ G p) P.1 * gramDet (G.relCocycle.M h (G.pr p) * F) := by
  set x := G.pr p with hxdef
  set q := G.sec x with hqdef
  set γ := dk G p
  have hq : γ • p = q := dk_spec G hx
  -- step 1: deck
  have e1 : volSq (HJ G (h • q)) (γ • P).1 = volSq (HJ G (h • p)) P.1 * cdeck G γ P := by
    rw [← volSq_deck, ← hq, G.deck_comm]
  have e2 : volSq (HJ G q) (γ • P).1 = volSq (HJ G p) P.1 * cdeck G γ P := by
    rw [← volSq_deck, hq]
  -- step 2: the plane at the fundamental domain is spanned by `Ψ(q) F`
  set Fv := Psi G q * F with hFv
  have hinj : Function.Injective Fv.mulVec := by
    intro u w huw
    have h1 : psiL G q (F *ᵥ u) = psiL G q (F *ᵥ w) := by
      rw [← Psi_mulVec, ← Psi_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; exact huw
    exact (gramDet_pos_iff F).1 hF (psiL_injective G q h1)
  have hFvpos : 0 < gramDet Fv := (gramDet_pos_iff Fv).2 hinj
  have hP' : (γ • P).1 = projOf Fv := by
    refine orthProj_eq_of_range_eq (γ • P).2.1 (projOf_mem hFvpos).1 ?_
    have hFs' : LinearMap.range F.mulVecLin = readR G (p, P) :=
      (range_mulVecLin_eq_colSpan F).trans hFs
    rw [range_projOf hFvpos, hFv, Matrix.mulVecLin_mul, LinearMap.range_comp, hFs',
      readR_good G (z := (p, P)) hx]
    have hle := range_dk_le G (z := (p, P)) hz hx
    have hPsi : (Psi G q).mulVecLin = psiL G q := LinearMap.ext fun w => Psi_mulVec G q w
    rw [hPsi]
    exact (Submodule.map_comap_eq_self hle).symm
  -- step 3: volumes through the frame `Fv`
  have a1 := volSq_projOf_mul (HJ G (h • q)) hFvpos
  have a2 := volSq_projOf_mul (HJ G q) hFvpos
  -- step 4: at `q` the coordinates are `J`-orthonormal
  have b2 : (Fvᵀ * HJ G q * Fv).det = gramDet F := by
    rw [gramDet, hFv, transpose_mul]
    have : (Fᵀ * (Psi G q)ᵀ * HJ G q * (Psi G q * F)) =
        Fᵀ * ((Psi G q)ᵀ * HJ G q * Psi G q) * F := by
      simp only [Matrix.mul_assoc]
    rw [this, Psi_isom, Matrix.mul_one]
  -- step 5: at `h q` the coordinates are transported by the cocycle
  set δ := G.deckElt h x
  have hhq : h • q = δ • G.sec (h • x) := (G.deckElt_spec h hx).symm
  have hHJ : HJ G (h • q) = (ρV G δ⁻¹)ᵀ * HJ G (G.sec (h • x)) * ρV G δ⁻¹ := by
    rw [HJ_deck G δ⁻¹ (h • q), hhq, inv_smul_smul]
  have b1 : (Fvᵀ * HJ G (h • q) * Fv).det = gramDet (G.relCocycle.M h x * F) := by
    have hT := transport_Psi G h hx
    have : Fvᵀ * HJ G (h • q) * Fv = (G.relCocycle.M h x * F)ᵀ *
        ((Psi G (G.sec (h • x)))ᵀ * HJ G (G.sec (h • x)) * Psi G (G.sec (h • x))) *
          (G.relCocycle.M h x * F) := by
      rw [hHJ, hFv]
      have e3 : ρV G δ⁻¹ * (Psi G q * F) = Psi G (G.sec (h • x)) * (G.relCocycle.M h x * F) := by
        rw [← Matrix.mul_assoc, hT, Matrix.mul_assoc]
      calc (Psi G q * F)ᵀ * ((ρV G δ⁻¹)ᵀ * HJ G (G.sec (h • x)) * ρV G δ⁻¹) * (Psi G q * F)
          = (ρV G δ⁻¹ * (Psi G q * F))ᵀ * HJ G (G.sec (h • x)) * (ρV G δ⁻¹ * (Psi G q * F)) := by
            rw [transpose_mul (ρV G δ⁻¹)]; simp only [Matrix.mul_assoc]
        _ = _ := by
            rw [e3, transpose_mul (Psi G (G.sec (h • x)))]; simp only [Matrix.mul_assoc]
    rw [this, Psi_isom, Matrix.mul_one, gramDet]
  -- conclusion
  rw [← hP'] at a1 a2
  rw [b1, e1] at a1
  rw [b2, e2] at a2
  rw [← a1, ← a2]
  ring

end Bridge

/-! ## 9. The walk space of Lemma 11.4 and Lemma 11.4 on it -/

section Frame

/-- a frame (columns = a basis) of a subspace of dimension `d` -/
noncomputable def frameSub {n d : ℕ} (S : Submodule ℝ (Fin n → ℝ)) : Matrix (Fin n) (Fin d) ℝ :=
  open Classical in
  if h : Module.finrank ℝ S = d then
    fun i j => ((Module.finBasisOfFinrankEq ℝ S h) j : Fin n → ℝ) i
  else 0

lemma frameSub_spec {n d : ℕ} (S : Submodule ℝ (Fin n → ℝ)) (h : Module.finrank ℝ S = d) :
    0 < gramDet (frameSub (d := d) S) ∧ StageRelV7.colSpan (frameSub (d := d) S) = S := by
  set b := Module.finBasisOfFinrankEq ℝ S h
  have hF : frameSub (d := d) S = fun i j => (b j : Fin n → ℝ) i := by
    simp only [frameSub, h, ↓reduceDIte, b]
    rfl
  have e : ∀ c : Fin d → ℝ, frameSub (d := d) S *ᵥ c = ((b.equivFun.symm c : S) : Fin n → ℝ) := by
    intro c
    funext i
    rw [hF, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, Finset.sum_apply]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨(gramDet_pos_iff _).2 fun c c' hcc => ?_, ?_⟩
  · rw [e, e] at hcc
    exact b.equivFun.symm.injective (Subtype.ext hcc)
  · have hr : (fun j i => frameSub (d := d) S i j) = S.subtype ∘ b := by
      funext j i; rw [hF]; rfl
    rw [StageRelV7.colSpan, hr, Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]

end Frame

section Walk

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StageRelV6 StageRelV7 RelBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} (I : FlatInputs G) (d : ℕ)

namespace RelBundle

/-- **the sub-bundle of planes of `𝓑 = π⁻¹ B`** ("`d₀`-planes in `𝓑`", tex 4537, 4673) -/
noncomputable def bSubR : SubMulAction SL(2, ℝ) (RelBundle G I d) where
  carrier := mk I d '' {z | planeInBR G z}
  smul_mem' h := by
    rintro _ ⟨⟨p, P⟩, hz, rfl⟩
    exact ⟨(h • p, P), (planeInBR_smul G h p P).2 hz, rfl⟩

lemma mem_bSubR_mk (z : G.Mt × GrV G d) : mk I d z ∈ bSubR I d ↔ planeInBR G z := by
  refine ⟨?_, fun hz => ⟨z, hz, rfl⟩⟩
  rintro ⟨z', hz', he⟩
  obtain ⟨γ, hγ⟩ := Quotient.exact he
  have hγ' : γ • z = z' := hγ
  rw [← hγ'] at hz'
  exact (planeInBR_deck G γ z).1 hz'

lemma isClosed_bSubR : IsClosed (bSubR I d : Set (RelBundle G I d)) := by
  rw [← (isOpenQuotientMap_mk I d).isQuotientMap.isClosed_preimage]
  have e : mk I d ⁻¹' (bSubR I d : Set (RelBundle G I d)) = {z | planeInBR G z} := by
    ext z
    exact mem_bSubR_mk I d z
  rw [e]
  exact isClosed_planeInBR G d

lemma exists_rep (z : bSubR I d) : ∃ w : G.Mt × GrV G d, planeInBR G w ∧ mk I d w = z.1 := by
  obtain ⟨w, hw, he⟩ := z.2
  exact ⟨w, hw, he⟩

/-- the plane of a point of the bundle in the coordinates of the relative cocycle -/
noncomputable def readB : RelBundle G I d → Submodule ℝ (Vrel G) :=
  Quotient.lift (readR G) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    rw [← hγ]
    exact readR_deck G γ b

/-- the normalized `J`-volume ratio `‖w‖_{J, h p} / ‖w‖_{J, p}` on representatives -/
noncomputable def jR (h : SL(2, ℝ)) (z : G.Mt × GrV G d) : ℝ := vJ G (h • z.1) z.2 / vJ G z.1 z.2

/-- the normalized star norm `‖w‖_{*, h p} / ‖w‖_{J, p}` on representatives -/
noncomputable def sR (h : SL(2, ℝ)) (z : G.Mt × GrV G d) : ℝ :=
  starJ G (h • z.1) z.2 / vJ G z.1 z.2

lemma jR_smul (h : SL(2, ℝ)) (γ : G.Γ) (z : G.Mt × GrV G d) : jR d h (γ • z) = jR d h z := by
  obtain ⟨p, P⟩ := z
  change vJ G (h • γ • p) (γ • P) / vJ G (γ • p) (γ • P) = _
  rw [← G.deck_comm, vJ_deck, vJ_deck, mul_div_mul_left _ _ (sqrt_cdeck_pos G γ P p).ne']
  rfl

lemma sR_smul (h : SL(2, ℝ)) (γ : G.Γ) (z : G.Mt × GrV G d) : sR d h (γ • z) = sR d h z := by
  obtain ⟨p, P⟩ := z
  change starJ G (h • γ • p) (γ • P) / vJ G (γ • p) (γ • P) = _
  rw [← G.deck_comm, starJ_deck, vJ_deck, mul_div_mul_left _ _ (sqrt_cdeck_pos G γ P p).ne']
  rfl

variable {d}

/-- the normalized `J`-volume ratio on the bundle -/
noncomputable def jB (h : SL(2, ℝ)) : RelBundle G I d → ℝ :=
  Quotient.lift (jR d h) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    rw [← hγ]
    exact jR_smul d h γ b

/-- the normalized star norm on the bundle -/
noncomputable def sB (h : SL(2, ℝ)) : RelBundle G I d → ℝ :=
  Quotient.lift (sR d h) fun a b hab => by
    obtain ⟨γ, hγ⟩ := hab
    rw [← hγ]
    exact sR_smul d h γ b

variable (d)

/-- the walk space of Lemma 11.4: the bundle of `d`-planes of `𝓑` -/
abbrev Wk := ↥(bSubR I d)

/-- the base point -/
noncomputable def projW (z : Wk I d) : unitAreaLocus A := proj I d z.1

/-- the plane in the coordinates of the relative cocycle -/
noncomputable def planeW (z : Wk I d) : Submodule ℝ (Vrel G) := readB I d z.1

lemma projW_smul (h : SL(2, ℝ)) (z : Wk I d) : projW I d (h • z) = h • projW I d z :=
  proj_smul I d h z.1

lemma planeW_smul (h : SL(2, ℝ)) (z : Wk I d) :
    planeW I d (h • z) = (planeW I d z).map (relArel G h (projW I d z) : Vrel G →ₗ[ℝ] Vrel G) := by
  obtain ⟨w, hw, he⟩ := exists_rep I d z
  have e1 : (h • z).1 = mk I d (h • w.1, w.2) := by
    change h • z.1 = _; rw [← he]; rfl
  simp only [planeW, projW, e1, ← he]
  exact readR_smul G hw h

lemma finrank_planeW (hd : d ≤ G.V.N - 2 + G.V.r) (z : Wk I d) :
    Module.finrank ℝ (planeW I d z) = d := by
  obtain ⟨w, hw, he⟩ := exists_rep I d z
  have e : planeW I d z = readR G w := by rw [planeW, ← he]; rfl
  rw [e]
  exact finrank_readR G hw hd

lemma continuous_projW : Continuous (projW I d) :=
  (continuous_proj I d).comp continuous_subtypeVal

lemma continuous_aSL_smul : Continuous fun q : ℝ × Wk I d => SL2.aSL q.1 • q.2 :=
  (((SL2.continuous_aSL.comp continuous_fst).smul
    (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

/-- **the `GrowthSetup` on the walk space of Lemma 11.4** (restriction to the closed invariant
sub-bundle of planes of `𝓑`) -/
noncomputable def growthSetupW (SI : StarInputs G d) {ι : Type*} (Nset : ι → Set (unitAreaLocus A))
    (F : ι → unitAreaLocus A → ℝ≥0∞) (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι) :
    GrowthSetup (Wk I d) ι :=
  (growthSetup I d SI Nset F hF a₀).restrict (bSubR I d) (isClosed_bSubR I d)

end RelBundle

end Walk

/-! ## 10. Lemma 11.4 on the relative flat bundle (no free chart) -/

section L114

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  RelBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **the `J`-volume growth of a plane of the bundle is the Gram growth of the relative cocycle
on its coordinate frame** (consequence of `volSq_bridge`) -/
lemma log_jR_eq {G : Cover (g := g) (κ := κ) μ} {d : ℕ} {p : G.Mt} {P : GrV G d}
    (hz : planeInBR G (p, P)) (hx : G.pr p ∈ G.good) (h : SL(2, ℝ))
    {F : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin d) ℝ} (hF : 0 < gramDet F)
    (hFs : colSpan F = readR G (p, P)) :
    Real.log (jR d h (p, P)) =
      (Real.log (gramDet (G.relCocycle.M h (G.pr p) * F)) - Real.log (gramDet F)) / 2 := by
  have hb := volSq_bridge G hz hx h hF hFs
  have ha := volSq_HJ_pos G (h • p) P.2.1
  have hp := volSq_HJ_pos G p P.2.1
  have hM : 0 < gramDet (G.relCocycle.M h (G.pr p) * F) := by
    have : 0 < volSq (HJ G p) P.1 * gramDet (G.relCocycle.M h (G.pr p) * F) := by
      rw [← hb]; exact mul_pos ha hF
    exact pos_of_mul_pos_right this hp.le
  have hl := congrArg Real.log hb
  rw [Real.log_mul ha.ne' hF.ne', Real.log_mul hp.ne' hM.ne'] at hl
  simp only [jR, vJ]
  rw [Real.log_div (Real.sqrt_pos.2 ha).ne' (Real.sqrt_pos.2 hp).ne', Real.log_sqrt ha.le,
    Real.log_sqrt hp.le]
  linarith

/-- **Lemma 11.4 (forward growth in degree `d₀`) on the relative flat bundle of planes of `𝓑`,
with no free chart.** the walk space is the actual bundle `Wk FI d₀` of `d₀`-planes of `𝓑` over
`M̃ / Γ` (`RelBundle`, `bSubR`) with the star-norm increment (`growthSetupW`), so the following
hypotheses are **built or derived**:
* the walk space `Z`, its `GrowthSetup` (metric, continuous action, continuous bounded increment,
  proper heights and drift) — built from (G) `SI : StarInputs` (tex 4645–4648), `FI : FlatInputs`
  (covering theory) and the heights `F` (Lemma 2.1);
* the bundle chart `proj, plane, hproj, hplane, hπp, hdim` — `projW`, `planeW` (reading at the
  fundamental domain in the coordinates of `Cover.relCocycle`), `projW_smul`, `planeW_smul`,
  `finrank_planeW`;
* the frames `Fz, hFz` — `frameSub`; the comparison `hcmpJ` — **derived exactly** (difference `0`
  at every good point) from the volume bridge `volSq_bridge`;
* the star norm `nS, nJ, hc, hcJ, hpos, hlow, hup` — the normalized star norm and `J`-volume of the
  bundle (`sB`, `jB`), the comparisons `vJ ≤ ‖·‖_* ≤ C_Z vJ` (`le_star`, `star_le`);
* `hc_diag` (bounded diagonal increments, `abs_c_le`), `hact_a` (continuity), `hf_inv` (from the
  invariance `hN` of the loci). -/
theorem rel_forward_growth_flat {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    (FI : FlatInputs I.G) (SI : StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r))
    {ι : Type*} (Nset : ι → Set (unitAreaLocus A)) (F : ι → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight (Nset a) (F a)) (a₀ : ι)
    (hN : ∀ (a : ι) (h : SL(2, ℝ)) (x : unitAreaLocus A), h • x ∈ Nset a ↔ x ∈ Nset a)
    (μ₀ : Measure (unitAreaLocus A)) (hgood0 : ∀ᵐ x ∂μ₀, x ∈ I.G.good)
    (hBadm : MeasurableSet (relPlaneModelFwd I.G ((I.G.V.N - 2) / 2)
      (projW FI ((I.G.V.N - 2) / 2 + I.G.V.r)) (planeW FI ((I.G.V.N - 2) / 2 + I.G.V.r))
      (projW_smul FI _) (planeW_smul FI _)).Bad)
    (Λ : ℝ) (O : OseledetsRelX I.G μ₀ ((I.G.V.N - 2) / 2) ((I.G.V.N - 2) / 2 + I.G.V.r) Λ)
    (ℓr : unitAreaLocus A → ℝ) (hℓr : ∀ k : ℕ, Measurable fun x => ℓr (SL2.aSL k • x))
    {C₀ q : ℝ} (hC₀ : 0 < C₀) (hq : 0 ≤ q) (hCz : ∀ x, SI.Cz x ≤ C₀ * Real.exp (q * ℓr x))
    {p : ℝ} (hp : 0 < p) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hmom : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (p * ℓr (SL2.aSL k • x))) ∂μ₀ ≤ M)
    (EFW : EFW18X I μ₀ ((I.G.V.N - 2) / 2))
    (hinv : ∀ h : SL(2, ℝ), μ₀.map (fun x => h • x) = μ₀)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ₀) (ηH : Measure SL(2, ℝ)) [SFinite ηH]
    (hqi : ∀ (h : SL(2, ℝ)) (s : Set SL(2, ℝ)), ηH ((fun g' => g' * h) ⁻¹' s) = 0 ↔ ηH s = 0)
    (hΦm : Measurable fun p : unitAreaLocus A × SL(2, ℝ) =>
      PhiH I.G ((I.G.V.N - 2) / 2) p.1 p.2)
    (hhoro : ∀ᵐ x ∂μ₀, essAnn ηH (PhiH I.G ((I.G.V.N - 2) / 2) x) =
      essAnn volume (fun s : ℝ => PhiH I.G ((I.G.V.N - 2) / 2) x (SL2.uSL s)))
    (hdense : ∀ᵐ x ∂μ₀, FrameDense (relJ I) volume (fun s => frameOf (fun k => relPi I
      ((relPlaneModelFwd I.G ((I.G.V.N - 2) / 2) (projW FI ((I.G.V.N - 2) / 2 + I.G.V.r))
        (planeW FI ((I.G.V.N - 2) / 2 + I.G.V.r)) (projW_smul FI _) (planeW_smul FI _)).Ψ
          x s k))))
    (hclass : ∀ ν' : Measure (Wk FI ((I.G.V.N - 2) / 2 + I.G.V.r)), IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      (∀ t : ℝ, ν'.map (fun z => SL2.aSL t • z) = ν') →
      ν'.map (fun z => (-1 : SL(2, ℝ)) • z) = ν' →
      (∀ a, ν' {z | (growthSetupW FI _ SI Nset F hF a₀).f a z = ⊤} = 0) →
      ν'.map (projW FI _) = μ₀)
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ⊤) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure (Wk FI ((I.G.V.N - 2) / 2 + I.G.V.r))),
      IsProbabilityMeasure ν →
      (growthSetupW FI _ SI Nset F hF a₀).toWalkSetup.Admissible Cb N ν →
      (unifShear.prod ν).real
        {p : ℝ × Wk FI ((I.G.V.N - 2) / 2 + I.G.V.r) | ε * N <
          |(growthSetupW FI _ SI Nset F hF a₀).c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤
          C * Real.exp (-c * N) := by
  let d₀ : ℕ := (I.G.V.N - 2) / 2 + I.G.V.r
  have hd : d₀ ≤ I.G.V.N - 2 + I.G.V.r := Nat.add_le_add_right (Nat.div_le_self _ _) _
  let Gw := growthSetupW FI d₀ SI Nset F hF a₀
  let nJ : ℕ → Wk FI d₀ → ℝ := fun k z => jB FI (SL2.aSL k) z.1
  let nS : ℕ → Wk FI d₀ → ℝ := fun k z => sB FI (SL2.aSL k) z.1
  let cJ : ℕ → Wk FI d₀ → ℝ := fun k z => Real.log (nJ k z / nJ 0 z)
  have ha0 : SL2.aSL ((0 : ℕ) : ℝ) = 1 := by rw [Nat.cast_zero, SL2.aSL_zero]
  -- values on representatives
  have hnJ : ∀ k (z : Wk FI d₀) (w : I.G.Mt × GrV I.G d₀), mk FI d₀ w = z.1 →
      nJ k z = jR d₀ (SL2.aSL k) w := by
    intro k z w he; simp only [nJ, ← he]; rfl
  have hnS : ∀ k (z : Wk FI d₀) (w : I.G.Mt × GrV I.G d₀), mk FI d₀ w = z.1 →
      nS k z = sR d₀ (SL2.aSL k) w := by
    intro k z w he; simp only [nS, ← he]; rfl
  have hjR0 : ∀ w : I.G.Mt × GrV I.G d₀, jR d₀ (SL2.aSL ((0 : ℕ) : ℝ)) w = 1 := by
    intro w; rw [jR, ha0, one_smul, div_self (vJ_pos I.G _ _).ne']
  have hcJ' : ∀ k (z : Wk FI d₀) (w : I.G.Mt × GrV I.G d₀), mk FI d₀ w = z.1 →
      cJ k z = Real.log (jR d₀ (SL2.aSL k) w) := by
    intro k z w he
    simp only [cJ]
    rw [hnJ k z w he, hnJ 0 z w he, hjR0, div_one]
  refine rel_forward_growth_stratum2 I Gw μ₀ (projW FI d₀) (planeW FI d₀) (projW_smul FI d₀)
    (planeW_smul FI d₀) (continuous_projW FI d₀).measurable hBadm (finrank_planeW FI d₀ hd) Λ O
    (fun z => frameSub (planeW FI d₀ z)) (fun z => frameSub_spec _ (finrank_planeW FI d₀ hd z))
    cJ ?_ nS nJ SI.Cz ℓr hℓr ?_ (fun _ _ => rfl) ?_ ?_ ?_ hC₀ hq hCz hp hM hmom EFW hinv herg ηH
    hqi hΦm hhoro hdense ?_ (continuous_aSL_smul FI d₀).measurable ?_ hclass hε Cb hCb
  · -- `hcmpJ`, derived exactly from the volume bridge
    filter_upwards [hgood0] with x hx z hz
    obtain ⟨w, hw, he⟩ := exists_rep FI d₀ z
    have hpx : I.G.pr w.1 = x := by rw [← hz]; simp only [projW, ← he]; rfl
    have hpl : planeW FI d₀ z = readR I.G w := by rw [planeW, ← he]; rfl
    have hspec := frameSub_spec (d := d₀) _ (finrank_planeW FI d₀ hd z)
    rw [hpl] at hspec
    have key : ∀ k : ℕ, (cJ k z - (Real.log (gramDet (I.G.relCocycle.M (SL2.aSL (k : ℝ)) x *
        frameSub (d := d₀) (planeW FI d₀ z))) -
          Real.log (gramDet (frameSub (d := d₀) (planeW FI d₀ z)))) / 2) /
        k = 0 := by
      intro k
      rw [hcJ' k z w he, hpl]
      rw [← hpx] at hx ⊢
      obtain ⟨p', P'⟩ := w
      rw [log_jR_eq hw hx (SL2.aSL k) hspec.1 hspec.2, sub_self, zero_div]
    simp only [key]
    exact tendsto_const_nhds
  · -- `hc`
    intro k z
    obtain ⟨w, hw, he⟩ := exists_rep FI d₀ z
    rw [hnS k z w he, hnS 0 z w he]
    change c SI (SL2.aSL k) z.1 = _
    rw [← he, c_mk]
    obtain ⟨p', P'⟩ := w
    simp only [cR, sR, ha0, one_smul]
    rw [div_div_div_cancel_right₀ (vJ_pos I.G _ _).ne', Real.log_div (starJ_pos SI _ _).ne'
      (starJ_pos SI _ _).ne']
  · -- `hpos`
    intro k z
    obtain ⟨w, hw, he⟩ := exists_rep FI d₀ z
    rw [hnJ k z w he]
    exact div_pos (vJ_pos I.G _ _) (vJ_pos I.G _ _)
  · -- `hlow`
    intro k z
    obtain ⟨w, hw, he⟩ := exists_rep FI d₀ z
    rw [hnJ k z w he, hnS k z w he]
    exact div_le_div_of_nonneg_right (vJ_le_starJ SI _ _) (vJ_pos I.G _ _).le
  · -- `hup`
    intro k z
    obtain ⟨w, hw, he⟩ := exists_rep FI d₀ z
    rw [hnJ k z w he, hnS k z w he]
    have hpz : projW FI d₀ z = I.G.pr w.1 := by simp only [projW, ← he]; rfl
    rw [hpz, ← I.G.pr_smul, jR, sR, mul_div_assoc']
    exact div_le_div_of_nonneg_right (starJ_le SI _ _) (vJ_pos I.G _ _).le
  · -- `hc_diag`
    refine ⟨((4 * d₀ : ℕ) : ℝ), fun t ht z => ?_⟩
    refine (abs_c_le SI _ z.1).trans ?_
    have h1 := log_sz_aSL_le t
    rw [abs_of_nonneg ht.1] at h1
    calc ((4 * d₀ : ℕ) : ℝ) * Real.log (sz (SL2.aSL t)) ≤ ((4 * d₀ : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left (h1.trans ht.2) (Nat.cast_nonneg _)
      _ = _ := mul_one _
  · -- `hf_inv`
    intro a h z
    change F a (proj FI d₀ (h • z.1)) = ⊤ ↔ F a (proj FI d₀ z.1) = ⊤
    rw [proj_smul, (hF a).eq_top_iff, (hF a).eq_top_iff, hN]

end L114

/-! ## 11. Lemma 11.5 from Lemma 11.4 on the relative flat bundle -/

section L115

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  RelBundle MixedCase RelForecastTests

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Ratios

variable {G : Cover (g := g) (κ := κ) μ} {FI : FlatInputs G} {d : ℕ}

/-- the star/`J` ratio of the plane at the image point, `‖w‖_{*, h p} / ‖w‖_{J, h p}` -/
noncomputable def ratB (h : SL(2, ℝ)) (ζ : RelBundle G FI d) : ℝ := sB FI h ζ / jB FI h ζ

lemma jB_mk (h : SL(2, ℝ)) (w : G.Mt × GrV G d) : jB FI h (mk FI d w) = jR d h w := rfl

lemma sB_mk (h : SL(2, ℝ)) (w : G.Mt × GrV G d) : sB FI h (mk FI d w) = sR d h w := rfl

lemma ratB_mk (h : SL(2, ℝ)) (w : G.Mt × GrV G d) :
    ratB h (mk FI d w) = starJ G (h • w.1) w.2 / vJ G (h • w.1) w.2 := by
  rw [ratB, jB_mk, sB_mk, jR, sR, div_div_div_cancel_right₀ (vJ_pos G _ _).ne']

lemma jB_pos (h : SL(2, ℝ)) (ζ : RelBundle G FI d) : 0 < jB FI h ζ := by
  obtain ⟨w, rfl⟩ := mk_surjective FI d ζ
  exact div_pos (vJ_pos G _ _) (vJ_pos G _ _)

lemma one_le_ratB (SI : StarInputs G d) (h : SL(2, ℝ)) (ζ : RelBundle G FI d) :
    1 ≤ ratB h ζ := by
  obtain ⟨w, rfl⟩ := mk_surjective FI d ζ
  rw [ratB_mk, one_le_div (vJ_pos G _ _)]
  exact vJ_le_starJ SI _ _

lemma ratB_le (SI : StarInputs G d) (h : SL(2, ℝ)) (ζ : RelBundle G FI d) :
    ratB h ζ ≤ SI.Cz (proj FI d (h • ζ)) := by
  obtain ⟨w, rfl⟩ := mk_surjective FI d ζ
  rw [ratB_mk, div_le_iff₀ (vJ_pos G _ _)]
  exact starJ_le SI _ _

/-- the star increment splits into the `J`-volume growth and the two star/`J` ratios -/
lemma c_eq_log (SI : StarInputs G d) (h : SL(2, ℝ)) (ζ : RelBundle G FI d) :
    c SI h ζ = Real.log (jB FI h ζ) + Real.log (ratB h ζ) - Real.log (ratB 1 ζ) := by
  obtain ⟨w, rfl⟩ := mk_surjective FI d ζ
  rw [c_mk, jB_mk, ratB_mk, ratB_mk, one_smul, cR, jR]
  have h1 := vJ_pos G (h • w.1) w.2
  have h2 := vJ_pos G w.1 w.2
  have h3 := starJ_pos SI (h • w.1) w.2
  have h4 := starJ_pos SI w.1 w.2
  rw [Real.log_div h1.ne' h2.ne', Real.log_div h3.ne' h1.ne', Real.log_div h4.ne' h2.ne']
  ring

end Ratios

variable (G : Cover (g := g) (κ := κ) μ)

/-- **the global data of the walk of Lemma 11.4**: the covering inputs, the star norm inputs (G),
regularized heights (Lemma 2.1) and the admissibility bounds `Cb` of the initial laws -/
structure RelWalk where
  FI : FlatInputs G
  SI : StarInputs G ((G.V.N - 2) / 2 + G.V.r)
  ι : Type
  Nset : ι → Set (unitAreaLocus A)
  F : ι → unitAreaLocus A → ℝ≥0∞
  hF : ∀ a, IsRegularHeight (Nset a) (F a)
  a₀ : ι
  Cb : ι → ℝ≥0∞

variable {G}

/-- the walk space -/
abbrev RelWalk.Z (RW : RelWalk G) := Wk RW.FI ((G.V.N - 2) / 2 + G.V.r)

/-- the growth setup of the walk -/
noncomputable def RelWalk.Gw (RW : RelWalk G) : GrowthSetup RW.Z RW.ι :=
  growthSetupW RW.FI _ RW.SI RW.Nset RW.F RW.hF RW.a₀

/-- **the conclusion of Lemma 11.4** for the walk `RW`, for every `ε > 0` (proved by
`rel_forward_growth_flat`, see `l114_of_flat`) -/
def L114 (RW : RelWalk G) (Λ : ℝ) : Prop :=
  ∀ ε > 0, ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure RW.Z), IsProbabilityMeasure ν →
    RW.Gw.toWalkSetup.Admissible RW.Cb N ν →
    (unifShear.prod ν).real {p : ℝ × RW.Z | ε * N <
      |RW.Gw.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤ C * Real.exp (-c * N)

lemma L114.ofEq {RW : RelWalk G} {Λ Λ' : ℝ} (H : L114 RW Λ) (h : Λ' = Λ) : L114 RW Λ' :=
  h ▸ H

/-- **the inputs of Lemma 11.5 at one visit, with the second interval on the relative flat
bundle.**  The arguments of `Exc115.ofStar` (same classification there:
`hfac, hS, hM, hvw, hcont, hmeas, H1, H4`, the constants, the moment data `ℓ, …, hmom`, `hCz` (G),
`hee, hslack` (D)), **except**: the walk space and its increment are those of the relative flat
bundle (`RW.Z`, `RW.Gw.c`); `hgrowth` is **derived** from Lemma 11.4 (`L114`, applied in `toExc`)
with the admissibility of the intermediate laws `hadm` ("For every initial distribution of
`d₀`-planes in `𝓑` over `ρ_{i+N}`", Lemma 11.4's hypothesis on the initial law); the star norm data
`nS0, nJ0, nS1, nJ1, Cz1, hc, hJ0, hJ1, hpos1, hlow0, hlow1, hup` are **derived** from the bundle
(`ratB`, `c_eq_log`, `one_le_ratB`, `ratB_le`).  New (D) fields:
* `hW`: the wedge at the intermediate point is nondegenerate;
* `hlinkJ`: the coordinates of `T₁, T₂` are `J`-orthonormal coordinates of the plane `Φ Θ (z, b)`:
  the squared `J`-volume ratio of that plane along `a_N u_t` is the Gram ratio (it holds for the
  coordinates of the relative cocycle by the volume bridge, `hlinkJ_of_read`). -/
structure Exc115In (RW : RelWalk G) (Λ D η' : ℝ) (L m d i : ℕ) : Type 1 where
  ε : ℝ
  c₁ : ℝ
  C : ℝ
  c₄ : ℝ
  C₅ : ℝ
  hc₁ : 0 < c₁
  hC : 0 < C
  hc₄ : 0 < c₄
  hC₅ : 0 ≤ C₅
  hε : 0 < ε
  hε1 : ε * (L + 3) < (D - 1) / 2
  hε2 : ε * L < (2 - D) / 2
  hm : m0_115 (Λ := Λ) hc₁ hC hc₄ hC₅ hε hε1 hε2 ≤ m
  Z : Type
  [mZ : MeasurableSpace Z]
  ν : Measure Z
  [hν : IsProbabilityMeasure ν]
  T : Z → ℝ → Matrix (Fin d) (Fin d) ℝ
  T₁ : Z → ℝ → Matrix (Fin d) (Fin d) ℝ
  T₂ : Z → ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ
  hfac : ∀ z b t, T z (b + Real.exp (-(2 * m)) * t) = T₂ z b t * T₁ z b
  P : Type
  [mP : MetricSpace P]
  [msP : MeasurableSpace P]
  [bP : BorelSpace P]
  [scP : SecondCountableTopology P]
  S : Set P
  hS : S.Nonempty
  Mf : Z → P → Matrix (Fin d) (Fin i) ℝ
  vf : Z → P → Fin d → ℝ
  wf : Z → P → Fin d → ℝ
  hM : ∀ z, ∀ p ∈ S, gramDet (Mf z p) = 1
  hvw : ∀ z, ∀ p ∈ S, Real.sqrt (gramDet (snocCol (Mf z p) (vf z p))) +
    Real.sqrt (gramDet (snocCol (Mf z p) (wf z p))) = 1
  hcont : ∀ z s, Continuous fun p =>
    Real.sqrt (gramDet (T z s * snocCol (Mf z p) (vf z p + s • wf z p)))
  hmeas : ∀ Θ : Z → P, Measurable Θ →
    Measurable (fun q : Z × ℝ => Real.sqrt (gramDet (snocCol (Mf q.1 (Θ q.1))
      (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1))))) ∧
    Measurable (fun q : Z × ℝ => Real.sqrt (gramDet (T q.1 q.2 * snocCol (Mf q.1 (Θ q.1))
      (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1)))))
  e₁ : ℝ
  e₄ : ℝ
  he₁ : 0 ≤ e₁
  he₄ : 0 ≤ e₄
  H1 : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
    (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
    ¬ (c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) ≤
        gramDet (T₁ p.2.1 p.2.2 * Mf p.2.1 (Θ p.2.1)) ∧
      ∀ x, eucl x ≤ C * Real.exp ((1 + ε) * m) * eucl (T₁ p.2.1 p.2.2 *ᵥ x))} ≤
      ENNReal.ofReal e₁
  N : ℕ
  hN : (N : ℝ) = (L - 1) * m
  εg : ℝ
  hεg : 0 < εg
  ε' : ℝ
  Φ : (Z → P) → Z × ℝ → RW.Z
  hΦ : ∀ Θ : Z → P, Measurable Θ → Measurable (Φ Θ)
  hadm : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
    RW.Gw.toWalkSetup.Admissible RW.Cb N ((ν.prod unifStep).map (Φ Θ))
  hW : ∀ (Θ : Z → P) (z : Z) (b : ℝ),
    0 < gramDet (T₁ z b * snocCol (Mf z (Θ z)) (vf z (Θ z) + b • wf z (Θ z)))
  hlinkJ : ∀ (Θ : Z → P) (t : ℝ) (z : Z) (b : ℝ),
    jB RW.FI (SL2.aSL N * SL2.uSL t) (Φ Θ (z, b)).1 ^ 2 *
      gramDet (T₁ z b * snocCol (Mf z (Θ z)) (vf z (Θ z) + b • wf z (Θ z))) =
    gramDet (T₂ z b t * (T₁ z b * snocCol (Mf z (Θ z)) (vf z (Θ z) + b • wf z (Θ z))))
  ℓ : (Z → P) → ℝ × (Z × ℝ) → ℝ
  hℓ : ∀ Θ : Z → P, Measurable Θ → Measurable (ℓ Θ)
  C₀ : ℝ
  q : ℝ
  pm : ℝ
  hq : 0 < q
  hpm : 0 < pm
  Mm : ℝ≥0∞
  hmom : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
    ∫⁻ ω, ENNReal.ofReal (Real.exp (pm * ℓ Θ ω)) ∂(unifShear.prod (ν.prod unifStep)) ≤ Mm
  hCz : ∀ (Θ : Z → P) (ω : ℝ × (Z × ℝ)), Real.log (RW.SI.Cz (proj RW.FI _
      ((SL2.aSL N * SL2.uSL ω.1) • (Φ Θ ω.2).1))) ≤ Real.log C₀ + q * ℓ Θ ω
  ee : ℝ
  hee : Mm / ENNReal.ofReal (Real.exp (pm * (ε' * N - Real.log C₀) / q)) ≤ ENNReal.ofReal ee
  hee0 : 0 ≤ ee
  hslack : Real.log c₄ + 2 * ((L - 1) * m * (Λ - ε)) ≤ 2 * ((L - 1) * m * (Λ - εg - ε'))
  H4 : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
    (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
    ¬ (Real.sqrt (gramDet (T₂ p.2.1 p.2.2 p.1 * T₁ p.2.1 p.2.2 *
        snocCol (Mf p.2.1 (Θ p.2.1)) (wf p.2.1 (Θ p.2.1))))
      ≤ C₅ * Real.exp ((Λ + ε) * (L * m)))} ≤ ENNReal.ofReal e₄
  hη' : 0 < η'

attribute [instance] Exc115In.mZ Exc115In.hν Exc115In.mP Exc115In.msP Exc115In.bP Exc115In.scP

namespace Exc115In

variable {RW : RelWalk G} {Λ D η' : ℝ} {L m d i : ℕ}

/-- the deviation bound of Lemma 11.4 at the scale `N` of the visit (from `L114`) -/
noncomputable def eg (EI : Exc115In RW Λ D η' L m d i) (H : L114 RW Λ) : ℝ :=
  max (H EI.εg EI.hεg).choose 0 * Real.exp (-(H EI.εg EI.hεg).choose_spec.choose * EI.N)

lemma eg_nonneg (EI : Exc115In RW Λ D η' L m d i) (H : L114 RW Λ) : 0 ≤ EI.eg H :=
  mul_nonneg (le_max_right _ _) (Real.exp_pos _).le

/-- **`hgrowth` of Lemma 11.5 from Lemma 11.4** on the relative flat bundle (the intermediate
laws are admissible, `hadm`) -/
lemma hgrowth (EI : Exc115In RW Λ D η' L m d i) (H : L114 RW Λ) (Θ : EI.Z → EI.P)
    (hΘ : Measurable Θ) (hΘS : ∀ z, Θ z ∈ EI.S) :
    (unifShear.prod ((EI.ν.prod unifStep).map (EI.Φ Θ))).real
      {p : ℝ × RW.Z | EI.εg * EI.N < |RW.Gw.c (SL2.aSL EI.N * SL2.uSL p.1) p.2 - EI.N * Λ|} ≤
      EI.eg H := by
  obtain ⟨-, hb⟩ := (H EI.εg EI.hεg).choose_spec.choose_spec
  have : IsProbabilityMeasure ((EI.ν.prod unifStep).map (EI.Φ Θ)) := inferInstance
  refine (hb EI.N _ this (EI.hadm Θ hΘ hΘS)).trans ?_
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- the `J`-volume of the wedge at the start -/
noncomputable def nJ0 (EI : Exc115In RW Λ D η' L m d i) (Θ : EI.Z → EI.P) (q : EI.Z × ℝ) : ℝ :=
  Real.sqrt (gramDet (EI.T₁ q.1 q.2 * snocCol (EI.Mf q.1 (Θ q.1))
    (EI.vf q.1 (Θ q.1) + q.2 • EI.wf q.1 (Θ q.1))))

/-- the `J`-volume of the wedge at the end -/
noncomputable def nJ1 (EI : Exc115In RW Λ D η' L m d i) (Θ : EI.Z → EI.P)
    (ω : ℝ × (EI.Z × ℝ)) : ℝ :=
  Real.sqrt (gramDet (EI.T₂ ω.2.1 ω.2.2 ω.1 * (EI.T₁ ω.2.1 ω.2.2 * snocCol
    (EI.Mf ω.2.1 (Θ ω.2.1)) (EI.vf ω.2.1 (Θ ω.2.1) + ω.2.2 • EI.wf ω.2.1 (Θ ω.2.1)))))

lemma nJ1_eq (EI : Exc115In RW Λ D η' L m d i) (Θ : EI.Z → EI.P) (ω : ℝ × (EI.Z × ℝ)) :
    EI.nJ1 Θ ω = jB RW.FI (SL2.aSL EI.N * SL2.uSL ω.1) (EI.Φ Θ ω.2).1 * EI.nJ0 Θ ω.2 := by
  rw [nJ1, ← EI.hlinkJ Θ ω.1 ω.2.1 ω.2.2, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (jB_pos _ _).le]
  rfl

lemma nJ0_pos (EI : Exc115In RW Λ D η' L m d i) (Θ : EI.Z → EI.P) (q : EI.Z × ℝ) :
    0 < EI.nJ0 Θ q := Real.sqrt_pos.2 (EI.hW Θ q.1 q.2)

/-- **Lemma 11.5 (the exceptional set of centers) with the second interval from Lemma 11.4 on
the relative flat bundle.**  `Exc115.ofStar` applied with: the walk space and increment of the
bundle; `hgrowth` from `L114`; the star norm data of the bundle (`ratB`): `nS0 = nJ0 ·
ratB 1`, `nS1 = nJ1 · ratB (a_N u_t)`, `Cz1 = C_Z` at the end point; `hc` from `c_eq_log` and
`hlinkJ`; `hlow`, `hup` from `one_le_ratB`, `ratB_le`; `e₃ = eg + ee`. -/
noncomputable def toExc (EI : Exc115In RW Λ D η' L m d i) (H : L114 RW Λ) :
    Exc115 Λ D η' L m d i :=
  Exc115.ofStar EI.hc₁ EI.hC EI.hc₄ EI.hC₅ EI.hε EI.hε1 EI.hε2 m EI.hm EI.Z EI.ν EI.T EI.T₁
    EI.T₂ EI.hfac EI.P EI.S EI.hS EI.Mf EI.vf EI.wf EI.hM EI.hvw EI.hcont EI.hmeas
    (e₃ := EI.eg H + EI.ee) EI.he₁ (add_nonneg (EI.eg_nonneg H) EI.hee0) EI.he₄ EI.H1 RW.Z
    RW.Gw.c EI.Φ EI.hΦ EI.hN (eg := EI.eg H) (EI.hgrowth H)
    (fun Θ q => EI.nJ0 Θ q * ratB 1 (EI.Φ Θ q).1) EI.nJ0
    (fun Θ ω => EI.nJ1 Θ ω * ratB (SL2.aSL EI.N * SL2.uSL ω.1) (EI.Φ Θ ω.2).1) EI.nJ1
    (fun Θ ω => RW.SI.Cz (proj RW.FI _ ((SL2.aSL EI.N * SL2.uSL ω.1) • (EI.Φ Θ ω.2).1)))
    (fun Θ t z b => by
      show c RW.SI _ _ = _
      have h0 := EI.nJ0_pos Θ (z, b)
      have hj := jB_pos (FI := RW.FI) (SL2.aSL EI.N * SL2.uSL t) (EI.Φ Θ (z, b)).1
      have r0 := lt_of_lt_of_le one_pos (one_le_ratB RW.SI 1 (EI.Φ Θ (z, b)).1)
      have r1 := lt_of_lt_of_le one_pos
        (one_le_ratB RW.SI (SL2.aSL EI.N * SL2.uSL t) (EI.Φ Θ (z, b)).1)
      rw [c_eq_log, EI.nJ1_eq Θ (t, (z, b))]
      simp only
      rw [Real.log_div (mul_pos (mul_pos hj h0) r1).ne' (mul_pos h0 r0).ne',
        Real.log_mul (mul_pos hj h0).ne' r1.ne', Real.log_mul hj.ne' h0.ne',
        Real.log_mul h0.ne' r0.ne']
      ring)
    (fun Θ z b => (Real.sq_sqrt (gramDet_nonneg _)).symm)
    (fun Θ t z b => (Real.sq_sqrt (gramDet_nonneg _)).symm)
    (fun Θ z b => EI.nJ0_pos Θ (z, b))
    (fun Θ t z b => by
      rw [EI.nJ1_eq]; exact mul_pos (jB_pos _ _) (EI.nJ0_pos Θ (z, b)))
    (fun Θ z b => le_mul_of_one_le_right (EI.nJ0_pos Θ (z, b)).le (one_le_ratB RW.SI _ _))
    (fun Θ t z b => le_mul_of_one_le_right (Real.sqrt_nonneg _) (one_le_ratB RW.SI _ _))
    (fun Θ t z b => by
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have := ratB_le RW.SI (SL2.aSL EI.N * SL2.uSL t) (EI.Φ Θ (z, b)).1
      exact this)
    EI.ℓ EI.hℓ EI.hq EI.hpm EI.hmom EI.hCz EI.hee EI.hee0 EI.hslack le_rfl EI.H4 EI.hη'

end Exc115In

end L115

/-! ## 12. `L114` from the inputs of Lemma 11.4; the link `hlinkJ` from the reading -/

section L114Flat

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  RelBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **Lemma 11.4 for every `ε`, as `L114`**, from the inputs of `rel_forward_growth_flat`
(classified there) for the walk `RW`. -/
theorem l114_of_flat {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) (RW : RelWalk I.G)
    (hCb : ∀ a, RW.Cb a ≠ ⊤)
    (hN : ∀ (a : RW.ι) (h : SL(2, ℝ)) (x : unitAreaLocus A), h • x ∈ RW.Nset a ↔ x ∈ RW.Nset a)
    (μ₀ : Measure (unitAreaLocus A)) (hgood0 : ∀ᵐ x ∂μ₀, x ∈ I.G.good)
    (hBadm : MeasurableSet (relPlaneModelFwd I.G ((I.G.V.N - 2) / 2)
      (projW RW.FI ((I.G.V.N - 2) / 2 + I.G.V.r)) (planeW RW.FI ((I.G.V.N - 2) / 2 + I.G.V.r))
      (projW_smul RW.FI _) (planeW_smul RW.FI _)).Bad)
    (Λ : ℝ) (O : OseledetsRelX I.G μ₀ ((I.G.V.N - 2) / 2) ((I.G.V.N - 2) / 2 + I.G.V.r) Λ)
    (ℓr : unitAreaLocus A → ℝ) (hℓr : ∀ k : ℕ, Measurable fun x => ℓr (SL2.aSL k • x))
    {C₀ q : ℝ} (hC₀ : 0 < C₀) (hq : 0 ≤ q) (hCz : ∀ x, RW.SI.Cz x ≤ C₀ * Real.exp (q * ℓr x))
    {p : ℝ} (hp : 0 < p) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hmom : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (p * ℓr (SL2.aSL k • x))) ∂μ₀ ≤ M)
    (EFW : EFW18X I μ₀ ((I.G.V.N - 2) / 2))
    (hinv : ∀ h : SL(2, ℝ), μ₀.map (fun x => h • x) = μ₀)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ₀) (ηH : Measure SL(2, ℝ)) [SFinite ηH]
    (hqi : ∀ (h : SL(2, ℝ)) (s : Set SL(2, ℝ)), ηH ((fun g' => g' * h) ⁻¹' s) = 0 ↔ ηH s = 0)
    (hΦm : Measurable fun p : unitAreaLocus A × SL(2, ℝ) =>
      PhiH I.G ((I.G.V.N - 2) / 2) p.1 p.2)
    (hhoro : ∀ᵐ x ∂μ₀, essAnn ηH (PhiH I.G ((I.G.V.N - 2) / 2) x) =
      essAnn volume (fun s : ℝ => PhiH I.G ((I.G.V.N - 2) / 2) x (SL2.uSL s)))
    (hdense : ∀ᵐ x ∂μ₀, FrameDense (relJ I) volume (fun s => frameOf (fun k => relPi I
      ((relPlaneModelFwd I.G ((I.G.V.N - 2) / 2) (projW RW.FI ((I.G.V.N - 2) / 2 + I.G.V.r))
        (planeW RW.FI ((I.G.V.N - 2) / 2 + I.G.V.r)) (projW_smul RW.FI _)
          (planeW_smul RW.FI _)).Ψ x s k))))
    (hclass : ∀ ν' : Measure RW.Z, IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      (∀ t : ℝ, ν'.map (fun z => SL2.aSL t • z) = ν') →
      ν'.map (fun z => (-1 : SL(2, ℝ)) • z) = ν' →
      (∀ a, ν' {z | RW.Gw.f a z = ⊤} = 0) → ν'.map (projW RW.FI _) = μ₀) :
    L114 RW Λ := fun _ hε =>
  rel_forward_growth_flat I RW.FI RW.SI RW.Nset RW.F RW.hF RW.a₀ hN μ₀ hgood0 hBadm Λ O ℓr hℓr
    hC₀ hq hCz hp hM hmom EFW hinv herg ηH hqi hΦm hhoro hdense hclass hε RW.Cb hCb

/-- the single-branch locus is conull for the affine measure -/
lemma ae_good (G : Cover (g := g) (κ := κ) μ) : ∀ᵐ x ∂μ, x ∈ G.good := by
  have h2 : ∀ᵐ x ∂μ, x ∈ μ.support := by
    rw [ae_iff]; exact Measure.measure_compl_support
  filter_upwards [G.ae_Ωs, h2] with x h1 h2' using ⟨h1, h2'⟩

/-- **The link `hlinkJ` holds for the coordinates of the relative cocycle** (equivalence test
of `Exc115In.hlinkJ`): if the plane of the bundle is read as the column span of `W` at a good
point and `T` is the relative cocycle along `h`, then the squared `J`-volume ratio is the Gram
ratio. -/
theorem hlinkJ_of_read {G : Cover (g := g) (κ := κ) μ} {d : ℕ} {w : G.Mt × GrV G d}
    (hz : planeInBR G w) (hx : G.pr w.1 ∈ G.good) (h : SL(2, ℝ))
    {W : Matrix (Fin (G.V.N - 2 + G.V.r)) (Fin d) ℝ} (hW : 0 < gramDet W)
    (hWs : colSpan W = readR G w) :
    jR d h w ^ 2 * gramDet W = gramDet (G.relCocycle.M h (G.pr w.1) * W) := by
  obtain ⟨p', P'⟩ := w
  have hb := volSq_bridge G hz hx h hW hWs
  have ha := volSq_HJ_pos G (h • p') P'.2.1
  have hp := volSq_HJ_pos G p' P'.2.1
  simp only [jR, vJ, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hp.le]
  field_simp
  linarith

end L114Flat

/-! ## 13. The exceptional set of Lemma 11.5 shared by the matching and the retention -/

section Centers

open StageChartsV2 StageForecastV3 StratumRel RelForecastTests MixedCase StageRelV6 StageRelV7

variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- the rows retained before the center test and whose center is good -/
def retC {α β : Type*} (R₀ : Set α) (ctr : α → β) (B : Set β) : Set α := {q | q ∈ R₀ ∧ ctr q ∉ B}

end Centers

/-! ## 14. The forecast data of Lemma 11.6 with the exceptional set from Lemma 11.4 -/

section Fc5

open StageChartsV2 StageForecastV3 StratumRel RelForecastTests MixedCase StageRelV6 StageRelV7
  Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {k : ℕ}

lemma exc_measure_le {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {Λ D' η' : ℝ}
    {L mm d i : ℕ} (EI : Exc115In RW Λ D' η' L mm d i) (H : L114 RW Λ) :
    (EI.toExc H).ν (EI.toExc H).B ≤ ENNReal.ofReal (EI.toExc H).bound := by
  have hfin : (EI.toExc H).ν (EI.toExc H).B ≠ ⊤ := by
    change EI.ν _ ≠ ⊤
    exact measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (EI.toExc H).hνB

end Fc5

end RelFlat

end RationalBilliards
