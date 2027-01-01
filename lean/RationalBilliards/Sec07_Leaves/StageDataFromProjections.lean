/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.CanonicalStage
import RationalBilliards.Sec07_Leaves.CaseSetsParametric
import RationalBilliards.Sec07_Leaves.StabilizerFrames

/-!
# Measurable stage data from projection fields

The planes of a stage are read through fields of orthogonal projections, averaged over the
normalized component; so every choice is a function of the planes only. `CanonFr`: a measurable
Gram–Schmidt process (`gsv`) and a measurable orthonormal frame of the range of a matrix (`onFr`).
The frames of (7.3) obtained in this way are Borel in the label and constant on the normalized
components (tex 2457–2499, 2673–2678).
-/

open MeasureTheory Set
open scoped Matrix MatrixGroups

namespace RationalBilliards
namespace CanonFr

open FlatGr

variable {n p : ℕ}

/-- the columns of a matrix, as vectors of Euclidean space -/
noncomputable def colE (F : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => F i j)

/-- the Gram–Schmidt vectors of the columns of `F` -/
noncomputable def gsv (F : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) : Fin n → ℝ :=
  (InnerProductSpace.gramSchmidt ℝ (colE F) k).ofLp

private lemma inner_eq_dot (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = y.ofLp ⬝ᵥ x.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

private lemma norm_sq_eq_dot (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = x.ofLp ⬝ᵥ x.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dot]

/-- the Gram–Schmidt recursion, in coordinates -/
lemma gsv_eq (F : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) :
    gsv F k = (fun r => F r k) - ∑ i ∈ Finset.Iio k,
      (((fun r => F r k) ⬝ᵥ gsv F i) / (gsv F i ⬝ᵥ gsv F i)) • gsv F i := by
  have h := congrArg WithLp.ofLp (InnerProductSpace.gramSchmidt_def'' ℝ (colE F) k)
  rw [WithLp.ofLp_add, WithLp.ofLp_sum] at h
  simp only [WithLp.ofLp_smul, inner_eq_dot, RCLike.ofReal_real_eq_id, id, norm_sq_eq_dot] at h
  rw [eq_sub_iff_add_eq]
  exact h.symm

private lemma measurable_dot {α : Type*} [MeasurableSpace α] {f g : α → Fin n → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => f x ⬝ᵥ g x := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_pi_apply i).comp hf).mul ((measurable_pi_apply i).comp hg)

private lemma measurable_col (k : Fin p) :
    Measurable fun F : Matrix (Fin n) (Fin p) ℝ => (fun r => F r k) :=
  measurable_pi_iff.2 fun r => (measurable_pi_apply k).comp (measurable_pi_apply r)

/-- the Gram–Schmidt vectors are Borel functions of the matrix -/
lemma measurable_gsv (k : Fin p) : Measurable fun F : Matrix (Fin n) (Fin p) ℝ => gsv F k := by
  suffices h : ∀ m, ∀ k : Fin p, k.val = m → Measurable fun F : Matrix (Fin n) (Fin p) ℝ =>
      gsv F k from h _ k rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hk
    have e : (fun F : Matrix (Fin n) (Fin p) ℝ => gsv F k) = fun F => (fun r => F r k) -
        ∑ i ∈ Finset.Iio k, (((fun r => F r k) ⬝ᵥ gsv F i) / (gsv F i ⬝ᵥ gsv F i)) • gsv F i :=
      funext fun F => gsv_eq F k
    rw [e]
    refine (measurable_col k).sub (Finset.measurable_sum _ fun i hi => ?_)
    have hik : i < k := Finset.mem_Iio.1 hi
    have hi' : (i : ℕ) < m := by rw [← hk]; exact hik
    have hg := ih i hi' i rfl
    exact ((measurable_dot (measurable_col k) hg).div (measurable_dot hg hg)).smul hg

/-- the columns of a matrix with injective `mulVec` are linearly independent -/
lemma linearIndependent_colE {F : Matrix (Fin n) (Fin p) ℝ} (hF : Function.Injective F.mulVec) :
    LinearIndependent ℝ (colE F) := by
  have h1 : LinearIndependent ℝ (fun j : Fin p => fun i => F i j) := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : F *ᵥ c = F *ᵥ 0 := by
      rw [Matrix.mulVec_zero]
      funext i
      have := congrFun hc i
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using this
    exact congrFun (hF h0)
  exact h1.map' (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap
    (LinearMap.ker_eq_bot.2 (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.injective)

lemma gsv_dot_of_ne (F : Matrix (Fin n) (Fin p) ℝ) {k l : Fin p} (h : k ≠ l) :
    gsv F k ⬝ᵥ gsv F l = 0 := by
  have := InnerProductSpace.gramSchmidt_orthogonal ℝ (colE F) h.symm
  rwa [inner_eq_dot] at this

lemma gsv_ne_zero {F : Matrix (Fin n) (Fin p) ℝ} (hF : Function.Injective F.mulVec) (k : Fin p) :
    gsv F k ≠ 0 := by
  intro h
  apply InnerProductSpace.gramSchmidt_ne_zero k (linearIndependent_colE hF)
  have : (InnerProductSpace.gramSchmidt ℝ (colE F) k).ofLp = (0 : EuclideanSpace ℝ (Fin n)).ofLp :=
    h
  exact WithLp.ofLp_injective 2 this

/-- the span of the Gram–Schmidt vectors is the range of the matrix -/
lemma span_gsv (F : Matrix (Fin n) (Fin p) ℝ) :
    Submodule.span ℝ (range (gsv F)) = LinearMap.range F.mulVecLin := by
  have h := congrArg (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap)
    (InnerProductSpace.span_gramSchmidt ℝ (colE F))
  rw [Submodule.map_span, Submodule.map_span, ← range_comp, ← range_comp] at h
  rw [Matrix.range_mulVecLin]
  convert h using 2 <;> rfl

lemma gsv_self_pos {F : Matrix (Fin n) (Fin p) ℝ} (hF : Function.Injective F.mulVec) (k : Fin p) :
    0 < gsv F k ⬝ᵥ gsv F k := by
  have h0 : 0 ≤ gsv F k ⬝ᵥ gsv F k := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine lt_of_le_of_ne h0 fun h => gsv_ne_zero hF k ?_
  exact dotProduct_self_eq_zero.1 h.symm

lemma continuous_gramDet : Continuous fun F : Matrix (Fin n) (Fin p) ℝ => gramDet F :=
  (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det

open Classical in
/-- **a measurable orthonormal `p`-frame of the range of `F`**: the normalized Gram–Schmidt vectors
of the columns of `F` when they are independent, the first standard basis vectors otherwise -/
noncomputable def onFr (F : Matrix (Fin n) (Fin p) ℝ) (k : Fin p) : Fin n → ℝ :=
  if 0 < gramDet F then (Real.sqrt (gsv F k ⬝ᵥ gsv F k))⁻¹ • gsv F k
  else if h : p ≤ n then Pi.single (Fin.castLE h k) 1 else 0

lemma measurable_onFr : Measurable fun F : Matrix (Fin n) (Fin p) ℝ => onFr F := by
  classical
  have hS : MeasurableSet {F : Matrix (Fin n) (Fin p) ℝ | 0 < gramDet F} :=
    measurableSet_lt measurable_const continuous_gramDet.measurable
  refine measurable_pi_iff.2 fun k => ?_
  simp only [onFr]
  refine Measurable.ite hS ?_ measurable_const
  have hg := measurable_gsv (n := n) k
  exact (Real.continuous_sqrt.measurable.comp (measurable_dot hg hg)).inv.smul hg

/-- the frame is orthonormal (for `p ≤ n`) -/
lemma onFr_orth (hp : p ≤ n) (F : Matrix (Fin n) (Fin p) ℝ) (k l : Fin p) :
    onFr F k ⬝ᵥ onFr F l = if k = l then 1 else 0 := by
  by_cases hF : 0 < gramDet F
  · have hinj := (gramDet_pos_iff F).1 hF
    simp only [onFr, hF, ↓reduceIte]
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    split_ifs with hkl
    · subst hkl
      have hd := gsv_self_pos hinj k
      have hs : Real.sqrt (gsv F k ⬝ᵥ gsv F k) * Real.sqrt (gsv F k ⬝ᵥ gsv F k) =
          gsv F k ⬝ᵥ gsv F k := Real.mul_self_sqrt hd.le
      rw [← mul_assoc, ← mul_inv, hs, inv_mul_cancel₀ hd.ne']
    · rw [gsv_dot_of_ne F hkl, mul_zero, mul_zero]
  · simp only [onFr, hF, ↓reduceIte, hp, ↓reduceDIte]
    rw [dotProduct_single, mul_one, Pi.single_apply]
    by_cases hkl : k = l
    · simp [hkl]
    · have : Fin.castLE hp l ≠ Fin.castLE hp k := fun h => hkl (Fin.castLE_injective hp h).symm
      simp [hkl, this]

/-- the frame spans the range of `F` when the columns are independent -/
lemma span_onFr {F : Matrix (Fin n) (Fin p) ℝ} (hF : 0 < gramDet F) :
    Submodule.span ℝ (range (onFr F)) = LinearMap.range F.mulVecLin := by
  rw [← span_gsv F]
  have hinj := (gramDet_pos_iff F).1 hF
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [onFr, hF, ↓reduceIte]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have hd := gsv_self_pos hinj k
    have hs0 : Real.sqrt (gsv F k ⬝ᵥ gsv F k) ≠ 0 := (Real.sqrt_pos.2 hd).ne'
    have e : gsv F k = Real.sqrt (gsv F k ⬝ᵥ gsv F k) • onFr F k := by
      simp only [onFr, hF, ↓reduceIte, smul_smul, mul_inv_cancel₀ hs0, one_smul]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-! ### Orthogonal projections -/

lemma isOrthProj_zero : IsOrthProj (0 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨by simp, by simp⟩

lemma measurableSet_isOrthProj : MeasurableSet {M : Matrix (Fin n) (Fin n) ℝ | IsOrthProj M} := by
  have e : {M : Matrix (Fin n) (Fin n) ℝ | IsOrthProj M} =
      {M | Mᵀ = M} ∩ {M | M * M = M} := by
    ext M
    exact ⟨fun h => ⟨h.symm, h.idem⟩, fun h => ⟨h.1, h.2⟩⟩
  rw [e]
  exact (isClosed_eq continuous_id.matrix_transpose continuous_id).measurableSet.inter
    (isClosed_eq (continuous_id.matrix_mul continuous_id) continuous_id).measurableSet

open Classical in
/-- **projection to an orthogonal projection**: `M` if it is one, `0` otherwise -/
noncomputable def orthRep (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if IsOrthProj M then M else 0

lemma isOrthProj_orthRep (M : Matrix (Fin n) (Fin n) ℝ) : IsOrthProj (orthRep M) := by
  unfold orthRep
  split_ifs with h
  · exact h
  · exact isOrthProj_zero

lemma orthRep_of {M : Matrix (Fin n) (Fin n) ℝ} (h : IsOrthProj M) : orthRep M = M := by
  simp [orthRep, h]

lemma measurable_orthRep : Measurable (orthRep (n := n)) := by
  classical
  exact Measurable.ite measurableSet_isOrthProj measurable_id measurable_const

/-- the chosen frame of an orthogonal projection of trace `p` spans its range -/
lemma range_colFrame' {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) (ht : P.trace = p) :
    LinearMap.range (colFrame p P).mulVecLin = LinearMap.range P.mulVecLin := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact colFrame_mem P u
  · rw [LinearMap.finrank_range_of_inj (colFrame_injective hP ht), Module.finrank_fin_fun,
      finrank_range_of_isOrthProj hP ht]

/-- **a measurable orthonormal frame of the range of an orthogonal projection of trace `p`** -/
noncomputable def planeFr (p : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) : Fin p → Fin n → ℝ :=
  onFr (colFrame p P)

lemma measurable_planeFr (p : ℕ) : Measurable (planeFr (n := n) p) :=
  measurable_onFr.comp (measurable_colFrame p)

lemma planeFr_orth (hp : p ≤ n) (P : Matrix (Fin n) (Fin n) ℝ) (k l : Fin p) :
    planeFr p P k ⬝ᵥ planeFr p P l = if k = l then 1 else 0 :=
  onFr_orth hp _ k l

lemma span_planeFr {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) (ht : P.trace = p) :
    Submodule.span ℝ (range (planeFr p P)) = LinearMap.range P.mulVecLin := by
  rw [planeFr, span_onFr ((gramDet_pos_iff _).2 (colFrame_injective hP ht)),
    range_colFrame' hP ht]

end CanonFr
end RationalBilliards

/-! ## Abstract linear algebra of differences of orthogonal projections -/

namespace RationalBilliards
namespace CanonFr

open FlatGr

variable {n : ℕ}

/-- an orthogonal projection fixes the vectors of its range -/
lemma mulVec_of_mem_range {P : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) {v : Fin n → ℝ}
    (hv : v ∈ LinearMap.range P.mulVecLin) : P *ᵥ v = v := by
  obtain ⟨w, rfl⟩ := hv
  change P *ᵥ (P *ᵥ w) = P *ᵥ w
  rw [Matrix.mulVec_mulVec, hP.idem]

/-- `P Q = Q` when the range of `Q` lies in the range of the orthogonal projection `P` -/
lemma mul_of_range_le {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P)
    (h : LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) : P * Q = Q := by
  have hv : ∀ v, (P * Q) *ᵥ v = Q *ᵥ v := fun v => by
    rw [← Matrix.mulVec_mulVec]
    exact mulVec_of_mem_range hP (h ⟨v, rfl⟩)
  exact Matrix.toLin'.injective (LinearMap.ext fun v => by simpa using hv v)

/-- **the difference of nested orthogonal projections** is an orthogonal projection -/
lemma isOrthProj_sub {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (h : LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) : IsOrthProj (P - Q) := by
  have h1 : P * Q = Q := mul_of_range_le hP h
  have h2 : Q * P = Q := by
    have := congrArg Matrix.transpose h1
    rwa [Matrix.transpose_mul, hP.symm, hQ.symm] at this
  refine ⟨by rw [Matrix.transpose_sub, hP.symm, hQ.symm], ?_⟩
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hP.idem, h1, h2, hQ.idem]
  abel

/-- the range of the difference lies in the larger range -/
lemma range_sub_le {P Q : Matrix (Fin n) (Fin n) ℝ}
    (h : LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) :
    LinearMap.range (P - Q).mulVecLin ≤ LinearMap.range P.mulVecLin := by
  rintro _ ⟨v, rfl⟩
  change (P - Q) *ᵥ v ∈ _
  rw [Matrix.sub_mulVec]
  exact Submodule.sub_mem _ ⟨v, rfl⟩ (h ⟨v, rfl⟩)

/-- the range of the difference is orthogonal to the smaller range -/
lemma dot_sub_eq_zero {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (h : LinearMap.range Q.mulVecLin ≤ LinearMap.range P.mulVecLin) {u : Fin n → ℝ}
    (hu : u ∈ LinearMap.range Q.mulVecLin) (v : Fin n → ℝ) : u ⬝ᵥ ((P - Q) *ᵥ v) = 0 := by
  have h1 : P * Q = Q := mul_of_range_le hP h
  have h2 : Q * P = Q := by
    have := congrArg Matrix.transpose h1
    rwa [Matrix.transpose_mul, hP.symm, hQ.symm] at this
  rw [← mulVec_of_mem_range hQ hu, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
    hQ.symm, Matrix.vecMul_vecMul, Matrix.mul_sub, h2, hQ.idem, sub_self, Matrix.vecMul_zero,
    zero_dotProduct]

/-- the range of `projOf M` is the range of `M` -/
lemma range_projOf {k : ℕ} {M : Matrix (Fin n) (Fin k) ℝ} (hM : 0 < gramDet M) :
    LinearMap.range (projOf M).mulVecLin = LinearMap.range M.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨((M.transpose * M)⁻¹ * M.transpose) *ᵥ v, ?_⟩
    change M *ᵥ _ = projOf M *ᵥ v
    rw [Matrix.mulVec_mulVec, projOf, Matrix.mul_assoc]
  · rintro _ ⟨v, rfl⟩
    refine ⟨M *ᵥ v, ?_⟩
    change projOf M *ᵥ (M *ᵥ v) = M *ᵥ v
    rw [Matrix.mulVec_mulVec, projOf_mul_self hM]

/-- the one-column matrix of a vector -/
def colM (y : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => y i

lemma gramDet_colM_pos {y : Fin n → ℝ} (hy : y ≠ 0) : 0 < gramDet (colM y) := by
  refine (gramDet_pos_iff _).2 fun c c' h => ?_
  funext j
  have hj : j = 0 := Subsingleton.elim _ _
  subst hj
  have h' : (c 0 - c' 0) • y = 0 := by
    funext i
    have := congrFun h i
    simp only [colM, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton] at this
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul]
    linarith
  rcases smul_eq_zero.1 h' with h0 | h0
  · linarith
  · exact absurd h0 hy

lemma mem_range_colM (y : Fin n → ℝ) : y ∈ LinearMap.range (colM y).mulVecLin :=
  ⟨fun _ => 1, by funext i; simp [colM, Matrix.mulVec, dotProduct]⟩

/-- the orthogonal projection onto the line `ℝ y` -/
noncomputable def lineProj (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := projOf (colM y)

lemma measurable_lineProj : Measurable (lineProj (n := n)) :=
  measurable_projOf (f := colM) (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun _ =>
    measurable_pi_apply i)

lemma lineProj_smul (y : Fin n → ℝ) {c : ℝ} (hc : c ≠ 0) : lineProj (c • y) = lineProj y := by
  have e : colM (c • y) = colM y * Matrix.of fun _ _ => c := by
    ext i j
    simp [colM, Matrix.mul_apply, mul_comm]
  rw [lineProj, lineProj, e, RelPlanes.projOf_mul_unit]
  rw [show (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => c).det = c by simp [Matrix.det_unique]]
  exact isUnit_iff_ne_zero.2 hc

/-- **the frame of `W ⊖ ℝy`**: for an orthogonal projection `P` onto `W` (trace `w + 1`) with
`y ∈ W`, `y ≠ 0`, the chosen frame of `P - P_y` has columns in `W`, is injective and orthogonal
to `y` -/
lemma frame_sub_line {P : Matrix (Fin n) (Fin n) ℝ} {w : ℕ} (hP : IsOrthProj P)
    (ht : P.trace = w + 1) {y : Fin n → ℝ} (hy : y ≠ 0) (hyP : y ∈ LinearMap.range P.mulVecLin) :
    (∀ v, colFrame w (P - lineProj y) *ᵥ v ∈ LinearMap.range P.mulVecLin) ∧
      Function.Injective (colFrame w (P - lineProj y)).mulVec ∧
      ∀ v, y ⬝ᵥ (colFrame w (P - lineProj y) *ᵥ v) = 0 := by
  have hL : lineProj y ∈ grSet n 1 := projOf_mem (gramDet_colM_pos hy)
  have hLr : LinearMap.range (lineProj y).mulVecLin = LinearMap.range (colM y).mulVecLin :=
    range_projOf (gramDet_colM_pos hy)
  have hrL : LinearMap.range (lineProj y).mulVecLin ≤ LinearMap.range P.mulVecLin := by
    rw [hLr]
    rintro _ ⟨c, rfl⟩
    have : colM y *ᵥ c = c 0 • y := by
      funext i; simp [colM, Matrix.mulVec, dotProduct, mul_comm]
    change colM y *ᵥ c ∈ _
    rw [this]
    exact Submodule.smul_mem _ _ hyP
  have hO := isOrthProj_sub hP hL.1 hrL
  have hT : (P - lineProj y).trace = w := by
    rw [Matrix.trace_sub, ht, hL.2]; push_cast; ring
  refine ⟨fun v => range_sub_le hrL (colFrame_mem _ v), colFrame_injective hO hT, fun v => ?_⟩
  obtain ⟨u, hu⟩ := colFrame_mem (P - lineProj y) v
  change (P - lineProj y) *ᵥ u = _ at hu
  rw [← hu]
  refine dot_sub_eq_zero hP hL.1 hrL ?_ u
  rw [hLr]
  exact mem_range_colM y

/-- **the new direction**: for nested orthogonal projections `P ≤ P'` with
`trace P' = trace P + 1`, the column of `P' - P` lies in the range of `P'` and not in that of
`P` -/
lemma dir_sub {P P' : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) (hP' : IsOrthProj P')
    (h : LinearMap.range P.mulVecLin ≤ LinearMap.range P'.mulVecLin)
    (ht : P'.trace = P.trace + 1) :
    colFrame 1 (P' - P) *ᵥ (fun _ => 1) ∈ LinearMap.range P'.mulVecLin ∧
      colFrame 1 (P' - P) *ᵥ (fun _ => 1) ∉ LinearMap.range P.mulVecLin := by
  have hO := isOrthProj_sub hP' hP h
  have hT : (P' - P).trace = ((1 : ℕ) : ℝ) := by rw [Matrix.trace_sub, ht]; push_cast; ring
  refine ⟨range_sub_le h (colFrame_mem _ _), fun hmem => ?_⟩
  set e := colFrame 1 (P' - P) *ᵥ (fun _ => 1) with he
  have hne : e ≠ 0 := by
    intro h0
    have := colFrame_injective hO hT (h0.trans (Matrix.mulVec_zero _).symm)
    exact one_ne_zero (congrFun this 0)
  obtain ⟨u, hu⟩ := colFrame_mem (P' - P) (fun _ => 1)
  change (P' - P) *ᵥ u = e at hu
  have h0 : e ⬝ᵥ e = 0 := by
    conv_rhs => skip
    have := dot_sub_eq_zero hP' hP h hmem u
    rwa [hu] at this
  exact hne (dotProduct_self_eq_zero.1 h0)

end CanonFr
end RationalBilliards

/-! ## Stratum-level constructions -/

namespace RationalBilliards
namespace Thm18
namespace CanonStageData

open Dynamics Moduli StratumInputs StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-! ### 2. Canonical component projections (joint fiber averages over `cn`) -/

variable (I) in
open Classical in
/-- **the canonical component projection of a field of projections** `Pt l q` (parameter `l` mapped
measurably to a finite label `L l`): the joint average (`JointDis.avgJ`) of `Pt l` over the leaves
of the counting lift of `L l` along the normalized component `cn`, into an orthogonal projection
(`orthRep`).  Jointly measurable in `(l, b)` (`measurable_cnProj`). -/
noncomputable def cnProj {Λ : Type*} [MeasurableSpace Λ] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    {L : Λ → Measure (unitAreaLocus A)} (hL : Measurable L)
    (Pt : Λ → I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (x : Λ × I.G.Cmp) :
    Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  if h : Nonempty I.G.Mt then
    haveI := h
    haveI := I7.standardBorel
    haveI := I7.measurableEq
    haveI := countablyGenerated_cmp GD
    orthRep (Matrix.of (JointDis.avgJ ((measurable_lift I7).comp hL) (measurable_wJ I7)
      (measurable_cn (I := I)) (E := Fin I.G.V.dV → Fin I.G.V.dV → ℝ)
      (fun l q => Matrix.of.symm (Pt l q)) x))
  else 0

lemma isOrthProj_cnProj {Λ : Type*} [MeasurableSpace Λ] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    {L : Λ → Measure (unitAreaLocus A)} (hL : Measurable L)
    (Pt : Λ → I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (x : Λ × I.G.Cmp) :
    IsOrthProj (cnProj I I7 GD hL Pt x) := by
  unfold cnProj
  split_ifs
  · exact isOrthProj_orthRep _
  · exact isOrthProj_zero

lemma measurable_cnProj {Λ : Type*} [MeasurableSpace Λ] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    {L : Λ → Measure (unitAreaLocus A)} (hL : Measurable L)
    {Pt : Λ → I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPt : Measurable fun x : Λ × I.G.Mt => Pt x.1 x.2) : Measurable (cnProj I I7 GD hL Pt) := by
  unfold cnProj
  split_ifs with h
  · have := I7.standardBorel
    have := I7.measurableEq
    have := countablyGenerated_cmp GD
    have : BorelSpace (Fin I.G.V.dV → Fin I.G.V.dV → ℝ) := Pi.borelSpace
    exact measurable_orthRep.comp (JointDis.measurable_avgJ (E := Fin I.G.V.dV → Fin I.G.V.dV → ℝ)
      (F := fun l q => Matrix.of.symm (Pt l q)) _ _ _ hPt)
  · exact measurable_const

/-- **The canonical component projection agrees almost everywhere with the field** when the
field takes orthogonal projections, constant on the normalized components, over a measurable
conull set (route (i) of `CanonicalData`; the input `hc` is the paper's "the spaces `W`, `W⁺` …
are common to the regular centers over the normalized component", tex 2675–2677). -/
theorem ae_cnProj_eq {Λ : Type*} [MeasurableSpace Λ] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    {L : Λ → Measure (unitAreaLocus A)} (hL : Measurable L)
    {Pt : Λ → I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPt : Measurable fun x : Λ × I.G.Mt => Pt x.1 x.2) (l : Λ) [IsFiniteMeasure (L l)]
    {G : Set I.G.Mt} (hG : MeasurableSet G) (hG0 : I.G.lift (L l) Gᶜ = 0)
    (hc : ∀ q ∈ G, ∀ q' ∈ G, cn I q = cn I q' → Pt l q = Pt l q')
    (hO : ∀ q ∈ G, IsOrthProj (Pt l q)) :
    ∀ᵐ q ∂(I.G.lift (L l)), cnProj I I7 GD hL Pt (l, cn I q) = Pt l q := by
  by_cases h : Nonempty I.G.Mt
  · have := I7.standardBorel
    have := I7.measurableEq
    have := countablyGenerated_cmp GD
    have : BorelSpace (Fin I.G.V.dV → Fin I.G.V.dV → ℝ) := Pi.borelSpace
    have hfin : JointDis.cw (fun l => I.G.lift (L l)) (wJ I I7) l ≠ ∞ :=
      ne_top_of_le_ne_top (measure_ne_top (L l) univ) (lintegral_wJ_le I7 (L l))
    have hae := JointDis.ae_eq_avgJ ((measurable_lift I7).comp hL) (measurable_wJ I7)
      (measurable_cn (I := I)) (wJ_ne_zero I7) (wJ_ne_top I7) l hfin
      (F := fun l q => Matrix.of.symm (Pt l q)) hPt hG hG0
      (fun q hq q' hq' h => by simp only [hc q hq q' hq' h])
    have hG' : ∀ᵐ q ∂(I.G.lift (L l)), q ∈ G := ae_iff.2 hG0
    filter_upwards [hae, hG'] with q hq hqG
    simp only [cnProj, h, ↓reduceDIte]
    rw [← hq, Equiv.apply_symm_apply]
    exact orthRep_of (hO q hqG)
  · have he : IsEmpty I.G.Mt := not_nonempty_iff.1 h
    exact Filter.Eventually.of_forall fun q => isEmptyElim q

/-- **An almost sure property of the lift of a mixture of labels holds almost surely for the
lifts of almost every label** (`ν = ∫ lab z dν(z)`, D: the labels disintegrate `ν`,
Definition 2.4; the counting lift is an integral of a Borel counting function,
`LabelNullMeas.measurable_encard_fiber`). -/
theorem ae_ae_lift_of_mix (I7 : Sec7Inputs I.G) {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hmix : ∀ E, MeasurableSet E → ν E = ∫⁻ z, lab z E ∂ν) {P : I.G.Mt → Prop}
    (h : ∀ᵐ q ∂(I.G.lift ν), P q) : ∀ᵐ z ∂ν, ∀ᵐ q ∂(I.G.lift (lab z)), P q := by
  have := I7.standardBorel
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have : StandardBorelSpace (unitAreaLocus A) := inferInstance
  obtain ⟨M, hMsub, hMm, hM0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  obtain ⟨V, hVm, hVc, hVi⟩ := LabelNullMeasS.exists_injCover I I7
  have hc := LabelNullMeas.measurable_encard_fiber (Λ := Unit) I.G.pr_cont.measurable V hVm hVc
    hVi (MeasurableSet.univ.prod hMm)
  set c : unitAreaLocus A → ℝ≥0∞ := fun x =>
    (({p | I.G.pr p = x ∧ p ∈ M}).encard : ℝ≥0∞) with hcdef
  have hcm : Measurable c := by
    have hu : Measurable fun x : unitAreaLocus A => ((), x) := measurable_const.prodMk measurable_id
    have := hc.comp hu
    simp only [mem_prod, mem_univ, true_and] at this
    exact this
  have hbind : ν = ν.bind lab := Measure.ext fun E hE => by
    rw [Measure.bind_apply hE hlab.aemeasurable]; exact hmix E hE
  have hlift : ∀ η : Measure (unitAreaLocus A), I.G.lift η M = ∫⁻ x, c x ∂η := fun η =>
    LabelNullMeasS.lift_eq_lintegral I η hMm
  have h0 : ∫⁻ z, I.G.lift (lab z) M ∂ν = 0 := by
    simp only [hlift]
    rw [← Measure.lintegral_bind hlab.aemeasurable hcm.aemeasurable, ← hbind, ← hlift]
    exact hM0
  have h0' := (lintegral_eq_zero_iff ((Measure.measurable_coe hMm).comp
    ((measurable_lift I7).comp hlab))).1 h0
  filter_upwards [h0'] with z hz
  rw [ae_iff]
  exact measure_mono_null hMsub hz

end CanonStageData
end Thm18
end RationalBilliards

/-! ## Projections onto the range of a frame with an arbitrary index -/

namespace RationalBilliards
namespace CanonFr

open FlatGr

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `M (MᵀM)⁻¹ Mᵀ` for a frame `M` with any finite index (`projOf` for `ι = Fin k`) -/
noncomputable def projI (M : Matrix (Fin n) ι ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  M * (M.transpose * M)⁻¹ * M.transpose

lemma projI_mul_self {M : Matrix (Fin n) ι ℝ} (hM : (M.transpose * M).det ≠ 0) :
    projI M * M = M := by
  rw [projI, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hM),
    Matrix.mul_one]

lemma isOrthProj_projI {M : Matrix (Fin n) ι ℝ} (hM : (M.transpose * M).det ≠ 0) :
    IsOrthProj (projI M) := by
  refine ⟨?_, ?_⟩
  · have hs : ((M.transpose * M)⁻¹).transpose = (M.transpose * M)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [projI, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
      Matrix.mul_assoc]
  · have e : projI M * projI M = (projI M * M) * ((M.transpose * M)⁻¹ * M.transpose) := by
      rw [projI]; simp only [Matrix.mul_assoc]
    rw [e, projI_mul_self hM, projI, Matrix.mul_assoc]

lemma range_projI {M : Matrix (Fin n) ι ℝ} (hM : (M.transpose * M).det ≠ 0) :
    LinearMap.range (projI M).mulVecLin = LinearMap.range M.mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    refine ⟨((M.transpose * M)⁻¹ * M.transpose) *ᵥ v, ?_⟩
    change M *ᵥ _ = projI M *ᵥ v
    rw [Matrix.mulVec_mulVec, projI, Matrix.mul_assoc]
  · rintro _ ⟨v, rfl⟩
    refine ⟨M *ᵥ v, ?_⟩
    change projI M *ᵥ (M *ᵥ v) = M *ᵥ v
    rw [Matrix.mulVec_mulVec, projI_mul_self hM]

/-- two orthogonal projections with the same range are equal -/
lemma eq_of_range_eq' {P Q : Matrix (Fin n) (Fin n) ℝ} (hP : IsOrthProj P) (hQ : IsOrthProj Q)
    (h : LinearMap.range P.mulVecLin = LinearMap.range Q.mulVecLin) : P = Q := by
  have h1 : Q * P = P := mul_of_range_le hQ h.le
  have h2 : P * Q = Q := mul_of_range_le hP h.ge
  calc P = (Q * P).transpose := by rw [h1, hP.symm]
    _ = P * Q := by rw [Matrix.transpose_mul, hP.symm, hQ.symm]
    _ = Q := h2

/-- **the projection onto the range of a frame depends only on the range** -/
lemma projI_eq_of_range_eq {ι' : Type*} [Fintype ι'] [DecidableEq ι'] {M : Matrix (Fin n) ι ℝ}
    {M' : Matrix (Fin n) ι' ℝ} (hM : (M.transpose * M).det ≠ 0)
    (hM' : (M'.transpose * M').det ≠ 0)
    (h : LinearMap.range M.mulVecLin = LinearMap.range M'.mulVecLin) : projI M = projI M' :=
  eq_of_range_eq' (isOrthProj_projI hM) (isOrthProj_projI hM')
    ((range_projI hM).trans (h.trans (range_projI hM').symm))

end CanonFr
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace CanonStageData

open Dynamics Moduli StratumInputs StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-! ### 3. Canonical coordinate data from component projections -/

variable (I) in
/-- the second row of a component, read at `Φ_b(0)` -/
noncomputable def yRead (b : I.G.Cmp) : Fin I.G.V.dV → ℝ := (I.G.dev (I.G.Φ b 0)).2

lemma measurable_yRead (GD : GeomData I) : Measurable (yRead I) :=
  (measurable_snd.comp I.G.dev_cont.measurable).comp
    (GD.jointΦ.comp (measurable_id.prodMk measurable_const))

/-- the line of the second row read at the normalized component is the line of the second row
of the center -/
lemma lineProj_yRead_cn {q : I.G.Mt} (hq : cn I q ∈ I.G.completeC) :
    lineProj (yRead I (cn I q)) = lineProj (I.G.dev q).2 := by
  have hc : I.G.comp (I.G.Φ (cn I q) 0) = I.G.comp (Z0 I q) := I.G.comp_Φ _ hq 0
  have h1 : yRead I (cn I q) = Real.exp (-nrm I q) • (I.G.dev q).2 := by
    rw [yRead, I.G.comp_fiber _ _ hc, dev_Z0]
  rw [h1, lineProj_smul _ (Real.exp_pos _).ne']

variable (I) in
/-- the canonical frame of `W ⊖ ℝy` of a component: chosen columns of `P_W − P_y` -/
noncomputable def A0 (dw : ℕ) (PW : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (b : I.G.Cmp) : Matrix (Fin I.G.V.dV) (Fin dw) ℝ :=
  colFrame dw (PW b - lineProj (yRead I b))

/-- the canonical new direction of a component: the column of `P_{W⁺} − P_W` -/
noncomputable def e0 {N : ℕ} {Y : Type*} (PW PWp : Y → Matrix (Fin N) (Fin N) ℝ) (b : Y) :
    Fin N → ℝ :=
  colFrame 1 (PWp b - PW b) *ᵥ (fun _ => 1)

lemma measurable_A0 (GD : GeomData I) (dw : ℕ)
    {PW : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPW : Measurable PW) :
    Measurable (A0 I dw PW) :=
  (measurable_colFrame dw).comp (hPW.sub (measurable_lineProj.comp (measurable_yRead GD)))

lemma measurable_e0 {N : ℕ} {Y : Type*} [MeasurableSpace Y] {PW PWp : Y → Matrix (Fin N) (Fin N) ℝ}
    (hPW : Measurable PW) (hPWp : Measurable PWp) : Measurable (e0 PW PWp) :=
  CoordData.measurable_mulVec_gen ((measurable_colFrame 1).comp (hPWp.sub hPW)) measurable_const

variable (I) in
/-- **canonical coordinate data from component projections** `P_W`, `P_{W⁺}` (read through the
normalized component, `CanonStage.ofCn`): `A` = chosen frame of `P_W − P_y`, `e` = column of
`P_{W⁺} − P_W`.  Every choice is a function of the planes only. -/
noncomputable def coordOfProj (GD : GeomData I) (dw dq : ℕ)
    (PW PWp : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (hPW : Measurable PW)
    (hPWp : Measurable PWp) (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ) : I.CoordData dw dq :=
  ofCn I (A0 I dw PW) (e0 PW PWp) ιQ (measurable_A0 GD dw hPW) (measurable_e0 hPW hPWp)

/-- **the link at a center between the component projections and the plane frames** of the
stage: the normalized component is complete (Lemma 7.2), the projections read at it are those of
the frames `Wf` of `W` and `Wpf` of `W⁺` at the center, the frames have full rank, `y ∈ W` and
`W ⊂ W⁺` ((7.3), tex 2470–2476) -/
def ProjLink {dw : ℕ} (PW PWp : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ)
    (Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ) (p : I.G.Mt) : Prop :=
  cn I p ∈ I.G.completeC ∧ PW (cn I p) = projOf (Wf p) ∧ PWp (cn I p) = projOf (Wpf p) ∧
    0 < gramDet (Wf p) ∧ 0 < gramDet (Wpf p) ∧
    (I.G.dev p).2 ∈ LinearMap.range (Wf p).mulVecLin ∧
    LinearMap.range (Wf p).mulVecLin ≤ LinearMap.range (Wpf p).mulVecLin

/-- **the frame part of (7.3) for the canonical data at a linked center** -/
theorem frame_of_link (GD : GeomData I) {dw dq : ℕ}
    {PW PWp : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPW : Measurable PW)
    (hPWp : Measurable PWp) (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ)
    {Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ}
    {Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ} {p : I.G.Mt}
    (h : ProjLink (I := I) PW PWp Wf Wpf p) :
    (∀ v, (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).A p *ᵥ v ∈
        LinearMap.range (Wf p).mulVecLin) ∧
      Function.Injective ((coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).A p).mulVec ∧
      (∀ v, (I.G.dev p).2 ⬝ᵥ ((coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).A p *ᵥ v) = 0) ∧
      (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).e p ∈ LinearMap.range (Wpf p).mulVecLin ∧
      (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).e p ∉ LinearMap.range (Wf p).mulVecLin := by
  obtain ⟨hc, h1, h2, hW, hWp, hy, hn⟩ := h
  have hP := projOf_mem hW
  have hP' := projOf_mem hWp
  have hr := range_projOf hW
  have hr' := range_projOf hWp
  have hA : (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).A p =
      colFrame dw (projOf (Wf p) - lineProj (I.G.dev p).2) := by
    change A0 I dw PW (cn I p) = _
    rw [A0, h1, lineProj_yRead_cn hc]
  have he : (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).e p =
      colFrame 1 (projOf (Wpf p) - projOf (Wf p)) *ᵥ (fun _ => 1) := by
    change e0 PW PWp (cn I p) = _
    rw [e0, h1, h2]
  have ht : (projOf (Wf p)).trace = (dw : ℝ) + 1 := by rw [hP.2]; push_cast; ring
  obtain ⟨a1, a2, a3⟩ := frame_sub_line hP.1 ht (I.dev_snd_ne_zero p) (hr ▸ hy)
  have ht' : (projOf (Wpf p)).trace = (projOf (Wf p)).trace + 1 := by
    rw [hP.2, hP'.2]; push_cast; ring
  obtain ⟨b1, b2⟩ := dir_sub hP.1 hP'.1 (by rw [hr, hr']; exact hn) ht'
  rw [hA, he]
  rw [hr] at a1 b2
  rw [hr'] at b1
  exact ⟨a1, a2, a3, b1, b2⟩

/-- **(7.3) and `hlink` for the canonical coordinate data** (`CoordProps`), from the link at
almost every center and the position of the stage direction (`hesec`, D: "`e` the positive lift
of `Ê_{ℓ+1}/Ê_ℓ`", tex 2466–2482; `secι` of the stage direction lies in `W⁺`). -/
theorem coordProps_coordOfProj (GD : GeomData I) {dw dq : ℕ}
    {PW PWp : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPW : Measurable PW)
    (hPWp : Measurable PWp) (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ) {η : Measure (unitAreaLocus A)}
    {Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ}
    {Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ}
    {esec : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ}
    (hL : ∀ᵐ p ∂(I.G.lift η), ProjLink (I := I) PW PWp Wf Wpf p)
    (hesec : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.secι (I.G.comp p) (esec (I.G.comp p)) ∈ LinearMap.range (Wpf p).mulVecLin) :
    I.CoordProps (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) η Wf Wpf esec := by
  have hD := hL.mono fun p hp => frame_of_link GD hPW hPWp ιQ hp
  have hlk := I.hlink_of_props (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) η Wf Wpf hD
    (hL.mono fun p hp => hp.2.2.2.2.1) (hL.mono fun p hp => hp.2.2.2.2.2.1)
    (hL.mono fun p hp => hp.2.2.2.2.2.2) esec hesec
  filter_upwards [hD, hlk] with p h1 h2
  exact ⟨h1, h2⟩

/-- `Mm = 1 − Z (ZᵀZ)⁻¹ Zᵀ` -/
lemma Mm_eq_projI {dw dq : ℕ} (D : I.CoordData dw dq) (p : I.G.Mt) :
    D.Mm p = 1 - projI (D.Z p) := by
  simp only [Mm, Lm, projI, Matrix.mul_assoc]

/-- **A projection family read at the normalized component**: if the component projection `P_{W⁺}`
read at `cn p` is the projection onto the range of a full-rank frame `Wplus p` of `W⁺` and the
frame `Z p` of the data (full rank, `Full`) has the same range, then `pfOfCn (1 − P_{W⁺})` is the
projection `Mm p` killing `W⁺`. -/
theorem pfOfCn_eq_Mm {dw dq k : ℕ} (D : I.CoordData dw dq)
    {PWplus : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    {Wplus : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin k) ℝ} {p : I.G.Mt}
    (hP : PWplus (cn I p) = projOf (Wplus p)) (hW : 0 < gramDet (Wplus p)) (hF : D.Full p)
    (hr : LinearMap.range (D.Z p).mulVecLin = LinearMap.range (Wplus p).mulVecLin) :
    pfOfCn (fun b => 1 - PWplus b) p = D.Mm p := by
  change 1 - PWplus (cn I p) = _
  rw [Mm_eq_projI, hP]
  congr 1
  exact (projI_eq_of_range_eq hF hW.ne' hr).symm

end CanonStageData
end Thm18
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace CanonStageData

open Dynamics Moduli StratumInputs StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-! ### 4. Parametric canonical data (`CaseParam.PCoord`) -/

variable (I) in
/-- **a Borel parametric family of canonical coordinate data** (`CaseParam.PCoord`): at the
parameter `l`, the canonical data `coordOfProj` of the canonical component projections
(`cnProj`) of point fields `PtW l`, `PtWp l` of projections onto `W` and `W⁺`, with a measurable
`Q` frame `ιQ l`.  The frames are constant on components (read through `cn`) and jointly Borel in
`(l, p)`.  Instances: `Λ = Measure` with `L = id` (data indexed by the labels themselves),
`Λ = unitAreaLocus A` with `L = lab` (data along the points, `posFamilyZ`). -/
noncomputable def pcoordOf {Λ : Type*} [MeasurableSpace Λ] (I7 : Sec7Inputs I.G)
    (GD : GeomData I) {L : Λ → Measure (unitAreaLocus A)} (hL : Measurable L) (dw dq : ℕ)
    (PtW PtWp : Λ → I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (hW : Measurable fun x : Λ × I.G.Mt => PtW x.1 x.2)
    (hWp : Measurable fun x : Λ × I.G.Mt => PtWp x.1 x.2)
    (ιQ : Λ → Matrix (Fin I.G.V.dV) (Fin dq) ℝ) (hιQ : Measurable ιQ) :
    CaseParam.PCoord I Λ dw dq where
  D l := coordOfProj I GD dw dq (fun b => cnProj I I7 GD hL PtW (l, b))
    (fun b => cnProj I I7 GD hL PtWp (l, b))
    ((measurable_cnProj I7 GD hL hW).comp (measurable_const.prodMk measurable_id))
    ((measurable_cnProj I7 GD hL hWp).comp (measurable_const.prodMk measurable_id)) (ιQ l)
  measurable_A := by
    have hc : Measurable fun x : Λ × I.G.Mt => cn I x.2 := (measurable_cn (I := I)).comp
      measurable_snd
    have h1 : Measurable fun x : Λ × I.G.Mt => cnProj I I7 GD hL PtW (x.1, cn I x.2) :=
      (measurable_cnProj I7 GD hL hW).comp (measurable_fst.prodMk hc)
    exact (measurable_colFrame dw).comp
      (h1.sub (measurable_lineProj.comp ((measurable_yRead GD).comp hc)))
  measurable_e := by
    have hc : Measurable fun x : Λ × I.G.Mt => cn I x.2 := (measurable_cn (I := I)).comp
      measurable_snd
    have h1 : Measurable fun x : Λ × I.G.Mt => cnProj I I7 GD hL PtW (x.1, cn I x.2) :=
      (measurable_cnProj I7 GD hL hW).comp (measurable_fst.prodMk hc)
    have h2 : Measurable fun x : Λ × I.G.Mt => cnProj I I7 GD hL PtWp (x.1, cn I x.2) :=
      (measurable_cnProj I7 GD hL hWp).comp (measurable_fst.prodMk hc)
    have h3 : Measurable fun x : Λ × I.G.Mt => colFrame 1
        (cnProj I I7 GD hL PtWp (x.1, cn I x.2) - cnProj I I7 GD hL PtW (x.1, cn I x.2)) :=
      (measurable_colFrame 1).comp (h2.sub h1)
    exact CoordData.measurable_mulVec_gen h3 (measurable_const (a := fun _ : Fin 1 => (1 : ℝ)))
  measurable_ιQ := hιQ

/-- **(7.3) and `hlink` for the parametric canonical data** at a parameter `l` with finite label
`L l`. -/
theorem coordProps_pcoordOf {Λ : Type*} [MeasurableSpace Λ] (I7 : Sec7Inputs I.G)
    (GD : GeomData I) {L : Λ → Measure (unitAreaLocus A)} (hL : Measurable L) {dw dq : ℕ}
    {PtW PtWp : Λ → I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hW : Measurable fun x : Λ × I.G.Mt => PtW x.1 x.2)
    (hWp : Measurable fun x : Λ × I.G.Mt => PtWp x.1 x.2)
    {ιQ : Λ → Matrix (Fin I.G.V.dV) (Fin dq) ℝ} (hιQ : Measurable ιQ) (l : Λ)
    [IsFiniteMeasure (L l)] {G : Set I.G.Mt} (hGm : MeasurableSet G)
    (hG0 : I.G.lift (L l) Gᶜ = 0)
    (hcW : ∀ q ∈ G, ∀ q' ∈ G, cn I q = cn I q' → PtW l q = PtW l q')
    (hcWp : ∀ q ∈ G, ∀ q' ∈ G, cn I q = cn I q' → PtWp l q = PtWp l q')
    (hOW : ∀ q ∈ G, IsOrthProj (PtW l q)) (hOWp : ∀ q ∈ G, IsOrthProj (PtWp l q))
    {Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ}
    {Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ}
    {esec : I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ}
    (hlk : ∀ᵐ p ∂(I.G.lift (L l)), cn I p ∈ I.G.completeC ∧ PtW l p = projOf (Wf p) ∧
      PtWp l p = projOf (Wpf p) ∧ 0 < gramDet (Wf p) ∧ 0 < gramDet (Wpf p) ∧
      (I.G.dev p).2 ∈ LinearMap.range (Wf p).mulVecLin ∧
      LinearMap.range (Wf p).mulVecLin ≤ LinearMap.range (Wpf p).mulVecLin)
    (hesec : ∀ᵐ p ∂(I.G.lift (L l)), I.G.comp p ∈ I.G.completeC →
      I.G.secι (I.G.comp p) (esec (I.G.comp p)) ∈ LinearMap.range (Wpf p).mulVecLin) :
    I.CoordProps ((pcoordOf I I7 GD hL dw dq PtW PtWp hW hWp ιQ hιQ).D l) (L l) Wf Wpf esec := by
  refine coordProps_coordOfProj GD
    ((measurable_cnProj I7 GD hL hW).comp (measurable_const.prodMk measurable_id))
    ((measurable_cnProj I7 GD hL hWp).comp (measurable_const.prodMk measurable_id)) (ιQ l) ?_
    hesec
  filter_upwards [ae_cnProj_eq I7 GD hL hW l hGm hG0 hcW hOW,
    ae_cnProj_eq I7 GD hL hWp l hGm hG0 hcWp hOWp, hlk] with p h1 h2 h3
  obtain ⟨hc, a, b, c, d, e, f⟩ := h3
  exact ⟨hc, h1.trans a, h2.trans b, c, d, e, f⟩

/-! ### 5. One label-free component projection for all labels (mixture) -/

variable (I) in
/-- **the label-free canonical component projection** of a label-free point field `Pt`: the
canonical component projection for the one finite measure `ν` (`cnProj` with a one-point
parameter).  It is measurable in the component (`measurable_cnProjν`) and serves every label
(`ae_cnProjν_eq`). -/
noncomputable def cnProjν (I7 : Sec7Inputs I.G) (GD : GeomData I) (ν : Measure (unitAreaLocus A))
    (Pt : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (b : I.G.Cmp) :
    Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  cnProj I I7 GD (measurable_const : Measurable fun _ : Unit => ν) (fun _ => Pt) ((), b)

lemma measurable_cnProjν (I7 : Sec7Inputs I.G) (GD : GeomData I) (ν : Measure (unitAreaLocus A))
    {Pt : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPt : Measurable Pt) :
    Measurable (cnProjν I I7 GD ν Pt) :=
  (measurable_cnProj I7 GD _ (hPt.comp measurable_snd)).comp
    (measurable_const.prodMk measurable_id)

lemma isOrthProj_cnProjν (I7 : Sec7Inputs I.G) (GD : GeomData I) (ν : Measure (unitAreaLocus A))
    (Pt : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (b : I.G.Cmp) :
    IsOrthProj (cnProjν I I7 GD ν Pt b) :=
  isOrthProj_cnProj I7 GD _ _ _

/-- **The label-free component projection reads the field at almost every center of almost
every label**: if `Pt` takes orthogonal projections constant on the normalized components over
a measurable `lift ν`-conull set (route (ii): one label-free point function, CanonicalStage
note 4), and `ν = ∫ lab z dν(z)` (D, labels), then for `ν`-a.e. `z`, for `lift (lab z)`-a.e.
center `q`, `cnProjν (cn q) = Pt q`. -/
theorem ae_cnProjν_eq (I7 : Sec7Inputs I.G) (GD : GeomData I) {ν : Measure (unitAreaLocus A)}
    [IsFiniteMeasure ν] {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hmix : ∀ E, MeasurableSet E → ν E = ∫⁻ z, lab z E ∂ν)
    {Pt : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPt : Measurable Pt)
    {G : Set I.G.Mt} (hGm : MeasurableSet G) (hG0 : I.G.lift ν Gᶜ = 0)
    (hc : ∀ q ∈ G, ∀ q' ∈ G, cn I q = cn I q' → Pt q = Pt q')
    (hO : ∀ q ∈ G, IsOrthProj (Pt q)) :
    ∀ᵐ z ∂ν, ∀ᵐ q ∂(I.G.lift (lab z)), cnProjν I I7 GD ν Pt (cn I q) = Pt q := by
  have : IsFiniteMeasure ((fun _ : Unit => ν) ()) := by simpa using (inferInstance :
    IsFiniteMeasure ν)
  have h := ae_cnProj_eq (L := fun _ : Unit => ν) I7 GD measurable_const
    (Pt := fun _ => Pt) (hPt.comp measurable_snd) () hGm hG0 hc hO
  exact ae_ae_lift_of_mix I7 hlab hmix h

end CanonStageData
end Thm18
end RationalBilliards

namespace RationalBilliards
namespace CanonFr

open FlatGr

/-- a frame with the same range as a full-rank frame with the same number of columns has full
rank -/
lemma gramDet_pos_of_range_eq {n k : ℕ} {M M' : Matrix (Fin n) (Fin k) ℝ} (hM : 0 < gramDet M)
    (h : LinearMap.range M.mulVecLin = LinearMap.range M'.mulVecLin) : 0 < gramDet M' := by
  refine (gramDet_pos_iff M').2 ?_
  have h1 : Module.finrank ℝ (LinearMap.range M.mulVecLin) = k := by
    rw [LinearMap.finrank_range_of_inj ((gramDet_pos_iff M).1 hM), Module.finrank_fin_fun]
  have h2 := LinearMap.finrank_range_add_finrank_ker M'.mulVecLin
  rw [← h, h1, Module.finrank_fin_fun] at h2
  have hk : LinearMap.ker M'.mulVecLin = ⊥ :=
    Submodule.finrank_eq_zero.1 (by omega)
  exact LinearMap.ker_eq_bot.1 hk

end CanonFr
end RationalBilliards

namespace RationalBilliards
namespace Thm18
namespace CanonStageData

open Dynamics Moduli StratumInputs StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr
open scoped ENNReal

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-! ### 6. The paper's positive stages along the points (`CaseParam.PCoord` over the points) -/

section PosZ

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G)
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
  (hlab1 : ∀ z, lab z univ ≤ 1) (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
  (FI : FlatInputs I.G)
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}

/-- the point field of projections onto the positive stage plane `S(lab z) ⊔ (ℝy + Ê_ℓ)`, from
the Borel frame `SfrM` of `S(lab z)` (`MeasurableFrames.WposFM`) -/
noncomputable def ptWposZ (s ℓ : ℕ) (z : unitAreaLocus A) (p : I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  projOf (I.WposFM I7 hlab hlab1 ν FI Fl s ℓ (z, p))

lemma measurable_ptWposZ (hFl : ∀ k hk, Measurable (Fl k hk)) (s ℓ : ℕ) :
    Measurable fun x : unitAreaLocus A × I.G.Mt =>
      ptWposZ I7 hlab hlab1 ν FI (Fl := Fl) s ℓ x.1 x.2 :=
  measurable_projOf (I.measurable_WposFM I7 hlab hlab1 ν FI Fl hFl s ℓ)

/-- **the Borel family of canonical positive coordinate data along the points**: at the point `z`,
the canonical data of the stage `ℓ` of the label `lab z` (component projections `cnProj` of
`ptWposZ`, `Q` frame `ιQM`, Borel in `z`).  Its frames are constant on components and jointly Borel
in `(z, p)`. -/
noncomputable def posFamilyZ (GD : GeomData I) (hFl : ∀ k hk, Measurable (Fl k hk)) (s ℓ : ℕ) :
    CaseParam.PCoord I (unitAreaLocus A) (s + ℓ) (I.G.V.r - s) :=
  pcoordOf I I7 GD hlab (s + ℓ) (I.G.V.r - s)
    (ptWposZ I7 hlab hlab1 ν FI (Fl := Fl) s ℓ) (ptWposZ I7 hlab hlab1 ν FI (Fl := Fl) s (ℓ + 1))
    (measurable_ptWposZ I7 hlab hlab1 ν FI hFl s ℓ)
    (measurable_ptWposZ I7 hlab hlab1 ν FI hFl s (ℓ + 1))
    (I.ιQM I7 hlab hlab1 ν s) (I.measurable_ιQM I7 hlab hlab1 ν s)

/-- **the canonical positive family has the paper's frame properties (7.3) and `hlink`** at the
label of almost every point, and its `Q` frame has the properties of Definition 7.4
(`ιQr_spec`): this is `PosData` except that `ι_Q` is the Borel frame `ιQM` instead of the
per-label choice `ιQr`.

Hypotheses at the points `z` with `dim S(lab z) = s` (all (D)/(E)/(G) as classified):
* `hℓ` (D): `ℓ + 1 ≤ dim B` (`N − 2`), the range of the positive stages;
* `hG` (route (i)): a measurable `lift (lab z)`-conull set of centers which are good
  (`pr q ∈ good`), whose normalized component is complete (Lemma 7.2), and on which the stage
  planes `W_ℓ`, `W_{ℓ+1}` depend only on the normalized component ("the spaces `W`, `W⁺` … are
  common to the regular centers over the normalized component", tex 2675–2677: Lemma 5.7,
  `range_relPl_eq_of_good`, and normalization invariance);
* `hnest`: `W_ℓ ⊂ W_{ℓ+1}` at almost every center (`range_relPl_le`, Prop 5.3);
* `hesec` (D): the stage direction lies in `W_{ℓ+1}` (tex 2466–2482). -/
theorem coordProps_posFamilyZ (GD : GeomData I) (hFl : ∀ k hk, Measurable (Fl k hk))
    (s ℓ : ℕ) (hℓ : ℓ + 1 ≤ I.G.V.N - 2)
    {esec : Measure (unitAreaLocus A) → I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ}
    (hG : ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s → ∃ G : Set I.G.Mt,
      MeasurableSet G ∧ I.G.lift (lab z) Gᶜ = 0 ∧
      (∀ q ∈ G, I.G.pr q ∈ I.G.good ∧ cn I q ∈ I.G.completeC) ∧
      ∀ q ∈ G, ∀ q' ∈ G, cn I q = cn I q' →
        LinearMap.range (I.WposF FI Fl (lab z) s ℓ q).mulVecLin =
          LinearMap.range (I.WposF FI Fl (lab z) s ℓ q').mulVecLin ∧
        LinearMap.range (I.WposF FI Fl (lab z) s (ℓ + 1) q).mulVecLin =
          LinearMap.range (I.WposF FI Fl (lab z) s (ℓ + 1) q').mulVecLin)
    (hnest : ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s → ∀ᵐ p ∂(I.G.lift (lab z)),
      LinearMap.range (I.WposF FI Fl (lab z) s ℓ p).mulVecLin ≤
        LinearMap.range (I.WposF FI Fl (lab z) s (ℓ + 1) p).mulVecLin)
    (hesec : ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s → ∀ᵐ p ∂(I.G.lift (lab z)),
      I.G.comp p ∈ I.G.completeC → I.G.secι (I.G.comp p) (esec (lab z) (I.G.comp p)) ∈
        LinearMap.range (I.WposF FI Fl (lab z) s (ℓ + 1) p).mulVecLin) :
    ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s →
      I.CoordProps ((posFamilyZ I7 hlab hlab1 ν FI GD hFl s ℓ).D z) (lab z)
        (I.WposF FI Fl (lab z) s ℓ)
        (fun p => (I.WposF FI Fl (lab z) s (ℓ + 1) p : Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 2)) ℝ))
        (esec (lab z)) ∧
      (Function.Injective (Matrix.mulVecLin ((posFamilyZ I7 hlab hlab1 ν FI GD hFl s ℓ).D z).ιQ) ∧
        (∀ q, ((posFamilyZ I7 hlab hlab1 ν FI GD hFl s ℓ).D z).ιQ *ᵥ q ∈ I.G.V.K) ∧
        LinearMap.range (Matrix.mulVecLin ((posFamilyZ I7 hlab hlab1 ν FI GD hFl s ℓ).D z).ιQ) ⊓
          I.relStab (lab z) = ⊥) := by
  filter_upwards [I.ae_WposFM I7 hlab hlab1 ν FI Fl, I.ae_ιQM I7 hlab hlab1 ν, hG, hnest, hesec]
    with z hW hQ hGz hnz hez hs
  refine ⟨?_, hQ s hs⟩
  have : IsFiniteMeasure (lab z) := ⟨(hlab1 z).trans_lt ENNReal.one_lt_top⟩
  obtain ⟨G, hGm, hG0, hgood, hcr⟩ := hGz hs
  have hW1 := hW s hs ℓ
  have hW2 := hW s hs (ℓ + 1)
  -- full rank of the paper's frames at good centers
  have hfr1 : ∀ q ∈ G, 0 < gramDet (I.WposFM I7 hlab hlab1 ν FI Fl s ℓ (z, q)) := fun q hq =>
    (hW1 q).2 (by omega) (hgood q hq).1
  have hfr2 : ∀ q ∈ G, 0 < gramDet (I.WposFM I7 hlab hlab1 ν FI Fl s (ℓ + 1) (z, q)) :=
    fun q hq => (hW2 q).2 hℓ (hgood q hq).1
  have hp1 : ∀ q ∈ G, 0 < gramDet (I.WposF FI Fl (lab z) s ℓ q) := fun q hq =>
    gramDet_pos_of_range_eq (hfr1 q hq) (hW1 q).1
  have hp2 : ∀ q ∈ G, 0 < gramDet (I.WposF FI Fl (lab z) s (ℓ + 1) q) := fun q hq =>
    gramDet_pos_of_range_eq (hfr2 q hq) (hW2 q).1
  -- the point fields are the projections onto the paper's frames on `G`
  have he1 : ∀ q ∈ G, ptWposZ I7 hlab hlab1 ν FI (Fl := Fl) s ℓ z q =
      projOf (I.WposF FI Fl (lab z) s ℓ q) := fun q hq =>
    projI_eq_of_range_eq (hfr1 q hq).ne' (hp1 q hq).ne' (hW1 q).1
  have he2 : ∀ q ∈ G, ptWposZ I7 hlab hlab1 ν FI (Fl := Fl) s (ℓ + 1) z q =
      projOf (I.WposF FI Fl (lab z) s (ℓ + 1) q) := fun q hq =>
    projI_eq_of_range_eq (hfr2 q hq).ne' (hp2 q hq).ne' (hW2 q).1
  have hGae : ∀ᵐ q ∂(I.G.lift (lab z)), q ∈ G := ae_iff.2 hG0
  refine coordProps_pcoordOf (L := lab) I7 GD hlab
    (measurable_ptWposZ I7 hlab hlab1 ν FI hFl s ℓ)
    (measurable_ptWposZ I7 hlab hlab1 ν FI hFl s (ℓ + 1))
    (I.measurable_ιQM I7 hlab hlab1 ν s) z hGm hG0 ?_ ?_ ?_ ?_ ?_ (hez hs)
  · intro q hq q' hq' hc
    rw [he1 q hq, he1 q' hq']
    exact projI_eq_of_range_eq (hp1 q hq).ne' (hp1 q' hq').ne' (hcr q hq q' hq' hc).1
  · intro q hq q' hq' hc
    rw [he2 q hq, he2 q' hq']
    exact projI_eq_of_range_eq (hp2 q hq).ne' (hp2 q' hq').ne' (hcr q hq q' hq' hc).2
  · intro q hq
    rw [he1 q hq]; exact isOrthProj_projI (hp1 q hq).ne'
  · intro q hq
    rw [he2 q hq]; exact isOrthProj_projI (hp2 q hq).ne'
  · filter_upwards [hGae, hnz hs] with p hp hn
    refine ⟨(hgood p hp).2, he1 p hp, he2 p hp, hp1 p hp, hp2 p hp, ?_, hn⟩
    refine ⟨Fin.snoc 0 1, funext fun i => ?_⟩
    simp [Matrix.mulVec, dotProduct, StratumInputs.WposF,
      MixedCase.snocCol, Fin.sum_univ_castSucc]

end PosZ

end CanonStageData
end Thm18
end RationalBilliards
