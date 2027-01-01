/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.GoodVisits
import RationalBilliards.Sec10_Mixed.EnlargedFrames
import RationalBilliards.Sec11_Relative.StageObjects

/-!
# The objects of the graph tests of Sections 10.4 and 11.4

The objects of the graph tests, defined from the frames of the plaques and the graph increments:
the projection onto the column space of a frame (`starProjection_colSp`), the objects of the mixed
case and those of the relative case (`relObjS`).
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal NNReal Topology MatrixGroups CompactlySupported

namespace RationalBilliards
namespace StageGraphObjs

open StageMixedV7 StageRelV6 LabelMeas

/-! ## Linear algebra: matrices on the Euclidean model, projections onto column spaces -/

section LinAlg

variable {d k : ℕ}

/-- the continuous linear map of a square matrix on the Euclidean model `ℝ^d` -/
noncomputable def mCLM (M : Matrix (Fin d) (Fin d) ℝ) : En d →L[ℝ] En d :=
  LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)

lemma mCLM_apply (M : Matrix (Fin d) (Fin d) ℝ) (v : En d) :
    mCLM M v = WithLp.toLp 2 (M *ᵥ WithLp.ofLp v) := rfl

lemma projM_mulVec_frame {F : Matrix (Fin d) (Fin k) ℝ} (hF : IsUnit (F.transpose * F).det)
    (c : Fin k → ℝ) : projM F *ᵥ (F *ᵥ c) = F *ᵥ c := by
  rw [projM, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hF, Matrix.mul_one]

lemma transpose_mulVec_sub_projM {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : IsUnit (F.transpose * F).det) (v : Fin d → ℝ) :
    F.transpose *ᵥ (v - projM F *ᵥ v) = 0 := by
  rw [Matrix.mulVec_sub, projM, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hF, Matrix.one_mul, sub_self]

/-- the column space of a frame, in the Euclidean model -/
noncomputable def colSp (F : Matrix (Fin d) (Fin k) ℝ) : Submodule ℝ (En d) :=
  (LinearMap.range F.mulVecLin).map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap

lemma mem_colSp {F : Matrix (Fin d) (Fin k) ℝ} {v : En d} :
    v ∈ colSp F ↔ ∃ c, WithLp.ofLp v = F *ᵥ c := by
  constructor
  · rintro ⟨x, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, rfl⟩
  · rintro ⟨c, hc⟩
    exact ⟨F *ᵥ c, ⟨c, rfl⟩, by rw [← hc]; rfl⟩

lemma inner_toLp_eq_dot (u v : Fin d → ℝ) :
    inner ℝ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = u ⬝ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

/-- **The orthogonal projection onto the column space is `projM`** (for a frame with invertible
Gram matrix, or the zero frame) -/
theorem starProjection_colSp {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : IsUnit (F.transpose * F).det ∨ F = 0) (v : En d) :
    (colSp F).starProjection v = WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp v) := by
  rcases hF with hF | rfl
  · refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · rw [mem_colSp]
      exact ⟨((F.transpose * F)⁻¹ * F.transpose) *ᵥ WithLp.ofLp v, by
        rw [Matrix.mulVec_mulVec]; rfl⟩
    · intro w hw
      obtain ⟨c, hc⟩ := mem_colSp.1 hw
      have hw' : w = WithLp.toLp 2 (F *ᵥ c) := by rw [← hc]
      have hv' : v - WithLp.toLp 2 (projM F *ᵥ WithLp.ofLp v) =
          WithLp.toLp 2 (WithLp.ofLp v - projM F *ᵥ WithLp.ofLp v) := rfl
      rw [hw', hv', inner_toLp_eq_dot, dotProduct_mulVec, ← Matrix.mulVec_transpose,
        transpose_mulVec_sub_projM hF, zero_dotProduct]
  · have h0 : projM (0 : Matrix (Fin d) (Fin k) ℝ) *ᵥ WithLp.ofLp v = 0 := by
      simp [projM]
    rw [h0]
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
    · exact mem_colSp.2 ⟨0, by simp⟩
    · intro w hw
      obtain ⟨c, hc⟩ := mem_colSp.1 hw
      have hw' : w = 0 := by
        have : WithLp.ofLp w = 0 := by rw [hc, Matrix.zero_mulVec]
        exact (WithLp.ofLp_eq_zero 2).1 this
      rw [hw', inner_zero_right]

/-- the linear functional `v ↦ v ⬝ f` on the Euclidean model -/
noncomputable def dotCLM (f : Fin d → ℝ) : En d →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.ofLp v ⬝ᵥ f
      map_add' := fun u v => by simp [add_dotProduct]
      map_smul' := fun t v => by simp [smul_dotProduct] }

lemma dotCLM_apply (f : Fin d → ℝ) (v : En d) : dotCLM f v = WithLp.ofLp v ⬝ᵥ f := rfl

/-- **The quotient norm by a column space**: `‖(1 - projM F) v‖ = dist(v, colSp F)` (frames with
invertible Gram matrix, or the zero frame) -/
theorem norm_perp_eq_infDist {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : IsUnit (F.transpose * F).det ∨ F = 0) (v : En d) :
    ‖mCLM (1 - projM F) v‖ = infDist v (colSp F : Set (En d)) := by
  have e : mCLM (1 - projM F) v = (colSp F)ᗮ.starProjection v := by
    rw [Submodule.starProjection_orthogonal_val, starProjection_colSp hF, mCLM_apply,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    rfl
  rw [e, Submodule.norm_starProjection_eq_infDist, Submodule.orthogonal_orthogonal]

/-- membership in the column space is the vanishing of the perpendicular part -/
theorem mem_colSp_iff_perp {F : Matrix (Fin d) (Fin k) ℝ}
    (hF : IsUnit (F.transpose * F).det ∨ F = 0) (v : En d) :
    v ∈ colSp F ↔ mCLM (1 - projM F) v = 0 := by
  rw [← norm_eq_zero, norm_perp_eq_infDist hF,
    ← (Submodule.isClosed_of_finiteDimensional (colSp F)).mem_iff_infDist_zero
      ⟨0, (colSp F).zero_mem⟩]
  rfl

/-- the defect of the graph test at `v` -/
@[irreducible] private noncomputable def gtst (Pm Hm : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ)
    (τc : ℝ)
    (z v : En d) : ℝ :=
  ‖mCLM Pm (mCLM Hm v) - dotCLM f v • mCLM Pm z‖ - τc * ‖v‖

private lemma gtst_eq (Pm Hm : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (τc : ℝ) (z v : En d) :
    gtst Pm Hm f τc z v = ‖WithLp.toLp 2 (Pm *ᵥ (Hm *ᵥ WithLp.ofLp v)) -
      (WithLp.ofLp v ⬝ᵥ f) • WithLp.toLp 2 (Pm *ᵥ WithLp.ofLp z)‖ - τc * ‖v‖ := by
  simp only [gtst, mCLM_apply, dotCLM_apply]

private lemma continuous_gtst (Pm Hm : Matrix (Fin d) (Fin d) ℝ) (f : Fin d → ℝ) (τc : ℝ) :
    Continuous fun q : En d × En d => gtst Pm Hm f τc q.1 q.2 := by
  have h1 : Continuous fun q : En d × En d => mCLM Pm (mCLM Hm q.2) :=
    (mCLM Pm).continuous.comp ((mCLM Hm).continuous.comp continuous_snd)
  have h2 : Continuous fun q : En d × En d => dotCLM f q.2 • mCLM Pm q.1 :=
    ((dotCLM f).continuous.comp continuous_snd).smul ((mCLM Pm).continuous.comp continuous_fst)
  unfold gtst
  exact (h1.sub h2).norm.sub (continuous_const.mul continuous_snd.norm)

private lemma measurable_gtst {Lb : Type*} [MeasurableSpace Lb]
    {Pm Hm : Lb → Matrix (Fin d) (Fin d) ℝ} {fv : Lb → Fin d → ℝ} (hP : Measurable Pm)
    (hH : Measurable Hm) (hf : Measurable fv) (τc : ℝ) (z v : En d) :
    Measurable fun w => gtst (Pm w) (Hm w) (fv w) τc z v := by
  have hg : Continuous fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ ×
      (Fin d → ℝ) => ‖WithLp.toLp 2 (x.1 *ᵥ (x.2.1 *ᵥ WithLp.ofLp v)) -
        (WithLp.ofLp v ⬝ᵥ x.2.2) • WithLp.toLp 2 (x.1 *ᵥ WithLp.ofLp z)‖ - τc * ‖v‖ := by
    refine ((((PiLp.continuous_toLp 2 _).comp (continuous_fst.matrix_mulVec
      ((continuous_fst.comp continuous_snd).matrix_mulVec continuous_const))).sub
      ((continuous_const.dotProduct (continuous_snd.comp continuous_snd)).smul
        ((PiLp.continuous_toLp 2 _).comp (continuous_fst.matrix_mulVec
          continuous_const)))).norm).sub continuous_const
  have e : (fun w => gtst (Pm w) (Hm w) (fv w) τc z v) =
      (fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) =>
        ‖WithLp.toLp 2 (x.1 *ᵥ (x.2.1 *ᵥ WithLp.ofLp v)) -
          (WithLp.ofLp v ⬝ᵥ x.2.2) • WithLp.toLp 2 (x.1 *ᵥ WithLp.ofLp z)‖ - τc * ‖v‖) ∘
        (fun w => (Pm w, Hm w, fv w)) := by
    funext w
    rw [Function.comp_apply, gtst_eq]
  rw [e]
  exact hg.measurable.comp (hP.prodMk (hH.prodMk hf))

/-- **Measurability of a graph test with a fixed coefficient space** (the matrix form of
`RelGraphTest`): `{w | ∃ z ∈ X, ‖z‖ ≤ r, ∀ v, ‖P(H v) - (v ⬝ f) P z‖ ≤ τc ‖v‖}` is measurable
when `P, H, f` depend measurably on `w`.  Effros measurability (`ZeroRep`) on the compact ball,
with the quantifier over `v` reduced to a dense sequence. -/
theorem measurableSet_graphTestM {Lb : Type*} [MeasurableSpace Lb] (X : Submodule ℝ (En d))
    {Pm Hm : Lb → Matrix (Fin d) (Fin d) ℝ} {fv : Lb → Fin d → ℝ} (hP : Measurable Pm)
    (hH : Measurable Hm) (hf : Measurable fv) (τc r : ℝ) :
    MeasurableSet {w | ∃ z ∈ X, ‖z‖ ≤ r ∧ ∀ v : En d,
      ‖mCLM (Pm w) (mCLM (Hm w) v) - dotCLM (fv w) v • mCLM (Pm w) z‖ ≤ τc * ‖v‖} := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq (En d)
  have hZ : ZeroRep (Lb := Lb) (K := En d) fun w =>
      {z | z ∈ X ∧ ∀ v : En d, gtst (Pm w) (Hm w) (fv w) τc z v ≤ 0} := by
    refine ZeroRep.of_countable (ι := Option ℕ)
      (fun o w z => Option.elim o ‖z - X.starProjection z‖
        (fun n => max 0 (gtst (Pm w) (Hm w) (fv w) τc z (u n))))
      (fun o w => ?_) (fun o z => ?_) (fun w z => ?_)
    · cases o with
      | none => exact (continuous_id.sub X.starProjection.continuous).norm
      | some n =>
        show Continuous fun z => max 0 (gtst (Pm w) (Hm w) (fv w) τc z (u n))
        have h := (continuous_gtst (Pm w) (Hm w) (fv w) τc).comp
          (continuous_id.prodMk (continuous_const (y := u n)))
        simp only [Function.comp_def, id] at h
        exact (continuous_const : Continuous fun _ : En d => (0 : ℝ)).max h
    · cases o with
      | none => exact measurable_const
      | some n =>
        show Measurable fun w => max 0 (gtst (Pm w) (Hm w) (fv w) τc z (u n))
        exact measurable_const.max (measurable_gtst hP hH hf τc z (u n))
    · constructor
      · rintro ⟨hzX, hv⟩ o
        cases o with
        | none =>
          simp only [Option.elim]
          rw [Submodule.starProjection_eq_self_iff.2 hzX, sub_self, norm_zero]
        | some n => exact max_eq_left (hv (u n))
      · intro h
        refine ⟨?_, ?_⟩
        · have h0 := h none
          simp only [Option.elim, norm_eq_zero, sub_eq_zero] at h0
          rw [h0]
          exact Submodule.coe_mem _
        · have hc := (continuous_gtst (Pm w) (Hm w) (fv w) τc).comp
            ((continuous_const (y := z)).prodMk continuous_id)
          simp only [Function.comp_def, id] at hc
          have hcl : IsClosed {v : En d | gtst (Pm w) (Hm w) (fv w) τc z v ≤ 0} :=
            isClosed_le hc continuous_const
          have hsub : range u ⊆ {v : En d | gtst (Pm w) (Hm w) (fv w) τc z v ≤ 0} := by
            rintro _ ⟨n, rfl⟩
            have := h (some n)
            simp only [Option.elim] at this
            exact (max_eq_left_iff.1 this)
          intro v
          exact hcl.closure_subset_iff.2 hsub (hu v)
  have e : {w | ∃ z ∈ X, ‖z‖ ≤ r ∧ ∀ v : En d,
      ‖mCLM (Pm w) (mCLM (Hm w) v) - dotCLM (fv w) v • mCLM (Pm w) z‖ ≤ τc * ‖v‖} =
      {w | ({z | z ∈ X ∧ ∀ v : En d, gtst (Pm w) (Hm w) (fv w) τc z v ≤ 0} ∩
        closedBall 0 r).Nonempty} := by
    ext w
    simp only [mem_ofPred_eq, gtst, sub_nonpos, Set.Nonempty, mem_inter_iff,
      mem_closedBall_zero_iff]
    constructor
    · rintro ⟨z, hz, hr, hv⟩
      exact ⟨z, ⟨hz, hv⟩, hr⟩
    · rintro ⟨z, ⟨hz, hv⟩, hr⟩
      exact ⟨z, hz, hr, hv⟩
  rw [e]
  exact hZ.measurableSet_inter_nonempty (isCompact_closedBall 0 r)

/-- the matrix inverse is measurable (any finite index type) -/
lemma measurable_inv_gen {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable fun M : Matrix ι ι ℝ => M⁻¹ := by
  have e : (fun M : Matrix ι ι ℝ => M⁻¹) = fun M => (M.det)⁻¹ • M.adjugate := by
    funext M
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (measurable_inv.comp (continuous_id.matrix_det).measurable).smul
    (continuous_id.matrix_adjugate).measurable

lemma measurable_projM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Measurable (projM : Matrix (Fin d) ι ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  have hX : Measurable fun F : Matrix (Fin d) ι ℝ => (F.transpose * F)⁻¹ :=
    measurable_inv_gen.comp (continuous_id.matrix_transpose.matrix_mul continuous_id).measurable
  have hc : Continuous fun x : Matrix (Fin d) ι ℝ × Matrix ι ι ℝ =>
      x.1 * (x.2 * x.1.transpose) :=
    continuous_fst.matrix_mul (continuous_snd.matrix_mul continuous_fst.matrix_transpose)
  have h := hc.measurable.comp (measurable_id.prodMk hX)
  simp only [Function.comp_def, id] at h
  exact h

lemma measurable_graphMat :
    Measurable fun x : Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin k) ℝ =>
    StageDiscV7.graphMat x.1 x.2 := by
  have hX : Measurable fun x : Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin k) ℝ =>
      (x.1.transpose * x.1)⁻¹ :=
    StageTestsV4.measurable_matrix_inv.comp
      (continuous_fst.matrix_transpose.matrix_mul continuous_fst).measurable
  have hc : Continuous fun y : (Matrix (Fin d) (Fin k) ℝ × Matrix (Fin d) (Fin k) ℝ) ×
      Matrix (Fin k) (Fin k) ℝ => y.1.2 * (y.2 * y.1.1.transpose) :=
    (continuous_snd.comp continuous_fst).matrix_mul
      (continuous_snd.matrix_mul (continuous_fst.comp continuous_fst).matrix_transpose)
  have h := hc.measurable.comp (measurable_id.prodMk hX)
  simp only [Function.comp_def, id] at h
  exact h

/-- **Measurability of the row test** `∃ c, ‖y' - y - R c‖ ≤ τ` (Effros measurability of the
closed solution sets in the proper space of coefficients) -/
theorem measurableSet_rowTestM {Lb : Type*} [MeasurableSpace Lb] {mR : ℕ}
    {Rf : Lb → Matrix (Fin d) (Fin mR) ℝ} {yv : Lb → Fin d → ℝ} (hR : Measurable Rf)
    (hy : Measurable yv) (τ : ℝ) :
    MeasurableSet {w | ∃ c : Fin mR → ℝ, eucl (yv w - Rf w *ᵥ c) ≤ τ} := by
  have hZ : ZeroRep (Lb := Lb) (K := Fin mR → ℝ) fun w =>
      {c | eucl (yv w - Rf w *ᵥ c) ≤ τ} := by
    refine ZeroRep.of_countable (ι := Unit)
      (fun _ w c => max 0 (‖WithLp.toLp 2 (yv w - Rf w *ᵥ c)‖ - τ))
      (fun _ w => ?_) (fun _ c => ?_) (fun w c => ?_)
    · have h := (PiLp.continuous_toLp 2 _).comp ((continuous_const (y := yv w)).sub
          ((continuous_const (y := Rf w)).matrix_mulVec continuous_id))
      simp only [Function.comp_def] at h
      exact (continuous_const : Continuous fun _ : Fin mR → ℝ => (0 : ℝ)).max
        (h.norm.sub continuous_const)
    · have hc : Continuous fun x : Matrix (Fin d) (Fin mR) ℝ × (Fin d → ℝ) =>
          max 0 (‖WithLp.toLp 2 (x.2 - x.1 *ᵥ c)‖ - τ) :=
        (continuous_const : Continuous fun _ : Matrix (Fin d) (Fin mR) ℝ × (Fin d → ℝ) =>
          (0 : ℝ)).max (((PiLp.continuous_toLp 2 _).comp (continuous_snd.sub
            (continuous_fst.matrix_mulVec continuous_const))).norm.sub continuous_const)
      have h := hc.measurable.comp (hR.prodMk hy)
      simp only [Function.comp_def] at h
      exact h
    · simp only [mem_ofPred_eq, ← eucl_eq_norm]
      exact ⟨fun h _ => max_eq_left (sub_nonpos.2 h), fun h => sub_nonpos.1
        (max_eq_left_iff.1 (h ()))⟩
  have e : {w | ∃ c : Fin mR → ℝ, eucl (yv w - Rf w *ᵥ c) ≤ τ} =
      {w | ({c | eucl (yv w - Rf w *ᵥ c) ≤ τ} ∩ univ).Nonempty} := by
    ext w; simp [Set.Nonempty]
  rw [e]
  exact hZ.measurableSet_inter_nonempty_of_isClosed isClosed_univ

/-- **The coefficient space can be enlarged from `K ⊖ (D ∩ K)` to `K`** in a test that sees the
coefficient only through its class modulo `D` (`(1 - projM F) z`): project `z ∈ K` orthogonally
to `D ∩ K` (norm does not increase, class modulo `D` unchanged). -/
theorem exists_Qnat_iff {F : Matrix (Fin d) (Fin k) ℝ} (hF : IsUnit (F.transpose * F).det ∨ F = 0)
    (Kx : Submodule ℝ (En d)) (r : ℝ) (Tz : En d → Prop)
    (hT : ∀ z z', mCLM (1 - projM F) z = mCLM (1 - projM F) z' → (Tz z ↔ Tz z')) :
    (∃ z ∈ (colSp F ⊓ Kx)ᗮ ⊓ Kx, ‖z‖ ≤ r ∧ Tz z) ↔ (∃ z ∈ Kx, ‖z‖ ≤ r ∧ Tz z) := by
  constructor
  · rintro ⟨z, hz, hr, ht⟩
    exact ⟨z, hz.2, hr, ht⟩
  · rintro ⟨z, hz, hr, ht⟩
    set q := (colSp F ⊓ Kx)ᗮ.starProjection z with hq
    have hq' : q = z - (colSp F ⊓ Kx).starProjection z :=
      Submodule.starProjection_orthogonal_val z
    have hmem : ((colSp F ⊓ Kx).starProjection z : En d) ∈ colSp F ⊓ Kx := Submodule.coe_mem _
    refine ⟨q, ⟨Submodule.coe_mem _, ?_⟩, ?_, ?_⟩
    · rw [hq']
      exact Kx.sub_mem hz hmem.2
    · exact (Submodule.norm_starProjection_apply_le _ z).trans hr
    · refine (hT q z ?_).2 ht
      have h0 := (mem_colSp_iff_perp hF _).1 hmem.1
      rw [hq', map_sub, h0, sub_zero]

lemma projM_mulVec_eq {F : Matrix (Fin d) (Fin k) ℝ} (v : Fin d → ℝ) :
    projM F *ᵥ v = F *ᵥ ((F.transpose * F)⁻¹ *ᵥ (F.transpose *ᵥ v)) := by
  rw [projM, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma norm_toLp_sub_smul (u q : Fin d → ℝ) (t : ℝ) :
    ‖WithLp.toLp 2 u - t • WithLp.toLp 2 q‖ = eucl (u - t • q) := by
  rw [eucl_eq_norm, WithLp.toLp_sub, WithLp.toLp_smul]

/-- **The graph forecast at a pair gives the rank-one form of the increment** (hypothesis
"`[H_* v] = Ω(v, y)[w] + 𝖤 v`" of Lemma 9.6): if the graph map `t · graphMat F G` (`t = e^j`,
`G` orthogonal to `D = colSp F`) passes the test `‖π_D(H v) - φ(v) π_D z‖ ≤ τc ‖v‖` with
`φ = Ω(P_D ·, y)`, then `‖G c - Ω(F c, y) w‖ ≤ (τc/t) ‖F c‖` for `w = t⁻¹ π_D z`. -/
theorem rankOne_of_graphTest {F G : Matrix (Fin d) (Fin k) ℝ} (hF : IsUnit (F.transpose * F).det)
    (hG : ∀ c, F.transpose *ᵥ (G *ᵥ c) = 0) (ωy : Fin d → ℝ) {t : ℝ} (ht : 0 < t) (τc : ℝ)
    (z : En d)
    (hz : ∀ v : En d, ‖mCLM (1 - projM F) (mCLM (t • StageDiscV7.graphMat F G) v) -
      dotCLM ((projM F).transpose *ᵥ ωy) v • mCLM (1 - projM F) z‖ ≤ τc * ‖v‖) (c : Fin k → ℝ) :
    eucl (G *ᵥ c - ((F *ᵥ c) ⬝ᵥ ωy) • (t⁻¹ • WithLp.ofLp (mCLM (1 - projM F) z))) ≤
      τc * t⁻¹ * eucl (F *ᵥ c) := by
  have h1 := hz (WithLp.toLp 2 (F *ᵥ c))
  set q := (1 - projM F) *ᵥ WithLp.ofLp z with hq
  have hPz : mCLM (1 - projM F) z = WithLp.toLp 2 q := rfl
  have hPG : projM F *ᵥ (t • (G *ᵥ c)) = 0 := by
    rw [projM_mulVec_eq, Matrix.mulVec_smul, hG c, smul_zero, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  have hH : mCLM (1 - projM F) (mCLM (t • StageDiscV7.graphMat F G) (WithLp.toLp 2 (F *ᵥ c))) =
      WithLp.toLp 2 (t • (G *ᵥ c)) := by
    rw [mCLM_apply, mCLM_apply, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.smul_mulVec,
      StageDiscV7.graphMat_mulVec G hF c, Matrix.sub_mulVec, Matrix.one_mulVec, hPG, sub_zero]
  have hφ : dotCLM ((projM F).transpose *ᵥ ωy) (WithLp.toLp 2 (F *ᵥ c)) = (F *ᵥ c) ⬝ᵥ ωy := by
    rw [dotCLM_apply, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      projM_mulVec_frame hF]
  rw [hH, hφ, hPz, norm_toLp_sub_smul, ← eucl_eq_norm] at h1
  have e : G *ᵥ c - ((F *ᵥ c) ⬝ᵥ ωy) • (t⁻¹ • WithLp.ofLp (WithLp.toLp 2 q)) =
      t⁻¹ • (t • (G *ᵥ c) - ((F *ᵥ c) ⬝ᵥ ωy) • q) := by
    rw [WithLp.ofLp_toLp, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      smul_smul, mul_comm t⁻¹]
  rw [hPz, e, StageDiscV7.eucl_smul7, abs_of_pos (inv_pos.2 ht)]
  calc t⁻¹ * eucl (t • (G *ᵥ c) - ((F *ᵥ c) ⬝ᵥ ωy) • q) ≤ t⁻¹ * (τc * eucl (F *ᵥ c)) :=
        mul_le_mul_of_nonneg_left h1 (inv_pos.2 ht).le
    _ = τc * t⁻¹ * eucl (F *ᵥ c) := by ring

@[irreducible] private noncomputable def ptst (Am Bm : Matrix (Fin d) (Fin d) ℝ) (t u : ℝ)
    (v : En d) : ℝ :=
  ‖mCLM (Am + u • Bm) v‖ - t * ‖v‖

private lemma ptst_eq (Am Bm : Matrix (Fin d) (Fin d) ℝ) (t u : ℝ) (v : En d) :
    ptst Am Bm t u v = ‖WithLp.toLp 2 ((Am + u • Bm) *ᵥ WithLp.ofLp v)‖ - t * ‖v‖ := by
  simp only [ptst, mCLM_apply]

private lemma continuous_ptst (Am Bm : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Continuous fun q : ℝ × En d => ptst Am Bm t q.1 q.2 := by
  have h : Continuous fun q : ℝ × En d =>
      ‖WithLp.toLp 2 ((Am + q.1 • Bm) *ᵥ WithLp.ofLp q.2)‖ - t * ‖q.2‖ :=
    have h1 : Continuous fun q : ℝ × En d => Am + q.1 • Bm :=
      continuous_const.add (continuous_fst.smul continuous_const)
    (((PiLp.continuous_toLp 2 _).comp (h1.matrix_mulVec
      ((PiLp.continuous_ofLp 2 _).comp continuous_snd))).norm).sub
      (continuous_const.mul continuous_snd.norm)
  simp only [← ptst_eq] at h
  exact h

/-- **Measurability of an operator test with one scalar parameter**:
`{w | ∃ u, |u| ≤ r w ∧ ∀ v, ‖(A w + u B w) v‖ ≤ t w ‖v‖}` (Effros measurability on the line,
the quantifier over `v` reduced to a dense sequence) -/
theorem measurableSet_paramTest {Lb : Type*} [MeasurableSpace Lb]
    {Am Bm : Lb → Matrix (Fin d) (Fin d) ℝ} {r t : Lb → ℝ} (hA : Measurable Am)
    (hB : Measurable Bm) (hr : Measurable r) (ht : Measurable t) :
    MeasurableSet {w | ∃ u : ℝ, |u| ≤ r w ∧ ∀ v : En d,
      ‖mCLM (Am w + u • Bm w) v‖ ≤ t w * ‖v‖} := by
  obtain ⟨vs, hvs⟩ := TopologicalSpace.exists_dense_seq (En d)
  have hm : ∀ u v, Measurable fun w => ptst (Am w) (Bm w) (t w) u v := by
    intro u v
    have hc : Continuous fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × ℝ =>
        ‖WithLp.toLp 2 ((x.1 + u • x.2.1) *ᵥ WithLp.ofLp v)‖ - x.2.2 * ‖v‖ := by
      have h1 : Continuous fun x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ × ℝ =>
          x.1 + u • x.2.1 :=
        continuous_fst.add ((continuous_fst.comp continuous_snd).const_smul u)
      exact (((PiLp.continuous_toLp 2 _).comp (h1.matrix_mulVec continuous_const)).norm).sub
        ((continuous_snd.comp continuous_snd).mul continuous_const)
    have h := hc.measurable.comp (hA.prodMk (hB.prodMk ht))
    simp only [Function.comp_def, ← ptst_eq] at h
    exact h
  have hZ : ZeroRep (Lb := Lb) (K := ℝ) fun w =>
      {u | |u| ≤ r w ∧ ∀ v : En d, ptst (Am w) (Bm w) (t w) u v ≤ 0} := by
    refine ZeroRep.of_countable (ι := Option ℕ)
      (fun o w u => Option.elim o (max 0 (|u| - r w))
        (fun n => max 0 (ptst (Am w) (Bm w) (t w) u (vs n))))
      (fun o w => ?_) (fun o u => ?_) (fun w u => ?_)
    · cases o with
      | none => exact continuous_const.max (continuous_abs.sub continuous_const)
      | some n =>
        show Continuous fun u => max 0 (ptst (Am w) (Bm w) (t w) u (vs n))
        have h := (continuous_ptst (Am w) (Bm w) (t w)).comp
          (continuous_id.prodMk (continuous_const (y := vs n)))
        simp only [Function.comp_def, id] at h
        exact (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)).max h
    · cases o with
      | none => exact measurable_const.max (measurable_const.sub hr)
      | some n =>
        show Measurable fun w => max 0 (ptst (Am w) (Bm w) (t w) u (vs n))
        exact measurable_const.max (hm u (vs n))
    · constructor
      · rintro ⟨hu, hv⟩ o
        cases o with
        | none => exact max_eq_left (sub_nonpos.2 hu)
        | some n => exact max_eq_left (hv (vs n))
      · intro h
        refine ⟨sub_nonpos.1 (max_eq_left_iff.1 (h none)), ?_⟩
        have hc := (continuous_ptst (Am w) (Bm w) (t w)).comp
          ((continuous_const (y := u)).prodMk continuous_id)
        simp only [Function.comp_def, id] at hc
        have hcl : IsClosed {v : En d | ptst (Am w) (Bm w) (t w) u v ≤ 0} :=
          isClosed_le hc continuous_const
        have hsub : range vs ⊆ {v : En d | ptst (Am w) (Bm w) (t w) u v ≤ 0} := by
          rintro _ ⟨n, rfl⟩
          exact max_eq_left_iff.1 (h (some n))
        intro v
        exact hcl.closure_subset_iff.2 hsub (hvs v)
  have e : {w | ∃ u : ℝ, |u| ≤ r w ∧ ∀ v : En d, ‖mCLM (Am w + u • Bm w) v‖ ≤ t w * ‖v‖} =
      {w | ({u | |u| ≤ r w ∧ ∀ v : En d, ptst (Am w) (Bm w) (t w) u v ≤ 0} ∩ univ).Nonempty} := by
    ext w
    simp only [mem_ofPred_eq, ptst, sub_nonpos, Set.Nonempty, mem_inter_iff, mem_univ, and_true]
  rw [e]
  exact hZ.measurableSet_inter_nonempty_of_isClosed isClosed_univ

lemma mCLM_smul (t : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : mCLM (t • M) = t • mCLM M := by
  ext1 v
  show _ = t • mCLM M v
  rw [mCLM_apply, mCLM_apply, Matrix.smul_mulVec, WithLp.toLp_smul]

lemma mCLM_rankOne (Am : Matrix (Fin d) (Fin d) ℝ) (gv f : Fin d → ℝ) (u : ℝ) (v : En d) :
    mCLM (Am + u • -Matrix.vecMulVec gv f) v = mCLM Am v - dotCLM f v • (u • WithLp.toLp 2 gv) := by
  rw [mCLM_apply, mCLM_apply, dotCLM_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.neg_mulVec, Matrix.vecMulVec_mulVec, ← WithLp.toLp_smul, ← WithLp.toLp_smul,
    ← WithLp.toLp_sub]
  congr 1
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul,
    op_smul_eq_mul, dotProduct_comm f]
  ring

/-- **Measurability of the two tests (10.4)** in matrix form -/
theorem measurableSet_mixedTestsM {Lb : Type*} [MeasurableSpace Lb]
    {Hm Dm : Lb → Matrix (Fin d) (Fin d) ℝ} {f gv xv : Lb → Fin d → ℝ} {rj tj : Lb → ℝ}
    (hH : Measurable Hm) (hD : Measurable Dm) (hf : Measurable f) (hg : Measurable gv)
    (hx : Measurable xv) (hr : Measurable rj) (ht : Measurable tj) (τ Cu Cw : ℝ) :
    MeasurableSet {w | MixedForecast.MixedTests (mCLM (Hm w)) (mCLM (Dm w)) (dotCLM (f w))
      (WithLp.toLp 2 (xv w)) (WithLp.toLp 2 (gv w)) (rj w) (tj w) τ Cu Cw} := by
  have hvm : ∀ {a b : Lb → Fin d → ℝ}, Measurable a → Measurable b →
      Measurable fun w => Matrix.vecMulVec (a w) (b w) := fun ha hb =>
    Measurable.of_eval_matrix _ fun i j =>
      ((measurable_pi_apply i).comp ha).mul ((measurable_pi_apply j).comp hb)
  have hA1 := measurableSet_paramTest (Am := Hm) (Bm := fun w => -Matrix.vecMulVec (gv w) (f w))
    (r := fun w => Cu * rj w) (t := fun w => τ * rj w) hH (hvm hg hf).neg
    (measurable_const.mul hr) (measurable_const.mul hr)
  have hDx : Measurable fun w => Dm w *ᵥ xv w :=
    (continuous_fst.matrix_mulVec continuous_snd).measurable.comp (hD.prodMk hx)
  have hA3 := measurableSet_paramTest (Am := fun w => Dm w - Matrix.vecMulVec (Dm w *ᵥ xv w) (f w))
    (Bm := fun _ => 0) (r := fun _ => 0) (t := fun w => τ * tj w) (hD.sub (hvm hDx hf))
    measurable_const measurable_const (measurable_const.mul ht)
  have hA2 : MeasurableSet {w | ‖mCLM (Dm w) (WithLp.toLp 2 (xv w))‖ ≤ Cw * tj w} := by
    refine measurableSet_le ?_ (measurable_const.mul ht)
    have hc : Continuous fun y : Fin d → ℝ => ‖WithLp.toLp 2 y‖ :=
      (PiLp.continuous_toLp 2 _).norm
    exact hc.measurable.comp hDx
  have e : {w | MixedForecast.MixedTests (mCLM (Hm w)) (mCLM (Dm w)) (dotCLM (f w))
      (WithLp.toLp 2 (xv w)) (WithLp.toLp 2 (gv w)) (rj w) (tj w) τ Cu Cw} =
      {w | ∃ u : ℝ, |u| ≤ Cu * rj w ∧ ∀ v : En d,
        ‖mCLM (Hm w + u • -Matrix.vecMulVec (gv w) (f w)) v‖ ≤ τ * rj w * ‖v‖} ∩
      ({w | ‖mCLM (Dm w) (WithLp.toLp 2 (xv w))‖ ≤ Cw * tj w} ∩
      {w | ∃ u : ℝ, |u| ≤ 0 ∧ ∀ v : En d,
        ‖mCLM ((Dm w - Matrix.vecMulVec (Dm w *ᵥ xv w) (f w)) + u • (0 : Matrix (Fin d) (Fin d) ℝ))
          v‖ ≤ τ * tj w * ‖v‖}) := by
    ext w
    simp only [MixedForecast.MixedTests, mem_ofPred_eq, mem_inter_iff, mCLM_rankOne, smul_zero,
      add_zero]
    have e3 : ∀ v : En d, mCLM (Dm w - Matrix.vecMulVec (Dm w *ᵥ xv w) (f w)) v =
        mCLM (Dm w) v - dotCLM (f w) v • mCLM (Dm w) (WithLp.toLp 2 (xv w)) := by
      intro v
      have := mCLM_rankOne (Dm w) (Dm w *ᵥ xv w) (f w) 1 v
      rw [one_smul, one_smul, ← sub_eq_add_neg] at this
      rw [this]
      rfl
    simp only [e3]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, 0, le_of_eq (abs_zero), h3⟩
    · rintro ⟨h1, h2, -, -, h3⟩
      exact ⟨h1, h2, h3⟩
  rw [e]
  exact hA1.inter (hA2.inter hA3)

end LinAlg

end StageGraphObjs
end RationalBilliards

namespace RationalBilliards
namespace StageGraphObjs

open StageMixedV7 StageRelV6 LabelMeas

/-! ## The relative test objects (11.6) built from the plaque atlas -/

section RelObj

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageTestsV4
  StageGoodBlocks StageDiscV7 DiscreteAssembly

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)

lemma coneMatK_eq_zero {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∉ G.completeC) :
    coneMatK G P hd a = 0 := by
  ext r c
  simp [coneMatK, coneMat, coneV_eq_zero G P ha]

/-- the plaque frame has an invertible Gram matrix (complete components) or vanishes -/
lemma coneMatK_dich (a : ℕ × P.𝒜) :
    IsUnit ((coneMatK G P hd a).transpose * coneMatK G P hd a).det ∨ coneMatK G P hd a = 0 := by
  by_cases ha : P.cmp a.2 ∈ G.completeC
  · exact Or.inl (isUnit_gram_coneMatK G P hd ha)
  · exact Or.inr (coneMatK_eq_zero G P hd ha)

/-- the column space of the plaque frame is the plaque plane `D` -/
lemma colSp_coneMatK (a : ℕ × P.𝒜) :
    colSp (coneMatK G P hd a) = (planeOf G P hd a).map (toE K.d).toLinearMap := by
  ext v
  rw [mem_colSp, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨WithLp.ofLp v, (mem_planeOf_iff G P hd a _).2 ⟨c, hc⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨c, rfl⟩ := (mem_planeOf_iff G P hd a x).1 hx
    exact ⟨c, rfl⟩

/-- **the quotient map `V → V/D`** realized as the orthogonal projection onto `D^⊥` (D: "the
quotient norm"), in matrix form `1 - projM F` -/
noncomputable def relPm (a : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  1 - projM (coneMatK G P hd a)

/-- **the graph map `H/d` of the partner plane over the source plane**, `d = e^{-j}`: the graph
increment `gInc` (eq:h0, "write `D'` as the graph of `h₀` over `D`") read as a map on `V` through
the frame of `D` (`graphMat`), multiplied by `e^j` -/
noncomputable def relHm (j : ℕ) (a a' : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  Real.exp (j : ℝ) • graphMat (coneMatK G P hd a) (gIncK G P hd a a')

/-- **the covector `φ = Ω(·, y)|_D`** (extended by zero on `D^⊥`): `v ↦ (P_D v) ⬝ Ω y`, with `y` the
actual second row of the source plaque -/
noncomputable def relFv (a : ℕ × P.𝒜) : Fin K.d → ℝ :=
  (projM (coneMatK G P hd a)).transpose *ᵥ (omK G hd *ᵥ rowCast G hd (labRow G P a))

/-- the relative directions `K = ker π` in the Euclidean model -/
noncomputable def Kc : Submodule ℝ (En K.d) :=
  (G.V.K.map (rowCastL G hd).toLinearMap).map (toE K.d).toLinearMap

lemma finrank_Kc : Module.finrank ℝ (Kc G hd) = Module.finrank ℝ G.V.K := by
  rw [Kc, LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq]

/-- **`Q = K ⊖ S` at the source plane**, with `S = D ∩ K` the radical part of the plane
("`D = span(x, y, Ê_n, S)`", "`Q = K ⊖ S`", tex 4497) -/
noncomputable def relQnat (a : ℕ × P.𝒜) : Submodule ℝ (En K.d) :=
  (colSp (coneMatK G P hd a) ⊓ Kc G hd)ᗮ ⊓ Kc G hd

lemma relQnat_le (a : ℕ × P.𝒜) : relQnat G P hd a ≤ Kc G hd := inf_le_right

lemma exists_Q0 (s : ℕ) : ∃ v : Fin (Module.finrank ℝ G.V.K - s) → En K.d,
    LinearIndependent ℝ v ∧ ∀ j, v j ∈ Kc G hd :=
  (exists_linearIndependent_iff_le_finrank (Kc G hd) _).2 (by rw [finrank_Kc]; exact Nat.sub_le _ _)

/-- a fixed subspace of `K` of dimension `dim K - s` (used only off the labels where
`dim(D ∩ K) = s`) -/
noncomputable def Q0 (s : ℕ) : Submodule ℝ (En K.d) :=
  Submodule.span ℝ (Set.range (exists_Q0 G hd s).choose)

lemma finrank_Q0 (s : ℕ) : Module.finrank ℝ (Q0 G hd s) = Module.finrank ℝ G.V.K - s := by
  rw [Q0, finrank_span_eq_card (exists_Q0 G hd s).choose_spec.1, Fintype.card_fin]

lemma Q0_le (s : ℕ) : Q0 G hd s ≤ Kc G hd :=
  Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact (exists_Q0 G hd s).choose_spec.2 j)

open Classical in
/-- **the coefficient space of the relative graph forecast**: `Q = K ⊖ (D ∩ K)` at labels with
`dim Q = dim K - s` (the labels of the stage), a fixed subspace of `K` of that dimension
elsewhere -/
noncomputable def relQ (s : ℕ) (a : ℕ × P.𝒜) : Submodule ℝ (En K.d) :=
  if Module.finrank ℝ (relQnat G P hd a) = Module.finrank ℝ G.V.K - s then relQnat G P hd a
  else Q0 G hd s

lemma relQ_of_eq {s : ℕ} {a : ℕ × P.𝒜}
    (h : Module.finrank ℝ (relQnat G P hd a) = Module.finrank ℝ G.V.K - s) :
    relQ G P hd s a = relQnat G P hd a := by
  unfold relQ; simp only [h, ↓reduceIte]

lemma relQ_of_ne {s : ℕ} {a : ℕ × P.𝒜}
    (h : ¬ Module.finrank ℝ (relQnat G P hd a) = Module.finrank ℝ G.V.K - s) :
    relQ G P hd s a = Q0 G hd s := by
  unfold relQ; simp only [h, ↓reduceIte]

lemma finrank_relQ (s : ℕ) (a : ℕ × P.𝒜) :
    Module.finrank ℝ (relQ G P hd s a) = Module.finrank ℝ G.V.K - s := by
  by_cases h : Module.finrank ℝ (relQnat G P hd a) = Module.finrank ℝ G.V.K - s
  · rw [relQ_of_eq G P hd h]; exact h
  · rw [relQ_of_ne G P hd h]; exact finrank_Q0 G hd s

lemma relQ_le (s : ℕ) (a : ℕ × P.𝒜) : relQ G P hd s a ≤ Kc G hd := by
  by_cases h : Module.finrank ℝ (relQnat G P hd a) = Module.finrank ℝ G.V.K - s
  · rw [relQ_of_eq G P hd h]; exact relQnat_le G P hd a
  · rw [relQ_of_ne G P hd h]; exact Q0_le G hd s

lemma measurable_rowCast : Measurable (rowCast G hd) :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

lemma measurable_relPm : Measurable (relPm G P hd) :=
  (continuous_const.sub continuous_id).measurable.comp
    (measurable_projM.comp (measurable_coneMatK G P hd))

lemma measurable_gIncK : Measurable fun aa : (ℕ × P.𝒜) × (ℕ × P.𝒜) => gIncK G P hd aa.1 aa.2 :=
  Measurable.of_eval_matrix _ fun _ _ => (measurable_gInc G P).eval_matrix

lemma measurable_relHm (j : ℕ) :
    Measurable fun aa : (ℕ × P.𝒜) × (ℕ × P.𝒜) => relHm G P hd j aa.1 aa.2 := by
  have h := measurable_graphMat.comp (((measurable_coneMatK G P hd).comp measurable_fst).prodMk
    (measurable_gIncK G P hd))
  simp only [Function.comp_def] at h
  exact ((continuous_const (y := Real.exp (j : ℝ))).smul
    (continuous_id (X := Matrix (Fin K.d) (Fin K.d) ℝ))).measurable.comp h

lemma measurable_relFv : Measurable (relFv G P hd) := by
  have h1 : Measurable fun a : ℕ × P.𝒜 => (projM (coneMatK G P hd a)).transpose :=
    continuous_id.matrix_transpose.measurable.comp
      (measurable_projM.comp (measurable_coneMatK G P hd))
  have h2 : Measurable fun a : ℕ × P.𝒜 => omK G hd *ᵥ rowCast G hd (labRow G P a) :=
    (continuous_const.matrix_mulVec continuous_id).measurable.comp
      ((measurable_rowCast G hd).comp (measurable_labRow G P))
  have hc : Continuous fun x : Matrix (Fin K.d) (Fin K.d) ℝ × (Fin K.d → ℝ) => x.1 *ᵥ x.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  have h := hc.measurable.comp (h1.prodMk h2)
  simp only [Function.comp_def] at h
  exact h

/-- the radical part `D ∩ K` of the source plane is cut out by countably many test equations
measurable in the label (`ZeroRep`) -/
lemma zeroRep_radical : ZeroRep (Lb := ℕ × P.𝒜) (K := En K.d)
    fun a => ((colSp (coneMatK G P hd a) ⊓ Kc G hd : Submodule ℝ (En K.d)) : Set (En K.d)) := by
  refine ZeroRep.of_countable (ι := Bool)
    (fun b a v => Bool.rec ‖v - (Kc G hd).starProjection v‖ ‖mCLM (relPm G P hd a) v‖ b)
    (fun b a => ?_) (fun b v => ?_) (fun a v => ?_)
  · cases b
    · exact (continuous_id.sub (Kc G hd).starProjection.continuous).norm
    · exact (mCLM (relPm G P hd a)).continuous.norm
  · cases b
    · exact measurable_const
    · have hc : Continuous fun M : Matrix (Fin K.d) (Fin K.d) ℝ =>
          ‖WithLp.toLp 2 (M *ᵥ WithLp.ofLp v)‖ :=
        ((PiLp.continuous_toLp 2 _).comp (continuous_id.matrix_mulVec continuous_const)).norm
      have h := hc.measurable.comp (measurable_relPm G P hd)
      simp only [Function.comp_def] at h
      exact h
  · simp only [SetLike.mem_coe, Submodule.mem_inf]
    rw [mem_colSp_iff_perp (coneMatK_dich G P hd a)]
    constructor
    · rintro ⟨h1, h2⟩ b
      cases b
      · show ‖v - (Kc G hd).starProjection v‖ = 0
        rw [Submodule.starProjection_eq_self_iff.2 h2, sub_self, norm_zero]
      · show ‖mCLM (relPm G P hd a) v‖ = 0
        rw [relPm, h1, norm_zero]
    · intro h
      have h0 : ‖v - (Kc G hd).starProjection v‖ = 0 := h false
      have h1 : ‖mCLM (relPm G P hd a) v‖ = 0 := h true
      rw [norm_eq_zero, sub_eq_zero] at h0
      rw [norm_eq_zero] at h1
      refine ⟨h1, ?_⟩
      rw [h0]
      exact Submodule.coe_mem _

lemma finrank_relQnat (a : ℕ × P.𝒜) :
    Module.finrank ℝ (relQnat G P hd a) + Module.finrank ℝ (colSp (coneMatK G P hd a) ⊓ Kc G hd :
      Submodule ℝ (En K.d)) = Module.finrank ℝ G.V.K := by
  rw [← finrank_Kc G hd, ← Submodule.finrank_add_inf_finrank_orthogonal
    (inf_le_right : colSp (coneMatK G P hd a) ⊓ Kc G hd ≤ Kc G hd), add_comm]
  rfl

/-- the labels where `Q = K ⊖ (D ∩ K)` has the stage dimension form a measurable set -/
lemma measurableSet_relQnat (s : ℕ) :
    MeasurableSet {a : ℕ × P.𝒜 | Module.finrank ℝ (relQnat G P hd a) =
      Module.finrank ℝ G.V.K - s} := by
  have hm := (zeroRep_radical G P hd).measurable_finrank
  have e : {a : ℕ × P.𝒜 | Module.finrank ℝ (relQnat G P hd a) = Module.finrank ℝ G.V.K - s} =
      (fun a => Module.finrank ℝ (colSp (coneMatK G P hd a) ⊓ Kc G hd :
        Submodule ℝ (En K.d))) ⁻¹'
          {n | Module.finrank ℝ G.V.K - n = Module.finrank ℝ G.V.K - s} := by
    ext a
    simp only [mem_ofPred_eq, mem_preimage]
    have := finrank_relQnat G P hd a
    omega
  rw [e]
  exact hm (MeasurableSet.of_discrete)

variable {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
  {Bst : ℝ} (hρM : ρ (μ.support)ᶜ = 0)
  (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (R : ChartRestV2 P ρ W Bst)

/-- **The relative test objects (11.6) built from the stratum**: `D` the actual plaque plane, `π_D`
the orthogonal projection onto `D^⊥` (`hquot` proved),
`H/d = e^j · (graph increment of the partner plane over D)`, `φ = Ω(·, y)|_D` with the actual form
and the actual source row, `Q = K ⊖ (D ∩ K)` (fixed subspace of `K` off the labels with
`dim(D ∩ K) = s`), `yr` the actual plaque rows.  Remaining parameters (D): the width `c`, the mesh
constant `Cz` and the radical frame `Rf`. -/
noncomputable def relObj (s : ℕ) (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) :
    RelTestObj (chartsROfAtlas P ρ hρM hρC R) K.d K.m where
  Dsub _ w := (planeOf G P hd w.1.2).map (toE K.d).toLinearMap
  πD _ w := mCLM (relPm G P hd w.1.2)
  hquot _ w v := by
    show ‖mCLM (1 - projM (coneMatK G P hd w.1.2)) v‖ =
      infDist v ((planeOf G P hd w.1.2).map (toE K.d).toLinearMap : Set (En K.d))
    have e := colSp_coneMatK G P hd w.1.2
    rw [norm_perp_eq_infDist (coneMatK_dich G P hd w.1.2), e]
  Hd j w := mCLM (relHm G P hd j w.1.2 w.2)
  φ _ w := dotCLM (relFv G P hd w.1.2)
  Q _ w := relQ G P hd s w.1.2
  Qd := Module.finrank ℝ G.V.K - s
  hQd _ w := finrank_relQ G P hd s w.1.2
  c := c
  Cz := Cz
  yr a := rowCast G hd (labRow G P a)
  Rf := Rf

section RelMeas

variable (s : ℕ) (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ)

/-- the defined relative graph forecast in matrix form -/
lemma relObj_GOK_iff (h j : ℕ) (w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)) :
    (relObj G P hd hρM hρC R s Rf c Cz).GOK h j w ↔
      ∃ z ∈ relQ G P hd s w.1.2, ‖z‖ ≤ Cz * c ∧ ∀ v : En K.d,
        ‖mCLM (relPm G P hd w.1.2) (mCLM (relHm G P hd j w.1.2 w.2) v) -
          dotCLM (relFv G P hd w.1.2) v • mCLM (relPm G P hd w.1.2) z‖ ≤
            tauRel h * c * ‖v‖ := Iff.rfl

/-- **Measurability of the defined relative graph forecast**: on the labels with
`dim(K ⊖ (D ∩ K)) = dim K - s` the coefficient space can be enlarged to `K` (`exists_Qnat_iff`),
elsewhere it is a fixed subspace; both tests are measurable (`measurableSet_graphTestM`), and so is
the splitting set (`measurableSet_relQnat`). -/
theorem relObj_measurableSet_GOK (h j : ℕ) :
    MeasurableSet {w | (relObj G P hd hρM hρC R s Rf c Cz).GOK h j w} := by
  have ha : Measurable fun w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) => w.1.2 :=
    measurable_snd.comp measurable_fst
  have hPm : Measurable fun w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) => relPm G P hd w.1.2 :=
    (measurable_relPm G P hd).comp ha
  have hHm : Measurable fun w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) => relHm G P hd j w.1.2 w.2 := by
    have h1 := (measurable_relHm G P hd j).comp (ha.prodMk measurable_snd)
    simp only [Function.comp_def] at h1
    exact h1
  have hfv : Measurable fun w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) => relFv G P hd w.1.2 :=
    (measurable_relFv G P hd).comp ha
  have hT := fun X => measurableSet_graphTestM X hPm hHm hfv (tauRel h * c) (Cz * c)
  have hN : MeasurableSet {w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) |
      Module.finrank ℝ (relQnat G P hd w.1.2) = Module.finrank ℝ G.V.K - s} :=
    ha (measurableSet_relQnat G P hd s)
  have e : {w | (relObj G P hd hρM hρC R s Rf c Cz).GOK h j w} =
      ({w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) |
        Module.finrank ℝ (relQnat G P hd w.1.2) = Module.finrank ℝ G.V.K - s} ∩
        {w | ∃ z ∈ Kc G hd, ‖z‖ ≤ Cz * c ∧ ∀ v : En K.d,
          ‖mCLM (relPm G P hd w.1.2) (mCLM (relHm G P hd j w.1.2 w.2) v) -
            dotCLM (relFv G P hd w.1.2) v • mCLM (relPm G P hd w.1.2) z‖ ≤
              tauRel h * c * ‖v‖}) ∪
      ({w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) |
        Module.finrank ℝ (relQnat G P hd w.1.2) = Module.finrank ℝ G.V.K - s}ᶜ ∩
        {w | ∃ z ∈ Q0 G hd s, ‖z‖ ≤ Cz * c ∧ ∀ v : En K.d,
          ‖mCLM (relPm G P hd w.1.2) (mCLM (relHm G P hd j w.1.2 w.2) v) -
            dotCLM (relFv G P hd w.1.2) v • mCLM (relPm G P hd w.1.2) z‖ ≤
              tauRel h * c * ‖v‖}) := by
    ext w
    rw [mem_ofPred_eq]
    refine Iff.trans (relObj_GOK_iff G P hd hρM hρC R s Rf c Cz h j w) ?_
    by_cases hw : Module.finrank ℝ (relQnat G P hd w.1.2) = Module.finrank ℝ G.V.K - s
    · rw [relQ_of_eq G P hd hw]
      have hiff := exists_Qnat_iff (coneMatK_dich G P hd w.1.2) (Kc G hd) (Cz * c)
        (fun z => ∀ v : En K.d,
          ‖mCLM (relPm G P hd w.1.2) (mCLM (relHm G P hd j w.1.2 w.2) v) -
            dotCLM (relFv G P hd w.1.2) v • mCLM (relPm G P hd w.1.2) z‖ ≤ tauRel h * c * ‖v‖)
        (fun z z' hzz => by unfold relPm; rw [hzz])
      constructor
      · intro hz
        exact Or.inl ⟨hw, hiff.1 hz⟩
      · rintro (⟨-, hz⟩ | ⟨hn, -⟩)
        · exact hiff.2 hz
        · exact absurd hw hn
    · rw [relQ_of_ne G P hd hw]
      constructor
      · intro hz
        exact Or.inr ⟨hw, hz⟩
      · rintro (⟨hn, -⟩ | ⟨-, hz⟩)
        · exact absurd hn hw
        · exact hz
  rw [e]
  exact (hN.inter (hT (Kc G hd))).union (hN.compl.inter (hT (Q0 G hd s)))

/-- **Measurability of the defined relative row forecast** (for a measurable radical frame) -/
theorem relObj_measurableSet_ROK (hRf : Measurable Rf) (h : ℕ) :
    MeasurableSet {w | (relObj G P hd hρM hρC R s Rf c Cz).ROK h w} := by
  have hy : Measurable fun a : ℕ × P.𝒜 => rowCast G hd (labRow G P a) :=
    (measurable_rowCast G hd).comp (measurable_labRow G P)
  have hyv : Measurable fun w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) =>
      rowCast G hd (labRow G P w.2) - rowCast G hd (labRow G P w.1.2) :=
    (hy.comp measurable_snd).sub (hy.comp (measurable_snd.comp measurable_fst))
  exact measurableSet_rowTestM (hRf.comp (measurable_snd.comp measurable_fst)) hyv (tauRel h)

/-- **Measurability of the defined relative tests** -/
theorem relObj_measurableSet_OK (hRf : Measurable Rf) (h j : ℕ) :
    MeasurableSet {w | (relObj G P hd hρM hρC R s Rf c Cz).OK h j w} :=
  (relObj_measurableSet_GOK G P hd hρM hρC R s Rf c Cz h j).inter
    (relObj_measurableSet_ROK G P hd hρM hρC R s Rf c Cz hRf h)

/-- the graph increment is orthogonal to the source plane (transversality, `gInc_graph`) -/
lemma coneMatK_transpose_gIncK {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (htr : IsUnit ((labFrame G P a).transpose * labFrame G P a').det) (c : Fin (p + 1) → ℝ) :
    (coneMatK G P hd a).transpose *ᵥ (gIncK G P hd a a' *ᵥ c) = 0 := by
  have h0 := (gInc_graph G P a a' htr c).2
  rw [gIncK_mulVec]
  ext i
  have hi := congrFun h0 i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hi ⊢
  rw [← hi]
  simp only [coneMatK, Matrix.submatrix_apply, id, coneMat_eq_labFrame7 G P ha, rowCast_eq_comp,
    Function.comp_apply]
  exact Equiv.sum_comp (finCongr hd) (fun r => labFrame G P a r i *
    ∑ x, gInc G P a a' r x * c x)

/-- **The defined relative graph forecast at a successful partner gives the rank-one form of the
actual increment** (hypothesis `htest` of `NearTestsG.toNearPinned`): with `ρ_s = c d`,
`d = e^{-j}`, the tolerance `τ = e^{-12h}` and the actual increment `gIncK`, frame `coneMatK`,
form `omK` and source row. -/
theorem relObj_rankOne (s : ℕ) (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ)
    {h j : ℕ} {w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)} (hc : P.cmp w.1.2.2 ∈ G.completeC)
    (htr : IsUnit ((labFrame G P w.1.2).transpose * labFrame G P w.2).det)
    (hok : (relObj G P hd hρM hρC R s Rf c Cz).GOK h j w) :
    ∃ v : Fin K.d → ℝ, ∀ cc, eucl (gIncK G P hd w.1.2 w.2 *ᵥ cc -
      ((coneMatK G P hd w.1.2 *ᵥ cc) ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P w.1.2)) • v) ≤
      tauRel h * (c * Real.exp (-(j : ℝ))) * eucl (coneMatK G P hd w.1.2 *ᵥ cc) := by
  obtain ⟨z, -, -, hz⟩ := (relObj_GOK_iff G P hd hρM hρC R s Rf c Cz h j w).1 hok
  refine ⟨(Real.exp (j : ℝ))⁻¹ • WithLp.ofLp (mCLM (1 - projM (coneMatK G P hd w.1.2)) z),
    fun cc => ?_⟩
  have := rankOne_of_graphTest (isUnit_gram_coneMatK G P hd hc)
    (coneMatK_transpose_gIncK G P hd hc htr) (omK G hd *ᵥ rowCast G hd (labRow G P w.1.2))
    (Real.exp_pos (j : ℝ)) (tauRel h * c) z hz cc
  rw [← Real.exp_neg] at this
  calc _ ≤ tauRel h * c * Real.exp (-(j : ℝ)) * eucl (coneMatK G P hd w.1.2 *ᵥ cc) := by
        rw [Real.exp_neg]; rw [Real.exp_neg] at this; exact this
    _ = _ := by ring

end RelMeas

/-! ## The mixed test objects (10.4) built from the plaque atlas -/

section MixObj

open StageMixedV6 (MixTestObj MixPar dj dj_pos)

variable {q' : ℕ} (mv ph : ℕ × P.𝒜 → Fin K.d → ℝ) (Zq : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin q') ℝ)

/-- **the frame of the enlarged plane** `D̃ = span(D, v̂ + z₀)` (tex 4120): the plaque frame with
the mixed vector `mv` (a representative of `α p̂ + z₀` at the source label) adjoined -/
noncomputable def mixFt (a : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin (p + 1 + 1)) ℝ :=
  snocCol (coneMatK G P hd a) (mv a)

/-- **the graph increment of the partner enlarged plane over the source enlarged plane**
(eq:h0mixed, `h₀ = H + Δ`), in the frame of `D̃` -/
noncomputable def mixGt (a a' : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin (p + 1 + 1)) ℝ :=
  mixFt G P hd mv a' * ((mixFt G P hd mv a).transpose * mixFt G P hd mv a')⁻¹ *
    ((mixFt G P hd mv a).transpose * mixFt G P hd mv a) - mixFt G P hd mv a

/-- **the bracket `[·]_{D̄}`**: projection to `V̄/D̄ = V/(Q' + D̃)`, realized as the orthogonal
projection onto `(D̃ + Q')^⊥` (`Zq` a frame of `Q' = Q ⊖ ℝz₀`) -/
noncomputable def mixBar (a : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  1 - projM (Matrix.fromCols (mixFt G P hd mv a) (Zq a))

/-- the part `H` of the graph (into the absolute complement, i.e. orthogonal to `Q'`) -/
noncomputable def mixHm (a a' : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  graphMat (mixFt G P hd mv a) ((1 - projM (Zq a)) * mixGt G P hd mv a a')

/-- the part `Δ` of the graph (into `Q'`) -/
noncomputable def mixDm (a a' : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  graphMat (mixFt G P hd mv a) (projM (Zq a) * mixGt G P hd mv a a')

/-- the covector `φ = Ω(·, y)` on `D̃` (extended by zero on `D̃^⊥`) -/
noncomputable def mixFv (a : ℕ × P.𝒜) : Fin K.d → ℝ :=
  (projM (mixFt G P hd mv a)).transpose *ᵥ (omK G hd *ᵥ rowCast G hd (labRow G P a))

variable {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ}
  {Bst : ℝ} (hρM : ρ (μ.support)ᶜ = 0)
  (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (R : ChartRestV2 P ρ W Bst)

/-- **The mixed test objects of Section 10.4 built from the stratum**: with `d = e^{-j}`,
`L₀ = [H]_{D̄}/(dα)`, `Δ₀ = Δ/d` (`H, Δ` the parts of the actual graph increment of the partner
enlarged plane over the source enlarged plane), `φ = Ω(·, y)` with the actual form and source row,
`x` the plaque row at section coordinate `0` (`Ω(x, y) = 1`), `g = [p̂]_{D̄}`, the actual rows.
Label-level (G/D) data: the mixed vector `mv` (`α p̂ + z₀`), `p̂` (`ph`), the coefficient `α`, the
frame `Zq` of `Q'`, the frame `SZ` of `S + ℝz₀` ("Include in the data the original `η`, `S`, `z₀`,
… the chosen `p, p̂`", tex 4281–4285). -/
noncomputable def mixObj (αf : ℕ → ℕ × P.𝒜 → ℝ) {sz : ℕ}
    (SZ : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin sz) ℝ) :
    MixTestObj (chartsROfAtlas P ρ hρM hρC R) K.d where
  n := K.d
  r := K.d
  L₀ j w := mCLM ((dj j * αf j w.1.2)⁻¹ •
    (mixBar G P hd mv Zq w.1.2 * mixHm G P hd mv Zq w.1.2 w.2))
  Δ₀ j w := mCLM ((dj j)⁻¹ • mixDm G P hd mv Zq w.1.2 w.2)
  φ _ w := dotCLM (mixFv G P hd mv w.1.2)
  x _ w := WithLp.toLp 2 (coneMatK G P hd w.1.2 *ᵥ Fin.cons 1 0)
  g _ w := WithLp.toLp 2 (mixBar G P hd mv Zq w.1.2 *ᵥ ph w.1.2)
  α := αf
  yr a := rowCast G hd (labRow G P a)
  sz := sz
  SZ := SZ

variable (αf : ℕ → ℕ × P.𝒜 → ℝ) {sz : ℕ} (SZ : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin sz) ℝ)

end MixObj

end RelObj

end StageGraphObjs
end RationalBilliards

namespace RationalBilliards
namespace StageGraphObjs

open StageMixedV7 StageRelV6 LabelMeas

/-! ## Lemma 9.6 through the defined relative forecast (`NearPinned.h96` derived) -/

section RelNear

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageLossV4
  StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageMixedV6 StageGoodBlocks StageDiscV7 StratumRel
  RelForecastTests RelDirections

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the relative test objects on a stage** (`relObj` for the stage measure) -/
noncomputable abbrev relObjS (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (s : ℕ)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) :
    RelTestObj (stageCR P ν hνM hνC lab S R) K.d K.m :=
  relObj I.G P hd (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) R s Rf c Cz

/-- the measurability of the defined relative tests on a stage (`relObj_measurableSet_OK`) -/
theorem relObjS_hOK (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (s : ℕ)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) (hRf : Measurable Rf) (h : ℕ) :
    ∀ j, MeasurableSet {w | (relObjS I P ν hνM hνC lab S R hd s Rf c Cz).OK h j w} :=
  fun j => relObj_measurableSet_OK I.G P hd (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) R s
    Rf c Cz hRf h j

end RelNear

end StageGraphObjs
end RationalBilliards
