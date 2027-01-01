/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.PatchTestsMixedRelative
import RationalBilliards.Sec10_Mixed.LemmasAtPair
import RationalBilliards.Sec10_Mixed.GraphSplit

/-!
# The test objects of the mixed case

The objects of a pair of labels defined from the plaque atlas and the mixed vector (tex 4153–4185):
the two planes, the graph of the increment and its parts `H`, `Δ` (`geoOf`), their relations with
the tests of Section 10.4 (`mixGeo_facts`), and the tests of the patches of a mixed stage
(`okMixP`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace Sat9Mix

section Lin

open StageMixedV7 StageGraphObjs StageMixedV6 StageMixedV8 LabelMeas StageDiscV7 MixedCase

variable {d : ℕ}

/-- the form of a matrix: `Ω(u, v) = u ⬝ J v` -/
noncomputable def omCLM (J : Matrix (Fin d) (Fin d) ℝ) : En d →L[ℝ] En d →L[ℝ] ℝ :=
  ((innerSL ℝ : En d →L[ℝ] En d →L[ℝ] ℝ).comp (mCLM J)).flip

lemma omCLM_apply (J : Matrix (Fin d) (Fin d) ℝ) (u v : En d) :
    omCLM J u v = WithLp.ofLp u ⬝ᵥ J *ᵥ WithLp.ofLp v := by
  change inner ℝ (mCLM J v) u = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [mCLM_apply]

lemma projM_ne_unit {k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ}
    (h : ¬ IsUnit (F.transpose * F).det) : projM F = 0 := by
  rw [projM, Matrix.nonsing_inv_apply_not_isUnit _ h]
  simp

lemma inj_of_gram_unit {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix (Fin d) ι ℝ}
    (h : IsUnit (M.transpose * M).det) : Function.Injective M.mulVec := by
  intro a b hab
  have h1 := congrArg (fun v => (M.transpose * M)⁻¹ *ᵥ (M.transpose *ᵥ v)) hab
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h] using h1

/-! ### The objects of a pair from matrices -/

section GeoOf

variable {k k₀ na nq : ℕ}

/-- the bracket `[·]_{D̄}` of `D̃ = colS F`, `Q' = colS Z`: `1 - Π` with `Π` the orthogonal
projection onto `D̃ + Q'` (`StageGraphObjs.mixBar`) -/
noncomputable def barM (F : Matrix (Fin d) (Fin k) ℝ) (Z : Matrix (Fin d) (Fin nq) ℝ) :
    Matrix (Fin d) (Fin d) ℝ := 1 - projM (Matrix.fromCols F Z)

/-- the event that `𝒩_a ⊕ Q'` is a complement of both planes, with independent frames (tex
4164–4167) -/
def trM (F F' : Matrix (Fin d) (Fin k) ℝ) (N : Matrix (Fin d) (Fin na) ℝ)
    (Z : Matrix (Fin d) (Fin nq) ℝ) : Prop :=
  Function.Injective (Matrix.fromCols N Z).mulVec ∧ Function.Injective F'.mulVec ∧
    IsCompl (colS F) (colS (Matrix.fromCols N Z)) ∧ IsCompl (colS F') (colS (Matrix.fromCols N Z))

/-- **The objects of a pair of planes given by frames**: `J` the matrix of the form, `D0` a frame of
`D`, `F, F'` frames of `D̃, D̃'`, `N, Z` frames of `𝒩_a, Q'`, `da = dα` -/
noncomputable def geoOf (J : Matrix (Fin d) (Fin d) ℝ) (D0 : Matrix (Fin d) (Fin k₀) ℝ)
    (F F' : Matrix (Fin d) (Fin k) ℝ) (N : Matrix (Fin d) (Fin na) ℝ)
    (Z : Matrix (Fin d) (Fin nq) ℝ) (y pv z₀ : Fin d → ℝ) (da : ℝ) : PairGeo d d where
  Ω := omCLM J
  y := WithLp.toLp 2 y
  pv := WithLp.toLp 2 pv
  z₀ := WithLp.toLp 2 z₀
  H₀ := mCLM (da⁻¹ • graphMat F (gH F F' N Z))
  Br := mCLM (barM F Z)
  D₀ := colS D0
  Dp := colS F
  Qp := colS Z
  Npl := colS (Matrix.fromCols N Z)
  Tr := trM F F' N Z

variable {J : Matrix (Fin d) (Fin d) ℝ} {D0 : Matrix (Fin d) (Fin k₀) ℝ}
  {F F' : Matrix (Fin d) (Fin k) ℝ} {N : Matrix (Fin d) (Fin na) ℝ}
  {Z : Matrix (Fin d) (Fin nq) ℝ} {y pv z₀ : Fin d → ℝ}

/-- `φ(x) = 1` makes the frame of `D̃` independent -/
lemma gram_of_phi {x : En d}
    (h : dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) x = 1) : IsUnit (F.transpose * F).det := by
  by_contra hn
  rw [projM_ne_unit hn, dotCLM_apply] at h
  simp at h

/-- **`H₀` takes values in the absolute complement `𝒩_a` on `D̃`** -/
theorem geoOf_H_mem {da : ℝ} (hF : IsUnit (F.transpose * F).det) (htr : trM F F' N Z) {v : En d}
    (hv : v ∈ colS F) : (geoOf J D0 F F' N Z y pv z₀ da).H₀ v ∈ colS N := by
  obtain ⟨c, rfl⟩ := mem_colS.1 hv
  obtain ⟨h1, h2, h3, h4⟩ := htr
  have h5 := gH_mem h1 h2 h3.sup_eq_top h4.disjoint c
  change mCLM (_ • _) _ ∈ _
  rw [mCLM_apply, Matrix.smul_mulVec, WithLp.ofLp_toLp, graphMat_mulVec _ hF, WithLp.toLp_smul]
  exact Submodule.smul_mem _ _ h5

/-- **The relations between the objects of a pair and its test objects** (`GeoFacts`), proved -/
theorem geoOf_facts (hJ : ∀ v : Fin d → ℝ, v ⬝ᵥ J *ᵥ v = 0) (hD : colS D0 ≤ colS F) (x : En d)
    (dd α : ℝ) :
    GeoFacts (geoOf J D0 F F' N Z y pv z₀ (dd * α))
      (mCLM ((dd * α)⁻¹ • (barM F Z * graphMat F (gH F F' N Z))))
      (mCLM (dd⁻¹ • graphMat F (gD F F' N Z)))
      (dotCLM ((projM F).transpose *ᵥ (J *ᵥ y))) x (WithLp.toLp 2 (barM F Z *ᵥ pv)) dd α where
  hΩ := fun v => by
    change omCLM J v v = 0
    rw [omCLM_apply]; exact hJ _
  hL₀ := fun v => by
    change mCLM _ v = mCLM (barM F Z) (mCLM _ v)
    rw [mCLM_apply, mCLM_apply, mCLM_apply, Matrix.smul_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, WithLp.ofLp_toLp, Matrix.mulVec_smul]
  hg := rfl
  hvan := fun v hv => by
    have hFv := transpose_mulVec_eq_zero_of_orth F v hv
    exact ⟨mCLM_smul_mul_graphMat_eq_zero _ _ hFv, mCLM_smul_graphMat_eq_zero _ hFv,
      dotCLM_projM_eq_zero _ hFv⟩
  hφ := fun h v hv => by
    obtain ⟨c, rfl⟩ := mem_colS.1 hv
    have hF := gram_of_phi h
    change _ = omCLM J _ _
    rw [dotCLM_apply, omCLM_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      WithLp.ofLp_toLp, projM_frame hF]
    rfl
  hBr := fun h htr v hv => by
    have hF := gram_of_phi h
    obtain ⟨h1, h2, h3, h4⟩ := htr
    have hdj : Disjoint (colS F) (colS Z) := h3.disjoint.mono_right (by
      rw [colS_fromCols]; exact le_sup_right)
    have hu := gram_unit (inj_fromCols (inj_of_gram_unit hF) (inj_right h1) hdj)
    have hv' : v ∈ colS (Matrix.fromCols F Z) := by rw [colS_fromCols]; exact hv
    obtain ⟨c, rfl⟩ := mem_colS.1 hv'
    change mCLM (barM F Z) _ = 0
    rw [mCLM_apply, barM, Matrix.sub_mulVec, Matrix.one_mulVec, WithLp.ofLp_toLp,
      projM_frame hu, sub_self]
    rfl
  hΔQ := fun u => by
    change _ ∈ colS Z
    rw [mCLM_apply, Matrix.smul_mulVec, WithLp.toLp_smul, graphMat, ← Matrix.mulVec_mulVec]
    exact Submodule.smul_mem _ _ (gD_mem F F' N Z _)
  hcompl := fun _ htr => htr.2.2.1
  hgr := fun h htr hd0 hα u hu => by
    have hF := gram_of_phi h
    obtain ⟨h1, h2, h3, h4⟩ := htr
    obtain ⟨c, rfl⟩ := mem_colS.1 hu
    have h5 := gInc_mem h1 h2 h3.sup_eq_top h4.disjoint c
    have hne : dd * α ≠ 0 := mul_ne_zero hd0.ne' hα
    have e1 : graphMap (geoOf J D0 F F' N Z y pv z₀ (dd * α)).H₀
        (mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) α dd =
        mCLM (graphMat F (gH F F' N Z)) + mCLM (graphMat F (gD F F' N Z)) := by
      rw [graphMap]
      change (dd * α) • mCLM ((dd * α)⁻¹ • _) + dd • mCLM (dd⁻¹ • _) = _
      rw [mCLM_smul, mCLM_smul, smul_smul, smul_smul, mul_inv_cancel₀ hne,
        mul_inv_cancel₀ hd0.ne', one_smul, one_smul]
    rw [e1]
    change mCLM _ _ + mCLM _ _ ∈ _
    rw [mCLM_apply, mCLM_apply, WithLp.ofLp_toLp, graphMat_mulVec _ hF, graphMat_mulVec _ hF,
      ← WithLp.toLp_add, ← Matrix.add_mulVec, gH_add_gD]
    exact h5
  hD₀ := hD
  hQN := by
    change colS Z ≤ colS (Matrix.fromCols N Z)
    rw [colS_fromCols]; exact le_sup_right

end GeoOf

/-! ### Measurability of the parts of the graph -/

section MeasM

variable {Lb : Type*} [MeasurableSpace Lb]

lemma mmul {a b c : Type*} [Fintype b] {M : Lb → Matrix a b ℝ} {N : Lb → Matrix b c ℝ}
    [Countable a] [Countable b] [Countable c]
    (hM : Measurable M) (hN : Measurable N) : Measurable fun t => M t * N t :=
  Measurable.of_eval_matrix _ fun i k => by
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun l _ => hM.eval_matrix.mul hN.eval_matrix

lemma mtr {a b : Type*} [Countable a] [Countable b] {M : Lb → Matrix a b ℝ} (hM : Measurable M) :
    Measurable fun t => (M t).transpose :=
  Measurable.of_eval_matrix _ fun _ _ => hM.eval_matrix

lemma msub {a b : Type*} [Countable a] [Countable b] {M N : Lb → Matrix a b ℝ}
    (hM : Measurable M) (hN : Measurable N) : Measurable fun t => M t - N t :=
  Measurable.of_eval_matrix _ fun _ _ => hM.eval_matrix.sub hN.eval_matrix

lemma mfc {a b : Type*} [Countable a] [Countable b] {M : Lb → Matrix (Fin d) a ℝ}
    {N : Lb → Matrix (Fin d) b ℝ} (hM : Measurable M) (hN : Measurable N) :
    Measurable fun t => Matrix.fromCols (M t) (N t) :=
  Measurable.of_eval_matrix _ fun r k => by
    cases k with
    | inl i => exact hM.eval_matrix (i := r) (j := i)
    | inr i => exact hN.eval_matrix (i := r) (j := i)

variable {k na nq : ℕ} {F F' : Lb → Matrix (Fin d) (Fin k) ℝ} {N : Lb → Matrix (Fin d) (Fin na) ℝ}
  {Z : Lb → Matrix (Fin d) (Fin nq) ℝ}

lemma measurable_gInc (hF : Measurable F) (hF' : Measurable F') (hN : Measurable N)
    (hZ : Measurable Z) : Measurable fun t => gInc (F t) (F' t) (Matrix.fromCols (N t) (Z t)) := by
  have hA : Measurable fun t => annM (F t) (Matrix.fromCols (N t) (Z t)) :=
    mmul (mtr hF) (msub measurable_const (measurable_projM.comp (mfc hN hZ)))
  exact msub (mmul (mmul hF' (measurable_inv_gen.comp (mmul hA hF'))) (mmul hA hF)) hF

lemma measurable_qPart (hN : Measurable N) (hZ : Measurable Z) :
    Measurable fun t => qPart (N t) (Z t) := by
  have hA : Measurable fun t => annM (Z t) (N t) :=
    mmul (mtr hZ) (msub measurable_const (measurable_projM.comp hN))
  exact mmul hZ (mmul (measurable_inv_gen.comp (mmul hA hZ)) hA)

lemma measurable_gH (hF : Measurable F) (hF' : Measurable F') (hN : Measurable N)
    (hZ : Measurable Z) : Measurable fun t => gH (F t) (F' t) (N t) (Z t) :=
  mmul (msub measurable_const (measurable_qPart hN hZ)) (measurable_gInc hF hF' hN hZ)

lemma measurable_gD (hF : Measurable F) (hF' : Measurable F') (hN : Measurable N)
    (hZ : Measurable Z) : Measurable fun t => gD (F t) (F' t) (N t) (Z t) :=
  mmul (measurable_qPart hN hZ) (measurable_gInc hF hF' hN hZ)

/-- `(da)(da)⁻¹ M`: the matrix returned to the scale of the graph -/
noncomputable def rescM (da : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  da • (da⁻¹ • M)

lemma measurable_rescM {da : Lb → ℝ} {M : Lb → Matrix (Fin d) (Fin d) ℝ} (ha : Measurable da)
    (hM : Measurable M) : Measurable fun w => rescM (da w) (M w) :=
  Measurable.of_eval_matrix _ fun _ _ => ha.mul (ha.inv.mul hM.eval_matrix)

lemma measurable_graphH (hF : Measurable F) (hF' : Measurable F') (hN : Measurable N)
    (hZ : Measurable Z) : Measurable fun w => graphMat (F w) (gH (F w) (F' w) (N w) (Z w)) := by
  have hG := measurable_gH hF hF' hN hZ
  have h := measurable_graphMat.comp (hF.prodMk hG)
  simp only [Function.comp_def] at h
  exact h

lemma measurable_graphD (hF : Measurable F) (hF' : Measurable F') (hN : Measurable N)
    (hZ : Measurable Z) : Measurable fun w => graphMat (F w) (gD (F w) (F' w) (N w) (Z w)) := by
  have hG := measurable_gD hF hF' hN hZ
  have h := measurable_graphMat.comp (hF.prodMk hG)
  simp only [Function.comp_def] at h
  exact h

end MeasM

end Lin

section Obj

open StageChartsV2 StageForecastV3
open StageMixedV7 StageMixedV8 StageGraphObjs LabelMeas
open MixedForecast MixedCase StratumMixed MixedAssembly StageMixedV6
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageGoodBlocks StageDiscV7
open StageMixRelV9 DiscreteBuilder
open DiscreteLoss PatchCharts DiscreteBuilder21 MixRel22

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Labels
variable (I : StratumInputs 𝔐 μ) {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas I.G Wf p) {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {q' na : ℕ}
  (mv : ℕ × P.𝒜 → Fin K.d → ℝ) (Zq : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin q') ℝ)
  (Nf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin na) ℝ)

/-- the part `H` of the graph along `𝒩_a ⊕ Q'` (tex 4169–4185), a matrix on `V` -/
noncomputable def mixHmP (a a' : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  graphMat (mixFt I.G P hd mv a) (gH (mixFt I.G P hd mv a) (mixFt I.G P hd mv a') (Nf a) (Zq a))

/-- the part `Δ` of the graph along `𝒩_a ⊕ Q'` -/
noncomputable def mixDmP (a a' : ℕ × P.𝒜) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  graphMat (mixFt I.G P hd mv a) (gD (mixFt I.G P hd mv a) (mixFt I.G P hd mv a') (Nf a) (Zq a))

/-- the pairs of labels that pass the graph tests (10.4), written with the graph along `𝒩_a ⊕ Q'` -/
def testSetP (ph : ℕ × P.𝒜 → Fin K.d → ℝ) (αj : ℕ × P.𝒜 → ℝ) (T : MixPar) (j : ℕ) :
    Set ((ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)) :=
  {w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) | MixedForecast.MixedTests
        (mCLM (rescM (dj j * αj w.1.2)
          (mixBar I.G P hd mv Zq w.1.2 * mixHmP I P hd mv Zq Nf w.1.2 w.2)))
        (mCLM (rescM (dj j) (mixDmP I P hd mv Zq Nf w.1.2 w.2)))
        (dotCLM (mixFv I.G P hd mv w.1.2))
        (WithLp.toLp 2 (coneMatK I.G P hd w.1.2 *ᵥ Fin.cons 1 0))
        (WithLp.toLp 2 (mixBar I.G P hd mv Zq w.1.2 *ᵥ ph w.1.2))
        (T.c * dj j * |αj w.1.2|) (T.cr * dj j) T.τ T.Cu T.Cw}

/-- measurability of the graph tests as sets of pairs of labels, for measurable label data -/
theorem measurableSet_testsP (ph : ℕ × P.𝒜 → Fin K.d → ℝ) (αj : ℕ × P.𝒜 → ℝ) (hmv : Measurable mv)
    (hZq : Measurable Zq) (hNf : Measurable Nf) (hph : Measurable ph) (hα : Measurable αj)
    (T : MixPar) (j : ℕ) :
    MeasurableSet (testSetP I P hd mv Zq Nf ph αj T j) := by
  have ha : Measurable fun w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) => w.1.2 :=
    measurable_snd.comp measurable_fst
  have hF : Measurable (mixFt I.G P hd mv) := by
    refine Measurable.of_eval_matrix _ fun r k => ?_
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp only [mixFt, StageMixedV7.snocCol, Matrix.of_apply, Fin.snoc_last]
      exact (measurable_pi_apply r).comp hmv
    · simp only [mixFt, StageMixedV7.snocCol, Matrix.of_apply, Fin.snoc_castSucc]
      exact (measurable_coneMatK I.G P hd).eval_matrix
  have hbar : Measurable (mixBar I.G P hd mv Zq) :=
    msub measurable_const (measurable_projM.comp (mfc hF hZq))
  have hFv : Measurable (mixFv I.G P hd mv) := by
    have h1 : Measurable fun a : ℕ × P.𝒜 => (projM (mixFt I.G P hd mv a)).transpose :=
      mtr (measurable_projM.comp hF)
    have h2 : Measurable fun a : ℕ × P.𝒜 => omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a) :=
      (continuous_const.matrix_mulVec continuous_id).measurable.comp
        ((measurable_rowCast I.G hd).comp (measurable_labRow I.G P))
    have h := (continuous_fst.matrix_mulVec continuous_snd).measurable.comp (h1.prodMk h2)
    simp only [Function.comp_def] at h
    exact h
  have hx : Measurable fun a : ℕ × P.𝒜 => coneMatK I.G P hd a *ᵥ Fin.cons 1 0 :=
    (continuous_id.matrix_mulVec continuous_const).measurable.comp (measurable_coneMatK I.G P hd)
  have hgv : Measurable fun a : ℕ × P.𝒜 => mixBar I.G P hd mv Zq a *ᵥ ph a :=
    (continuous_fst.matrix_mulVec continuous_snd).measurable.comp (hbar.prodMk hph)
  have hrj : Measurable fun w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) => T.c * dj j * |αj w.1.2| :=
    measurable_const.mul (continuous_abs.measurable.comp (hα.comp ha))
  have hH : Measurable fun w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) =>
      rescM (dj j * αj w.1.2) (mixBar I.G P hd mv Zq w.1.2 * mixHmP I P hd mv Zq Nf w.1.2 w.2) :=
    measurable_rescM (measurable_const.mul (hα.comp ha)) (mmul (hbar.comp ha)
      (measurable_graphH (hF.comp ha) (hF.comp measurable_snd) (hNf.comp ha) (hZq.comp ha)))
  have hD : Measurable fun w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) =>
      rescM (dj j) (mixDmP I P hd mv Zq Nf w.1.2 w.2) :=
    measurable_rescM measurable_const
      (measurable_graphD (hF.comp ha) (hF.comp measurable_snd) (hNf.comp ha) (hZq.comp ha))
  exact measurableSet_mixedTestsM hH hD (hFv.comp ha) (hgv.comp ha) (hx.comp ha) hrj
    measurable_const T.τ T.Cu T.Cw

/-- `D ≤ D̃` -/
lemma coneMat_le_mixFt (a : ℕ × P.𝒜) :
    colS (coneMatK I.G P hd a) ≤ colS (mixFt I.G P hd mv a) := by
  intro v hv
  obtain ⟨c, rfl⟩ := mem_colS.1 hv
  refine mem_colS.2 ⟨Fin.snoc (α := fun _ => ℝ) c 0, ?_⟩
  rw [mixFt, StageMixedV7.snocCol_mulVec]
  simp

end Labels

variable (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {Wd : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (R : ChartRestV2 P (stageMeas ν lab S) Wd Bst) {K : DiscreteConstants}
    (hd : K.d = I.G.V.dV) {q' na : ℕ} (mv : ℕ × P.𝒜 → Fin K.d → ℝ)
    (Zq : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin q') ℝ)
    (Nf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin na) ℝ)
    (ph : ℕ × P.𝒜 → Fin K.d → ℝ) (αf : ℕ → ℕ × P.𝒜 → ℝ) {sz : ℕ}
    (SZ : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin sz) ℝ)

/-- **The mixed test objects of a stage with the graph of the paper** (tex 4157–4185, 4305–4327):
`H` and `Δ` are the parts in `𝒩_a` and `Q'` of the graph along `𝒩_a ⊕ Q'`. -/
noncomputable abbrev mixObjP : MixTestObj (stageCR P ν hνM hνC lab S R) K.d :=
  { mixObj I.G P hd mv ph Zq (stageMeas_ac ν hνM) (ae_stageMeas_of_ae ν hνC) R αf SZ with
    L₀ := fun j w => mCLM ((dj j * αf j w.1.2)⁻¹ •
      (mixBar I.G P hd mv Zq w.1.2 *
        mixHmP I P hd mv Zq Nf w.1.2 w.2))
    Δ₀ := fun j w => mCLM ((dj j)⁻¹ •
      mixDmP I P hd mv Zq Nf w.1.2 w.2) }

/-- **The objects of a pair of labels of a stage** (`PairGeo`); `z0f` the vector `z₀` of a label
(tex 4111) -/
noncomputable def mixGeo (z0f : ℕ × P.𝒜 → Fin K.d → ℝ) (j : ℕ)
    (w : (ℤ × (stageCR P ν hνM hνC lab S R).𝒜) × (stageCR P ν hνM hνC lab S R).𝒜) :
    PairGeo K.d K.d :=
  geoOf (omK I.G hd) (coneMatK I.G P hd w.1.2) (mixFt I.G P hd mv w.1.2)
    (mixFt I.G P hd mv w.2) (Nf w.1.2) (Zq w.1.2)
    (rowCast I.G hd (labRow I.G P w.1.2)) (ph w.1.2) (z0f w.1.2) (dj j * αf j w.1.2)

variable (z0f : ℕ × P.𝒜 → Fin K.d → ℝ)

/-- **The relations between the objects of a pair and the test objects of the stage** (`GeoFacts`),
proved -/
theorem mixGeo_facts (j : ℕ) (w : (ℤ × (stageCR P ν hνM hνC lab S R).𝒜) ×
      (stageCR P ν hνM hνC lab S R).𝒜) :
    GeoFacts (mixGeo I P ν hνM hνC lab S R hd mv Zq Nf ph αf z0f j w)
      ((mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).L₀ j w)
      ((mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).Δ₀ j w)
      ((mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).φ j w)
      ((mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).x j w)
      ((mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).g j w) (dj j) (αf j w.1.2) :=
  geoOf_facts (fun v => by
      obtain ⟨u, hu⟩ := (rowCastL I.G hd).surjective v
      have hu' : rowCast I.G hd u = v := hu
      rw [← hu', omK_apply, I.G.V.Ωf_self])
    (coneMat_le_mixFt I P hd _ w.1.2) _ (dj j) (αf j w.1.2)

/-- the graph tests (10.4) on the actual increments -/
lemma mixObjP_GOK_iff (T : MixPar) (j : ℕ) (w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)) :
    (mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).GOK T j w ↔
      w ∈ testSetP I P hd mv Zq Nf ph (αf j) T j := by
  rw [testSetP, mem_ofPred_eq, rescM, rescM, mCLM_smul (dj j * αf j w.1.2), mCLM_smul (dj j)]
  rfl

/-- measurability of the graph tests (10.4) -/
theorem mixObjP_measurableSet_GOK (hmv : Measurable mv)
    (hZq : Measurable Zq) (hNf : Measurable Nf) (hph : Measurable ph)
    (hα : ∀ j, Measurable (αf j)) (T : MixPar) (j : ℕ) :
    MeasurableSet {w | (mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).GOK T j w} := by
  have hiff := mixObjP_GOK_iff I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ T j
  have h := measurableSet_testsP I P hd mv Zq Nf ph
    (αf j)
    hmv hZq hNf hph (hα j) T j
  generalize testSetP I P hd mv Zq Nf ph (αf j) T j = U
    at h hiff
  have e : {w | (mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).GOK T j w} = U :=
    Set.ext hiff
  rw [e]
  exact h

/-- measurability of the defined row test (10.5) -/
theorem mixObjP_measurableSet_ROK (hSZ : Measurable SZ) (T : MixPar) :
    MeasurableSet {w | (mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).ROK T w} := by
  have hy : Measurable fun a : ℕ × P.𝒜 => rowCast I.G hd (labRow I.G P a) :=
    (measurable_rowCast I.G hd).comp (measurable_labRow I.G P)
  have hyv : Measurable fun w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) =>
      rowCast I.G hd (labRow I.G P w.2) - rowCast I.G hd (labRow I.G P w.1.2) :=
    (hy.comp measurable_snd).sub (hy.comp (measurable_snd.comp measurable_fst))
  have hT := measurableSet_rowTestM (hSZ.comp (measurable_snd.comp measurable_fst)) hyv T.τr
  have e : {w | (mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).ROK T w} =
      {w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) | T.top = true → ∃ c : Fin sz → ℝ,
        eucl (rowCast I.G hd (labRow I.G P w.2) - rowCast I.G hd (labRow I.G P w.1.2) -
          SZ w.1.2 *ᵥ c) ≤ T.τr} := rfl
  rw [e]
  by_cases htop : T.top = true
  · simp only [htop, true_implies]
    exact hT
  · have e2 : {w : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜) | T.top = true → ∃ c : Fin sz → ℝ,
        eucl (rowCast I.G hd (labRow I.G P w.2) - rowCast I.G hd (labRow I.G P w.1.2) -
          SZ w.1.2 *ᵥ c) ≤ T.τr} = univ := eq_univ_of_forall fun w h => absurd h htop
    rw [e2]
    exact MeasurableSet.univ

/-- measurability of the tests (10.4), (10.5) -/
theorem mixObjP_measurableSet_OK (hmv : Measurable mv)
    (hZq : Measurable Zq) (hNf : Measurable Nf) (hph : Measurable ph)
    (hα : ∀ j, Measurable (αf j)) (hSZ : Measurable SZ) (T : MixPar) (j : ℕ) :
    MeasurableSet {w | (mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).OK T j w} :=
  (mixObjP_measurableSet_GOK I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ hmv hZq hNf hph hα T
    j).inter (mixObjP_measurableSet_ROK I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ hSZ T)

/-- **The tests of the patches of a mixed stage** (D; `mixObjP`) -/
noncomputable abbrev okMixP (T : MixPar) {Kp : ℕ} {𝒜p : Type}
    (gl : Fin Kp → 𝒜p → ℕ × P.𝒜) : Fin Kp → ℕ → (ℤ × 𝒜p) × (ℕ × P.𝒜) → Prop :=
  patchTests ((mixObjP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ).OK T) gl

/-- measurability of the tests of the patches -/
theorem hokMixP (hmv : Measurable mv)
    (hZq : Measurable Zq) (hNf : Measurable Nf) (hph : Measurable ph)
    (hα : ∀ j, Measurable (αf j)) (hSZ : Measurable SZ) (T : MixPar)
    {Kp : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p] {gl : Fin Kp → 𝒜p → ℕ × P.𝒜}
    (hgl : ∀ i, Measurable (gl i)) :
    ∀ i j, MeasurableSet {l | okMixP I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ T gl i j l} :=
  measurableSet_patchTests (mixObjP_measurableSet_OK I P ν hνM hνC lab S R hd mv Zq Nf ph αf SZ
    hmv hZq hNf hph hα hSZ T) hgl

end Obj

end Sat9Mix
end RationalBilliards
