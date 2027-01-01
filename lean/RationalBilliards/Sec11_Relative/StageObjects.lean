/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.StageTestObjects
import RationalBilliards.Sec11_Relative.OnStratum

/-!
# The objects of the relative stage, and Lemma 11.5 from Lemma 11.4

`RelTestObj`: the objects of the forecast (11.6) as functions of the two labels. The
second-interval estimate of Lemma 11.5 from the forward growth of Lemma 11.4
(`h3_of_forward_growth`), and Lemma 11.5 in simultaneous form
(`rel_two_interval_of_forward_growth`). Paper: tex 4899.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageRelV6

open StageChartsV2 StratumRel RelForecastTests

/-- the Euclidean model `V = ℝ^d` of the fibre (Section 11.4) -/
abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## The tests (11.6) as functions of the two labels -/

section Tests

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ}

/-- **The objects of the relative forecast (11.6), as functions of the two labels** at the visit
`j` and the data value `w = ((m, a), a')` of a pair (source label `a`, partner label `a'`), on
the Euclidean model `V = ℝ^d` of the fibre (D).  Paper: "In fixed source cubes keep `H/d`, `y`,
`y'`, `D`, `S`, `η` with the labels.  The varying `C_j`, the matrix and the endpoints are
excluded" (tex 4818–4820); "Include `S`, `Q`, `η` and the generic points in the compact terminal
graph" (tex 4834):
* `Dsub` the source plane `D = span(x, y, Ê_n, S)` (pinned to the actual plaque plane in the
  builder), `πD` the quotient map `V → V/D` realized in `ℝ^d` (`hquot`: it realizes the quotient
  norm);
* `Hd` the graph map `H/d` of the partner plane over `D`, `φ = Ω(·, y)|_D`;
* `Q` the relative directions `Q = K ⊖ S` of the source label, of dimension `Qd` (`hQd`);
* `c` the fixed width, `Cz` the mesh constant of "`‖w‖ ≪ cd`";
* `yr` the second row of a plaque label, `Rf` a frame of the radical `R = Ê_n + S` of the
  source plane ("Let `R` be the radical of the form on one reference source plane `D_0`. It has
  dimension `m = n + s`", tex 4902–4903). -/
structure RelTestObj (D : ChartsR ρ W Bst) (d mR : ℕ) where
  Dsub : ℕ → (ℤ × D.𝒜) × D.𝒜 → Submodule ℝ (En d)
  πD : ℕ → (ℤ × D.𝒜) × D.𝒜 → En d →L[ℝ] En d
  hquot : ∀ j w v, ‖πD j w v‖ = infDist v (Dsub j w : Set (En d))
  Hd : ℕ → (ℤ × D.𝒜) × D.𝒜 → En d →L[ℝ] En d
  φ : ℕ → (ℤ × D.𝒜) × D.𝒜 → En d →L[ℝ] ℝ
  Q : ℕ → (ℤ × D.𝒜) × D.𝒜 → Submodule ℝ (En d)
  Qd : ℕ
  hQd : ∀ j w, Module.finrank ℝ (Q j w) = Qd
  c : ℝ
  Cz : ℝ
  yr : D.𝒜 → Fin d → ℝ
  Rf : D.𝒜 → Matrix (Fin d) (Fin mR) ℝ

/-- **The tolerances of (11.6) at block length `h`** (D): "Take the row and graph tolerances in
(11.6) below `e^{-12h}` at block length `h`" (tex 4899–4900); pinned to `τ = e^{-12h}`. -/
noncomputable def tauRel (h : ℕ) : ℝ := Real.exp (-(12 * (h : ℝ)))

lemma tauRel_pos (h : ℕ) : 0 < tauRel h := Real.exp_pos _

namespace RelTestObj

variable {D : ChartsR ρ W Bst} {d mR : ℕ} (O : RelTestObj D d mR) (h : ℕ)

/-- **the graph forecast (11.6)** at the pair `w`, visit `j`, tolerance `τ = e^{-12h}`:
some `z ∈ Q`, `‖z‖ ≤ C_z c`, with `‖[H/d]_{V/D} - φ ⊗ [z]_{V/D}‖ ≤ τ c` -/
def GOK (j : ℕ) (w : (ℤ × D.𝒜) × D.𝒜) : Prop :=
  RelGraphTest (O.Hd j w) (O.φ j w) (O.πD j w) (O.Q j w) (tauRel h) O.c O.Cz

/-- **the row forecast (11.6)** `dist(y' - y, Ê_n + S) ≤ τ`, `τ = e^{-12h}` -/
def ROK (w : (ℤ × D.𝒜) × D.𝒜) : Prop :=
  ∃ c : Fin mR → ℝ, eucl (O.yr w.2 - O.yr w.1.2 - O.Rf w.1.2 *ᵥ c) ≤ tauRel h

/-- both forecasts (11.6) hold -/
def OK (j : ℕ) (w : (ℤ × D.𝒜) × D.𝒜) : Prop := O.GOK h j w ∧ O.ROK h w

/-- **The success set of the tests (Def. 9.1(d))**: the pairs whose data value passes both
forecasts (11.6) ("the partners for which … all joint tests succeed", tex 3610–3612). -/
noncomputable def testSuc (N j : ℕ) : Set (Z × D.𝒜) := D.Wq N j ⁻¹' {w | O.OK h j w}

lemma measurableSet_testSuc (hOK : ∀ j, MeasurableSet {w | O.OK h j w}) (N j : ℕ) :
    MeasurableSet (O.testSuc h N j) :=
  D.measurable_Wq N j (hOK j)

end RelTestObj

end Tests

end StageRelV6
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageRelV6

/-! ## The pencil space of Lemma 11.5: an isometric model of `p₀ ∧ 𝓑` -/

section Wedge

open MixedCase

variable {d i : ℕ}

/-- the vectors orthogonal to the columns of `N` (the complement of `P₊ + K₀` when `N` is a
frame of it), in the Euclidean model -/
def colPerp (N : Matrix (Fin d) (Fin i) ℝ) : Submodule ℝ (En d) :=
  LinearMap.ker (N.transpose.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap)

lemma mem_colPerp {N : Matrix (Fin d) (Fin i) ℝ} {y : En d} :
    y ∈ colPerp N ↔ N.transpose *ᵥ WithLp.ofLp y = 0 := Iff.rfl

lemma finrank_colPerp (N : Matrix (Fin d) (Fin i) ℝ) (hN : 0 < gramDet N) :
    Module.finrank ℝ (colPerp N) = d - i := by
  set f := N.transpose.mulVecLin ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap with hf
  have h := LinearMap.finrank_range_add_finrank_ker f
  have hr : LinearMap.range f = LinearMap.range N.transpose.mulVecLin := by
    rw [hf, LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hinj : Function.Injective N.mulVecLin := (gramDet_pos_iff N).1 hN
  have hrk : Module.finrank ℝ (LinearMap.range N.transpose.mulVecLin) = i := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.rank_transpose, ← Matrix.finrank_range_mulVecLin,
      LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  rw [hr, hrk, finrank_euclideanSpace_fin] at h
  change Module.finrank ℝ (LinearMap.ker f) = d - i
  omega

/-- **the residual of `x` with respect to the columns of `N`** is the orthogonal projection on
`colPerp N`, and `vol([N | x])² = vol(N)² ‖residual‖²` (the distance formula) -/
lemma starProjection_colPerp (N : Matrix (Fin d) (Fin i) ℝ) (hN : 0 < gramDet N)
    (x : Fin d → ℝ) :
    gramDet (snocCol N x) = gramDet N * ‖(colPerp N).starProjection (WithLp.toLp 2 x)‖ ^ 2 := by
  obtain ⟨c, hc⟩ := exists_orth_residual N hN x
  have hmem : WithLp.toLp 2 (x - N *ᵥ c) ∈ colPerp N := hc
  have hP : (colPerp N).starProjection (WithLp.toLp 2 x) = WithLp.toLp 2 (x - N *ᵥ c) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal hmem ?_
    rw [Submodule.mem_orthogonal']
    intro y hy
    have hy' : N.transpose *ᵥ WithLp.ofLp y = 0 := hy
    have e : WithLp.toLp 2 x - WithLp.toLp 2 (x - N *ᵥ c) = WithLp.toLp 2 (N *ᵥ c) := by
      rw [← WithLp.toLp_sub]; congr 1; abel
    rw [e, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hy', zero_dotProduct]
  rw [← gramDet_snocCol_sub N x c, gramDet_snocCol_of_orth N _ hc, hP, ← eucl_eq_norm,
    MixedCase.eucl_sq]

/-- **The isometric model of the pencil space and the transported wedges** ("Take affine pencils
`W(s) = v + sw` with `v, w ∈ p₀ ∧ 𝓑` and `‖v‖_J + ‖w‖_J = 1`", tex 4697–4698): for a frame `M` of
`P₊ + K₀` with `vol(M) = 1` and transports `T(σ)`, there are an isometric embedding
`E : ℝ^{d-i} → M^⊥` and linear maps `Tl(σ)` of `ℝ^{d-i}` with `‖Tl(σ) u‖ = vol(T(σ)[M | E u])`, so
that `‖E u‖ = vol([M | E u])`: the normed space `Λ = ℝ^{d-i}` is `p₀ ∧ 𝓑` with the wedge norm. -/
theorem exists_wedge_model (M : Matrix (Fin d) (Fin i) ℝ) (hM : gramDet M = 1)
    (T : ℝ → Matrix (Fin d) (Fin d) ℝ) :
    ∃ (E : En (d - i) →ₗ[ℝ] (Fin d → ℝ)) (Tl : ℝ → En (d - i) →L[ℝ] En (d - i)),
      (∀ u, M.transpose *ᵥ E u = 0) ∧ (∀ u, Real.sqrt (gramDet (snocCol M (E u))) = ‖u‖) ∧
      ∀ σ u, ‖Tl σ u‖ = Real.sqrt (gramDet (T σ * snocCol M (E u))) := by
  classical
  have hM0 : 0 < gramDet M := by rw [hM]; exact one_pos
  have hWd : Module.finrank ℝ (colPerp M) = d - i := finrank_colPerp M hM0
  let b : OrthonormalBasis (Fin (d - i)) ℝ (colPerp M) :=
    (stdOrthonormalBasis ℝ (colPerp M)).reindex (finCongr hWd)
  let E : En (d - i) →ₗ[ℝ] (Fin d → ℝ) :=
    (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap ∘ₗ (colPerp M).subtype ∘ₗ
      b.repr.symm.toLinearEquiv.toLinearMap
  have hEW : ∀ u, WithLp.toLp 2 (E u) ∈ colPerp M := fun u => (b.repr.symm u).2
  have hEperp : ∀ u, M.transpose *ᵥ E u = 0 := fun u => hEW u
  have hEnorm : ∀ u, ‖WithLp.toLp 2 (E u)‖ = ‖u‖ := fun u => by
    have : WithLp.toLp 2 (E u) = ((b.repr.symm u : colPerp M) : En d) := rfl
    rw [this, Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  -- the transported wedge, in an orthonormal frame of the complement of `T(σ) M`
  let L : ℝ → En (d - i) →L[ℝ] En d := fun σ => LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ₗ (T σ).mulVecLin ∘ₗ E)
  have hL : ∀ σ u, L σ u = WithLp.toLp 2 (T σ *ᵥ E u) := fun _ _ => rfl
  let Tl : ℝ → En (d - i) →L[ℝ] En (d - i) := fun σ =>
    if hA : 0 < gramDet (T σ * M) then
      Real.sqrt (gramDet (T σ * M)) •
        (((stdOrthonormalBasis ℝ (colPerp (T σ * M))).reindex
          (finCongr (finrank_colPerp _ hA))).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((colPerp (T σ * M)).orthogonalProjectionOnto.comp (L σ)))
    else 0
  refine ⟨E, Tl, hEperp, fun u => ?_, fun σ u => ?_⟩
  · rw [gramDet_snocCol_of_orth M _ (hEperp u), hM, one_mul, ← MixedCase.eucl_sq,
      Real.sqrt_sq (eucl_nonneg _), eucl_eq_norm, hEnorm]
  · rw [mul_snocCol]
    by_cases hA : 0 < gramDet (T σ * M)
    · have e : Tl σ = Real.sqrt (gramDet (T σ * M)) •
          (((stdOrthonormalBasis ℝ (colPerp (T σ * M))).reindex
            (finCongr (finrank_colPerp _ hA))).repr.toContinuousLinearEquiv.toContinuousLinearMap
              |>.comp ((colPerp (T σ * M)).orthogonalProjectionOnto.comp (L σ))) :=
        dite_eq_left_of_eq_true (eq_true hA)
      rw [e, starProjection_colPerp _ hA, Real.sqrt_mul (gramDet_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]
      set c := Real.sqrt (gramDet (T σ * M))
      set F := ((stdOrthonormalBasis ℝ (colPerp (T σ * M))).reindex
        (finCongr (finrank_colPerp _ hA))).repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((colPerp (T σ * M)).orthogonalProjectionOnto.comp (L σ))
      have h1 : (c • F) u = c • F u := rfl
      have h2 : ‖F u‖ = ‖(colPerp (T σ * M)).starProjection (WithLp.toLp 2 (T σ *ᵥ E u))‖ := by
        have h3 : F u = ((stdOrthonormalBasis ℝ (colPerp (T σ * M))).reindex
            (finCongr (finrank_colPerp _ hA))).repr
              ((colPerp (T σ * M)).orthogonalProjectionOnto (L σ u)) := rfl
        rw [h3, LinearIsometryEquiv.norm_map, ← Submodule.norm_coe,
          ← Submodule.starProjection_apply, hL]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), h2]
    · have h0 : gramDet (T σ * M) = 0 := le_antisymm (not_lt.1 hA) (gramDet_nonneg _)
      have e : Tl σ = 0 := dite_eq_right_of_eq_false (eq_false hA)
      have h1 : (0 : En (d - i) →L[ℝ] En (d - i)) u = 0 := rfl
      rw [e, h1, RelDirections.gramDet_snocCol_eq_zero _ _ h0, Real.sqrt_zero, norm_zero]

/-- the isometric embedding `E : ℝ^{d-i} → (P₊ + K₀)^⊥` of the wedge model (`exists_wedge_model`) -/
noncomputable def wedgeE (M : Matrix (Fin d) (Fin i) ℝ) (hM : gramDet M = 1)
    (T : ℝ → Matrix (Fin d) (Fin d) ℝ) : En (d - i) →ₗ[ℝ] (Fin d → ℝ) :=
  (exists_wedge_model M hM T).choose

/-- the transported wedges in the wedge model (`exists_wedge_model`) -/
noncomputable def wedgeT (M : Matrix (Fin d) (Fin i) ℝ) (hM : gramDet M = 1)
    (T : ℝ → Matrix (Fin d) (Fin d) ℝ) : ℝ → En (d - i) →L[ℝ] En (d - i) :=
  (exists_wedge_model M hM T).choose_spec.choose

lemma wedgeE_perp (M : Matrix (Fin d) (Fin i) ℝ) (hM : gramDet M = 1)
    (T : ℝ → Matrix (Fin d) (Fin d) ℝ) (u : En (d - i)) :
    M.transpose *ᵥ wedgeE M hM T u = 0 :=
  (exists_wedge_model M hM T).choose_spec.choose_spec.1 u

lemma wedgeE_norm (M : Matrix (Fin d) (Fin i) ℝ) (hM : gramDet M = 1)
    (T : ℝ → Matrix (Fin d) (Fin d) ℝ) (u : En (d - i)) :
    Real.sqrt (gramDet (snocCol M (wedgeE M hM T u))) = ‖u‖ :=
  (exists_wedge_model M hM T).choose_spec.choose_spec.2.1 u

lemma wedgeT_norm (M : Matrix (Fin d) (Fin i) ℝ) (hM : gramDet M = 1)
    (T : ℝ → Matrix (Fin d) (Fin d) ℝ) (σ : ℝ) (u : En (d - i)) :
    ‖wedgeT M hM T σ u‖ = Real.sqrt (gramDet (T σ * snocCol M (wedgeE M hM T u))) :=
  (exists_wedge_model M hM T).choose_spec.choose_spec.2.2 σ u

/-- **The two-interval estimate in the pencil space `Λ = ℝ^{d-i}` from Lemma 11.5 at a center**:
if at the center the conclusion of `rel_two_interval_simultaneous` (equivalently
`rel_two_interval_of_forward_growth`, i.e. with `H3` from Lemma 11.4) holds for all normalized
pencils `v + s w` with `v, w ⊥ P₊ + K₀` (the parameter set of the lemma, with `Mf = M`, `vf = v`,
`wf = w`), then in the isometric model of `p₀ ∧ 𝓑` the transports `wedgeT` satisfy the two-interval
estimate, for all pencils of `Λ` with `‖v‖ + ‖w‖ = 1` ("Take affine pencils `W(s) = v + sw` with
`v, w ∈ p₀ ∧ 𝓑` and `‖v‖_J + ‖w‖_J = 1`", tex 4697). -/
theorem htest_of_two_interval (M : Matrix (Fin d) (Fin i) ℝ) (hM : gramDet M = 1)
    (T : ℝ → Matrix (Fin d) (Fin d) ℝ) {thr δ : ℝ}
    (h115 : ∀ v w : Fin d → ℝ, M.transpose *ᵥ v = 0 → M.transpose *ᵥ w = 0 →
      Real.sqrt (gramDet (snocCol M v)) + Real.sqrt (gramDet (snocCol M w)) = 1 →
      (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
        Real.sqrt (gramDet (T s * snocCol M (v + s • w))) < thr}).toReal ≤ δ) :
    ∀ v w : En (d - i), ‖v‖ + ‖w‖ = 1 →
      volume {σ : ℝ | σ ∈ Icc (-1 : ℝ) 1 ∧ ‖wedgeT M hM T σ (v + σ • w)‖ < thr} ≤
        ENNReal.ofReal δ := by
  intro v w hvw
  have h := h115 (wedgeE M hM T v) (wedgeE M hM T w) (wedgeE_perp M hM T v)
    (wedgeE_perp M hM T w) (by rw [wedgeE_norm, wedgeE_norm]; exact hvw)
  have hset : {σ : ℝ | σ ∈ Icc (-1 : ℝ) 1 ∧ ‖wedgeT M hM T σ (v + σ • w)‖ < thr} =
      {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ Real.sqrt (gramDet (T s * snocCol M
        (wedgeE M hM T v + s • wedgeE M hM T w))) < thr} := by
    ext σ
    simp only [mem_ofPred_eq]
    rw [wedgeT_norm, map_add, map_smul]
  rw [hset]
  have hfin : volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧ Real.sqrt (gramDet (T s * snocCol M
      (wedgeE M hM T v + s • wedgeE M hM T w))) < thr} ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun s hs => hs.1)
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal h

end Wedge

end StageRelV6
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageRelV6

open StageChartsV2 StratumRel RelForecastTests MixedCase

/-! ## Lemma 11.6 at a failing pair of labels, with the actual test objects -/

section Labels

variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- **The data of Lemma 11.6 (row forecast) at one pair of labels, with the actual rows `y, y'`
of the two labels, the radical frame `Rf` of the source and the pinned tolerance `τ`**
(`RelRowData` without `y, y', τ, hfail`; the radical `R` is required to lie in the range of the
frame `Rf` used by the defined test, `hR`, D).  Other fields as in `RelRowData`. -/
structure RelRowDataP (d mR p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (sR : ℝ≥0∞) (y y' : Fin d → ℝ)
    (Rf : Matrix (Fin d) (Fin mR) ℝ) (τ : ℝ) : Type where
  Ω : En d →L[ℝ] En d →L[ℝ] ℝ
  Dsub : Submodule ℝ (En d)
  R : Submodule ℝ (En d)
  hR : ∀ v ∈ R, ∃ c : Fin mR → ℝ, WithLp.ofLp v = Rf *ᵥ c
  u : En d
  e : En d
  hu : u ∈ Dsub
  hy' : WithLp.toLp 2 y' - WithLp.toLp 2 y = u + e
  κ : ℝ
  δ : ℝ
  hκ : 0 ≤ κ
  he : ‖e‖ ≤ δ
  hnd : ∀ v ∈ Dsub, ∃ x ∈ Dsub, ‖x‖ ≤ 1 ∧ κ * infDist v (R : Set (En d)) ≤ |Ω x v|
  x₀ : En d
  w : Fin (p + 1) → En d
  Cb : ℝ
  hCb : 0 < Cb
  hbasis : ∀ x ∈ Dsub, ‖x‖ ≤ 1 → ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    x = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb
  hσ : 0 < κ * (τ - δ) - ‖Ω‖ * δ
  ζ : ℝ
  hζ0 : 0 ≤ ζ
  hζ1 : ζ ≤ 1
  hRet : ∀ t ∈ Ret, t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
    Ω (x₀ + ∑ i, t i • w i) (WithLp.toLp 2 y) = 1 ∧
    0 < Ω (x₀ + ∑ i, t i • w i) (WithLp.toLp 2 y') ∧
    |-Real.log (Ω (x₀ + ∑ i, t i • w i) (WithLp.toLp 2 y')) - 0| ≤ ζ
  hsR : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζ) / ((κ * (τ - δ) - ‖Ω‖ * δ) / Cb))
    ≤ sR

/-- **`RelRowData` (Lemma 11.6, row) from the data at a pair of labels where the defined row
forecast fails**: `hfail` is derived (`StageMixedV6.infDist_of_not_rowTest`). -/
noncomputable def RelRowDataP.toRowData {d mR p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)}
    {sR : ℝ≥0∞} {y y' : Fin d → ℝ} {Rf : Matrix (Fin d) (Fin mR) ℝ} {τ : ℝ}
    (G : RelRowDataP d mR p Ret sR y y' Rf τ)
    (hfail : ¬ ∃ c : Fin mR → ℝ, eucl (y' - y - Rf *ᵥ c) ≤ τ) : RelRowData (En d) p Ret sR where
  Ω := G.Ω
  Dsub := G.Dsub
  R := G.R
  y := WithLp.toLp 2 y
  y' := WithLp.toLp 2 y'
  u := G.u
  e := G.e
  hu := G.hu
  hy' := G.hy'
  κ := G.κ
  τ := τ
  δ := G.δ
  hκ := G.hκ
  he := G.he
  hnd := G.hnd
  hfail := StageMixedV6.infDist_of_not_rowTest G.hR hfail
  x₀ := G.x₀
  w := G.w
  Cb := G.Cb
  hCb := G.hCb
  hbasis := G.hbasis
  hσ := G.hσ
  ζ := G.ζ
  hζ0 := G.hζ0
  hζ1 := G.hζ1
  hRet := G.hRet
  hsR := G.hsR

end Labels

end StageRelV6
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageRelV6

open StageChartsV2 StratumRel RelForecastTests

/-! ## The relative experiment from a chart grid with the cell count of Lemma 9.6 -/

section Experiment

open ExperimentCore StratumDisc DiscreteAssembly

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The successor-cell count of the relative experiment from Lemma 9.6 on the actual planes**
("For each such matrix apply Lemma 9.6 to `D` with width `cd` … There are boundedly many
successor cells for this matrix", tex 4927–4935): the relative key count (G, `RelKeyCount`) and
the common centers of `NearPinned.hnear` (Lemma 9.6 at the successful partners, with one mesh for
the recorded cell), by `MixedRelCounts.rel_cell_count`; `hCrest` (D). -/
theorem hcell_of_pinned (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) {Rn Cp : ℝ}
    (hRn : 0 ≤ Rn) (hkey : RelKeyCount S G Cp)
    (hnear : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ ctr : Fin G.n → ℝ, ∀ ω, (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        ∀ i, |G.z (S.msgOf (S.out N j (j + h) ω)) i - ctr i| ≤ (Rn + 1) * G.r k)
    (hCrest : Cp * (2 * (Rn + 1) + 2) ^ G.n ≤ K.Crest) :
    ∀ N ζ j m (T : Finset S.X),
      (∀ ω ∈ T, ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
      Set.InjOn (S.out N j (j + h)) T →
      (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + h) ω) = S.A (S.out N j (j + h) ω')) →
      ∀ᵐ a ∂(S.κ N ζ j m), (∀ ω ∈ T, a ∈ S.Suc N j ω) → (T.card : ℝ) ≤ K.Crest := by
  classical
  intro N ζ j m T hT hinj hA
  have h1 := MixedRelCounts.rel_cell_count (S.κ N ζ j m)
    (fun ω => ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) (S.out N j (j + h))
    (S.Suc N j) S.A S.msgOf G.key G.z G.r G.hr (by linarith : (0 : ℝ) ≤ Rn + 1) G.hout_code
    G.hmsg_code
    (fun T' hT' hA' => hkey N j T' (fun ω hω => ⟨(hT' ω hω).1.1.2, (hT' ω hω).1.2⟩) hA')
    (hnear N ζ j m) T hT hinj hA
  filter_upwards [h1] with a ha hsuc
  exact (ha hsuc).trans hCrest

end Experiment

end StageRelV6
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageRelV6

open StageChartsV2 StratumRel RelForecastTests

/-! ## The builder of a stage of Proposition 11.1 on the stratum -/

section Builder

open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4 StageMixedV6

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The skeleton of the relative experiment** (Definition 9.1 pinned, `pinnedSkel`): the
pinned coding on the stage charts at the zero depth ("At a fixed exact label and fixed patches,
resample from the outer plaque measure in the same cell of `D` of side `cd`, with no random
depth", tex 4787–4788), success set the defined forecasts (11.6) (`testSuc`), retained density
with the good-block factor. -/
noncomputable abbrev relSkel (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (hL : LabelData ν lab)
    (S : Set (Measure (unitAreaLocus A))) (hS : MeasurableSet S) [Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Bst : ℝ} (R : ChartRestV2 P (stageMeas ν lab S) (W0 A) Bst)
    {𝒞 : Type} [Countable 𝒞] [MeasurableSpace 𝒞] [MeasurableSingletonClass 𝒞]
    (cell : ℕ → ℕ → ℤ → (ℕ × P.𝒜) × (Fin p → ℝ) → 𝒞) (hcell : ∀ N j m, Measurable (cell N j m))
    (binOf : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒞 → R.𝒲)
    (hbin : ∀ N j (ζ : unitAreaLocus A),
      ∀ ω ∈ {w | lab w = lab ζ} ∩ (stageCR P ν hνM hνC lab S R).Hs j,
        binOf N j ζ (msgS (stageCR P ν hνM hνC lab S R) cell N j ω) =
          (stageCR P ν hνM hνC lab S R).ψ N j ((stageCR P ν hνM hνC lab S R).mj N j ω)
            ((stageCR P ν hνM hνC lab S R).ι j ω).1)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {E : Set (unitAreaLocus A)}
    (hE : MeasurableSet E) (O : RelTestObj (stageCR P ν hνM hνC lab S R) K.d K.m) (h : ℕ)
    (hOK : ∀ j, MeasurableSet {w | O.OK h j w})
    {Gb : ℕ → Set (unitAreaLocus A)} (hGbm : ∀ j, MeasurableSet (Gb j)) (jl : ℕ)
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKc : MeasurableSet Kc)
    {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad) :
    Skeleton K (stageMeas ν lab S E).toReal :=
  pinnedSkel I.G hd ν hL hS (stageCR P ν hνM hνC lab S R) cell hcell binOf hbin hE
    (O.testSuc h) (O.measurableSet_testSuc h hOK)
    (hKc.inter (StageLossV4.ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S R) hGbm jl))
    hGs hBad

end Builder

end StageRelV6
end RationalBilliards

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageRelV6

/-! ## `hcmp` of Lemma 11.4: the star norm and the `J` norm along typical orbits -/

section Hcmp

/-- **Borel–Cantelli for an exponential moment**: if `∫ e^{p f_k} ≤ M` for all `k` (`p > 0`),
then almost surely `f_k ≤ εk` eventually, for every `ε > 0`.  (Markov's inequality gives
`μ{f_k > εk} ≤ M e^{-pεk}`, which is summable.) -/
theorem ae_eventually_le_of_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (hf : ∀ k, Measurable (f k)) {p : ℝ} (hp : 0 < p) {M : ℝ≥0∞}
    (hM : M ≠ ⊤) (hmom : ∀ k, ∫⁻ x, ENNReal.ofReal (Real.exp (p * f k x)) ∂μ ≤ M) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∀ᶠ k : ℕ in atTop, f k x ≤ ε * k := by
  -- one rational slack `1/(n+1)` at a time
  have hone : ∀ n : ℕ, ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop, f k x ≤ (1 / ((n : ℝ) + 1)) * k := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    set s : ℕ → Set Ω := fun k => {x | ε * k < f k x} with hs
    have hbound : ∀ k : ℕ, μ (s k) ≤ M * ENNReal.ofReal (Real.exp (-(p * ε) * k)) := by
      intro k
      have hsub : s k ⊆ {x | ENNReal.ofReal (Real.exp (p * (ε * k))) ≤
          ENNReal.ofReal (Real.exp (p * f k x))} := by
        intro x hx
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
          have : ε * k < f k x := hx
          nlinarith))
      have hpos : ENNReal.ofReal (Real.exp (p * (ε * k))) ≠ 0 := by
        simp [Real.exp_pos]
      have hmeas : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (p * f k x))) μ :=
        (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
          (measurable_const.mul (hf k)))).aemeasurable
      calc μ (s k) ≤ μ {x | ENNReal.ofReal (Real.exp (p * (ε * k))) ≤
            ENNReal.ofReal (Real.exp (p * f k x))} := measure_mono hsub
        _ ≤ (∫⁻ x, ENNReal.ofReal (Real.exp (p * f k x)) ∂μ) /
            ENNReal.ofReal (Real.exp (p * (ε * k))) :=
            meas_ge_le_lintegral_div hmeas hpos ENNReal.ofReal_ne_top
        _ ≤ M / ENNReal.ofReal (Real.exp (p * (ε * k))) := by gcongr; exact hmom k
        _ = M * ENNReal.ofReal (Real.exp (-(p * ε) * k)) := by
            rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
            congr 3
            ring
    have hsum : ∑' k : ℕ, μ (s k) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
      rw [ENNReal.tsum_mul_left]
      refine ENNReal.mul_ne_top hM ?_
      have hr : Real.exp (-(p * ε)) < 1 := Real.exp_lt_one_iff.2 (by
        have := mul_pos hp hε0
        linarith)
      have e : ∀ k : ℕ, ENNReal.ofReal (Real.exp (-(p * ε) * k)) =
          ENNReal.ofReal (Real.exp (-(p * ε))) ^ k := by
        intro k
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
        ring_nf
      simp only [e]
      rw [ENNReal.tsum_geometric]
      refine ENNReal.inv_ne_top.2 ?_
      refine (tsub_pos_iff_lt.2 ?_).ne'
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hr
    filter_upwards [ae_eventually_notMem hsum] with x hx
    filter_upwards [hx] with k hk
    exact not_lt.1 hk
  filter_upwards [ae_all_iff.2 hone] with x hx ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  filter_upwards [hx n] with k hk
  exact hk.trans (mul_le_mul_of_nonneg_right hn.le (Nat.cast_nonneg k))

/-- **The hypothesis `hcmp` of Lemma 11.4 (`hgood_of_transversality`), derived** ("Its
logarithmic ratio to the `J` norm is sublinear along typical affine integer orbits, by the
systole moment and summability", tex 4649–4650): the log-growth `c` of the star norm and the
log-growth `cJ` of the `J` norm of the volume wedge of a plane differ by `o(k)` along the orbit
of almost every base point.

Hypotheses:
* `nS, nJ` (D): the star norm and the `J` norm of the transported wedge `∧A(a_k, Z) w_Z` at
  `a_k Z`; `hc`, `hcJ` (D): `c, cJ` are their logarithmic growths;
* `hpos, hlow, hup` (G, the comparison of norms, `nrm_le_starNorm`, `starNorm_le`):
  `‖w‖_J ≤ ‖w‖_* ≤ C_Z ‖w‖_J` at the base point of the plane;
* `ℓr`, `hCz` (G: "By Lemma 5.1, `r_{gZ} ≥ r_Z/‖g‖` and the `J`-operator norm of `A(g, Z)` is at
  most `C r_Z^{-2} ‖g‖^3`"): `C_Z ≤ C₀ e^{q ℓr(Z)}` with `ℓr = log r_Z^{-1}`, `q = 2 d₀`;
* `hmom` (the affine systole moment, (2.2)): `∫ r_{a_k x}^{-p} dμ ≤ M` for all `k`. -/
theorem hcmp_of_moment {Z Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
    (μ : Measure Ω) (proj : Z → Ω) (c : SL(2, ℝ) → Z → ℝ) (cJ : ℕ → Z → ℝ)
    (nS nJ : ℕ → Z → ℝ) (Cz : Ω → ℝ) (ℓr : Ω → ℝ)
    (hℓr : ∀ k : ℕ, Measurable fun x => ℓr (SL2.aSL k • x))
    (hc : ∀ (k : ℕ) z, c (SL2.aSL k) z = Real.log (nS k z / nS 0 z))
    (hcJ : ∀ (k : ℕ) z, cJ k z = Real.log (nJ k z / nJ 0 z))
    (hpos : ∀ k z, 0 < nJ k z) (hlow : ∀ k z, nJ k z ≤ nS k z)
    (hup : ∀ (k : ℕ) z, nS k z ≤ Cz (SL2.aSL k • proj z) * nJ k z)
    {C₀ q : ℝ} (hC₀ : 0 < C₀) (hq : 0 ≤ q) (hCz : ∀ x, Cz x ≤ C₀ * Real.exp (q * ℓr x))
    {p : ℝ} (hp : 0 < p) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hmom : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (p * ℓr (SL2.aSL k • x))) ∂μ ≤ M) :
    ∀ᵐ x ∂μ, ∀ z, proj z = x →
      Tendsto (fun k : ℕ => (c (SL2.aSL k) z - cJ k z) / k) atTop (𝓝 0) := by
  have hBC := ae_eventually_le_of_moment μ (fun k x => ℓr (SL2.aSL k • x)) hℓr hp hM hmom
  filter_upwards [hBC] with x hx z hz
  -- the logarithmic comparison at one time
  have hlog : ∀ k : ℕ, 0 ≤ Real.log (nS k z) - Real.log (nJ k z) ∧
      Real.log (nS k z) - Real.log (nJ k z) ≤ Real.log C₀ + q * ℓr (SL2.aSL k • x) := by
    intro k
    have h0 := hpos k z
    have hS0 : 0 < nS k z := lt_of_lt_of_le h0 (hlow k z)
    have hCpos : 0 < Cz (SL2.aSL k • proj z) := by
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonpos_of_nonneg hcon h0.le
      linarith [hup k z]
    refine ⟨by linarith [Real.log_le_log h0 (hlow k z)], ?_⟩
    have h1 := Real.log_le_log hS0 (hup k z)
    rw [Real.log_mul hCpos.ne' h0.ne'] at h1
    have h2 := Real.log_le_log hCpos ((hCz _).trans_eq rfl)
    rw [Real.log_mul hC₀.ne' (Real.exp_pos _).ne', Real.log_exp] at h2
    rw [← hz]
    linarith
  have hdiff : ∀ k : ℕ, |c (SL2.aSL k) z - cJ k z| ≤
      (Real.log C₀ + q * ℓr (SL2.aSL k • x)) +
        (Real.log C₀ + q * ℓr (SL2.aSL ((0 : ℕ) : ℝ) • x)) := by
    intro k
    have hS0 : ∀ k, 0 < nS k z := fun k => lt_of_lt_of_le (hpos k z) (hlow k z)
    rw [hc, hcJ, Real.log_div (hS0 k).ne' (hS0 0).ne',
      Real.log_div (hpos k z).ne' (hpos 0 z).ne']
    have a := hlog k
    have b := hlog 0
    rw [abs_le]
    constructor <;> linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K0 : ℝ := |Real.log C₀ + (Real.log C₀ + q * ℓr (SL2.aSL ((0 : ℕ) : ℝ) • x))| with hK0
  have hε' : 0 < ε / (2 * (q + 1)) := by positivity
  obtain ⟨N₁, hN₁⟩ := (hx (ε / (2 * (q + 1))) hε').exists_forall_of_atTop
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * K0 / ε)
  refine ⟨max (max N₁ N₂) 1, fun k hk => ?_⟩
  have hk1 : N₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk
  have hk2' : N₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hk2 : (N₂ : ℝ) ≤ k := by exact_mod_cast hk2'
  have hk3 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk3
  rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast, div_lt_iff₀ hkpos]
  have hℓ := hN₁ k hk1
  have hd := hdiff k
  have hqℓ : q * ℓr (SL2.aSL k • x) ≤ q * (ε / (2 * (q + 1)) * k) :=
    mul_le_mul_of_nonneg_left hℓ hq
  have hq1 : q * (ε / (2 * (q + 1)) * k) ≤ ε / 2 * k := by
    rw [show q * (ε / (2 * (q + 1)) * k) = (q / (q + 1)) * (ε / 2 * k) by field_simp]
    have : q / (q + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h0 : 0 ≤ ε / 2 * k := by positivity
    nlinarith
  have hK : K0 < ε / 2 * k := by
    have h1 : 2 * K0 / ε < k := lt_of_lt_of_le hN₂ hk2
    rw [div_lt_iff₀ hε] at h1
    linarith
  have hK0' : Real.log C₀ + (Real.log C₀ + q * ℓr (SL2.aSL ((0 : ℕ) : ℝ) • x)) ≤ K0 := le_abs_self _
  calc |c (SL2.aSL k) z - cJ k z|
      ≤ (Real.log C₀ + q * ℓr (SL2.aSL k • x)) +
          (Real.log C₀ + q * ℓr (SL2.aSL ((0 : ℕ) : ℝ) • x)) := hd
    _ = q * ℓr (SL2.aSL k • x) +
          (Real.log C₀ + (Real.log C₀ + q * ℓr (SL2.aSL ((0 : ℕ) : ℝ) • x))) := by
        ring
    _ < ε * k := by linarith

end Hcmp

end StageRelV6
end RationalBilliards

namespace RationalBilliards
namespace StageRelV6

/-! ## Lemma 11.4 on the stratum: the plane model of the relative cocycle `Cover.relCocycle` -/

section PlaneModel

open Dynamics Moduli Thm18 StratumRel RelDirections

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the fibre `𝓑 = π⁻¹ B` of the relative cocycle: `ℝ^{N-2} ⊕ ℝ^r` -/
abbrev Vrel (G : Cover (g := g) (κ := κ) μ) := Fin (G.V.N - 2 + G.V.r) → ℝ

/-- **The relative cocycle as a linear automorphism** of `𝓑`: `M(g, x)` with inverse
`M(g⁻¹, g x)` (cocycle identity `RelCocycle.M_mul`, `M(1, x) = 1`) -/
noncomputable def relArel (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    Vrel G ≃ₗ[ℝ] Vrel G where
  toFun v := G.relCocycle.M h x *ᵥ v
  invFun v := G.relCocycle.M h⁻¹ (h • x) *ᵥ v
  map_add' u v := Matrix.mulVec_add _ u v
  map_smul' c v := Matrix.mulVec_smul _ c v
  left_inv v := by
    simp only [Matrix.mulVec_mulVec]
    rw [← RelCocycle.M_mul, inv_mul_cancel, RelCocycle.M_one, Matrix.one_mulVec]
  right_inv v := by
    simp only [Matrix.mulVec_mulVec]
    have h1 := G.relCocycle.M_mul h h⁻¹ (h • x)
    rw [mul_inv_cancel, inv_smul_smul, RelCocycle.M_one] at h1
    rw [← h1, Matrix.one_mulVec]

lemma relArel_apply (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (x : unitAreaLocus A)
    (v : Vrel G) : relArel G h x v = G.relCocycle.M h x *ᵥ v := rfl

/-- **The bundle of `d₀`-planes in `𝓑` of the stratum**.  The plane bundle `Z` with its projection
and planes, the frame `Nfr` of `N = Ê^-` and its regular set `Good` remain (D) data with the
equivariances `hproj`, `hplane` (D: "Right translation makes it equivariant"), `good_a`, `N_a` (D:
"`N` is equivariant under the lower triangular group by its forward characterization"). -/
noncomputable def relPlaneModelStratum (G : Cover (g := g) (κ := κ) μ) {Z : Type*}
    [MulAction SL(2, ℝ) Z]
    {n : ℕ} (proj : Z → unitAreaLocus A) (plane : Z → Submodule ℝ (Vrel G))
    (hproj : ∀ (h : SL(2, ℝ)) z, proj (h • z) = h • proj z)
    (hplane : ∀ (h : SL(2, ℝ)) z,
      plane (h • z) = (plane z).map (relArel G h (proj z) : Vrel G →ₗ[ℝ] Vrel G))
    (Nfr : unitAreaLocus A → Fin n → Vrel G) (Good : Set (unitAreaLocus A))
    (good_a : ∀ x, SL2.aSL 1 • x ∈ Good ↔ x ∈ Good)
    (N_a : ∀ x ∈ Good, Submodule.span ℝ (Set.range (Nfr (SL2.aSL 1 • x))) =
      (Submodule.span ℝ (Set.range (Nfr x))).map
        (relArel G (SL2.aSL 1) x : Vrel G →ₗ[ℝ] Vrel G)) :
    RelPlaneModel (unitAreaLocus A) Z (Vrel G) n where
  proj := proj
  plane := plane
  Arel := relArel G
  Nfr := Nfr
  proj_smul := hproj
  plane_smul := hplane
  Good := Good
  good_a := good_a
  N_a := N_a

/-- the cast `Fin (N - 2) ≃ Fin (2n)`, `n = (N - 2)/2` (`dim B` is even, `even_dimB`) -/
lemma two_mul_half_dimB {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) :
    2 * ((I.G.V.N - 2) / 2) = I.G.V.N - 2 :=
  Nat.two_mul_div_two_of_even I.even_dimB

/-- **the absolute projection `π : 𝓑 → B = ℝ^{2n}`** (first block, through the cast) -/
noncomputable def relPi {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) :
    Vrel I.G →ₗ[ℝ] (Fin (2 * ((I.G.V.N - 2) / 2)) → ℝ) :=
  LinearMap.funLeft ℝ ℝ (fun i => Fin.castAdd I.G.V.r (Fin.cast (two_mul_half_dimB I) i))

lemma relPi_range {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) :
    LinearMap.range (relPi I) = ⊤ := by
  refine LinearMap.range_eq_top.2 (LinearMap.funLeft_surjective_of_injective _ _ _ ?_)
  intro i j hij
  exact Fin.cast_injective _ (Fin.castAdd_injective _ _ hij)

lemma relPi_ker {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) :
    Module.finrank ℝ (LinearMap.ker (relPi I)) = I.G.V.r := by
  have h := LinearMap.finrank_range_add_finrank_ker (relPi I)
  rw [relPi_range, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  have := two_mul_half_dimB I
  omega

/-- **the symplectic form on `B`** (`J_B` of the stratum, through the cast) -/
noncomputable def relJ {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) :
    Matrix (Fin (2 * ((I.G.V.N - 2) / 2))) (Fin (2 * ((I.G.V.N - 2) / 2))) ℝ :=
  Matrix.reindex (finCongr (two_mul_half_dimB I).symm) (finCongr (two_mul_half_dimB I).symm)
    I.G.V.Jb

lemma relJ_anti {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) :
    (relJ I).transpose = -relJ I := by
  rw [relJ, Matrix.transpose_reindex, I.G.V.Jb_anti]
  ext i j
  simp

lemma relJ_det {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) : IsUnit (relJ I).det := by
  rw [relJ, Matrix.det_reindex_self]
  have h := congrArg Matrix.det I.G.V.Jb_orth
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0, zero_mul] at h
  exact zero_ne_one h

/-- **Lemma 11.4 (forward growth in degree `d₀`) on the stratum**, single shear form:
`rel_forward_growth_of_transversality` for the plane model of the actual relative cocycle
(`relPlaneModelStratum`, `Arel = M(g, x)` of `Cover.relCocycle`), with the absolute projection,
its kernel and the symplectic form of the stratum **derived** (`relPi_range`, `relPi_ker`,
`relJ_anti`, `relJ_det`), and with the hypothesis `hcmp` **derived** from the comparison of the
star norm with the `J` norm and the affine systole moment by Borel–Cantelli (`hcmp_of_moment`).

* (D) the plane bundle: `proj, plane, hproj, hplane, Nfr, Good, good_a, N_a` (see
  `relPlaneModelStratum`), `hπp, hBadm` (measurability), `hdim` (`dim P = d₀ = n + r`),
  `hgoodx` ("On affine regular points"), `hc_diag, hact_a, hf_inv` (as Lemma 4.2), `Cb, hCb`
  (E (4.4));
* **`hosel` Oseledets' multiplicative ergodic theorem on `∧^{d₀}𝓑`** [Oseledets 1968, the
  exterior-power form], with the spectrum of Theorem 1.11: only for planes complementary to `N`, in
  the `J` norm ("At an affine regular point the unique fastest `d₀`-wedge in `𝓑` has exponent `Λ_n`
  … The top plane is `Ê^+ + K`, and the other exterior components each contain a factor from `N`");
* the star norm (G/D): `nS, nJ, hc, hcJ, hpos, hlow, hup, Cz, ℓr, hℓr, C₀, q, hCz` (see
  `hcmp_of_moment`; "By Lemma 5.1 … `‖w‖_J ≤ ‖w‖_* ≤ C^{d₀} r_Z^{-2d₀} ‖w‖_J`") and the systole
  moment `p, M, hmom` ((2.2));
* **`hshear` [EFW18, Definition 2.2 and Theorem 1.2(1)]**: the stabilizer of the essential span
  contains the shears `v ↦ v + f(π v)`, `f : B → K` (annihilator form, at almost every base point,
  over the horocycle: Remark 11.3);
* `hdense` (Lemma 4.1 density: Zariski density of the projected transported planes);
* `hclass`: "Any stationary limit … projects to the affine measure downstairs". -/
theorem rel_forward_growth_stratum {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction SL(2, ℝ) Z] (Gw : GrowthSetup Z ι) (μ₀ : Measure (unitAreaLocus A))
    (proj : Z → unitAreaLocus A) (plane : Z → Submodule ℝ (Vrel I.G))
    (hproj : ∀ (h : SL(2, ℝ)) z, proj (h • z) = h • proj z)
    (hplane : ∀ (h : SL(2, ℝ)) z,
      plane (h • z) = (plane z).map (relArel I.G h (proj z) : Vrel I.G →ₗ[ℝ] Vrel I.G))
    (Nfr : unitAreaLocus A → Fin ((I.G.V.N - 2) / 2) → Vrel I.G) (Good : Set (unitAreaLocus A))
    (good_a : ∀ x, SL2.aSL 1 • x ∈ Good ↔ x ∈ Good)
    (N_a : ∀ x ∈ Good, Submodule.span ℝ (Set.range (Nfr (SL2.aSL 1 • x))) =
      (Submodule.span ℝ (Set.range (Nfr x))).map
        (relArel I.G (SL2.aSL 1) x : Vrel I.G →ₗ[ℝ] Vrel I.G))
    (hπp : Measurable proj)
    (hBadm : MeasurableSet (relPlaneModelStratum I.G proj plane hproj hplane Nfr Good good_a
      N_a).Bad)
    (hdim : ∀ z, Module.finrank ℝ (plane z) = (I.G.V.N - 2) / 2 + I.G.V.r)
    (hgoodx : ∀ᵐ x ∂μ₀, x ∈ Good) (cJ : ℕ → Z → ℝ) (Λ : ℝ)
    (hosel : ∀ᵐ x ∂μ₀, ∀ z, proj z = x →
      IsCompl (plane z) (Submodule.span ℝ (Set.range (Nfr x))) →
      Tendsto (fun k : ℕ => cJ k z / k) atTop (𝓝 Λ))
    (nS nJ : ℕ → Z → ℝ) (Cz ℓr : unitAreaLocus A → ℝ)
    (hℓr : ∀ k : ℕ, Measurable fun x => ℓr (SL2.aSL k • x))
    (hc : ∀ (k : ℕ) z, Gw.c (SL2.aSL k) z = Real.log (nS k z / nS 0 z))
    (hcJ : ∀ (k : ℕ) z, cJ k z = Real.log (nJ k z / nJ 0 z))
    (hpos : ∀ k z, 0 < nJ k z) (hlow : ∀ k z, nJ k z ≤ nS k z)
    (hup : ∀ (k : ℕ) z, nS k z ≤ Cz (SL2.aSL k • proj z) * nJ k z)
    {C₀ q : ℝ} (hC₀ : 0 < C₀) (hq : 0 ≤ q) (hCz : ∀ x, Cz x ≤ C₀ * Real.exp (q * ℓr x))
    {p : ℝ} (hp : 0 < p) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hmom : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (p * ℓr (SL2.aSL k • x))) ∂μ₀ ≤ M)
    (hshear : ∀ᵐ x ∂μ₀, ∀ a ∈ essAnn volume ((relPlaneModelStratum I.G proj plane hproj hplane
        Nfr Good good_a N_a).Ψ x),
      ∀ f : (Fin (2 * ((I.G.V.N - 2) / 2)) → ℝ) →ₗ[ℝ] Vrel I.G, relPi I ∘ₗ f = 0 →
        a.compLinearMap (shear (relPi I) f) ∈ essAnn volume
          ((relPlaneModelStratum I.G proj plane hproj hplane Nfr Good good_a N_a).Ψ x))
    (hdense : ∀ᵐ x ∂μ₀, FrameDense (relJ I) volume (fun s => frameOf (fun k => relPi I
      ((relPlaneModelStratum I.G proj plane hproj hplane Nfr Good good_a N_a).Ψ x s k))))
    (hc_diag : ∃ b : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, |Gw.c (SL2.aSL t) z| ≤ b)
    (hact_a : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (hf_inv : ∀ (a : ι) (g : SL(2, ℝ)) (z : Z), Gw.f a (g • z) = ⊤ ↔ Gw.f a z = ⊤)
    (hclass : ∀ ν' : Measure Z, IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      (∀ t : ℝ, ν'.map (fun z => SL2.aSL t • z) = ν') →
      ν'.map (fun z => (-1 : SL(2, ℝ)) • z) = ν' →
      (∀ a, ν' {z | Gw.f a z = ⊤} = 0) → ν'.map proj = μ₀)
    {ε : ℝ} (hε : 0 < ε) (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ⊤) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ν : Measure Z), IsProbabilityMeasure ν →
      Gw.toWalkSetup.Admissible Cb N ν →
      (unifShear.prod ν).real
        {p : ℝ × Z | ε * N < |Gw.c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤
          C * Real.exp (-c * N) :=
  rel_forward_growth_of_transversality Gw μ₀
    (relPlaneModelStratum I.G proj plane hproj hplane Nfr Good good_a N_a) hπp hBadm hdim
    (relPi I) (relPi_range I) (relPi_ker I) (relJ I) (relJ_anti I) (relJ_det I) hgoodx cJ Λ
    hosel (hcmp_of_moment μ₀ proj Gw.c cJ nS nJ Cz ℓr hℓr hc hcJ hpos hlow hup hC₀ hq hCz hp hM
      hmom) hshear hdense hc_diag hact_a hf_inv hclass hε Cb hCb

end PlaneModel

end StageRelV6
end RationalBilliards

namespace RationalBilliards
namespace StageRelV6

/-! ## Lemma 11.4 ⇒ the second-interval hypothesis `H3` of Lemma 11.5 -/

section H3

open MixedCase RelForecastTests

/-- **The second-interval estimate of Lemma 11.5 from Lemma 11.4** ("The second-interval estimate
is (11.2) applied to the transported simple wedge at the intermediate base point, before drawing
`t`", tex 4740–4742): the hypothesis `H3` of `rel_two_interval_tested` /
`rel_two_interval_simultaneous`, in its exact form, with `R = (L - 1) m`, from the conclusion of
Lemma 11.4 (`rel_forward_growth`, `rel_forward_growth_stratum`) for the initial distribution of
planes `ν' = (ν ⊗ unif)_* Φ` of the transported wedges at the intermediate base point.

Hypotheses:
* `Φ, hΦ` (D): the plane at the intermediate base point spanned by the transported wedge
  `T₁ [M | v + b w]` of the center `z` and the first shear `b`;
* `hgrowth` (E, **Lemma 11.4** at the distribution `ν'`, which is admissible: "For every initial
  distribution of `d₀`-planes in `𝓑` … chosen before an independent shear `s`"): the deviation
  `|c(a_R u_t, Φ) - R Λ_n| > εR` has mass `≤ e₁`;
* `Err, hlink` (D/G): the cocycle `c` of the walk is the logarithmic growth of the volume of the
  transported wedge (`gramDet` is the squared `J`-volume in `J`-orthonormal coordinates) up to the
  comparison error `Err` ("the displayed comparison of norms … allow the switch to the `J` norm");
  `hpos` (G: the transport is invertible); `hErr` (systole moment: "the uniform systole moment
  allow the switch to the `J` norm, after reducing the slack") the comparison error exceeds `ε' R`
  with mass `≤ e₂`;
* `hc₄, hslack` (D: "reducing the two slacks first"). -/
theorem h3_of_forward_growth {Zc Zp : Type*} [MeasurableSpace Zc] [MeasurableSpace Zp]
    (ν : Measure Zc) [IsProbabilityMeasure ν] (c : SL(2, ℝ) → Zp → ℝ) (Φ : Zc × ℝ → Zp)
    (hΦ : Measurable Φ) {N : ℕ} {R Λ ε ε' ε₀ c₄ e₁ e₂ : ℝ} (hR : (N : ℝ) = R)
    (hgrowth : (unifShear.prod ((ν.prod unifStep).map Φ)).real
      {p : ℝ × Zp | ε * N < |c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤ e₁)
    {d i : ℕ} (W : Zc × ℝ → Matrix (Fin d) (Fin i) ℝ)
    (T₂ : Zc → ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ) (Err : ℝ × (Zc × ℝ) → ℝ)
    (hpos : ∀ t z b, 0 < gramDet (W (z, b)) → 0 < gramDet (T₂ z b t * W (z, b)))
    (hlink : ∀ t z b, 0 < gramDet (W (z, b)) →
      2 * c (SL2.aSL N * SL2.uSL t) (Φ (z, b)) - 2 * Err (t, (z, b)) ≤
        Real.log (gramDet (T₂ z b t * W (z, b))) - Real.log (gramDet (W (z, b))))
    (hErr : (unifShear.prod (ν.prod unifStep)) {p | ε' * N < Err p} ≤ ENNReal.ofReal e₂)
    (he₂ : 0 ≤ e₂) (hc₄ : 0 < c₄)
    (hslack : Real.log c₄ + 2 * (R * (Λ - ε₀)) ≤ 2 * (R * (Λ - ε - ε'))) :
    (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Zc × ℝ) |
      ¬ (c₄ * Real.exp (2 * (R * (Λ - ε₀))) * gramDet (W p.2) ≤
        gramDet (T₂ p.2.1 p.2.2 p.1 * W p.2))} ≤ ENNReal.ofReal (e₁ + e₂) := by
  subst hR
  set ρ := unifShear.prod (ν.prod unifStep) with hρ
  set Bg := {p : ℝ × Zp | ε * N < |c (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} with hBg
  have hsub : {p : ℝ × (Zc × ℝ) | ¬ (c₄ * Real.exp (2 * ((N : ℝ) * (Λ - ε₀))) * gramDet (W p.2) ≤
      gramDet (T₂ p.2.1 p.2.2 p.1 * W p.2))} ⊆
      (Prod.map id Φ) ⁻¹' Bg ∪ {p | ε' * N < Err p} := by
    rintro ⟨t, z, b⟩ hp
    by_contra hcon
    simp only [mem_union, mem_preimage, Prod.map_apply, id, mem_ofPred_eq, not_or, not_lt,
      hBg] at hcon
    obtain ⟨h1, h2⟩ := hcon
    apply hp
    rcases (gramDet_nonneg (W (z, b))).lt_or_eq with hW | hW
    · have hT := hpos t z b hW
      have hl := hlink t z b hW
      have hc1 : N * Λ - ε * N ≤ c (SL2.aSL N * SL2.uSL t) (Φ (z, b)) := by
        have := neg_abs_le (c (SL2.aSL N * SL2.uSL t) (Φ (z, b)) - N * Λ)
        linarith
      have key : Real.log c₄ + 2 * ((N : ℝ) * (Λ - ε₀)) + Real.log (gramDet (W (z, b))) ≤
          Real.log (gramDet (T₂ z b t * W (z, b))) := by
        linarith
      have := Real.exp_le_exp.2 key
      rw [Real.exp_add, Real.exp_add, Real.exp_log hc₄, Real.exp_log hW, Real.exp_log hT] at this
      simpa only [mul_comm, mul_assoc, mul_left_comm] using this
    · rw [← hW, mul_zero]
      exact gramDet_nonneg _
  have hmap : ρ ((Prod.map id Φ) ⁻¹' Bg) ≤ ENNReal.ofReal e₁ := by
    have h1 : ρ ((Prod.map id Φ) ⁻¹' Bg) ≤ (ρ.map (Prod.map id Φ)) Bg :=
      Measure.le_map_apply (measurable_id.prodMap hΦ).aemeasurable _
    have h2 : ρ.map (Prod.map id Φ) = unifShear.prod ((ν.prod unifStep).map Φ) := by
      rw [hρ, ← Measure.map_prod_map _ _ measurable_id hΦ, Measure.map_id]
    rw [h2] at h1
    refine h1.trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hgrowth
  calc ρ _ ≤ ρ ((Prod.map id Φ) ⁻¹' Bg ∪ {p | ε' * N < Err p}) := measure_mono hsub
    _ ≤ ρ ((Prod.map id Φ) ⁻¹' Bg) + ρ {p | ε' * N < Err p} := measure_union_le _ _
    _ ≤ ENNReal.ofReal e₁ + ENNReal.ofReal e₂ := add_le_add hmap hErr
    _ = ENNReal.ofReal (e₁ + e₂) := by
        have he₁ : 0 ≤ e₁ := le_trans ENNReal.toReal_nonneg hgrowth
        rw [ENNReal.ofReal_add he₁ he₂]

end H3

end StageRelV6
end RationalBilliards

namespace RationalBilliards
namespace StageRelV6

section H3b

open MixedCase RelForecastTests

/-- **Lemma 11.5 (simultaneous form) with its second-interval hypothesis supplied by Lemma 11.4**
(`h3_of_forward_growth`): `rel_two_interval_simultaneous` in which `H3` is replaced, for every
measurable choice `Θ` of parameters, by the conclusion of Lemma 11.4 at the distribution of the
intermediate planes `Φ Θ` (`hgrowth`, E), the link of the walk cocycle with the volumes of the
transported wedges (`hpos`, `hlink`, D/G) and the comparison error (`hErr`, E), with
`R = (L - 1) m` (`hN`, D) and the slacks reduced first (`hslack`, `he₃`, D).  All other
hypotheses are those of `rel_two_interval_simultaneous` (classified there). -/
theorem rel_two_interval_of_forward_growth {Λ ε D c₁ C c₄ C₅ : ℝ} {L : ℕ} (hc₁ : 0 < c₁)
    (hC : 0 < C) (hc₄ : 0 < c₄) (hC₅ : 0 ≤ C₅) (hε : 0 < ε) (hε1 : ε * (L + 3) < (D - 1) / 2)
    (hε2 : ε * L < (2 - D) / 2) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (Z : Type) [MeasurableSpace Z] (ν : Measure Z)
      [IsProbabilityMeasure ν] {d i : ℕ} (T : Z → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (T₁ : Z → ℝ → Matrix (Fin d) (Fin d) ℝ) (T₂ : Z → ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ)
      (_hfac : ∀ z b t, T z (b + Real.exp (-(2 * m)) * t) = T₂ z b t * T₁ z b)
      (P : Type) [MetricSpace P] [MeasurableSpace P] [BorelSpace P]
      [SecondCountableTopology P] (S : Set P) (_hS : S.Nonempty)
      (Mf : Z → P → Matrix (Fin d) (Fin i) ℝ) (vf wf : Z → P → Fin d → ℝ)
      (_hM : ∀ z, ∀ p ∈ S, gramDet (Mf z p) = 1)
      (_hvw : ∀ z, ∀ p ∈ S, Real.sqrt (gramDet (snocCol (Mf z p) (vf z p))) +
        Real.sqrt (gramDet (snocCol (Mf z p) (wf z p))) = 1)
      (_hcont : ∀ z s, Continuous fun p =>
        Real.sqrt (gramDet (T z s * snocCol (Mf z p) (vf z p + s • wf z p))))
      (_hmeas : ∀ Θ : Z → P, Measurable Θ →
        Measurable (fun q : Z × ℝ => Real.sqrt (gramDet (snocCol (Mf q.1 (Θ q.1))
          (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1))))) ∧
        Measurable (fun q : Z × ℝ => Real.sqrt (gramDet (T q.1 q.2 * snocCol (Mf q.1 (Θ q.1))
          (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1))))))
      {e₁ e₃ e₄ : ℝ} (_he₁ : 0 ≤ e₁) (_he₃ : 0 ≤ e₃) (_he₄ : 0 ≤ e₄)
      (_H1 : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
        (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
        ¬ (c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) ≤
            gramDet (T₁ p.2.1 p.2.2 * Mf p.2.1 (Θ p.2.1)) ∧
          ∀ x, eucl x ≤ C * Real.exp ((1 + ε) * m) * eucl (T₁ p.2.1 p.2.2 *ᵥ x))} ≤
          ENNReal.ofReal e₁)
      -- Lemma 11.4 in place of `H3`
      (Zp : Type) [MeasurableSpace Zp] (cw : SL(2, ℝ) → Zp → ℝ)
      (Φ : (Z → P) → Z × ℝ → Zp) (_hΦ : ∀ Θ : Z → P, Measurable Θ → Measurable (Φ Θ))
      {N : ℕ} (_hN : (N : ℝ) = (L - 1) * m) {εg ε' eg ee : ℝ}
      (_hgrowth : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
        (unifShear.prod ((ν.prod unifStep).map (Φ Θ))).real
          {p : ℝ × Zp | εg * N < |cw (SL2.aSL N * SL2.uSL p.1) p.2 - N * Λ|} ≤ eg)
      (Err : (Z → P) → ℝ × (Z × ℝ) → ℝ)
      (_hpos : ∀ Θ : Z → P, ∀ t z b,
        0 < gramDet (T₁ z b * snocCol (Mf z (Θ z)) (vf z (Θ z) + b • wf z (Θ z))) →
        0 < gramDet (T₂ z b t * (T₁ z b * snocCol (Mf z (Θ z)) (vf z (Θ z) + b • wf z (Θ z)))))
      (_hlink : ∀ Θ : Z → P, ∀ t z b,
        0 < gramDet (T₁ z b * snocCol (Mf z (Θ z)) (vf z (Θ z) + b • wf z (Θ z))) →
        2 * cw (SL2.aSL N * SL2.uSL t) (Φ Θ (z, b)) - 2 * Err Θ (t, (z, b)) ≤
          Real.log (gramDet (T₂ z b t *
            (T₁ z b * snocCol (Mf z (Θ z)) (vf z (Θ z) + b • wf z (Θ z))))) -
          Real.log (gramDet (T₁ z b * snocCol (Mf z (Θ z)) (vf z (Θ z) + b • wf z (Θ z)))))
      (_hErr : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
        (unifShear.prod (ν.prod unifStep)) {p | ε' * N < Err Θ p} ≤ ENNReal.ofReal ee)
      (_hee : 0 ≤ ee)
      (_hslack : Real.log c₄ + 2 * ((L - 1) * m * (Λ - ε)) ≤
        2 * ((L - 1) * m * (Λ - εg - ε')))
      (_he₃' : eg + ee ≤ e₃)
      (_H4 : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
        (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
        ¬ (Real.sqrt (gramDet (T₂ p.2.1 p.2.2 p.1 * T₁ p.2.1 p.2.2 *
            snocCol (Mf p.2.1 (Θ p.2.1)) (wf p.2.1 (Θ p.2.1))))
          ≤ C₅ * Real.exp ((Λ + ε) * (L * m)))} ≤ ENNReal.ofReal e₄)
      {η' : ℝ} (_hη' : 0 < η'),
      ∃ B : Set Z, MeasurableSet B ∧
        ν.real B ≤ 4 * (e₁ + e₃ + e₄ + 4 * Real.exp (-(ε * m))) / η' ∧
        ∀ z, z ∉ B → ∀ p ∈ S, (volume {s : ℝ | s ∈ Icc (-1 : ℝ) 1 ∧
          Real.sqrt (gramDet (T z s * snocCol (Mf z p) (vf z p + s • wf z p))) <
            Real.exp (Λ * (L * m) - D * m)}).toReal ≤ η' := by
  obtain ⟨m₀, hm₀⟩ := rel_two_interval_simultaneous (Λ := Λ) (L := L) hc₁ hC hc₄ hC₅ hε hε1 hε2
  refine ⟨m₀, fun m hm Z _ ν _ d i T T₁ T₂ hfac P _ _ _ _ S hS Mf vf wf hM hvw hcont hmeas e₁ e₃
    e₄ he₁ he₃ he₄ H1 Zp _ cw Φ hΦ N hN εg ε' eg ee hgrowth Err hpos hlink hErr hee hslack he₃'
    H4 η' hη' => ?_⟩
  refine hm₀ m hm Z ν T T₁ T₂ hfac P S hS Mf vf wf hM hvw hcont hmeas he₁ he₃ he₄ H1
    (fun Θ hΘ hΘS => ?_) H4 hη'
  have h := h3_of_forward_growth ν cw (Φ Θ) (hΦ Θ hΘ) (R := (L - 1) * m) (ε₀ := ε) hN
    (hgrowth Θ hΘ hΘS)
    (fun q => T₁ q.1 q.2 * snocCol (Mf q.1 (Θ q.1)) (vf q.1 (Θ q.1) + q.2 • wf q.1 (Θ q.1)))
    T₂ (Err Θ) (fun t z b => hpos Θ t z b) (fun t z b => hlink Θ t z b) (hErr Θ hΘ hΘS) hee
    hc₄ hslack
  refine h.trans (ENNReal.ofReal_le_ofReal he₃')

end H3b

end StageRelV6
end RationalBilliards
