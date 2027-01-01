/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteSkeleton
import RationalBilliards.Sec08_Matching.JointTests

/-!
# Lemma 8.8 on one patch, with the joint tests at the actual depth

The joint tests (tex 3324–3331) with the depth of the source (`HOKd`, `OKd`), the forecast of Lemma
8.8 (tex 3333–3580) on a cube patch ("form the hit processes and the integers (8.4) separately in a
finite family of cube patches", tex 3682–3687) with its bound of the proportion
(`forecastP_sF_le`), and the experiment of the patch with the failures charged (`patchVisitOf23`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace DiscreteBuilder23

open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
  StageChartsV2

/-! ## 1. The joint tests with the actual depth -/

section DepthTests

open StageTestsV4

variable {n k g : ℕ}

/-- `NearRank1` is closed jointly in the tolerance and the data -/
theorem isClosed_nearRank1J (Ω : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (B : ℝ) :
    IsClosed {x : ℝ × Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin k) ℝ ×
      Matrix (Fin n) (Fin g) ℝ | NearRank1 Ω B x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2} := by
  set C : Set ((ℝ × Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin k) ℝ ×
      Matrix (Fin n) (Fin g) ℝ) × (Fin g → ℝ)) :=
    ⋂ c : Fin k → ℝ, {q | eucl (q.1.2.2.2.1 *ᵥ c - Ω (q.1.2.1 *ᵥ c) q.1.2.2.1 •
      (q.1.2.2.2.2 *ᵥ q.2)) ≤ q.1.1 * eucl (q.1.2.1 *ᵥ c)}
  have hC : IsClosed C := by
    refine isClosed_iInter fun c => isClosed_le ?_ ?_
    · have hF : Continuous fun q : (ℝ × Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) ×
          Matrix (Fin n) (Fin k) ℝ × Matrix (Fin n) (Fin g) ℝ) × (Fin g → ℝ) =>
          q.1.2.1 *ᵥ c :=
        (continuous_fst.comp (continuous_snd.comp continuous_fst)).matrix_mulVec
          continuous_const
      have hΩ : Continuous fun q : (ℝ × Matrix (Fin n) (Fin k) ℝ × (Fin n → ℝ) ×
          Matrix (Fin n) (Fin k) ℝ × Matrix (Fin n) (Fin g) ℝ) × (Fin g → ℝ) =>
          Ω (q.1.2.1 *ᵥ c) q.1.2.2.1 :=
        Ω.continuous₂.comp (hF.prodMk (continuous_fst.comp (continuous_snd.comp
          (continuous_snd.comp continuous_fst))))
      refine continuous_eucl.comp (Continuous.sub ?_ (hΩ.smul ?_))
      · exact (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
          continuous_fst)))).matrix_mulVec continuous_const
      · exact (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
          continuous_fst)))).matrix_mulVec continuous_snd
    · exact (continuous_fst.comp continuous_fst).mul (continuous_eucl.comp
        ((continuous_fst.comp (continuous_snd.comp continuous_fst)).matrix_mulVec
          continuous_const))
  have h := isClosed_exists_mem_of_isCompact (isCompact_closedBall (0 : Fin g → ℝ) B) hC
  convert h using 1
  ext x
  simp only [mem_ofPred_eq, NearRank1, C, mem_iInter, mem_closedBall_zero_iff]

/-- `NearRank1` is monotone in the tolerance -/
theorem nearRank1_mono {Ω : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} {B ε ε' : ℝ}
    {F : Matrix (Fin n) (Fin k) ℝ} {y : Fin n → ℝ} {M : Matrix (Fin n) (Fin k) ℝ}
    {Cg : Matrix (Fin n) (Fin g) ℝ} (h : NearRank1 Ω B ε F y M Cg) (hε : ε ≤ ε') :
    NearRank1 Ω B ε' F y M Cg := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, ha, fun c => (h c).trans (mul_le_mul_of_nonneg_right hε (eucl_nonneg _))⟩

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst}

/-- **The first graph test with the actual depth** (eq:tests, tex 3324–3331: "`H mod P` is
within `τ c D_j` of a map killing `P ∩ (πy)^⊥` with image in `G^⊥/P` … All spaces in these tests
are computed at the source"): the tolerance is `τ c D_j` with the actual depth
`D_j = e^{-W_j}` of the source ("Let `W_j = -log D_j`", tex 2862), not a function of a matching
integer. -/
def HOKd (O : TestObj D) (T : TestPar) (j : ℕ) (ω : Z) (a' : D.𝒜) : Prop :=
  NearRank1 O.Ω T.B (T.τ * T.c * Real.exp (-W j ω)) (O.F (D.ι j ω).1) (O.yr (D.ι j ω).1)
    (O.Hm ((D.ι j ω).1, a')) (O.Cg (D.ι j ω).1)

/-- **All joint tests succeed, with the actual depth** at the source `ω` and the partner `a'`:
the first graph test `HOKd`, the second graph test and the row test (which do not involve the
depth; `TestObj.DOK`, `TestObj.ROK` at the labels of the source and the partner) -/
def OKd (O : TestObj D) (T : TestPar) (j : ℕ) (ω : Z) (a' : D.𝒜) : Prop :=
  HOKd O T j ω a' ∧ O.DOK T j ((0, (D.ι j ω).1), a') ∧
    (T.top = true → O.ROK T ((0, (D.ι j ω).1), a'))

/-- **The success set of Definition 9.1(d) with the actual depth** ("Its success set in
partner-label space consists of the partners for which the correction of Section 8.3 and all joint
tests succeed", tex 3610–3612).  It does not depend on a matching integer, hence it is the same
for every patch. -/
def testSucD (O : TestObj D) (T : TestPar) (_N j : ℕ) : Set (Z × D.𝒜) :=
  {q | OKd O T j q.1 q.2}

/-- the success set with the actual depth is measurable -/
theorem measurableSet_testSucD (O : TestObj D) (T : TestPar) (N j : ℕ) :
    MeasurableSet (testSucD O T N j) := by
  have ha : Measurable fun q : Z × D.𝒜 => (D.ι j q.1).1 :=
    measurable_fst.comp ((D.hι j).comp measurable_fst)
  have hw : Measurable fun q : Z × D.𝒜 => (((0 : ℤ), (D.ι j q.1).1), q.2) :=
    (measurable_const.prodMk ha).prodMk measurable_snd
  have hH : MeasurableSet {q : Z × D.𝒜 | HOKd O T j q.1 q.2} := by
    have hm : Measurable fun q : Z × D.𝒜 => (T.τ * T.c * Real.exp (-W j q.1),
        O.F (D.ι j q.1).1, O.yr (D.ι j q.1).1, O.Hm ((D.ι j q.1).1, q.2), O.Cg (D.ι j q.1).1) :=
      (measurable_const.mul (Real.measurable_exp.comp ((D.hW j).comp measurable_fst).neg)).prodMk
        ((O.hF.comp ha).prodMk ((O.hyr.comp ha).prodMk
          ((O.hHm.comp (ha.prodMk measurable_snd)).prodMk (O.hCg.comp ha))))
    exact hm (isClosed_nearRank1J O.Ω T.B).measurableSet
  have e : testSucD O T N j = {q : Z × D.𝒜 | HOKd O T j q.1 q.2} ∩
      ((fun q : Z × D.𝒜 => (((0 : ℤ), (D.ι j q.1).1), q.2)) ⁻¹' {w | O.DOK T j w} ∩
        ({_q | T.top = true}ᶜ ∪
          (fun q : Z × D.𝒜 => (((0 : ℤ), (D.ι j q.1).1), q.2)) ⁻¹' {w | O.ROK T w})) := by
    ext q
    simp only [testSucD, OKd, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_union,
      mem_compl_iff]
    tauto
  rw [e]
  exact hH.inter ((hw (O.measurableSet_DOK T j)).inter
    ((MeasurableSet.const _).compl.union (hw (O.measurableSet_ROK T))))

/-- **The test scale of the source with the actual depth**, `ρ_s = c D_j + c_r e^{-j}` (the sum
of the meshes of the two graph tests (eq:tests), `D_j = e^{-W_j}`) -/
noncomputable def testScaleD (W : ℕ → Z → ℝ) (T : TestPar) (_N j : ℕ) (ω : Z) : ℝ :=
  T.c * Real.exp (-W j ω) + T.cr * Real.exp (-(j : ℝ))

omit [MeasurableSpace Z] in
lemma testScaleD_nonneg (W : ℕ → Z → ℝ) {T : TestPar} (hc : 0 ≤ T.c) (hcr : 0 ≤ T.cr)
    (N j : ℕ) (ω : Z) : 0 ≤ testScaleD W T N j ω :=
  add_nonneg (mul_nonneg hc (Real.exp_pos _).le) (mul_nonneg hcr (Real.exp_pos _).le)

end DepthTests

/-! ## 2. The forecasts of one patch, with the tests at the actual depth -/

section PatchForecastD

open StageTestsV4 StageForecastV3 DiscreteBuilder21

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {𝒜p : Type}

/-- **The failing retained pairs of one patch** at the visit `j`: hits of the patch (`H j`)
which are global hits, the joint tests (at the actual depth) fail, and the corrected partner read
in the patch is retained (`Φ ∉ Bad`) -/
def failQ (O : TestObj D) (T : TestPar) (H : ℕ → Set Z) (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs)
    (Bad : Set (D.𝒜 × D.Xs)) (N j : ℕ) (q : Z × D.𝒜) : Prop :=
  q.1 ∈ H j ∧ q.1 ∈ D.Hs j ∧ q ∉ testSucD O T N j ∧ Φ N j q ∉ Bad

/-- the success set charged to the forecast of a patch: the joint tests succeed, or the corrected
partner is discarded, or the source is not a global hit (both charged elsewhere) -/
def sucQ (O : TestObj D) (T : TestPar) (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs)
    (Bad : Set (D.𝒜 × D.Xs)) (N j : ℕ) : Set (Z × D.𝒜) :=
  testSucD O T N j ∪ Φ N j ⁻¹' Bad ∪ (D.Hs j)ᶜ ×ˢ univ

lemma measurableSet_sucQ (O : TestObj D) (T : TestPar) {Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs}
    (hΦ : ∀ N j, Measurable (Φ N j)) {Bad : Set (D.𝒜 × D.Xs)} (hBad : MeasurableSet Bad)
    (N j : ℕ) : MeasurableSet (sucQ O T Φ Bad N j) :=
  ((measurableSet_testSucD O T N j).union ((hΦ N j) hBad)).union
    ((D.measurableSet_Hs j).compl.prod MeasurableSet.univ)

/-- **The inputs of the alternatives of one patch**, on the failing retained pairs of the patch and
with the data `V_j = (m, a)` revealed **in the patch** ("Use `V_j = (a, j, m, a')` in Lemma 8.7",
tex 3369; `m` the integer (8.4) of the patch, tex 3683). -/
structure AltInP (O : TestObj D) (T : TestPar) (H : ℕ → Set Z) (v : ℕ → ℕ → Z → ℤ × 𝒜p)
    (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs) (Bad : Set (D.𝒜 × D.Xs)) where
  M₀ : ℕ
  ζ : ℝ
  Ξ₂ : Type
  [mΞ₂ : PseudoMetricSpace Ξ₂]
  [nΞ₂ : Nonempty Ξ₂]
  srcC : ℕ → Z → Fin O.k → ℝ
  ξ₂ : ℕ → ℕ → Z × D.𝒜 → Ξ₂
  hcov : ∀ N j (w : (ℤ × 𝒜p) × D.𝒜), ∃ S : Finset (ℝ × Ξ₂ × (Fin O.n → ℝ)), S.card ≤ M₀ ∧
    ∀ q, failQ O T H Φ Bad N j q → wq v N j q = w → ∃ c ∈ S, dist (xiOf O srcC ξ₂ N j q) c < ζ

attribute [instance] AltInP.mΞ₂ AltInP.nΞ₂

namespace AltInP

variable {O : TestObj D} {T : TestPar} {H : ℕ → Set Z} {v : ℕ → ℕ → Z → ℤ × 𝒜p}
  {Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs} {Bad : Set (D.𝒜 × D.Xs)} (A : AltInP O T H v Φ Bad)
  {dP : ℕ}

/-- the centres and alternatives of a patch from the cover (`exists_alt_of_cover`) -/
theorem exists_alt (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1))) (N j : ℕ) :
    ∃ (ctr : Fin (A.M₀ + 1) → (ℤ × 𝒜p) × D.𝒜 → ℝ × A.Ξ₂ × (Fin O.n → ℝ))
      (Alt : Fin (A.M₀ + 1) → (ℤ × 𝒜p) × D.𝒜 → Finset (Fin (dP + 1) → Fin (N + 1))),
      (∀ q, failQ O T H Φ Bad N j q → ∃ i, cell N j q.1 ∈ Alt i (wq v N j q)) ∧
      ∀ i w, ∀ c ∈ Alt i w, ∃ q, failQ O T H Φ Bad N j q ∧ wq v N j q = w ∧ cell N j q.1 = c ∧
        dist (xiOf O A.srcC A.ξ₂ N j q) (ctr i w) < A.ζ :=
  exists_alt_of_cover A.M₀ (failQ O T H Φ Bad N j) (fun q => cell N j q.1) (wq v N j)
    (xiOf O A.srcC A.ξ₂ N j) A.ζ (A.hcov N j)

/-- the centres of the balls -/
noncomputable def ctr (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1))) (N j : ℕ) :
    Fin (A.M₀ + 1) → (ℤ × 𝒜p) × D.𝒜 → ℝ × A.Ξ₂ × (Fin O.n → ℝ) :=
  (A.exists_alt cell N j).choose

/-- **the alternatives of the patch**: the cells of the failing retained witnesses of the patch
in each ball, on each fibre of the data revealed in the patch -/
noncomputable def alt (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1))) (N j : ℕ) :
    Fin (A.M₀ + 1) → (ℤ × 𝒜p) × D.𝒜 → Finset (Fin (dP + 1) → Fin (N + 1)) :=
  (A.exists_alt cell N j).choose_spec.choose

theorem alt_wit (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1))) (N j : ℕ)
    (q : Z × D.𝒜) (hq : failQ O T H Φ Bad N j q) :
    ∃ i, cell N j q.1 ∈ A.alt cell N j i (wq v N j q) :=
  (A.exists_alt cell N j).choose_spec.choose_spec.1 q hq

theorem mem_alt (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1))) (N j : ℕ)
    (i : Fin (A.M₀ + 1)) (w : (ℤ × 𝒜p) × D.𝒜) (c : Fin (dP + 1) → Fin (N + 1))
    (hc : c ∈ A.alt cell N j i w) :
    ∃ q, failQ O T H Φ Bad N j q ∧ wq v N j q = w ∧ cell N j q.1 = c ∧
      dist (xiOf O A.srcC A.ξ₂ N j q) (A.ctr cell N j i w) < A.ζ :=
  (A.exists_alt cell N j).choose_spec.choose_spec.2 i w c hc

end AltInP

/-- the labels of a data value of the patch, read as global labels through `gl` -/
def lw (gl : 𝒜p → D.𝒜) (w : (ℤ × 𝒜p) × D.𝒜) : (ℤ × D.𝒜) × D.𝒜 := ((w.1.1, gl w.1.2), w.2)

/-- **The first graph test of a data value of the patch, at the scale `e^{-2} e^{-m}`**: this is
a function of the data `(m, a, a')` revealed in the patch.  A source with
`0 ≤ W_j - m < 2` failing the first graph test with its actual depth `D_j = e^{-W_j}` fails this
one, since `e^{-2} e^{-m} ≤ D_j` ("Use also `e^m D_j ≥ e^{-2}`", tex 3522). -/
def HOKw (O : TestObj D) (T : TestPar) (gl : 𝒜p → D.𝒜) (w : (ℤ × 𝒜p) × D.𝒜) : Prop :=
  NearRank1 O.Ω T.B (T.τ * T.c * (Real.exp (-2) * Real.exp (-(w.1.1 : ℝ)))) (O.F (gl w.1.2))
    (O.yr (gl w.1.2)) (O.Hm (gl w.1.2, w.2)) (O.Cg (gl w.1.2))

variable (H : ℕ → Set Z) (v : ℕ → ℕ → Z → ℤ × 𝒜p) (dP : ℕ)
  (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1)))
  (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs) (Bad : Set (D.𝒜 × D.Xs))

/-- **The inputs of the test field on one patch**: the frame `c₀, cw` of the cube cells of the
patch is a function of the plaque label of the patch (D: "the cell of a hit is the cube cell of its
section coordinate in the affine frame `x = x_*(a) + L𝖴(a)z`", tex 2963–2967, in the patch); the
test objects are read at the global labels `gl a` of the patch labels; the strip input `hH` is
stated for the data value failing `HOKw`; there is no field `hDsc`: the scale relation
`e^m D_j ≥ e^{-2}` is the matching rule of the patch (`hmW`). -/
structure TestsInP (O : TestObj D) (T : TestPar) (A : AltInP O T H v Φ Bad) (P : FcPar)
    (gl : 𝒜p → D.𝒜) where
  hF : ∀ N j q, failQ O T H Φ Bad N j q → ∀ c, O.F (D.ι j q.1).1 *ᵥ c = 0 → c = 0
  hsec : ∀ j ω, ω ∈ D.Hs j → O.Ω (O.F (D.ι j ω).1 *ᵥ A.srcC j ω) (O.yr (D.ι j ω).1) = 1
  c₀ : 𝒜p → Fin O.k → ℝ
  cw : 𝒜p → Fin (dP + 1) → Fin O.k → ℝ
  hcube : ∀ N j ω, ω ∈ H j → ω ∈ D.Hs j → ∃ t ∈ gridCell (N + 1) (cell N j ω),
    A.srcC j ω = c₀ (v N j ω).2 + ∑ i, t i • cw (v N j ω).2 i
  Cb : ℝ
  hCb : 0 < Cb
  hbasis : ∀ N j q, failQ O T H Φ Bad N j q → ∀ c, eucl (O.F (D.ι j q.1).1 *ᵥ c) ≤ 1 →
    ∃ (a₀ : ℝ) (al : Fin (dP + 1) → ℝ),
      c = a₀ • c₀ (v N j q.1).2 + ∑ i, al i • cw (v N j q.1).2 i ∧ |a₀| + ∑ i, |al i| ≤ Cb
  ιΔ : EuclideanSpace ℝ (Fin O.n) →ₗᵢ[ℝ] P.Λ
  CΔ : ℝ
  Cdw : ℝ
  Cyw : ℝ
  hCΔ : ∀ N j q, failQ O T H Φ Bad N j q → ‖(xiOf O A.srcC A.ξ₂ N j q).2.2‖ ≤ CΔ
  hDw : ∀ N j q, failQ O T H Φ Bad N j q → ∀ i,
    eucl (Real.exp (j : ℝ) • (O.Dm ((D.ι j q.1).1, q.2) *ᵥ cw (v N j q.1).2 i)) ≤ Cdw ∧
      |O.Ω (O.F (D.ι j q.1).1 *ᵥ cw (v N j q.1).2 i) (O.yr (D.ι j q.1).1)| ≤ Cyw
  Lκ : ℝ
  hκ : ∀ N j q, failQ O T H Φ Bad N j q →
    0 < O.Ω (O.F (D.ι j q.1).1 *ᵥ A.srcC j q.1) (O.yr q.2) ∧
      |Real.log (O.Ω (O.F (D.ι j q.1).1 *ᵥ A.srcC j q.1) (O.yr q.2))| ≤ Lκ
  cΨ : ℝ
  hcΨ : 0 < cΨ
  hH : ∀ N j, P.N₀ ≤ N → D.j₀ ≤ j → ∀ i w, ¬ HOKw O T gl w →
    (A.alt cell N j i w).Nonempty →
    ∃ (Bl : (Fin O.k → ℝ) →ₗ[ℝ] P.Λ) (a : Fin O.g → ℝ), ‖a‖ ≤ T.B ∧
      (∀ c, cΨ * Real.exp (w.1.1 : ℝ) * eucl (O.Hm (gl w.1.2, w.2) *ᵥ c -
        O.Ω (O.F (gl w.1.2) *ᵥ c) (O.yr (gl w.1.2)) • (O.Cg (gl w.1.2) *ᵥ a)) ≤ ‖Bl c‖) ∧
      ∀ x ∈ remSet (A.alt cell N j i w) (Bl (c₀ w.1.2)) (fun i => Bl (cw w.1.2 i)) P.κg,
        ∃ Tq : ℝ → P.Λ →L[ℝ] P.Λ,
          (∀ v u : P.Λ, ‖v‖ + ‖u‖ = 1 →
            volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧ ‖Tq σ' (v + σ' • u)‖ < P.θg} ≤
              ENNReal.ofReal P.δg) ∧
          ∀ s ∈ Icc (-P.hg) P.hg, x + s • Pi.single 0 1 ∈
              remSet (A.alt cell N j i w) (Bl (c₀ w.1.2)) (fun i => Bl (cw w.1.2 i)) P.κg →
            ‖Tq (s / P.hg) (affineCube (Bl (c₀ w.1.2)) (fun i => Bl (cw w.1.2 i))
              (x + s • Pi.single 0 1))‖ ≤ P.ηg
  hR : ∀ N j, P.N₀ ≤ N → D.j₀ ≤ j → ∀ i w, T.top = true → ¬ O.ROK T (lw gl w) →
    (A.alt cell N j i w).Nonempty →
    RowGeom O P.sR T.Brow T.τr A.ζ Lκ (N + 1) (dP + 1) (c₀ w.1.2) (cw w.1.2) (gl w.1.2) w.2
  hτ : 0 < T.τ
  hc : 0 < T.c
  hcr : 0 < T.cr
  hζ0 : 0 ≤ A.ζ
  hζ1 : A.ζ ≤ 1
  hB : CΔ + A.ζ ≤ T.B
  hσH : P.σ ≤ cΨ * Real.exp (-2) * (T.τ * T.c) / Cb
  hσΔ : P.σ ≤ T.τ * T.cr / Cb
  hκΔ : Real.sqrt O.n * A.ζ + ((dP + 1 : ℕ) : ℝ) * (Cdw + Cyw * (Real.sqrt O.n * (CΔ + A.ζ))) /
    ((P.N₀ + 1 : ℕ) : ℝ) ≤ P.κg

namespace TestsInP

variable {H v dP cell Φ Bad} {O : TestObj D} {T : TestPar} {A : AltInP O T H v Φ Bad}
  {P : FcPar} {gl : 𝒜p → D.𝒜}

private lemma wq_eqP (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (D.ι j ω).1) {N j : ℕ}
    {q : Z × D.𝒜} {w : (ℤ × 𝒜p) × D.𝒜} (hq : q.1 ∈ H j) (hw : wq v N j q = w) :
    (D.ι j q.1).1 = gl w.1.2 ∧ q.2 = w.2 ∧ v N j q.1 = w.1 := by
  subst hw
  exact ⟨(hgl N j q.1 hq).symm, rfl, rfl⟩

private lemma dist_partsP {Ξ₂ : Type} [PseudoMetricSpace Ξ₂] {n : ℕ}
    {x y : ℝ × Ξ₂ × (Fin n → ℝ)} {ζ : ℝ} (h : dist x y < ζ) :
    |x.1 - y.1| < ζ ∧ ‖x.2.2 - y.2.2‖ < ζ := by
  rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff] at h
  rw [Real.dist_eq] at h
  rw [← dist_eq_norm]
  exact ⟨h.1, h.2.2⟩

private lemma eucl_smulP {n : ℕ} (t : ℝ) (u : Fin n → ℝ) : eucl (t • u) = |t| * eucl u := by
  rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

/-- the map `𝖡' x = Δ₀x - Ω(x, y) z₀` of the step "Testing the graph increments" (tex 3510),
in the frame of `D`, placed in `Λ` -/
noncomputable def bD (In : TestsInP H v dP cell Φ Bad O T A P gl) (j : ℕ) (a a' : D.𝒜)
    (z₀ : Fin O.n → ℝ) : (Fin O.k → ℝ) →ₗ[ℝ] P.Λ where
  toFun c := In.ιΔ (WithLp.toLp 2 (Real.exp (j : ℝ) • (O.Dm (a, a') *ᵥ c) -
    O.Ω (O.F a *ᵥ c) (O.yr a) • z₀))
  map_add' c c' := by
    rw [← map_add, ← WithLp.toLp_add]
    congr 2
    have e : O.Ω (O.F a *ᵥ (c + c')) (O.yr a) = O.Ω (O.F a *ᵥ c) (O.yr a) +
        O.Ω (O.F a *ᵥ c') (O.yr a) := by rw [Matrix.mulVec_add, map_add]; rfl
    rw [e, Matrix.mulVec_add, smul_add, add_smul]
    abel
  map_smul' t c := by
    rw [RingHom.id_apply, ← map_smul, ← WithLp.toLp_smul]
    congr 2
    have e : O.Ω (O.F a *ᵥ (t • c)) (O.yr a) = t * O.Ω (O.F a *ᵥ c) (O.yr a) := by
      rw [Matrix.mulVec_smul, map_smul]; rfl
    rw [e, Matrix.mulVec_smul, smul_sub, smul_smul, smul_smul, smul_smul]
    congr 1
    congr 1
    ring

private lemma norm_bD (In : TestsInP H v dP cell Φ Bad O T A P gl) (j : ℕ) (a a' : D.𝒜)
    (z₀ : Fin O.n → ℝ) (c : Fin O.k → ℝ) : ‖In.bD j a a' z₀ c‖ =
      eucl (Real.exp (j : ℝ) • (O.Dm (a, a') *ᵥ c) - O.Ω (O.F a *ᵥ c) (O.yr a) • z₀) := by
  simp only [bD, LinearMap.coe_mk, AddHom.coe_mk, LinearIsometry.norm_map]
  rw [eucl_eq_norm]

/-- **Lemma 8.8 on the patch at an alternative failing the second graph test**: "If `‖𝖡'‖ ≥ σ_τ`,
the strip bound already suffices" (tex 3552) -/
theorem graphAlt_of_not_DOKw (In : TestsInP H v dP cell Φ Bad O T A P gl)
    (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (D.ι j ω).1) {N j : ℕ} (hN : P.N₀ ≤ N)
    (i : Fin (A.M₀ + 1)) (w : (ℤ × 𝒜p) × D.𝒜) (hD : ¬ O.DOK T j (lw gl w))
    (hne : (A.alt cell N j i w).Nonempty) :
    StratumDisc.GraphAlt (Λ := P.Λ) P.σ P.κg P.θg P.δg P.ηg P.hg (A.alt cell N j i w) := by
  obtain ⟨c₁, hc₁⟩ := hne
  obtain ⟨q, hq, hw, -, hd⟩ := A.mem_alt cell N j i w c₁ hc₁
  obtain ⟨ha, -, hv⟩ := wq_eqP hgl hq.1 hw
  set z₀ := (A.ctr cell N j i w).2.2 with hz₀
  have hn0 : 0 ≤ Real.sqrt O.n := Real.sqrt_nonneg _
  have hz : ‖z₀‖ ≤ In.CΔ + A.ζ := by
    have h1 := In.hCΔ N j q hq
    have h2 := (dist_partsP hd).2
    have h3 := norm_sub_norm_le z₀ (xiOf O A.srcC A.ξ₂ N j q).2.2
    rw [norm_sub_rev] at h2
    linarith
  set Bl := In.bD j (gl w.1.2) w.2 z₀ with hBl
  have hbig : P.σ ≤ ‖Bl (In.c₀ w.1.2)‖ ∨ ∃ i, P.σ ≤ ‖Bl (In.cw w.1.2 i)‖ := by
    have hej : Real.exp (-(j : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    have ha0 : ‖Real.exp (-(j : ℝ)) • z₀‖ ≤ T.B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (-(j : ℝ)) * ‖z₀‖ ≤ 1 * ‖z₀‖ :=
            mul_le_mul_of_nonneg_right hej (norm_nonneg _)
        _ ≤ T.B := by linarith [In.hB]
    have hB : ∀ c, Real.exp (j : ℝ) * eucl (O.Dm (gl w.1.2, w.2) *ᵥ c -
        O.Ω (O.F (gl w.1.2) *ᵥ c) (O.yr (gl w.1.2)) •
          ((1 : Matrix (Fin O.n) (Fin O.n) ℝ) *ᵥ (Real.exp (-(j : ℝ)) • z₀))) ≤ ‖Bl c‖ := by
      intro c
      rw [hBl, norm_bD]
      have e : Real.exp (j : ℝ) • (O.Dm (gl w.1.2, w.2) *ᵥ c - O.Ω (O.F (gl w.1.2) *ᵥ c)
          (O.yr (gl w.1.2)) •
          ((1 : Matrix (Fin O.n) (Fin O.n) ℝ) *ᵥ (Real.exp (-(j : ℝ)) • z₀))) =
          Real.exp (j : ℝ) • (O.Dm (gl w.1.2, w.2) *ᵥ c) -
            O.Ω (O.F (gl w.1.2) *ᵥ c) (O.yr (gl w.1.2)) • z₀ := by
        rw [Matrix.one_mulVec, smul_sub, smul_smul, smul_smul, mul_comm (Real.exp (j : ℝ)),
          mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      rw [← e, eucl_smulP, abs_of_pos (Real.exp_pos _)]
    have hε : 0 < T.τ * T.cr * Real.exp (-(j : ℝ)) :=
      mul_pos (mul_pos In.hτ In.hcr) (Real.exp_pos _)
    have hF' := In.hF N j q hq
    have hb' := In.hbasis N j q hq
    rw [ha] at hF' hb'
    rw [hv] at hb'
    have hD' : ¬ NearRank1 O.Ω T.B (T.τ * T.cr * Real.exp (-(j : ℝ))) (O.F (gl w.1.2))
        (O.yr (gl w.1.2)) (O.Dm (gl w.1.2, w.2)) (1 : Matrix (Fin O.n) (Fin O.n) ℝ) := hD
    have h := big_of_not_nearRank1 O.Ω hD' ha0 hF' Bl (Real.exp_pos _) hB
      (In.c₀ w.1.2) (In.cw w.1.2) In.hCb hb' hε
    have e : Real.exp (j : ℝ) * (T.τ * T.cr * Real.exp (-(j : ℝ))) / In.Cb =
        T.τ * T.cr / In.Cb := by
      rw [mul_comm (T.τ * T.cr), ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_mul]
    rw [e] at h
    rcases h with h | ⟨i, h⟩
    · exact Or.inl (In.hσΔ.trans h)
    · exact Or.inr ⟨i, In.hσΔ.trans h⟩
  refine graphAlt_of_strip _ _ hbig _ fun c hc => ?_
  obtain ⟨q', hq', hw', hcq', hd'⟩ := A.mem_alt cell N j i w c hc
  obtain ⟨ha₁, ha₁', hv₁⟩ := wq_eqP hgl hq'.1 hw'
  obtain ⟨t, ht, hsrc⟩ := In.hcube N j q'.1 hq'.1 hq'.2.1
  rw [hcq'] at ht
  rw [hv₁] at hsrc
  refine ⟨t, ht, ?_⟩
  have haff : affineCube (Bl (In.c₀ w.1.2)) (fun i => Bl (In.cw w.1.2 i)) t =
      Bl (A.srcC j q'.1) := by
    rw [hsrc, map_add, map_sum]
    simp only [affineCube, map_smul]
  have hwit : ‖Bl (A.srcC j q'.1)‖ ≤ Real.sqrt O.n * A.ζ := by
    rw [hBl, norm_bD]
    have hs := In.hsec j q'.1 hq'.2.1
    rw [ha₁] at hs
    rw [hs, one_smul]
    have h1 := eucl_le_sqrt_mul_norm ((xiOf O A.srcC A.ξ₂ N j q').2.2 - z₀)
    have h2 := (dist_partsP hd').2
    have e : Real.exp (j : ℝ) • (O.Dm (gl w.1.2, w.2) *ᵥ A.srcC j q'.1) =
        (xiOf O A.srcC A.ξ₂ N j q').2.2 := by
      simp only [xiOf, ha₁, ha₁']
    rw [e]
    nlinarith
  have hcoef : ∀ i, ‖Bl (In.cw w.1.2 i)‖ ≤
      In.Cdw + In.Cyw * (Real.sqrt O.n * (In.CΔ + A.ζ)) := by
    intro i
    rw [hBl, norm_bD]
    obtain ⟨h1, h2⟩ := In.hDw N j q' hq' i
    rw [ha₁, ha₁', hv₁] at h1
    rw [ha₁, hv₁] at h2
    have h3 : eucl z₀ ≤ Real.sqrt O.n * (In.CΔ + A.ζ) :=
      (eucl_le_sqrt_mul_norm z₀).trans (mul_le_mul_of_nonneg_left hz hn0)
    have hy0 : 0 ≤ In.Cyw := (abs_nonneg _).trans h2
    calc eucl (Real.exp (j : ℝ) • (O.Dm (gl w.1.2, w.2) *ᵥ In.cw w.1.2 i) -
          O.Ω (O.F (gl w.1.2) *ᵥ In.cw w.1.2 i) (O.yr (gl w.1.2)) • z₀)
        ≤ eucl (Real.exp (j : ℝ) • (O.Dm (gl w.1.2, w.2) *ᵥ In.cw w.1.2 i)) +
          eucl (O.Ω (O.F (gl w.1.2) *ᵥ In.cw w.1.2 i) (O.yr (gl w.1.2)) • z₀) := by
            rw [sub_eq_add_neg]
            exact (eucl_add_le _ _).trans (by rw [eucl_neg])
      _ ≤ In.Cdw + In.Cyw * (Real.sqrt O.n * (In.CΔ + A.ζ)) := by
            rw [eucl_smulP (O.Ω _ _) z₀]
            exact add_le_add h1 (mul_le_mul h2 h3 (eucl_nonneg _) hy0)
  have hX0 : 0 ≤ In.Cdw + In.Cyw * (Real.sqrt O.n * (In.CΔ + A.ζ)) :=
    (norm_nonneg _).trans (hcoef 0)
  have hsum : (∑ i, ‖Bl (In.cw w.1.2 i)‖) / ((N + 1 : ℕ) : ℝ) ≤
      ((dP + 1 : ℕ) : ℝ) * (In.Cdw + In.Cyw * (Real.sqrt O.n * (In.CΔ + A.ζ))) /
        ((P.N₀ + 1 : ℕ) : ℝ) := by
    have hS : ∑ i, ‖Bl (In.cw w.1.2 i)‖ ≤
        ((dP + 1 : ℕ) : ℝ) * (In.Cdw + In.Cyw * (Real.sqrt O.n * (In.CΔ + A.ζ))) := by
      refine (Finset.sum_le_sum fun i _ => hcoef i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (0 : ℝ) < ((P.N₀ + 1 : ℕ) : ℝ) := by positivity
    have hle : ((P.N₀ + 1 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ hN
    calc (∑ i, ‖Bl (In.cw w.1.2 i)‖) / ((N + 1 : ℕ) : ℝ)
        ≤ ((dP + 1 : ℕ) : ℝ) * (In.Cdw + In.Cyw * (Real.sqrt O.n * (In.CΔ + A.ζ))) /
            ((N + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hS (hpos.le.trans hle)
      _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hX0) hpos hle
  rw [haff]
  linarith [In.hκΔ]

/-- **Lemma 8.8 on the patch at an alternative failing the first graph test**: the bigness comes
from the failure of `HOKw` at the scale `e^{-2} e^{-m}`; then "`e^m · e^{-2}e^{-m} = e^{-2}`"
replaces the input `hDsc`. -/
theorem graphAlt_of_not_HOKw (In : TestsInP H v dP cell Φ Bad O T A P gl)
    (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (D.ι j ω).1) {N j : ℕ} (hN : P.N₀ ≤ N)
    (hj : D.j₀ ≤ j) (i : Fin (A.M₀ + 1)) (w : (ℤ × 𝒜p) × D.𝒜) (hH : ¬ HOKw O T gl w)
    (hne : (A.alt cell N j i w).Nonempty) :
    StratumDisc.GraphAlt (Λ := P.Λ) P.σ P.κg P.θg P.δg P.ηg P.hg (A.alt cell N j i w) := by
  obtain ⟨Bl, a, ha, hBl, htest⟩ := In.hH N j hN hj i w hH hne
  obtain ⟨c₁, hc₁⟩ := hne
  obtain ⟨q, hq, hw, -⟩ := A.mem_alt cell N j i w c₁ hc₁
  obtain ⟨hqa, -, hv⟩ := wq_eqP hgl hq.1 hw
  have hF' := In.hF N j q hq
  have hb' := In.hbasis N j q hq
  rw [hqa] at hF' hb'
  rw [hv] at hb'
  have hlam : 0 < In.cΨ * Real.exp (w.1.1 : ℝ) := mul_pos In.hcΨ (Real.exp_pos _)
  have hε : 0 < T.τ * T.c * (Real.exp (-2) * Real.exp (-(w.1.1 : ℝ))) :=
    mul_pos (mul_pos In.hτ In.hc) (mul_pos (Real.exp_pos _) (Real.exp_pos _))
  have hH' : ¬ NearRank1 O.Ω T.B (T.τ * T.c * (Real.exp (-2) * Real.exp (-(w.1.1 : ℝ))))
      (O.F (gl w.1.2)) (O.yr (gl w.1.2)) (O.Hm (gl w.1.2, w.2)) (O.Cg (gl w.1.2)) := hH
  have h := big_of_not_nearRank1 O.Ω hH' ha hF' Bl hlam hBl (In.c₀ w.1.2)
    (In.cw w.1.2) In.hCb hb' hε
  have hge : P.σ ≤ In.cΨ * Real.exp (w.1.1 : ℝ) *
      (T.τ * T.c * (Real.exp (-2) * Real.exp (-(w.1.1 : ℝ)))) / In.Cb := by
    have e1 : Real.exp (w.1.1 : ℝ) * Real.exp (-(w.1.1 : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have e : In.cΨ * Real.exp (w.1.1 : ℝ) *
        (T.τ * T.c * (Real.exp (-2) * Real.exp (-(w.1.1 : ℝ)))) =
        In.cΨ * Real.exp (-2) * (T.τ * T.c) := by
      calc _ = In.cΨ * Real.exp (-2) * (T.τ * T.c) *
            (Real.exp (w.1.1 : ℝ) * Real.exp (-(w.1.1 : ℝ))) := by ring
        _ = _ := by rw [e1, mul_one]
    rw [e]
    exact In.hσH
  refine ⟨Bl (In.c₀ w.1.2), fun i => Bl (In.cw w.1.2 i), ?_, htest⟩
  rcases h with h | ⟨i, h⟩
  · exact Or.inl (hge.trans h)
  · exact Or.inr ⟨i, hge.trans h⟩

/-- **Lemma 8.8 on the patch at an alternative failing the row test** -/
theorem rowAlt_of_not_ROKw (In : TestsInP H v dP cell Φ Bad O T A P gl)
    (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (D.ι j ω).1) {N j : ℕ} (hN : P.N₀ ≤ N)
    (hj : D.j₀ ≤ j) (i : Fin (A.M₀ + 1)) (w : (ℤ × 𝒜p) × D.𝒜) (htop : T.top = true)
    (hR : ¬ O.ROK T (lw gl w)) (hne : (A.alt cell N j i w).Nonempty) :
    StratumDisc.RowAlt (Fin O.n → ℝ) P.sR (A.alt cell N j i w) := by
  obtain ⟨u, e, κ, δ, CbR, hy, hu, hy', hκ, he, hnd, hCbR, hbasis, hσr, hcoef, hsR⟩ :=
    In.hR N j hN hj i w htop hR hne
  have hR' : ¬ RowOK O.κP T.Brow T.τr (O.F (gl w.1.2)) (O.yr (gl w.1.2)) (O.yr w.2) := hR
  have hfail := infDist_of_not_rowOK O.κP hR' hcoef
  obtain ⟨c₁, hc₁⟩ := hne
  obtain ⟨q, hq, hw, -, hd⟩ := A.mem_alt cell N j i w c₁ hc₁
  set r := (A.ctr cell N j i w).1 with hr
  have hrb : |r| ≤ In.Lκ + A.ζ := by
    have h1 := (In.hκ N j q hq).2
    have h2 := (dist_partsP hd).1
    have h3 : (xiOf O A.srcC A.ξ₂ N j q).1 =
        -Real.log (O.Ω (O.F (D.ι j q.1).1 *ᵥ A.srcC j q.1) (O.yr q.2)) := rfl
    rw [h3] at h2
    rw [abs_lt] at h2
    rw [abs_le] at h1 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨O.Ω, LinearMap.range (O.F (gl w.1.2)).mulVecLin,
    LinearMap.range (O.F (gl w.1.2)).mulVecLin ⊓ LinearMap.ker O.κP, O.yr (gl w.1.2), O.yr w.2,
    u, e, O.F (gl w.1.2) *ᵥ In.c₀ w.1.2, fun i => O.F (gl w.1.2) *ᵥ In.cw w.1.2 i, κ,
    T.τr / Real.sqrt O.n, δ, CbR, r, A.ζ, hy, hu, hy', hκ, he, hnd, hfail, hCbR, hbasis, hσr,
    In.hζ0, In.hζ1, ?_, hsR r hrb⟩
  intro c hc
  obtain ⟨q', hq', hw', hcq', hd'⟩ := A.mem_alt cell N j i w c hc
  obtain ⟨ha₁, ha₁', hv₁⟩ := wq_eqP hgl hq'.1 hw'
  obtain ⟨t, ht, hsrc⟩ := In.hcube N j q'.1 hq'.1 hq'.2.1
  rw [hcq'] at ht
  rw [hv₁] at hsrc
  have hx : O.F (gl w.1.2) *ᵥ In.c₀ w.1.2 + ∑ i, t i • (O.F (gl w.1.2) *ᵥ In.cw w.1.2 i) =
      O.F (D.ι j q'.1).1 *ᵥ A.srcC j q'.1 := by
    rw [hsrc, ha₁, Matrix.mulVec_add, Matrix.mulVec_sum]
    simp only [Matrix.mulVec_smul]
  refine ⟨t, ht, ?_⟩
  rw [hx]
  have hs := In.hsec j q'.1 hq'.2.1
  obtain ⟨hk1, -⟩ := In.hκ N j q' hq'
  rw [ha₁'] at hk1
  refine ⟨by rw [← ha₁]; exact hs, hk1, ?_⟩
  have h2 := (dist_partsP hd').1
  have h3 : (xiOf O A.srcC A.ξ₂ N j q').1 =
      -Real.log (O.Ω (O.F (D.ι j q'.1).1 *ᵥ A.srcC j q'.1) (O.yr q'.2)) := rfl
  rw [h3, ha₁'] at h2
  exact h2.le

/-- **The test field of the forecast of one patch, derived** (Lemma 8.8, "Returning to the
experiment"): every alternative of the patch is a graph-test or a row-test alternative. A nonempty
alternative carries a failing retained witness `q` of the patch; its data value `w = (m, a, a')`
(revealed in the patch) fails `HOKw`, the second graph test or the row test, because the witness
fails the joint tests **at its actual depth**, `HOKw w` implies the first graph test at `q`
(`nearRank1_mono`, from `0 ≤ W_j - m < 2`, the matching rule `hmW` of the patch, i.e.
`e^m D_j ≥ e^{-2}`), and the other two tests depend only on the labels (`hgl`: the label read in
the patch is the global label of the source). -/
theorem tests (In : TestsInP H v dP cell Φ Bad O T A P gl)
    (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (D.ι j ω).1)
    (hmW : ∀ N j ω, ω ∈ H j → 0 ≤ W j ω - (v N j ω).1 ∧ W j ω - (v N j ω).1 < 2) :
    ∀ N j, P.N₀ ≤ N → D.j₀ ≤ j → ∀ i w,
      StratumDisc.GraphAlt (Λ := P.Λ) P.σ P.κg P.θg P.δg P.ηg P.hg (A.alt cell N j i w) ∨
        StratumDisc.RowAlt (Fin O.n → ℝ) P.sR (A.alt cell N j i w) := by
  intro N j hN hj i w
  by_cases hne : (A.alt cell N j i w).Nonempty
  · obtain ⟨c₁, hc₁⟩ := hne
    obtain ⟨q, hq, hw, -⟩ := A.mem_alt cell N j i w c₁ hc₁
    obtain ⟨ha, ha', hv⟩ := wq_eqP hgl hq.1 hw
    have eD : O.DOK T j (lw gl w) = O.DOK T j ((0, (D.ι j q.1).1), q.2) := by
      rw [ha, ha']; rfl
    have eR : O.ROK T (lw gl w) = O.ROK T ((0, (D.ι j q.1).1), q.2) := by
      rw [ha, ha']; rfl
    by_cases hD : O.DOK T j (lw gl w)
    · by_cases hH : HOKw O T gl w
      · have hR : T.top = true ∧ ¬ O.ROK T (lw gl w) := by
          by_contra hcon
          apply hq.2.2.1
          refine ⟨?_, eD ▸ hD, fun ht => ?_⟩
          · have hm := hmW N j q.1 hq.1
            rw [hv] at hm
            have hle : T.τ * T.c * (Real.exp (-2) * Real.exp (-(w.1.1 : ℝ))) ≤
                T.τ * T.c * Real.exp (-W j q.1) := by
              refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg In.hτ.le In.hc.le)
              rw [← Real.exp_add]
              exact Real.exp_le_exp.2 (by linarith [hm.2])
            have h1 := nearRank1_mono hH hle
            show NearRank1 O.Ω T.B (T.τ * T.c * Real.exp (-W j q.1)) (O.F (D.ι j q.1).1)
              (O.yr (D.ι j q.1).1) (O.Hm ((D.ι j q.1).1, q.2)) (O.Cg (D.ι j q.1).1)
            rw [ha, ha']
            exact h1
          · by_contra h
            exact hcon ⟨ht, fun h' => h (eR ▸ h')⟩
        exact Or.inr (In.rowAlt_of_not_ROKw hgl hN hj i w hR.1 hR.2 ⟨c₁, hc₁⟩)
      · exact Or.inl (In.graphAlt_of_not_HOKw hgl hN hj i w hH ⟨c₁, hc₁⟩)
    · exact Or.inl (In.graphAlt_of_not_DOKw hgl hN i w hD ⟨c₁, hc₁⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    exact Or.inl (graphAlt_empty P.hσ.le)

end TestsInP

end PatchForecastD

/-! ## 3. The forecast of a patch, the patch experiment, and the packages of a patch -/

section PatchForecastPkg

open StageTestsV4 StageForecastV3 DiscreteBuilder21

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {𝒜p : Type} [MeasurableSpace 𝒜p]
  (H : ℕ → Set Z) (v : ℕ → ℕ → Z → ℤ × 𝒜p) (dP : ℕ)
  (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1)))
  (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs) (Bad : Set (D.𝒜 × D.Xs))

/-- **The forecast of one patch** (a `DiscreteBuilder21.PatchForecast` for the hit experiment of
the patch): the alternatives `AltInP.alt` of the patch (defined from the cover), the success set
`sucQ` (the joint tests at the actual depth, enlarged by the discarded partners and the sources
which are not global hits), the strip parameters `P`, the measurability `hnm` (D, Lusin–Souslin)
and the test space `ℝ^n` of the rows. -/
noncomputable def forecastP (O : TestObj D) (T : TestPar) (A : AltInP O T H v Φ Bad) (P : FcPar)
    (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜)
    (hnm : ∀ N j c, NullMeasurableSet (wq v N j '' ((sucQ O T Φ Bad N j)ᶜ ∩ (H j ×ˢ univ) ∩
      (fun q : Z × D.𝒜 => cell N j q.1) ⁻¹' {c}))
      ((hitE ρ (fun _ j => H j) v hv κ N j).map (wq v N j))) :
    PatchForecast ρ (fun _ j => H j) v hv κ dP cell (sucQ O T Φ Bad) D.j₀ where
  M₀ := A.M₀
  Alt := A.alt cell
  hnm := hnm
  hwit := fun N j q hq hF => A.alt_wit cell N j q
    ⟨hq, by_contra fun h => hF (Or.inr ⟨h, mem_univ _⟩), fun h => hF (Or.inl (Or.inl h)),
      fun h => hF (Or.inl (Or.inr h))⟩
  Λ := P.Λ
  V := Fin O.n → ℝ
  σ := P.σ
  κg := P.κg
  θg := P.θg
  δg := P.δg
  ηg := P.ηg
  hg := P.hg
  mg := P.mg
  hσ := P.hσ
  hκg := P.hκg
  hhg := P.hhg
  hmg := P.hmg
  hηg := P.hηg
  sR := P.sR
  N₀ := P.N₀

variable {H v dP cell Φ Bad}

/-- **The test field of the forecast of a patch, derived** (`TestsInP.tests`) -/
theorem forecastP_tests {O : TestObj D} {T : TestPar} {A : AltInP O T H v Φ Bad} {P : FcPar}
    {gl : 𝒜p → D.𝒜} (In : TestsInP H v dP cell Φ Bad O T A P gl)
    (hgl : ∀ N j ω, ω ∈ H j → gl (v N j ω).2 = (D.ι j ω).1)
    (hmW : ∀ N j ω, ω ∈ H j → 0 ≤ W j ω - (v N j ω).1 ∧ W j ω - (v N j ω).1 < 2)
    (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜) (hnm) :
    (forecastP H v dP cell Φ Bad O T A P hv κ hnm).Tests :=
  fun N j hN hj i w => In.tests hgl hmW N j hN hj i w

/-- **The proportion bound of the forecast of a patch** -/
theorem forecastP_sF_le {O : TestObj D} {T : TestPar} (A : AltInP O T H v Φ Bad) (P : FcPar)
    (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → Kernel (ℤ × 𝒜p) D.𝒜) (hnm)
    (hδ : 0 ≤ P.δg) (hs : 0 ≤ P.sR) :
    (forecastP H v dP cell Φ Bad O T A P hv κ hnm).sF ≤ ENNReal.ofReal
      ((4 * ((dP + 1 : ℕ) : ℝ) + 4) * P.κg / P.σ + P.mg * P.hg * P.δg + P.sR) := by
  change max (ENNReal.ofReal ((4 * ((dP + 1 : ℕ) : ℝ) + 4) * P.κg / P.σ) +
    P.mg * ENNReal.ofReal (P.hg * P.δg)) (ENNReal.ofReal P.sR) ≤ _
  have h1 : 0 ≤ (4 * ((dP + 1 : ℕ) : ℝ) + 4) * P.κg / P.σ :=
    div_nonneg (mul_nonneg (by positivity) P.hκg.le) P.hσ.le
  have h2 : 0 ≤ (P.mg : ℝ) * P.hg * P.δg :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) P.hhg.le) hδ
  have e : (P.mg : ℝ≥0∞) * ENNReal.ofReal (P.hg * P.δg) =
      ENNReal.ofReal (P.mg * P.hg * P.δg) := by
    rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [e, ← ENNReal.ofReal_add h1 h2]
  exact max_le (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal (by linarith))

end PatchForecastPkg

section Visit23

variable {X 𝒜 Xs Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [MeasurableSpace Xs]
  [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace Pt] [MeasurableSpace Y]

open DiscreteBuilder21

/-- **The experiment of one patch with the forecast charged on the retained global hits**, except
that the forecast `F` of the patch is stated for the success set enlarged by the discarded partners
(`Φ ∈ Bad`, charged to the partner restriction) and by the sources outside `Gs` (a set containing
every source of positive retained density, here the global hits), so the forecast covers only the
failing **retained** pairs of the patch. -/
noncomputable def patchVisitOf23 (ρ : Measure X) [IsProbabilityMeasure ρ] [Nonempty 𝒜]
    (W : ℕ → X → ℝ) (Bst : ℝ) (hBst : 0 < Bst) (ι : ℕ → X → 𝒜 × Xs) (Hc : ℕ → Set (𝒜 × Xs))
    {dP : ℕ} (R : PatchFirstRow ρ W Bst ι Hc (dP + 1))
    (huni : ∀ N j, ∀ᵐ a ∂(hitLaw ρ (ι j) (Hc j)).fst, ∀ c,
      (hitLaw ρ (ι j) (Hc j)).condKernel a (R.cc N j ⁻¹' {c}) =
        (Fintype.card (Fin (dP + 1) → Fin (N + 1)) : ℝ≥0∞)⁻¹)
    (κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt) [∀ N j, IsMarkovKernel (κ N j)]
    (u : ℕ → ℕ → X → ℝ) (hu : ∀ N j, Measurable (u N j))
    (hu01 : ∀ N j ω, u N j ω ∈ Icc (0 : ℝ) 1)
    (huH : ∀ N j ω, u N j ω ≤ (patchHs ι Hc j).indicator 1 ω)
    (SucT : ℕ → ℕ → Set (X × Pt)) (hSucT : ∀ N j, MeasurableSet (SucT N j))
    (Gs : ℕ → ℕ → Set X) (hGs : ∀ N j, MeasurableSet (Gs N j))
    (huG : ∀ N j ω, 0 < u N j ω → ω ∈ Gs N j)
    (τ : ℕ → X → Y) (hτ : ∀ j, Measurable (τ j)) (Φ : ℕ → ℕ → X × Pt → Y)
    (hΦ : ∀ N j, Measurable (Φ N j)) (Bad : Set Y) (hBad : MeasurableSet Bad) (j₀ N₀ : ℕ)
    (Cdom : ℝ≥0∞)
    (hdom : ∀ N j, j₀ ≤ j → (experiment ρ (u N j) (patchV W Bst ι Hc N j)
      (R.measurable_patchV N j) (κ N j)).map (Φ N j) ≤ Cdom • ρ.map (τ j))
    (F : PatchForecast ρ (fun _ j => patchHs ι Hc j) (patchV W Bst ι Hc) R.measurable_patchV κ
      dP R.cell (fun N j => SucT N j ∪ Φ N j ⁻¹' Bad ∪ (Gs N j)ᶜ ×ˢ univ) j₀)
    (ht : F.Tests) (hN₀ : F.N₀ ≤ N₀) (εcpt : ℝ≥0∞)
    (hcpt : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ρ.map (τ j) Bad ≤ N * εcpt) :
    PatchVisit ρ j₀ N₀ where
  Pt := Pt
  𝒱 := ℤ × 𝒜
  Y := Y
  H := fun _ j => patchHs ι Hc j
  hH := fun _ j => R.hι j (R.hHc j)
  u := u
  hu := hu
  hu01 := hu01
  huH := huH
  v := patchV W Bst ι Hc
  hv := R.measurable_patchV
  κ := κ
  Suc := fun N j => SucT N j ∩ (Φ N j ⁻¹' Bad)ᶜ
  hSuc := fun N j => (hSucT N j).inter ((hΦ N j) hBad).compl
  Fpart := fun N j => Φ N j ⁻¹' Bad
  Ffore := fun N j => (SucT N j ∪ Φ N j ⁻¹' Bad ∪ (Gs N j)ᶜ ×ˢ univ)ᶜ
  hFpart := fun N j => (hΦ N j) hBad
  hFfore := fun N j => (((hSucT N j).union ((hΦ N j) hBad)).union
    ((hGs N j).compl.prod MeasurableSet.univ)).compl
  hfail := fun N j _ ω a hu hs => by
    by_cases hb : (ω, a) ∈ Φ N j ⁻¹' Bad
    · exact Or.inl hb
    · refine Or.inr ?_
      simp only [mem_compl_iff, mem_union, mem_prod, mem_univ, and_true, not_or, not_not]
      exact ⟨⟨fun h => hs ⟨h, hb⟩, hb⟩, huG N j ω hu⟩
  τ := τ
  hτ := hτ
  Φ := Φ
  hΦ := hΦ
  Bad := Bad
  hBad := hBad
  hFpart_sub := fun N j => subset_rfl
  Cdom := Cdom
  hdom := hdom
  𝒞 := fun N => Fin (dP + 1) → Fin (N + 1)
  cell := R.cell
  hcell := R.hcell
  eTV := Classical.choose (R.exists_eTV huni)
  htv := (Classical.choose_spec (R.exists_eTV huni)).1
  Rel := fun N j => Classical.choose (exists_rel_patch F (fun _ j => R.hι j (R.hHc j)) R.hcell
    (fun N j => ((hSucT N j).union ((hΦ N j) hBad)).union
      ((hGs N j).compl.prod MeasurableSet.univ)) N j)
  hRel := fun N j => (Classical.choose_spec (exists_rel_patch F (fun _ j => R.hι j (R.hHc j))
    R.hcell (fun N j => ((hSucT N j).union ((hΦ N j) hBad)).union
      ((hGs N j).compl.prod MeasurableSet.univ)) N j)).1
  hFR := fun N j => (Classical.choose_spec (exists_rel_patch F (fun _ j => R.hι j (R.hHc j))
    R.hcell (fun N j => ((hSucT N j).union ((hΦ N j) hBad)).union
      ((hGs N j).compl.prod MeasurableSet.univ)) N j)).2.1
  M₀ := F.M₀
  Alt := F.Alt
  hcover := fun N j => (Classical.choose_spec (exists_rel_patch F (fun _ j => R.hι j (R.hHc j))
    R.hcell (fun N j => ((hSucT N j).union ((hΦ N j) hBad)).union
      ((hGs N j).compl.prod MeasurableSet.univ)) N j)).2.2
  sF := F.sF
  hstrip := fun N j hN hj i w => F.hstrip ht (hN₀.trans hN) hj i w
  Bst := Bst
  hBst := hBst
  nrec := R.nrec
  Crec := R.Crec
  hCrec := R.hCrec
  hrec1 := R.hrec1
  hrec := R.hrec
  εh := R.εh
  Chist := R.Chist
  hChist := R.hChist
  hεh := R.hεh
  hclass := (Classical.choose_spec (R.exists_eTV huni)).2
  εcpt := εcpt
  hcpt := hcpt

end Visit23

/-! ## 4. The packages of a patch and `(M₀ + 1) s_F ≤ ε_F` per patch -/

section PkgP

open StageTestsV4 StageForecastV3 DiscreteBuilder21 Meas77

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ} {D : ChartsR ρ W Bst} {𝒜p : Type} [MeasurableSpace 𝒜p]
  (H : ℕ → Set Z) (v : ℕ → ℕ → Z → ℤ × 𝒜p) (dP : ℕ)
  (cell : (N : ℕ) → ℕ → Z → (Fin (dP + 1) → Fin (N + 1)))
  (Φ : ℕ → ℕ → Z × D.𝒜 → D.𝒜 × D.Xs) (Bad : Set (D.𝒜 × D.Xs))

/-- **The inputs of the test field of a patch without `hF` and `hsec`** (fields of `TestsInP`,
same classification and quotes): on the stratum the frame injectivity `hF` and the section identity
`hsec` at global hits are theorems (`stratum_hF`, `stratum_hsec`). -/
structure TestsInRP (O : TestObj D) (T : TestPar) (A : AltInP O T H v Φ Bad) (P : FcPar)
    (gl : 𝒜p → D.𝒜) where
  c₀ : 𝒜p → Fin O.k → ℝ
  cw : 𝒜p → Fin (dP + 1) → Fin O.k → ℝ
  hcube : ∀ N j ω, ω ∈ H j → ω ∈ D.Hs j → ∃ t ∈ gridCell (N + 1) (cell N j ω),
    A.srcC j ω = c₀ (v N j ω).2 + ∑ i, t i • cw (v N j ω).2 i
  Cb : ℝ
  hCb : 0 < Cb
  hbasis : ∀ N j q, failQ O T H Φ Bad N j q → ∀ c, eucl (O.F (D.ι j q.1).1 *ᵥ c) ≤ 1 →
    ∃ (a₀ : ℝ) (al : Fin (dP + 1) → ℝ),
      c = a₀ • c₀ (v N j q.1).2 + ∑ i, al i • cw (v N j q.1).2 i ∧ |a₀| + ∑ i, |al i| ≤ Cb
  ιΔ : EuclideanSpace ℝ (Fin O.n) →ₗᵢ[ℝ] P.Λ
  CΔ : ℝ
  Cdw : ℝ
  Cyw : ℝ
  hCΔ : ∀ N j q, failQ O T H Φ Bad N j q → ‖(xiOf O A.srcC A.ξ₂ N j q).2.2‖ ≤ CΔ
  hDw : ∀ N j q, failQ O T H Φ Bad N j q → ∀ i,
    eucl (Real.exp (j : ℝ) • (O.Dm ((D.ι j q.1).1, q.2) *ᵥ cw (v N j q.1).2 i)) ≤ Cdw ∧
      |O.Ω (O.F (D.ι j q.1).1 *ᵥ cw (v N j q.1).2 i) (O.yr (D.ι j q.1).1)| ≤ Cyw
  Lκ : ℝ
  hκ : ∀ N j q, failQ O T H Φ Bad N j q →
    0 < O.Ω (O.F (D.ι j q.1).1 *ᵥ A.srcC j q.1) (O.yr q.2) ∧
      |Real.log (O.Ω (O.F (D.ι j q.1).1 *ᵥ A.srcC j q.1) (O.yr q.2))| ≤ Lκ
  cΨ : ℝ
  hcΨ : 0 < cΨ
  hH : ∀ N j, P.N₀ ≤ N → D.j₀ ≤ j → ∀ i w, ¬ HOKw O T gl w →
    (A.alt cell N j i w).Nonempty →
    ∃ (Bl : (Fin O.k → ℝ) →ₗ[ℝ] P.Λ) (a : Fin O.g → ℝ), ‖a‖ ≤ T.B ∧
      (∀ c, cΨ * Real.exp (w.1.1 : ℝ) * eucl (O.Hm (gl w.1.2, w.2) *ᵥ c -
        O.Ω (O.F (gl w.1.2) *ᵥ c) (O.yr (gl w.1.2)) • (O.Cg (gl w.1.2) *ᵥ a)) ≤ ‖Bl c‖) ∧
      ∀ x ∈ remSet (A.alt cell N j i w) (Bl (c₀ w.1.2)) (fun i => Bl (cw w.1.2 i)) P.κg,
        ∃ Tq : ℝ → P.Λ →L[ℝ] P.Λ,
          (∀ v u : P.Λ, ‖v‖ + ‖u‖ = 1 →
            volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧ ‖Tq σ' (v + σ' • u)‖ < P.θg} ≤
              ENNReal.ofReal P.δg) ∧
          ∀ s ∈ Icc (-P.hg) P.hg, x + s • Pi.single 0 1 ∈
              remSet (A.alt cell N j i w) (Bl (c₀ w.1.2)) (fun i => Bl (cw w.1.2 i)) P.κg →
            ‖Tq (s / P.hg) (affineCube (Bl (c₀ w.1.2)) (fun i => Bl (cw w.1.2 i))
              (x + s • Pi.single 0 1))‖ ≤ P.ηg
  hR : ∀ N j, P.N₀ ≤ N → D.j₀ ≤ j → ∀ i w, T.top = true → ¬ O.ROK T (lw gl w) →
    (A.alt cell N j i w).Nonempty →
    RowGeom O P.sR T.Brow T.τr A.ζ Lκ (N + 1) (dP + 1) (c₀ w.1.2) (cw w.1.2) (gl w.1.2) w.2
  hτ : 0 < T.τ
  hc : 0 < T.c
  hcr : 0 < T.cr
  hζ0 : 0 ≤ A.ζ
  hζ1 : A.ζ ≤ 1
  hB : CΔ + A.ζ ≤ T.B
  hσH : P.σ ≤ cΨ * Real.exp (-2) * (T.τ * T.c) / Cb
  hσΔ : P.σ ≤ T.τ * T.cr / Cb
  hκΔ : Real.sqrt O.n * A.ζ + ((dP + 1 : ℕ) : ℝ) * (Cdw + Cyw * (Real.sqrt O.n * (CΔ + A.ζ))) /
    ((P.N₀ + 1 : ℕ) : ℝ) ≤ P.κg

variable {H v dP cell Φ Bad}

/-- `TestsInP` from the reduced inputs and the two proved fields -/
def TestsInRP.toTestsInP {O : TestObj D} {T : TestPar} {A : AltInP O T H v Φ Bad} {P : FcPar}
    {gl : 𝒜p → D.𝒜} (In : TestsInRP H v dP cell Φ Bad O T A P gl)
    (hF : ∀ N j q, failQ O T H Φ Bad N j q → ∀ c, O.F (D.ι j q.1).1 *ᵥ c = 0 → c = 0)
    (hsec : ∀ j ω, ω ∈ D.Hs j → O.Ω (O.F (D.ι j ω).1 *ᵥ A.srcC j ω) (O.yr (D.ι j ω).1) = 1) :
    TestsInP H v dP cell Φ Bad O T A P gl :=
  { In with hF := hF, hsec := hsec }

variable (H v dP cell Φ Bad)
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

variable {H v dP cell Φ Bad}

end PkgP

end DiscreteBuilder23
end RationalBilliards
