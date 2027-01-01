/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.GoodBlockFactor
import RationalBilliards.Sec08_Matching.JointTests
import RationalBilliards.Sec10_Mixed.ExperimentObjects

/-!
# The objects of the tests of the mixed case

`MixTestObj`: the planes, vectors and maps of the tests (10.4), (10.5) as functions of the two
labels ("The kernel depends on the labels only … without any depth selection by `x`", tex
4185–4188).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageMixedV6

open StageChartsV2 MixedForecast MixedCase StratumMixed MixedAssembly

/-- the Euclidean model `ℝⁿ` of the spaces of Section 10 -/
abbrev En (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## The tests (10.4), (10.5) as functions of the two labels -/

section Tests

variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsFiniteMeasure ρ] {W : ℕ → Z → ℝ}
  {Bst : ℝ}

/-- **The objects of the tests of Section 10.4, as functions of the two labels** (tex
4281–4290: "Include in the data the original `η`, `S`, `z₀`, both second rows, the source
section and its frame, the earlier lifted positive flags through `ℓ+1`, the chosen `p, p̂`, and
the two scaled maps `H₀, Δ₀`.  All these are functions of the two labels at the prescribed
integer time"), at the visit `j` and the data value `w = ((m, a), a')` of a pair (source
label `a`, partner `a'`), on the Euclidean model `V = ℝⁿ` (D):
* `L₀ = [H₀]_{D̄}` (the scaled graph map read in `V̄/D̄ ≅ ℝʳ`), `Δ₀` (the scaled `Q'`-graph),
  `φ = Ω(·, y)`, the row `x` with `φ(x) = 1`, the generator `g = [p̂]_{D̄}`;
* `α` (a function of the source label alone: "the transported quotient vector and `α` are
  constant on the enlarged source section", tex 4288–4289);
* `yr` the second row of a plaque label (`d₀`-dimensional), `SZ` a frame of `S + ℝz₀` at the
  source label ("Both `S` and `z₀` are fixed at the original ergodic label", tex 4432–4433). -/
structure MixTestObj (D : ChartsR ρ W Bst) (d₀ : ℕ) where
  n : ℕ
  r : ℕ
  L₀ : ℕ → (ℤ × D.𝒜) × D.𝒜 → (En n →L[ℝ] En r)
  Δ₀ : ℕ → (ℤ × D.𝒜) × D.𝒜 → (En n →L[ℝ] En n)
  φ : ℕ → (ℤ × D.𝒜) × D.𝒜 → (En n →L[ℝ] ℝ)
  x : ℕ → (ℤ × D.𝒜) × D.𝒜 → En n
  g : ℕ → (ℤ × D.𝒜) × D.𝒜 → En r
  α : ℕ → D.𝒜 → ℝ
  yr : D.𝒜 → Fin d₀ → ℝ
  sz : ℕ
  SZ : D.𝒜 → Matrix (Fin d₀) (Fin sz) ℝ

/-- **The parameters of the tests** (D): the widths `c, c_r`, the tolerance `τ`, the constants
`C_u, C_w` of "`|u| ≪ r_j`", "`‖w‖ ≪ t_j`" (tex 4305–4317), whether the row test applies
(`top`: `ℓ = 0`, "For `ℓ = 0` include also the row test", tex 4321) and its tolerance `τ_r`. -/
structure MixPar where
  c : ℝ
  cr : ℝ
  τ : ℝ
  Cu : ℝ
  Cw : ℝ
  top : Bool
  τr : ℝ

/-- the scale `d = e^{-j}` of the visit `j` (tex 4135) -/
noncomputable def dj (j : ℕ) : ℝ := Real.exp (-(j : ℝ))

lemma dj_pos (j : ℕ) : 0 < dj j := Real.exp_pos _

namespace MixTestObj

variable {D : ChartsR ρ W Bst} {d₀ : ℕ} (O : MixTestObj D d₀) (T : MixPar)

/-- **the graph tests (10.4)** at the pair `w`, visit `j`: `[H] = (dα) L₀`, `Δ = d Δ₀`,
`r_j = c d |α|`, `t_j = c_r d` -/
def GOK (j : ℕ) (w : (ℤ × D.𝒜) × D.𝒜) : Prop :=
  MixedTests ((dj j * O.α j w.1.2) • O.L₀ j w) (dj j • O.Δ₀ j w) (O.φ j w) (O.x j w) (O.g j w)
    (T.c * dj j * |O.α j w.1.2|) (T.cr * dj j) T.τ T.Cu T.Cw

/-- **the row test (10.5)** `dist(y' - y, S + ℝz₀) ≤ τ_r` (only when `top`, i.e. `ℓ = 0`) -/
def ROK (w : (ℤ × D.𝒜) × D.𝒜) : Prop :=
  T.top = true → ∃ c : Fin O.sz → ℝ, eucl (O.yr w.2 - O.yr w.1.2 - O.SZ w.1.2 *ᵥ c) ≤ T.τr

/-- all tests of Section 10.4 succeed -/
def OK (j : ℕ) (w : (ℤ × D.𝒜) × D.𝒜) : Prop := O.GOK T j w ∧ O.ROK T w

/-- **The success set of the tests (Def. 9.1(d))**: the pairs whose data value passes all tests
of Section 10.4 ("the partners for which … all joint tests succeed", tex 3610–3612). -/
noncomputable def testSuc (N j : ℕ) : Set (Z × D.𝒜) := D.Wq N j ⁻¹' {w | O.OK T j w}

lemma measurableSet_testSuc (hOK : ∀ j, MeasurableSet {w | O.OK T j w}) (N j : ℕ) :
    MeasurableSet (O.testSuc T N j) :=
  D.measurable_Wq N j (hOK j)

end MixTestObj

end Tests

/-! ## Lemma 10.2 at a failing pair of labels, with the actual test objects -/

section Labels

/-- the rate of Lemma 10.1 on the retained growth bounds (`pyt_of_mixed_PYT_rate`):
`C_α (C_P + C_f ‖z₀‖) C_N C_s / c_J · e^{-(λ - μ - 3ε) j}` -/
noncomputable def pytRate (Cα CP Cf Ez CN Cs cJ lam μ ε j : ℝ) : ℝ :=
  Cα * (CP + Cf * Ez) * CN * Cs / cJ * Real.exp (-((lam - μ - 3 * ε) * j))

/-- **The data of Lemma 10.2 (row test (10.5), `ℓ = 0`) at a pair of labels, for the actual rows**
`y` (source) and `y'` (partner), the actual frame `SZ` of `S + ℝz₀` and the tolerance `τ` of
`MixTestObj.ROK`. The fields of `StratumMixed.RowLabel` (classification there), on `V = ℝ^{d₀}`
with `y, y'` the actual rows, except `hfail`, which is derived from the failure of the defined row
test (`toRowLabel`); also `hSZ` (G: `SZ` spans `S + ℝz₀`, "Both `S` and `z₀` are fixed at the
original ergodic label", tex 4432–4433). -/
structure RowLabelP (p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (s : ℝ≥0∞) {d₀ sz : ℕ}
    (y y' : Fin d₀ → ℝ) (SZ : Matrix (Fin d₀) (Fin sz) ℝ) (τ : ℝ) where
  Ω : En d₀ →L[ℝ] En d₀ →L[ℝ] ℝ
  hΩ : ∀ v, Ω v v = 0
  S : Submodule ℝ (En d₀)
  hS : ∀ s ∈ S, ∀ v, Ω s v = 0
  x₀ : En d₀
  z₀ : En d₀
  ph : En d₀
  α : ℝ
  hSZ : ∀ v ∈ (S ⊔ Submodule.span ℝ {z₀} : Submodule ℝ (En d₀)),
    ∃ c : Fin sz → ℝ, WithLp.ofLp v = SZ *ᵥ c
  hxy : Ω x₀ (WithLp.toLp 2 y) = 1
  hmx : Ω (α • ph + z₀) x₀ = 0
  hmy : Ω (α • ph + z₀) (WithLp.toLp 2 y) = 0
  w : Fin (p + 1) → En d₀
  cy : Fin (p + 1) → ℝ
  Cy : ℝ
  hy : WithLp.toLp 2 y = ∑ k, cy k • w k
  hCy : ∑ k, |cy k| ≤ Cy
  a : ℝ
  b : ℝ
  c : ℝ
  ζ : ℝ
  sv : En d₀
  e : En d₀
  hsv : sv ∈ S
  hτ : 0 < τ
  hζ : 0 ≤ ζ
  hζ1 : ζ ≤ 1
  hy' : WithLp.toLp 2 y' - WithLp.toLp 2 y =
    a • x₀ + b • WithLp.toLp 2 y + sv + c • (α • ph + z₀) + e
  hsmall : |c| * |α| * ‖ph‖ + (1 + 2 * ‖Ω‖ * ‖x₀‖ * ‖WithLp.toLp 2 y‖) * ‖e‖ ≤ τ / 2
  hRet : ∀ t ∈ Ret, t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
    Ω (MixedForecast.cubeRow x₀ w t) (WithLp.toLp 2 y) = 1 ∧
    0 < Ω (MixedForecast.cubeRow x₀ w t) (WithLp.toLp 2 y') ∧
    |-Real.log (Ω (MixedForecast.cubeRow x₀ w t) (WithLp.toLp 2 y')) - 0| ≤ ζ
  hbound : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
    ((τ / 2) / (‖x₀‖ * Cy + ‖WithLp.toLp 2 y‖ + 1))) ≤ s

/-- the failure of the defined row test gives the distance of (10.5) -/
theorem infDist_of_not_rowTest {d₀ sz : ℕ} {y y' : Fin d₀ → ℝ}
    {SZ : Matrix (Fin d₀) (Fin sz) ℝ} {τ : ℝ} {M : Submodule ℝ (En d₀)}
    (hSZ : ∀ v ∈ M, ∃ c : Fin sz → ℝ, WithLp.ofLp v = SZ *ᵥ c)
    (hfail : ¬ ∃ c : Fin sz → ℝ, eucl (y' - y - SZ *ᵥ c) ≤ τ) :
    τ ≤ infDist (WithLp.toLp 2 y' - WithLp.toLp 2 y) (M : Set (En d₀)) := by
  refine (le_infDist ⟨0, M.zero_mem⟩).2 fun v hv => ?_
  obtain ⟨c, hc⟩ := hSZ v hv
  rw [dist_eq_norm]
  have e : WithLp.toLp 2 y' - WithLp.toLp 2 y - v = WithLp.toLp 2 (y' - y - SZ *ᵥ c) := by
    rw [← hc]; rfl
  rw [e, ← eucl_eq_norm]
  by_contra hlt
  exact hfail ⟨c, (not_le.1 hlt).le⟩

/-- **`RowLabel` from the data at a pair of labels where the defined row test fails** -/
noncomputable def RowLabelP.toRowLabel {p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)} {s : ℝ≥0∞}
    {d₀ sz : ℕ} {y y' : Fin d₀ → ℝ} {SZ : Matrix (Fin d₀) (Fin sz) ℝ} {τ : ℝ}
    (G : RowLabelP p Ret s y y' SZ τ)
    (hfail : ¬ ∃ c : Fin sz → ℝ, eucl (y' - y - SZ *ᵥ c) ≤ τ) : RowLabel p Ret s where
  V := En d₀
  Ω := G.Ω
  hΩ := G.hΩ
  S := G.S
  hS := G.hS
  x₀ := G.x₀
  y := WithLp.toLp 2 y
  z₀ := G.z₀
  ph := G.ph
  α := G.α
  hxy := G.hxy
  hmx := G.hmx
  hmy := G.hmy
  w := G.w
  cy := G.cy
  Cy := G.Cy
  hy := G.hy
  hCy := G.hCy
  a := G.a
  b := G.b
  c := G.c
  τ := τ
  ζ := G.ζ
  sv := G.sv
  e := G.e
  y' := WithLp.toLp 2 y'
  hsv := G.hsv
  hτ := G.hτ
  hζ := G.hζ
  hζ1 := G.hζ1
  hy' := G.hy'
  hfail := infDist_of_not_rowTest G.hSZ hfail
  hsmall := G.hsmall
  hRet := G.hRet
  hbound := G.hbound

end Labels

/-! ## The builder of a stage of Proposition 10.3 -/

section Builder

open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3 StageLossV4
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77 StageTestsV4

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable (A) in
/-- **the zero depth** (D): the matching integer of (8.4) computed from `W = 0` is `m_j = 0`
(`mj_W0`), so the partner kernel of the experiment depends on the plaque labels only — the
kernel of Section 10.2: "Resample from the unweighted outer labels in these cells.  The kernel
depends on the labels only, so it preserves their outer distribution, without any depth
selection by `x`" (tex 4185–4188). -/
def W0 : ℕ → unitAreaLocus A → ℝ := fun _ _ => 0

omit [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] in
/-- at the zero depth the matching integer vanishes -/
theorem mj_W0 {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {Bst : ℝ}
    (D : ChartsR ρ (W0 A) Bst) (N j : ℕ) (ω : unitAreaLocus A) : D.mj N j ω = 0 := by
  simp [ChartsR.mj, mjOf, matchIdx, W0]

/-- **The skeleton of the experiment of Section 10** (Definition 9.1 pinned, `pinnedSkel`): the
pinned coding on the stage charts at the zero depth, success set the defined tests of Section
10.4 (`testSuc`), retained density with the good-block factor (`K_c ∩ K_g`). -/
noncomputable abbrev mixSkel (I : StratumInputs 𝔐 μ)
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
    {K : MixedConstants} (hd : K.dc.d = I.G.V.dV) {E : Set (unitAreaLocus A)}
    (hE : MeasurableSet E) {d₀ : ℕ} (O : MixTestObj (stageCR P ν hνM hνC lab S R) d₀)
    (Tp : MixPar) (hOK : ∀ j, MeasurableSet {w | O.OK Tp j w})
    {Gb : ℕ → Set (unitAreaLocus A)} (hGbm : ∀ j, MeasurableSet (Gb j)) (jl : ℕ)
    {Kc : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKc : MeasurableSet Kc)
    {Gs : Set (unitAreaLocus A)} (hGs : MeasurableSet Gs)
    {Bad : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hBad : MeasurableSet Bad) :
    Skeleton K.dc (stageMeas ν lab S E).toReal :=
  pinnedSkel I.G hd ν hL hS (stageCR P ν hνM hνC lab S R) cell hcell binOf hbin hE
    (O.testSuc Tp) (O.measurableSet_testSuc Tp hOK)
    (hKc.inter (StageLossV4.ChartsR.measurableSet_Kg (stageCR P ν hνM hνC lab S R) hGbm jl))
    hGs hBad

variable {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {K : MixedConstants} {Irt lamI lamJ γ bud : ℝ} {h : ℕ}
  {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {dw' dq' : ℕ} {Dm : Measure (unitAreaLocus A) → I.CoordData dw' dq'} {UseFr : Prop}

end Builder

end StageMixedV6
end RationalBilliards
