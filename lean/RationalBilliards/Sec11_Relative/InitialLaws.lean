/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.WalkAndLabels

/-!
# The initial laws of Lemma 11.4

Every law of planes over `(a_{-M})_* ρ` is admissible for Lemma 11.4 (`RelFlat.admissible_of_base`,
tex 4662), and the base law of the walk is that of `ν` at an earlier time (`basePin`).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace RelFlat

section Adm20

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  RelBundle MixedCase RelForecastTests

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

private lemma stepProd_aSL_neg (j M : ℕ) (hj : j ≤ M) (s : ℕ → ℝ) :
    stepProd j s * SL2.aSL (-(M : ℝ)) =
      SL2.aSL (-((M - j : ℕ) : ℝ)) * SL2.uSL (Real.exp (-2 * (-(M : ℝ))) * shearSum j s) := by
  rw [stepProd_eq, mul_assoc, SL2.uSL_mul_aSL, ← mul_assoc, SL2.aSL_mul, Nat.cast_sub hj]
  congr 2
  ring

/-- **Admissibility of every law of planes over `ρ_M = (a_{-M})_* ρ`** for the walk of
Lemma 11.4 (`N ≤ M` steps): the heights of the walk depend only on the base point, the base
point after `j` steps of `a_1 u_s` started from `(a_{-M})_* ρ` with `ρ` `U`-invariant has law
`(a_{-(M-j)})_* ρ` for every choice of the steps (`a_j u_R a_{-M} = a_{-(M-j)} u_{e^{2M}R}`),
so the bounds of the backward height moments of `ρ` (`hH`) bound the mean heights.  This is
Lemma 11.4's hypothesis "For every initial distribution of `d₀`-planes in `𝓑` over
`ρ_{i+N}`" (tex 4662), proved: the initial plane is arbitrary. -/
theorem admissible_of_base {G : Cover (g := g) (κ := κ) μ} (RW : RelWalk G)
    (ρ : Measure (unitAreaLocus A))
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ)
    (hH : ∀ (M : ℕ) (a : RW.ι),
      ∫⁻ x, RW.F a x ∂(ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) ≤ RW.Cb a)
    (ν₁ : Measure RW.Z) {N M : ℕ} (hNM : N ≤ M)
    (hb : ν₁.map (RelBundle.projW RW.FI _) = ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) :
    RW.Gw.toWalkSetup.Admissible RW.Cb N ν₁ := by
  intro j hj a
  have hX : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  have hπm : Measurable (RelBundle.projW RW.FI ((G.V.N - 2) / 2 + G.V.r)) :=
    (RelBundle.continuous_projW RW.FI _).measurable
  have hFm : Measurable (RW.F a) := (RW.hF a).lsc.measurable
  have hjM : j ≤ M := hj.trans hNM
  calc ∫⁻ p, RW.Gw.toWalkSetup.f a (walk RW.Gw.toWalkSetup.T j p.1 p.2)
        ∂(RW.Gw.toWalkSetup.law ν₁)
      = ∫⁻ p, RW.F a (RelBundle.projW RW.FI _
          (stepProd j (fun i => clamp2 (p.1 i)) • p.2)) ∂(RW.Gw.toWalkSetup.law ν₁) := by
        refine lintegral_congr fun p => ?_
        rw [RW.Gw.walk_toWalkSetup]
        rfl
    _ ≤ ∫⁻ s, ∫⁻ z, RW.F a (RelBundle.projW RW.FI _
          (stepProd j (fun i => clamp2 (s i)) • z)) ∂ν₁ ∂RW.Gw.toWalkSetup.seqMeasure :=
        lintegral_prod_le _
    _ ≤ ∫⁻ _s, RW.Cb a ∂RW.Gw.toWalkSetup.seqMeasure := by
        refine lintegral_mono fun s => ?_
        set h := stepProd j (fun i => clamp2 (s i))
        have e1 : ∫⁻ z, RW.F a (RelBundle.projW RW.FI _ (h • z)) ∂ν₁ =
            ∫⁻ x, RW.F a (h • x) ∂(ν₁.map (RelBundle.projW RW.FI _)) := by
          rw [lintegral_map (f := fun x => RW.F a (h • x)) (hFm.comp (hX h)) hπm]
          refine lintegral_congr fun z => ?_
          rw [RelBundle.projW_smul]
        rw [e1, hb, lintegral_map (f := fun x => RW.F a (h • x)) (hFm.comp (hX h)) (hX _)]
        have e2 : ∀ x : unitAreaLocus A, h • SL2.aSL (-(M : ℝ)) • x =
            SL2.aSL (-((M - j : ℕ) : ℝ)) •
              SL2.uSL (Real.exp (-2 * (-(M : ℝ))) * shearSum j (fun i => clamp2 (s i))) • x := by
          intro x
          rw [← mul_smul, ← mul_smul, stepProd_aSL_neg j M hjM]
        simp only [e2]
        have e3 := lintegral_map (μ := ρ)
          (f := fun x => RW.F a (SL2.aSL (-((M - j : ℕ) : ℝ)) • x))
          (hFm.comp (hX (SL2.aSL (-((M - j : ℕ) : ℝ)))))
          (hX (SL2.uSL (Real.exp (-2 * (-(M : ℝ))) * shearSum j (fun i => clamp2 (s i)))))
        rw [hU] at e3
        rw [← e3, ← lintegral_map hFm (hX _)]
        exact hH (M - j) a
    _ = RW.Cb a := by rw [lintegral_const, measure_univ, mul_one]

/-- **The base law of the walk of Lemma 11.4** (`ρ` in "over `ρ_{i+N}`", tex 4662, with
`ρ_s = (a_{-s})_* ρ`, Lemma 4.1 (tex 895–897)): a `U`-invariant probability measure whose
backward height moments are bounded by the admissibility bounds `Cb` of the walk.  On the
stratum it is **pinned** to `ν` (`Thm18.basePin`: `hU` and `hheight` of Theorem 1.10). -/
structure BaseLaw {G : Cover (g := g) (κ := κ) μ} (RW : RelWalk G) where
  ρ : Measure (unitAreaLocus A)
  hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ
  hH : ∀ (M : ℕ) (a : RW.ι),
    ∫⁻ x, RW.F a x ∂(ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) ≤ RW.Cb a

variable {G : Cover (g := g) (κ := κ) μ}

/-- **`Exc115In` with Lemma 11.4's hypothesis on the initial laws proved**. All fields of
`Exc115In` (same classification and quotes there) except `hadm`; in its place `Mb, hNMb, hbase`
(D): the unrestricted intermediate law is a law of planes over `ρ_{i+N} = (a_{-(i+N)})_* ρ`, `ρ`
the base law `BL` of the walk (on the stratum `ν`, pinned by `Thm18.basePin`). The restriction to
the retained rows is the density domination `hdom` of the forecast data ("with respect to the
original measure of Lemma 11.5"). `toIn` rebuilds `Exc115In`, with `hadm` **proved** by
`admissible_of_base`. -/
structure Exc115InB (RW : RelWalk G) (BL : BaseLaw RW) (Λ D η' : ℝ) (L m d i : ℕ) :
    Type 1 where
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
  /-- (D) the time `i + N` of the base law of the unrestricted intermediate law -/
  Mb : ℕ
  hNMb : N ≤ Mb
  /-- (D) **the unrestricted intermediate law of planes lies over `ρ_{i+N}`**: its base
  marginal is `(a_{-M_b})_* ρ` for the base law `BL.ρ` ("For every initial distribution of
  `d₀`-planes in `𝓑` over `ρ_{i+N}`", tex 4662; "The two base marginals before restrictions
  are `ρ_{i+N}` and `ρ_i`", tex 4686–4687); the planes `Θ` are arbitrary -/
  hbase : ∀ Θ : Z → P, Measurable Θ → (∀ z, Θ z ∈ S) →
    ((ν.prod unifStep).map (Φ Θ)).map (projW RW.FI _) =
      BL.ρ.map fun x => SL2.aSL (-(Mb : ℝ)) • x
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

attribute [instance] Exc115InB.mZ Exc115InB.hν Exc115InB.mP Exc115InB.msP Exc115InB.bP
  Exc115InB.scP

/-- **`Exc115In` from `Exc115InB`**: `hadm` from the base marginal (`admissible_of_base`, with
the `U`-invariance and the backward height bounds of the base law). -/
noncomputable def Exc115InB.toIn {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G}
    {BL : BaseLaw RW} {Λ D η' : ℝ} {L m d i : ℕ} (EI : Exc115InB RW BL Λ D η' L m d i) :
    Exc115In RW Λ D η' L m d i :=
  { EI with
    hadm := fun Θ hΘ hΘS => admissible_of_base RW BL.ρ BL.hU BL.hH _ EI.hNMb
      (EI.hbase Θ hΘ hΘS) }

end Adm20

end RelFlat

namespace Thm18

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups
open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts

section Top20

open Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- **The base law of the walk of Lemma 11.4, pinned**: `ρ = ν`, `U`-invariant by `hU`, with the
backward height bounds `hheight` of Theorem 1.10, which are the admissibility bounds `Cb` of the
pinned walk `relWalkPin` ("`sup_i ∫ f_𝒩 dρ_i < ∞`", tex 1308–1311; "Let `ρ` be `ν` …, and put
`ρ_s = (a_{-s})_* ρ`", tex 895–897). -/
noncomputable def basePin (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    [𝔐.CoverFacts] (x₀ : unitAreaLocus A) {μ : Measure (unitAreaLocus A)}
    (ν : Measure (unitAreaLocus A)) (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (SI : RelFlat.StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r)) :
    RelFlat.BaseLaw (relWalkPin hg hκ 𝔐 x₀ ν hheight I FI SI) where
  ρ := ν
  hU := hU
  hH := fun M a => (hheight a.1 a.2).choose_spec.2 M

end Top20

end Thm18

end RationalBilliards
