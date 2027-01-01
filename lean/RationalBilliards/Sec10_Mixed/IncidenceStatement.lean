import RationalBilliards.Sec07_Leaves.GeometricData
import RationalBilliards.Sec10_Mixed.Assembly
import RationalBilliards.Sec09_Counting.IncidencePerVisit

/-!
# Lemma 9.2 along the enlarged planes: the statement for the mixed case

`EnlInc`: the incidence estimate of Lemma 9.2 on the enlarged sections of Section 10, with the
growth of the volume of `T` still taken on `D` (tex 4408–4416).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace Sat7Mix
open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StageIncV3

/-- **The incidence inputs of Lemma 9.2 on the enlarged sections of Section 10** (tex 3651–3673 for
"the modified planes of Sections 10 and 11, with their indicated determinants", tex 3664–3666).
Parameters: `row j ω` the actual first row at the visit `j`; `Dc j ω` the chart of the plane `D` of
the actual plaque of the source (dimension `p + 1`); `dir j ω` the actual new direction `v̂ + z₀`;
`act T` the action of the matrix `T` on rows. -/
structure EnlInc {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) {p d : ℕ} (N : ℕ)
    (Irt γ lam : ℝ) (row : ℕ → S.X → Fin d → ℝ) (Dc : ℕ → S.X → (Ep p →ₗ[ℝ] (Fin d → ℝ)))
    (dir : ℕ → S.X → Fin d → ℝ) (act : S.𝒯 → ((Fin d → ℝ) →ₗ[ℝ] Vd d)) (ε C₁ : ℝ) where
  /-- (D) the enlarged plaque labels -/
  𝒜e : Type
  [m𝒜e : MeasurableSpace 𝒜e]
  /-- (D) the chart of the enlarged plane `D̃` of a label (coordinates `(t, z)`,
  `t = Ω(·, y)`) -/
  cone : 𝒜e → (Ep (p + 1) →ₗ[ℝ] (Fin d → ℝ))
  /-- (D) the enlarged label of the earlier point and its coordinate in the enlarged section -/
  ple : ℕ → S.X → 𝒜e × (Fin (p + 1) → ℝ)
  /-- (D) the earlier point lies in its enlarged section, at its coordinate: the first row is the
  point `t = 1` of the chart (`x ∈ D̃`, `Ω(x, y) = 1`; tex 2509–2512, 4131–4132) -/
  hrow : ∀ j, ∀ ω ∈ S.Ret N j, cone (ple j ω).1 (cone1 (ple j ω).2) = row j ω
  /-- (D) **the enlarged plane is the paper's**: `D̃ = span(D, v̂ + z₀)` (tex 4120–4124) -/
  hrange : ∀ j, ∀ ω ∈ S.Ret N j, LinearMap.range (cone (ple j ω).1) =
    LinearMap.range (Dc j ω) ⊔ Submodule.span ℝ {dir j ω}
  /-- (D) the constant of the comparison of volumes -/
  Cc : ℝ
  hCc : 0 < Cc
  /-- (G) **"On compact endpoint patches the volume of `T` on `D̃` is comparable to its volume on
  `E_ℓ`"** (tex 4408–4414), the lower bound used, with the volume on `D` in place of that on
  `E_ℓ` (both are the volume on `E_ℓ` up to constants, as `y` and `x` scale inversely) -/
  hcmp : ∀ j, ∀ ω ∈ S.Ret N j, secJac (act (S.retMat j ω) ∘ₗ Dc j ω) ≤
    Cc * secJac (act (S.retMat j ω) ∘ₗ cone (ple j ω).1)
  /-- The inputs of Lemma 9.2 on the enlarged sections, an outer label measure for each visit
  (`Sat6Inc.IncPinnedJ`, classified there); the section volume is Lemma 7.4 "Passing to a new
  family of sections" (tex 2585–2612, 4125–4126); `hrate` reads `Irt ≤ dim D̃ + Λ` -/
  inc : Sat6Inc.IncPinnedJ S N Irt γ lam ple (fun a T => act T ∘ₗ cone a) ε (Cc * C₁)

/-- **Lemma 9.2 on the enlarged sections** (tex 4414–4416: "Thus the incidence exponent is
`D_* + Λ_ℓ`"), with the growth of the volume given on the plane `D` (Lemma 4.2). -/
theorem EnlInc.hinc {K : DiscreteConstants} {p₀ : ℝ} {S : Skeleton K p₀} {p d : ℕ} {N : ℕ}
    {Irt γ lam : ℝ} {row : ℕ → S.X → Fin d → ℝ} {Dc : ℕ → S.X → (Ep p →ₗ[ℝ] (Fin d → ℝ))}
    {dir : ℕ → S.X → Fin d → ℝ} {act : S.𝒯 → ((Fin d → ℝ) →ₗ[ℝ] Vd d)} {ε C₁ : ℝ}
    (D : EnlInc S N Irt γ lam row Dc dir act ε C₁) (hC₁ : 0 < C₁)
    (hJac : ∀ j, ∀ ω ∈ S.Ret N j,
      Real.exp ((lam - ε) * j) ≤ C₁ * secJac (act (S.retMat j ω) ∘ₗ Dc j ω)) :
    ∀ᵐ ζ ∂S.P, ∀ (T : S.𝒯) (j : ℕ),
      S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤
        ENNReal.ofReal (K.Cinc * Real.exp (-((Irt - γ) * j))) := by
  let := D.m𝒜e
  refine D.inc.hinc (mul_pos D.hCc hC₁) fun j ω hω => (hJac j ω hω).trans ?_
  calc C₁ * secJac (act (S.retMat j ω) ∘ₗ Dc j ω)
      ≤ C₁ * (D.Cc * secJac (act (S.retMat j ω) ∘ₗ D.cone (D.ple j ω).1)) :=
        mul_le_mul_of_nonneg_left (D.hcmp j ω hω) hC₁.le
    _ = D.Cc * C₁ * secJac (act (S.retMat j ω) ∘ₗ D.cone (D.ple j ω).1) := by ring

end Sat7Mix

namespace MixRel22

open StageChartsV2
open LabelMeas
open MixedCase MixedAssembly
open Dynamics Moduli StratumCharts StageCodingV3 StageIncV3
open StratumSkel StratumDisc StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18
  Thm18.StratumInputs Meas77
open DiscreteLoss

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {GD : GeomData I} {hdeck : I.G.DeckPermutesComponents}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {hL : LabelData ν lab}
  {S : Set (Measure (unitAreaLocus A))} {hS : MeasurableSet S} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {E : Set (unitAreaLocus A)} {K : MixedConstants} {Irt lamI lamJ γ bud : ℝ}
  {dw dq : ℕ} {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {vscQ : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → ℝ}
  {hvscQm : ∀ η, Measurable (vscQ η)}
  {Bq : Measure (unitAreaLocus A) → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {UseFr : Prop}
  {εb : ℝ≥0∞} {εI Cret lamB Cm : ℝ}
  {Wpos : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {emix : Measure (unitAreaLocus A) → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ}

/-- the action of a flat matrix on row coordinates, with values in the Euclidean row space -/
noncomputable def flatAct (I : StratumInputs 𝔐 μ) (T : FlatT I.G) :
    (Fin I.G.V.dV → ℝ) →ₗ[ℝ] Vd I.G.V.dV :=
  matLin T.mat ∘ₗ (toE I.G.V.dV).toLinearMap

end MixRel22
end RationalBilliards
