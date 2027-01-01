/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.ComplementFrame

/-!
# The data of the absolute plane at a discrete stage

`AbsLow`: the three facts behind `Disc38AbsTest.AbsData` (tex 3067–3082, 3871–3883) which
`Sat6Abs.AbsData.ofStage` uses besides the transversality of the partner planes. `AbsLow.toAbsData`
gives `AbsData` with the complement `L` of `S = D ∩ K` in `D` **constructed** (`Sat6Abs.cplL`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat7DiscAbs

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StratumDisc StratumDisc2 StageTestsV4
  StageDiscV7 NearTwoMesh Disc38AbsTest DiscreteAssembly StageIncV3 Sat6Abs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- **What the absolute plane needs at the retained sources** (`Ret`) **and for their partners**
(`Sc`: the successful partners in the matching cell, which carry the label of the source):
* the dimension `k₂ = dim P` of the absolute planes is a parameter: `k₂ = N - dim F` and
  `dim (D ∩ K) = p + 1 - k₂` is a theorem at the visits (`Sat13Disc.finrank_ker_abs`; it was the
  field `hrk`);
* `κ₂, hlow` (G): `|F c| ≤ κ₂ |π F c|` on the Euclidean complement of `S = D ∩ K` ("Work on the
  compact bounds … with arbitrarily small loss", tex 3081–3083);
* `hSD` (G): the partner plane contains `S = D ∩ K`: a partner in the matching cell has the ergodic
  label of the source, whose relative stabilizer is `S` (tex 2461–2466, 2868–2872);
  `D = span(x, W)` and `W ⊃ S`.  That "`H` factors through `π`, and both maps kill `S`" (tex
  3073–3074) is **proved** from it (`Sat10Len.gIncN_kill`). -/
structure AbsLow (Ret : ℕ → ℕ → Set (unitAreaLocus A)) (h : ℕ)
    (Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)) (k₂ : ℕ) where
  κ₂ : ℝ
  hκ₂ : 0 ≤ κ₂
  hlow : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ c : Fin (p + 1) → ℝ,
    (∀ z, (absProj G * labFrame G P (PlaqueAtlasT.earlyPt P j ω).1) *ᵥ z = 0 → c ⬝ᵥ z = 0) →
    eucl (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) ≤
      κ₂ * eucl ((absProj G * labFrame G P (PlaqueAtlasT.earlyPt P j ω).1) *ᵥ c)
  hSD : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ a ∈ Sc N j ω, ∀ z,
    (absProj G * labFrame G P (PlaqueAtlasT.earlyPt P j ω).1) *ᵥ z = 0 →
      ∃ z', labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ z = labFrame G P a *ᵥ z'

namespace AbsLow

variable {G P} {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {h : ℕ}
  {Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)} {k₂ : ℕ} (Ab : AbsLow G P Ret h Sc k₂)

/-- **`AbsData` from `AbsLow`** and the transversality of the partner planes (`htr`, a conjunct of
the field `hgridG`), at hits on complete components (`Sat6Abs.AbsData.ofStage`). -/
noncomputable def toAbsData (W : ℕ → unitAreaLocus A → ℝ)
    (hrk : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) →
      Module.finrank ℝ (LinearMap.ker (absProj G *
        labFrame G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin) + k₂ = p + 1)
    (hcmp : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) →
      P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC)
    (htr : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ a ∈ Sc N j ω,
      IsUnit (Sat10Len.annL G.V (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1)
        (labFrame G P a)).det) :
    AbsData G P hd W Ret h Sc :=
  AbsData.ofStage G P hd W Ret h Sc hcmp k₂ hrk Ab.κ₂ Ab.hκ₂ Ab.hlow htr Ab.hSD

end AbsLow

end Sat7DiscAbs
end RationalBilliards
