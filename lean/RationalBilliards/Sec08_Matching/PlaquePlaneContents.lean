/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.SuccessorMainTerm

/-!
# What the plaque plane of a visit contains

The stage planes are `D = ℝx + W`, `W = S(η) + ℝy + Ê_ℓ` or `(ℝy + Ê_k)^⊥` (tex 2465, 2497). So the
plane of the label of a visit contains `y`, and at `k = 2n` (`ℓ = 0`) `D ∩ K = S(η)`
("`D = span(x, y, S)` has radical `S`", tex 3484). `StageReads` collects these facts with the
transport of the planes; almost every source has them (`Sec08_Matching/ReadingAlmostSure.lean`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Disc

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  StageTestsV4 DiscreteAssembly StratumDisc StageIncV3 Disc38AbsTest

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ) {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas I.G Wf p) (lab : unitAreaLocus A → Measure (unitAreaLocus A))

/-- (D) the sources whose visits read the stage planes: the planes are transported along the
visits, contain the second row, and at `k = 2n` (`¬ UseFr`) their radical is the relative
stabilizer of the label, of dimension `s` -/
def StageReads (UseFr : Prop) (s : ℕ) : Set (unitAreaLocus A) :=
  {ω | ω ∈ PlaneMoves I.G P ∧
    (∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
      labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1 ∈
        LinearMap.range (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin) ∧
    (¬ UseFr → Module.finrank ℝ (I.relStab (lab ω)) = s ∧
      ∀ j, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j → ∀ c,
      I.G.V.absP (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) = 0 →
        labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c ∈ I.relStab (lab ω))}

/-- **Data for the row frames at `k = 2n`** (tex 3795–3822; `Sat11Row.RowLow` without the frame of
`S(η)`, which is constructed).  the lower bound `1/2` of the pairing of the first row of a
candidate with the second row of its partner (tex 3814–3816: "bounded away from zero, by pairing
with `x_i` in the common patch") is a theorem (`RowNum.hκ`); what is asked is the choice of the
patches of the second rows -/
structure RowNum {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (h : ℕ) (C : ChartRestStage.CodeIn P)
    (γ Rb : ℝ) (Good : ℕ → ℕ → unitAreaLocus A → Prop) where
  /-- (C) the diameter of the patches of the second rows -/
  ρy : ℝ
  /-- (C) "The second rows need only lie in a common small chart" (tex 2841–2842); "Use a common
  small second-row patch" (tex 3063): the labels with the patch index of a candidate have their
  second row close to that of the candidate -/
  hpatch : ∀ N j ω a, Good N j ω → C.pidx a = C.pidx (PlaqueAtlasT.earlyPt P j ω).1 →
    eucl (labRow I.G P a - labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) ≤ ρy
  /-- (C) the patches are small against the bound of the pairing with the first rows -/
  hρy : Sat11Row.CxR I.G hd Rb * ρy ≤ 1 / 2
  /-- (C) `h` large (tex 3816–3822) -/
  hrowC : 4 * Real.exp (-(6 * h)) / (1 / 2) ≤ K.C₀ * K.ρb * Real.exp (-(4 * h))
  /-- (C) `h` large -/
  hg : 2 * (max 1 (K.C * Real.exp h)) ^ 2 *
    (Real.exp (-(6 * h)) / Sat11Row.d0R I.G hd Rb (1 / 2)) ≤ 1
  /-- (C) `h` large -/
  hJ : Rb / Sat11Row.d0R I.G hd Rb (1 / 2) ≤ K.KJ * Real.exp (γ * h)

variable {I P lab}

/-- **the coefficient of `y_i` is bounded away from zero** (tex 3814–3816: "by pairing with `x_i` in
the common patch"): `Ω(x_i, y_i) = 1` and `y'` is close to `y_i` -/
theorem RowNum.hκ {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {h : ℕ}
    {C : ChartRestStage.CodeIn P} {γ Rb : ℝ} {Good : ℕ → ℕ → unitAreaLocus A → Prop}
    (F : RowNum I P hd h C γ Rb Good) {N j : ℕ} {ω : unitAreaLocus A} {a : ℕ × P.𝒜}
    (hG : Good N j ω) (hg : ω ∈ goodAt I.G j)
    (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC)
    (hx : eucl (rows I.G j ω).1 ≤ Rb)
    (ha : C.pidx a = C.pidx (PlaqueAtlasT.earlyPt P j ω).1) :
    1 / 2 ≤ I.G.V.Ωf (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω)
      (labRow I.G P a) := by
  obtain ⟨h1, h2⟩ := stratum_rows I.G P hg hc
  have h3 := Sat11Row.abs_phiR_le I.G hd (x := (rows I.G j ω).1) hx
    (rowCast I.G hd (labRow I.G P a - labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1))
  rw [Sat11Row.phiR_rowCast, StageDiscV7.eucl_rowCast7, map_sub] at h3
  have h4 := (h3.trans (mul_le_mul_of_nonneg_left (F.hpatch N j ω a hG ha)
    (Sat11Row.CxR_nonneg (G := I.G) (hd := hd) Rb))).trans F.hρy
  have h5 : I.G.V.Ωf (rows I.G j ω).1 (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) = 1 := by
    rw [h2]; exact I.G.dev_area _
  rw [h1]
  rw [h5] at h4
  linarith [(abs_le.1 h4).1]

/-- **the row frames of one ergodic label**: the frame is an orthonormal frame of `S(η)` -/
theorem RowNum.toRowLow {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {h : ℕ}
    {C : ChartRestStage.CodeIn P} {γ Rb : ℝ}
    {Good : ℕ → ℕ → unitAreaLocus A → Prop} {Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)}
    (F : RowNum I P hd h C γ Rb Good)
    (hR : ∀ N j ω, Good N j ω → ω ∈ goodAt I.G j ∧
      P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC ∧ eucl (rows I.G j ω).1 ≤ Rb)
    (hSc : ∀ N j ω, Good N j ω → ∀ a ∈ Sc N j ω,
      C.pidx a = C.pidx (PlaqueAtlasT.earlyPt P j ω).1) {η : Measure (unitAreaLocus A)}
    (hη : Module.finrank ℝ (I.relStab η) = K.m - 1)
    (hSD : ∀ N j ω, Good N j ω → ∀ c,
      I.G.V.absP (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) = 0 →
        labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c ∈ I.relStab η) :
    Nonempty (Sat11Row.RowLow I.G P hd h γ Rb Good Sc) := by
  obtain ⟨E, hE, hr⟩ := Sat11Row.exists_frame_of_finrank hη
  refine ⟨{ Sf := E
            κ₀ := 1 / 2
            hSf := hE
            hSfK := fun c => I.relStab_le_K η (hr ▸ ⟨c, rfl⟩)
            hSD := fun N j ω hG c hc => ?_
            hκ₀ := by norm_num
            hκ := fun N j ω a hG ha => F.hκ hG (hR N j ω hG).1 (hR N j ω hG).2.1 (hR N j ω hG).2.2
              (hSc N j ω hG a ha)
            hrowC := F.hrowC
            hg := F.hg
            hJ := F.hJ }⟩
  have h1 := hSD N j ω hG c hc
  rw [← hr] at h1
  obtain ⟨c', hc'⟩ := h1
  exact ⟨c', hc'.symm⟩

/-- **the row frames for each ergodic label** (tex 3591 "conditional on one original ergodic
label", 3814): if the candidates `Good` have the label `ζ` and read the stage planes, the frame of
`S(ζ)` serves; without candidates any label of the stage does -/
theorem RowNum.exists_rowLow {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {h : ℕ}
    {C : ChartRestStage.CodeIn P} {γ Rb : ℝ}
    {Good : ℕ → ℕ → unitAreaLocus A → Prop} {Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)}
    (F : RowNum I P hd h C γ Rb Good)
    (hR : ∀ N j ω, Good N j ω → ω ∈ goodAt I.G j ∧
      P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC ∧ eucl (rows I.G j ω).1 ≤ Rb)
    (hSc : ∀ N j ω, Good N j ω → ∀ a ∈ Sc N j ω,
      C.pidx a = C.pidx (PlaqueAtlasT.earlyPt P j ω).1) {UseFr : Prop} (hU : ¬ UseFr)
    (hne : ∃ η, Module.finrank ℝ (I.relStab η) = K.m - 1) {ζ : Measure (unitAreaLocus A)}
    (hG : ∀ N j ω, Good N j ω → lab ω = ζ ∧ ω ∈ StageReads I P lab UseFr (K.m - 1) ∧
      PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j) :
    Nonempty (Sat11Row.RowLow I.G P hd h γ Rb Good Sc) := by
  by_cases h0 : ∃ N j ω, Good N j ω
  · obtain ⟨N, j, ω, h1⟩ := h0
    obtain ⟨h2, h3, -⟩ := hG N j ω h1
    refine F.toRowLow hR hSc (h2 ▸ (h3.2.2 hU).1) fun N j ω h4 c hc => ?_
    obtain ⟨h5, h6, h7⟩ := hG N j ω h4
    exact h5 ▸ (h6.2.2 hU).2 j h7 c hc
  · obtain ⟨η, hη⟩ := hne
    exact F.toRowLow hR hSc hη fun N j ω h4 => absurd ⟨N, j, ω, h4⟩ h0

end Sat13Disc
end RationalBilliards
