/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.MatchingCells

/-!
# The patch named by a realized message

`first_of_binP`: with the message of `Sat7DiscMsg.PatchLayer`, a realized message names a patch only
when its source is hit by that patch and by no earlier one (Definition 9.1(c)(1), tex 3600–3605).
It
is used by `StageRestGB24F.toGB24` to derive the matching cell of the partners.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat7DiscCell

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StratumSkel StratumDisc
  StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18 Thm18.StratumInputs ChartRestStage
  PatchCharts DiscreteBuilder DiscreteBuilder21 DiscreteBuilder24 Sat7DiscMsg

/-- a value of the code of the first patch names the patch first hit -/
theorem first_of_firstDec {X : Type} {K : ℕ} (H : Fin K → Set X) (c : Fin K → X → ℤ × ℕ) {ω : X}
    {t : ℕ × ℤ × ℕ} (h : firstDec (firstCode H c ω) = some t) :
    ∃ i : Fin K, (i : ℕ) = t.1 ∧ ω ∈ H i ∧ ∀ i' < i, ω ∉ H i' := by
  classical
  by_cases hex : ∃ i, ω ∈ H i
  · have hne : (Finset.univ.filter fun i => ω ∈ H i).Nonempty :=
      ⟨hex.choose, by simpa using hex.choose_spec⟩
    set i := (Finset.univ.filter fun i => ω ∈ H i).min' hne with hi
    have h1 : ω ∈ H i := by simpa using Finset.min'_mem _ hne
    have h2 : ∀ i' < i, ω ∉ H i' := fun i' hlt hH =>
      absurd (Finset.min'_le _ i' (by simpa using hH)) (not_le.2 hlt)
    rw [firstDec_firstCode H c h1 h2] at h
    exact ⟨i, congrArg Prod.fst (Option.some.inj h), h1, h2⟩
  · have h0 : firstCode H c ω = 0 := by
      unfold firstCode
      exact Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hex ⟨i, h.1⟩
    rw [h0] at h
    simp [firstDec] at h

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **A realized message names only the patch first hit** (the hypothesis `hfirst` of
`Sat6Cell.hκcell_of_patches`, Definition 9.1(c)(1)). -/
theorem first_of_binP {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}
    (L : PatchLayer P) (W : ℕ → unitAreaLocus A → ℝ) (Bst : ℝ) (C : CodeIn P)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (N j : ℕ) (ζ ω : unitAreaLocus A)
    (hH : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j) {i : Fin L.Kp}
    {w : ℝ × ℤ × ℕ}
    (h : L.binP C lab ζ (L.sel W Bst N j (PlaqueAtlasT.earlyPt P j ω)) = some (i, w)) :
    ω ∈ patchHs (L.ιp i) (L.Hcp i) j ∧ ∀ i' < i, ω ∉ patchHs (L.ιp i') (L.Hcp i') j := by
  rw [L.sel_earlyPt Bst N j ω hH, PatchLayer.binP, Option.bind_eq_some_iff] at h
  obtain ⟨t, h1, h2⟩ := h
  obtain ⟨i₀, h3, h4, h5⟩ := first_of_firstDec _ _ h1
  have hlt : t.1 < L.Kp := h3 ▸ i₀.2
  rw [dite_eq_left hlt] at h2
  have h6 : (⟨t.1, hlt⟩ : Fin L.Kp) = i := congrArg Prod.fst (Option.some.inj h2)
  have h7 : i₀ = i := by rw [← h6]; exact Fin.ext h3
  rw [← h7]
  exact ⟨h4, h5⟩

end Sat7DiscCell

namespace DiscreteBuilder24

open StratumDisc StratumSkel StratumDisc2 PatchCharts DiscreteBuilder22

section Fibre

variable {X 𝒜 Xs Pt Y Bin : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace Pt]
  [MeasurableSpace Y] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}
  {ι : ℕ → X → 𝒜 × Xs} {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X}
  {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt} {Φ : ℕ → ℕ → X × Pt → Y} {τ : ℕ → X → Y}
  {Rs : ℕ → Set X} {qd : ℕ → X → ℝ} {Cq : ℝ} {j₀ : ℕ}

/-- **"Conditional support on the exact fiber"** (tex 2903–2904) at every hit of a patch: the kernel
`K_m(a, ·)`, before the labels are transported, is carried by the labels with the matching bin of
the
label `a` of the hit, at the integer `m = m_j` of the patch.  It holds for almost every label and
all
integers (`Sat6Cell.ae_expKernel_fiber`). -/
def PatchBranchPre.HitFibre (B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀) : Prop :=
  ∀ N j, ∀ ω ∈ patchHs ι Hc j,
    ∀ᵐ a' ∂(expKernel (outerLaw ρ (ι j) (B.Outer j)).fst (B.ψ N j) (B.hψ N j)
      (patchV W Bst ι Hc N j ω)),
      B.ψ N j (patchV W Bst ι Hc N j ω).1 a' = B.ψ N j (patchV W Bst ι Hc N j ω).1 (ι j ω).1

/-- the patch kernel at a hit is carried by the labels with the stage bins `ψg` of the source at the
integers within one, if the bins of the patch refine `ψg` -/
theorem PatchBranchPre.HitFibre.stage {B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀}
    (h : B.HitFibre) [MeasurableSpace Bin] [MeasurableEq Bin] (N j : ℕ) (ψg : ℤ → Pt → Bin)
    (hψg : ∀ m, Measurable (ψg m))
    (href : ∀ m m' a a', |m' - m| ≤ 1 → B.ψ N j m a' = B.ψ N j m a →
      ψg m' (B.gl a') = ψg m' (B.gl a)) {ω : X} (hω : ω ∈ patchHs ι Hc j) :
    ∀ᵐ b ∂(κ N j (patchV W Bst ι Hc N j ω)), ∀ m', |m' - (patchV W Bst ι Hc N j ω).1| ≤ 1 →
      ψg m' b = ψg m' (B.gl (ι j ω).1) := by
  rw [B.hκ N j]
  exact Sat6Cell.fiber_of_refines _ (B.ψ N j) (B.hψ N j) B.gl B.hgl ψg hψg href (h N j ω hω)

end Fibre

end DiscreteBuilder24
end RationalBilliards
