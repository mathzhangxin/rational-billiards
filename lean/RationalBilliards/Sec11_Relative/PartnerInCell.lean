/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PatchesConstructed

/-!
# The drawn partners lie in the cell of their source

`PatchAsk.partOk`: the partners drawn by the kernel of a patch of the relative stage lie in the
matching cell of their source, almost surely (tex 2866–2877, 4783–4788).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Rel24

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StratumSkel StratumDisc StratumDisc2
  DiscreteAssembly Thm18 Thm18.StratumInputs LabelMeas PatchCharts DiscreteBuilder21
  DiscreteBuilder24 StageMixedV6 ChartRestStage GeomAtlas GeomCharts Sat10Inc Sat11Com Sat12Rel
  PlaqueLabel StageIncV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {εunc : ℝ≥0∞}
  {Cr : Set (unitAreaLocus A)} {nP : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {P57 : Sat11Rel.Plane57 I.G PS}
  {s : ℕ} {Lo : Sat15Rel.SrcLo I.G PS (stageMeas ν lab S)}

/-- **The drawn partners of the patches of the clause lie in the cell of their source**, see the
module docstring -/
theorem PatchAsk.partOk (Q : PatchAsk D Wf ν S εunc Cr P57 s Lo)
    (F : StageFacts D Wf ν S PS s εunc Cr)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hna : Sat7Rel.SecNoAtom (atl D Wf) (stageMeas ν lab S)) (I7 : Sec7Inputs I.G)
    (hL : LabelData ν lab) : (Q.pt F hνM hνC hna I7 hL).PartOk := by
  classical
  refine ⟨fun _ _ _ _ => rfl, fun N ζ j c hj => ?_⟩
  -- the kernel named in the message of a retained hit
  have key : ∀ ω, lab ω = lab ζ →
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      (∃ i, ω ∈ (Q.pt F hνM hνC hna I7 hL).M.A j i) →
      msgS (stageCR (atl D Wf) ν hνM hνC lab S ((Q.pt F hνM hνC hna I7 hL).Rc.R hna
        (Q.pt F hνM hνC hna I7 hL).Bst)) (Q.pt F hνM hνC hna I7 hL).cell N j ω = c →
      ∃ i : Fin Q.Kp, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ hitP D Wf ν Q.C (Q.Ap i) j ∧
        (Q.pt F hνM hνC hna I7 hL).M.binP N j ζ c =
          some (i, cellBin Q.C (Q.cp i N j) 0 (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) := by
    intro ω h1 h2 h3 h4
    obtain ⟨i, hi, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := Fin Q.Kp))
      {i | ω ∈ (Q.pt F hνM hνC hna I7 hL).M.A j i} h3
    refine ⟨i, hi, ?_⟩
    have h5 := (Q.pt F hνM hνC hna I7 hL).M.hbinP N j ζ i ω h1 h2 hi fun i' h' h6 => hmin i' h6 h'
    rw [h4] at h5
    refine h5.trans (congrArg some (Prod.ext rfl ?_))
    have h6 : mjOf (W0 A) Q.Bst (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j)
        (hitP D Wf ν Q.C (Q.Ap i))) N j ω = 0 := by simp [mjOf, matchIdx, W0]
    have h7 : (Q.pt F hνM hνC hna I7 hL).M.ψp i N j (patchV (W0 A) (Q.pt F hνM hνC hna I7 hL).Bst
        ((Q.pt F hνM hνC hna I7 hL).M.ιp i) ((Q.pt F hνM hνC hna I7 hL).M.Hcp i) N j ω) =
        cellBin Q.C (Q.cp i N j) (mjOf (W0 A) Q.Bst (patchHs
          (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i))) N j ω)
            (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := rfl
    exact h7.trans (by rw [h6])
  by_cases hex : ∃ ω, lab ω = lab ζ ∧
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ (Q.shr F hνM hνC I7 hL).Rc.Rg ∧
      (∃ i, ω ∈ (Q.pt F hνM hνC hna I7 hL).M.A j i) ∧
      msgS (stageCR (atl D Wf) ν hνM hνC lab S ((Q.pt F hνM hνC hna I7 hL).Rc.R hna
        (Q.pt F hνM hνC hna I7 hL).Bst)) (Q.pt F hνM hνC hna I7 hL).cell N j ω = c
  swap
  · exact Eventually.of_forall fun a ω h1 h2 h3 h4 h5 => absurd ⟨ω, h1, h2, h3, h4, h5⟩ hex
  obtain ⟨ω₀, h1, h2, h3, h4, h5⟩ := hex
  obtain ⟨i, hi, hb⟩ := key ω₀ h1 h2 h4 h5
  have hκ : (Q.pt F hνM hνC hna I7 hL).M.κm N ζ j c =
      matchKernel (lawP D Wf ν S Q.C (Q.Ap i) j) (measurable_cellBin Q.C (Q.hcp i N j) 0)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω₀).1 := by
    unfold PatchMsg.κm
    rw [hb]
    rfl
  rw [hκ]
  have hok : Q.CellOK i N j (PlaqueAtlasT.earlyPt (atl D Wf) j ω₀).1 := Q.cellOK_of_mem F hνM hνC
      I7 hL h3 hi
  refine hok.mono fun a ha ω k1 k2 _ k4 k5 => ⟨ha.2, ?_⟩
  obtain ⟨i', hi', hb'⟩ := key ω k1 k2 k4 k5
  rw [hb] at hb'
  have e1 := Option.some_injective _ hb'
  obtain rfl : i = i' := congrArg Prod.fst e1
  have e2 : cellBin Q.C (Q.cp i N j) 0 (PlaqueAtlasT.earlyPt (atl D Wf) j ω₀).1 =
      cellBin Q.C (Q.cp i N j) 0 (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 := congrArg Prod.snd e1
  have e3 := PatchIn.cell_of_match (Q.hcpm i N j) (ha.1.trans e2)
  have hs : 0 < Q.C.cr * Real.exp (-(j : ℝ)) := mul_pos Q.C.hcr (Real.exp_pos _)
  refine Sat13Rel.trans_of_close (K := Sat13Rel.K85 I.G) (hd := rfl) k2.2 ha.2 ?_
    (PatchIn.close_of_cells Q.hr' Q.hgc hs e3)
  -- the side of the cell is small
  have h10 : Q.C.cr * Real.exp (-(j : ℝ)) ≤ Q.C.cr * Real.exp (-(Q.Rc.j₀ : ℝ)) := by
    have : ((Q.Rc.j₀ : ℕ) : ℝ) ≤ j := Nat.cast_le.2 hj
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) Q.C.hcr.le
  have h11 : Q.B85.β ≤ 1 / 2 := by
    have := Q.B85.small.1
    nlinarith [mul_nonneg Q.B85.pos.1 Q.B85.pos.2.1]
  have h12 : (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(j : ℝ))) ≤
      (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(Q.Rc.j₀ : ℝ))) := by gcongr
  have h13 := Q.hcsm
  change (I.G.V.dV : ℝ) * I.G.V.dV * (Q.C.cr * Real.exp (-(j : ℝ))) < 1
  linarith

end Rel24
end RationalBilliards
