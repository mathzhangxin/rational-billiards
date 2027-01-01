/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_ScalarRule

/-!
# Lemma 7.17: the chart direction of the canonical frames is orthogonal to the free directions

Paper: proof of Lemma 7.17, tex 2747–2748: "take the generator `v` of unit quotient norm in its
scalar summand with shortest representative". For the canonical coordinate data
`CanonStageData.coordOfProj` the scalar direction `e` is a column of `P_{W⁺} − P_W`, with `P_W`,
`P_{W⁺}` the Euclidean orthogonal projections of the chart onto `W ⊂ W⁺` (`CanonStageData.e0`,
`FlatGr.projOf`), so it is orthogonal to `W` for the Euclidean product of the chart.

* `dotProduct_sub_proj` (linear algebra): for orthogonal projections `P`, `P'` with
  `range P ≤ range P'`, every vector of `range (P' − P)` is orthogonal to `range P`;
* **`horth_coordOfProj`**: at a centre with `CanonStageData.ProjLink` and good frames
  (`GeomCoords.NFrame`), `vcOf D p ⬝ᵥ w = 0` for every `w ∈ WOf D p`, `D` the canonical data;
* `ae_horth_coordOfProj`: the almost-everywhere form.
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Thm18
namespace Sheets717Orth

open Dynamics Moduli StratumInputs StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr CanonStageData Sheets717ModW Thm18.Sheets717Scalar

set_option linter.unusedSectionVars false

/-- for orthogonal projections `P`, `P'` with `range P ≤ range P'`, the range of `P' − P` is
orthogonal to the range of `P` -/
lemma dotProduct_sub_proj {N : ℕ} {P P' : Matrix (Fin N) (Fin N) ℝ} (hP : IsOrthProj P)
    (hP' : IsOrthProj P')
    (hle : LinearMap.range P.mulVecLin ≤ LinearMap.range P'.mulVecLin)
    {e w : Fin N → ℝ} (he : e ∈ LinearMap.range (P' - P).mulVecLin)
    (hw : w ∈ LinearMap.range P.mulVecLin) : e ⬝ᵥ w = 0 := by
  obtain ⟨c, rfl⟩ := he
  obtain ⟨u, rfl⟩ := hw
  obtain ⟨x, hx⟩ := hle ⟨u, rfl⟩
  simp only [Matrix.mulVecLin_apply] at hx ⊢
  have h1 : P' *ᵥ (P *ᵥ u) = P *ᵥ u := by
    rw [← hx, Matrix.mulVec_mulVec, hP'.idem]
  have h2 : P *ᵥ (P *ᵥ u) = P *ᵥ u := by rw [Matrix.mulVec_mulVec, hP.idem]
  have hT : (P' - P)ᵀ = P' - P := by rw [Matrix.transpose_sub, hP'.symm, hP.symm]
  have h3 : ((P' - P) *ᵥ c) ⬝ᵥ (P *ᵥ u) = c ⬝ᵥ ((P' - P)ᵀ *ᵥ (P *ᵥ u)) := by
    rw [Matrix.dotProduct_mulVec c, Matrix.vecMul_transpose]
  rw [h3, hT, Matrix.sub_mulVec, h1, h2, sub_self]
  simp

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

/-- **`horth` for the canonical coordinate data** ("shortest representative", tex 2747–2748): at a
centre `p` with the link `CanonStageData.ProjLink` between the component projections and the frames
of `W`, `W⁺` (D, (7.3), tex 2470–2476) and good frames (`NFrame`, D), the chart generator
`vcOf D p = e` is orthogonal, for the Euclidean product of the chart, to the free directions
`WOf D p = span (y, A)`: `e` lies in the range of `P_{W⁺} − P_W` (`colFrame_mem`), `y` and the
columns of `A` lie in `W` (`ProjLink`, `frame_of_link`). -/
theorem horth_coordOfProj (GD : GeomData I) {dw dq : ℕ}
    {PW PWp : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPW : Measurable PW)
    (hPWp : Measurable PWp) (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ)
    {Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ}
    {Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ} {p : I.G.Mt}
    (h : ProjLink (I := I) PW PWp Wf Wpf p)
    (hp : NFrame (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) p) :
    ∀ w ∈ WOf (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) p,
      vcOf (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) p ⬝ᵥ w = 0 := by
  have hA := (frame_of_link GD hPW hPWp ιQ h).1
  obtain ⟨hc, h1, h2, hW, hWp, hy, hn⟩ := h
  have heZ : (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).e (Z0 I p) =
      colFrame 1 (projOf (Wpf p) - projOf (Wf p)) *ᵥ (fun _ => 1) := by
    change e0 PW PWp (cn I (Z0 I p)) = _
    rw [cn_Z0, e0, h1, h2]
  have hne : (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).e (Z0 I p) ≠ 0 :=
    e_ne_zero_of_full _ hp.2.1
  have hvc : vcOf (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) p =
      (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).e (Z0 I p) := by
    unfold vcOf
    split_ifs with h0
    · exact absurd h0 hne
    · rfl
  have hAZ : (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).A
      (Zs (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) p) =
      (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).A p := by
    rw [(coordOfProj I GD dw dq PW PWp hPW hPWp ιQ).const_A _ _ hp.comp_Zs]
    exact ofCn_A_Z0 p
  intro w hw
  obtain ⟨u, rfl⟩ := mem_WOf.1 hw
  rw [hvc, heZ]
  refine dotProduct_sub_proj (projOf_mem hW).1 (projOf_mem hWp).1 ?_ (colFrame_mem _ _) ?_
  · rw [range_projOf hW, range_projOf hWp]
    exact hn
  · rw [range_projOf hW, Mw_mulVec, hAZ]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (hA _)
    rw [hp.dev_Zs]
    show (I.G.dev (Z0 I p)).2 ∈ _
    rw [dev_Z0]
    exact Submodule.smul_mem _ _ hy

/-- the almost-everywhere form of `horth_coordOfProj` (the field `horth` of
`Sheets717Stage2.FieldZeroOneRay` for the canonical data) -/
theorem ae_horth_coordOfProj (GD : GeomData I) {dw dq : ℕ}
    {PW PWp : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPW : Measurable PW)
    (hPWp : Measurable PWp) (ιQ : Matrix (Fin I.G.V.dV) (Fin dq) ℝ)
    {Wf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ}
    {Wpf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin (dw + 2)) ℝ} {η : Measure (unitAreaLocus A)}
    (hl : ∀ᵐ p ∂(I.G.lift η), ProjLink (I := I) PW PWp Wf Wpf p)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) p) :
    ∀ᵐ p ∂(I.G.lift η), ∀ w ∈ WOf (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) p,
      vcOf (coordOfProj I GD dw dq PW PWp hPW hPWp ιQ) p ⬝ᵥ w = 0 := by
  filter_upwards [hl, hF] with p h1 h2 using horth_coordOfProj GD hPW hPWp ιQ h1 h2

end Sheets717Orth
end Thm18
end RationalBilliards
