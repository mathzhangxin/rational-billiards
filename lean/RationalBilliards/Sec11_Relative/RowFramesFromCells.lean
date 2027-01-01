/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.MessageKeys

/-!
# The row frames of the relative stage from the cells of the planes

Two sources with one message have planes in one cell of side `c e^{-j}`, hence at distance at most
a multiple of it, and the current row lies in the plane (`RowOk`): the frames for the row packing
of Section 11.4 follow (tex 4865–4925).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal

namespace RationalBilliards
namespace Sat13Rel

open StageCodingV3 StratumCharts StageChartsV2 ExperimentCore DiscreteAssembly StratumDisc
  StageIncV3 ChartRestStage GridAtStage Sat11Com StageTestsV4 StageGoodBlocks StageDiscV7
      StageMixedV7 RelLists76

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **What the message cells and the planes give for the rows** (D/G; tex 3600–3612, 2821) -/
def RowOk (S : Skeleton K p₀) (c : ℝ) (E : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) : Prop :=
  (∀ N j ω ω', ω ∈ S.Ret N j → ω' ∈ S.Ret N j → S.msg N j ω = S.msg N j ω' →
    ∀ v ∈ E N j ω, distTo (E N j ω') v ≤ (K.d * K.d * side c j) * eucl v) ∧
  ∀ N j ω, ω ∈ S.Ret N j → S.y N j ω ∈ E N j ω

/-- sources with one message have close planes (tex 3600–3612: "fine cells of the planes") -/
theorem MsgCells.plane_gap {S : Skeleton K p₀} {E : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)}
    {c : ℝ} {Nr : ℕ} (R : MsgCells S E c Nr) {N j : ℕ} {ω ω' : S.X} (h : ω ∈ S.Ret N j)
    (h' : ω' ∈ S.Ret N j) (hm : S.msg N j ω = S.msg N j ω') :
    ∀ v ∈ E N j ω, distTo (E N j ω') v ≤ (K.d * K.d * side c j) * eucl v := by
  have hcell : cellZ (side c j) (projCoord rfl (E N j ω')) =
      cellZ (side c j) (projCoord rfl (E N j ω)) := by
    rw [← R.hcl N j ω h, ← R.hcl N j ω' h', hm]
  exact distTo_le_of_projCoord (Sat12Disc.abs_sub_le_of_cellZ (side_pos R.hc j) hcell)

/-- **The row frames besides the bounds of the rows**: the frames of the radicals (D:
`hQ₀, hRf, hperp, hrank`), the bound of the partners' rows (G: `hradA`) and the numbers (C);
`hlate`: "at late visits" (tex 4904–4905), at the start `jl`.

Classes, as for the same fields of `RowGrid`: `hCr, hlate, hτ0, hrowC, hh1, hh2, hCm` (C);
`hQ₀, hRf, hperp, hrank` (D); `hradA` (G) -/
structure RowGridL (S : Skeleton K p₀) (h jl : ℕ) (τ cW : ℝ) (yP : S.Pt → Fin K.d → ℝ)
    (Rf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ) (Good : ℕ → ℕ → S.X → Prop) (Cm : ℝ)
    (J : Matrix (Fin K.d) (Fin K.d) ℝ) (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ))
    (xr : ℕ → ℕ → S.X → Fin K.d → ℝ) (Cx Cy : ℝ) where
  Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ
  hQ₀ : Q₀.transpose * Q₀ = 1
  hRf : ∀ N j ω, Good N j ω → (Rf N j ω).transpose * Rf N j ω = 1
  Crad : ℝ
  hCr : Cy ≤ Crad
  hradA : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
    (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
    a ∈ S.Suc N j ω → eucl (yP a) ≤ Crad
  hperp : ∀ N j ω, Good N j ω → ∀ v ∈ LinearMap.range (Rf N j ω).mulVecLin,
    v ∈ Epl N j ω ∧ ∀ u ∈ Epl N j ω, v ⬝ᵥ J *ᵥ u = 0
  hrank : ∀ N j ω, Good N j ω → ∀ u ∈ Epl N j ω,
    u - (u ⬝ᵥ J *ᵥ S.y N j ω) • xr N j ω + (u ⬝ᵥ J *ᵥ xr N j ω) • S.y N j ω ∈
      LinearMap.range (Rf N j ω).mulVecLin
  cl : ℝ
  hlate : |1 + 4 * entrySum J * Cx * Crad| * (K.d * K.d * side cW jl) ≤
    cl * K.ρb * Real.exp (-(4 * h))
  hτ0 : 0 ≤ τ
  hrowC : 2 * τ + cl * K.ρb * Real.exp (-(4 * h)) * (2 * Crad + τ) <
    K.C₀ * K.ρb * Real.exp (-(4 * h))
  hh1 : cl * K.ρb * Real.exp (-(4 * h)) ≤ 1 / 2
  hh2 : 2 * K.C ^ 2 * cl * K.ρb * Real.exp (-(2 * h)) ≤ 1
  hCm : entrySum J * Cx * Crad ≤ Real.exp Cm

lemma nsq_le_of_eucl {d d' : ℕ} {v : Fin d → ℝ} {w : Fin d' → ℝ} {C : ℝ}
    (h : eucl v ≤ C * eucl w) : nsq v ≤ C ^ 2 * nsq w := by
  have e : ∀ {n : ℕ} (u : Fin n → ℝ), eucl u ^ 2 = nsq u := fun u =>
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_self_nonneg (u i))
  have h2 : eucl v ^ 2 ≤ (C * eucl w) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rwa [mul_pow, e, e] at h2

/-- `RowGrid` with the closeness of the planes, the bounds of the matrices and the row in the plane
proved -/
noncomputable def RowGridL.toRow {S : Skeleton K p₀} {h jl : ℕ} {τ cW : ℝ}
    {yP : S.Pt → Fin K.d → ℝ} {Rf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ}
    {Good : ℕ → ℕ → S.X → Prop} {Cm : ℝ} {J : Matrix (Fin K.d) (Fin K.d) ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {xr : ℕ → ℕ → S.X → Fin K.d → ℝ} {Cx Cy : ℝ}
    (F : RowGridL S h jl τ cW yP Rf Good Cm J Epl xr Cx Cy) (hcW : 0 < cW) (hN : GridNorm S K.C)
    (hR : RowOk S cW Epl)
    (hG : ∀ N j ω, Good N j ω → jl ≤ j ∧ ω ∈ S.Ret N j ∧ ω ∈ S.Ret N (j + h)) :
    Sat10Rel.RowGrid S h τ yP Rf Good Cm J Epl xr Cx Cy where
  Q₀ := F.Q₀
  hQ₀ := F.hQ₀
  hRf := F.hRf
  Crad := F.Crad
  hCr := F.hCr
  hradA := F.hradA
  hyD := fun N j ω h1 => hR.2 N j ω (hG N j ω h1).2.1
  hperp := F.hperp
  hrank := F.hrank
  gD := fun _ j _ => K.d * K.d * side cW j
  hgD0 := fun _ j _ => by have := side_pos hcW j; positivity
  hgapD := fun N j ω ω' h1 h2 hm => hR.1 N j ω ω' (hG N j ω h1).2.1 (hG N j ω' h2).2.1 hm
  cl := F.cl
  hlateD := fun N j ω h1 => by
    have h2 := side_pos hcW j
    have h3 : side cW j ≤ side cW jl := by
      unfold side
      have : ((jl : ℕ) : ℝ) ≤ j := Nat.cast_le.2 (hG N j ω h1).1
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hcW.le
    refine le_trans ?_ F.hlate
    refine mul_le_mul (le_abs_self _) ?_ (by positivity) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  Cn := K.C
  hCn := K.hC
  hA := fun N j ω h1 v => by
    have h2 := (Sat12Disc.eucl_of_norm (K := K) (hN N j h ω (hG N j ω h1).2.1
        (hG N j ω h1).2.2)).1 v
    exact nsq_le_of_eucl h2
  hAi := fun N j ω h1 v => by
    have h2 := (Sat12Disc.eucl_of_norm (K := K) (hN N j h ω (hG N j ω h1).2.1
        (hG N j ω h1).2.2)).2 v
    exact nsq_le_of_eucl h2
  hτ0 := F.hτ0
  hrowC := F.hrowC
  hh1 := F.hh1
  hh2 := F.hh2
  hCm := F.hCm

end Sat13Rel
end RationalBilliards
