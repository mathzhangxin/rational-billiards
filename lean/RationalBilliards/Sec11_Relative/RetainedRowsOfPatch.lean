/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PlaneOfCentres
import RationalBilliards.Sec11_Relative.GraphDataPair
import RationalBilliards.Sec11_Relative.ForecastRankOne
import RationalBilliards.Sec11_Relative.PencilAtVisit
import RationalBilliards.Sec11_Relative.RadicalJacobian
import RationalBilliards.Sec11_Relative.PartnerRowClose

/-!
# The retained rows of one patch of the relative stage

What a retained row of a pair of plaque labels satisfies: in rank one (`RowGeo`) and in rank at
least two, where the splitting of the centres is the paper's `𝒫 S^{[j]}` (`VisitFree.EP`, tex
4745–4751); Lemmas 11.5 and 11.6 on the patch are stated for such rows (`RelFcInLT`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat7Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open MixRel22 (lwP)

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the dimension of the sections in rank one: `p = 1 + s` -/
theorem dim_rankOne {p s N : ℕ} (hp : p = 1 + s + (N - 2) / 2) (hN : N = 2) : p = 1 + s := by
  subst hN; simpa using hp

/-- the row data at labels without rows, from the bound with the constants of the stage -/
theorem rowData_of_empty' {d mR p kq : ℕ} {sR : ℝ≥0∞} (y y' : Fin d → ℝ)
    (Rf : Matrix (Fin d) (Fin mR) ℝ) {τ κn δ ω Cb : ℝ} (hτ : 0 < τ)
    (dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)) {ζm : ℝ} (hζm : 0 ≤ ζm) (hζ1 : ζm ≤ 1)
    (hκ1 : κn ≤ 1) (hδ : 0 ≤ δ) (hω : 0 ≤ ω) (hκ : 0 ≤ κn)
    (hσ : 0 < κn * (τ - δ) - ω * δ) (hCb : (p : ℝ) + 2 ≤ Cb)
    (hsR : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζm) /
      ((κn * (τ - δ) - ω * δ) / Cb)) ≤ sR) :
    Nonempty (RelRowDataT d mR p ∅ sR y y' Rf τ dsp ζm) := by
  refine Sat6RelStage.rowData_of_empty y y' Rf hτ dsp hζm hζ1 (le_trans ?_ hsR)
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : κn * (τ - δ) - ω * δ ≤ τ := by nlinarith [mul_nonneg hω hδ, mul_nonneg hκ hδ]
  have hp : (0 : ℝ) < (p : ℝ) + 2 := by positivity
  have hCb0 : 0 < Cb := lt_of_lt_of_le hp hCb
  have h2 : (κn * (τ - δ) - ω * δ) / Cb ≤ τ / ((p : ℝ) + 2) := by
    rw [div_le_div_iff₀ hCb0 hp]
    nlinarith
  exact div_le_div_of_nonneg_left (by positivity) (div_pos hσ hCb0) h2

/-! ## Rank one -/

/-- **What a retained row of a pair of plaque labels satisfies in rank one: geometry only** (from
it `RowTies` is proved, `RowGeo.ties`).  All (D) or (G):
* the labels: complete source component, `dim (D ∩ K) = s`, the partner plane is a graph over the
  source plane (`det(FᵀF') ≠ 0`: the partner is in the same cell of `D`, tex 4783–4788), `y ∈ D`,
  `y' ∈ D'` (tex 4503);
* compact bounds (tex 4784–4785): the angle of `D` and `Q` ("compact lift slopes", tex 4861), the
  section basis (tex 2939–2942), `‖y‖, ‖y'‖ ≤ C_Y`, `‖x‖ ≤ C_x`, and `‖H/d‖ ≤ C_G c` on `D` (cells
  of side `cd`, tex 4783–4785);
* `Rf` spans the radical modulo which `D = span(x, y)`; the nondegeneracy of the form on `D` modulo
  the radical (tex 4844–4846) is proved from it (`Sat9Rel.nondeg_of_rank`);
* the row: in the cube and in `D`, `Ω(x, y) = 1`, `Ω(x, y') > 0`, and the displacement read by the
  list model is `(-log Ω(x, y'), Γ(Hx/d))` (tex 4828–4830), written without `Γ`: `Hx/d - ∑ zᵢ bᵢ ∈
  D` ("the identity on `Q` and zero on `D + C_j`", `C_j = 0` in rank one, tex 4529–4530, 4797).
**Not asked any more**: the size of the displacement, `dist(y', D) ≤ δ`, the projection, the
nondegeneracy constant -/
def RowGeo (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cπ Cb Cx CG CY : ℝ) {pc : ℕ}
    (b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a))
    (j : ℕ) (a a' : ℕ × P.𝒜) (x₀ : En K.d) (w : Fin (pc + 1) → En K.d)
    (dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ I.G.V.K - s) → ℝ))
    (t : Fin (pc + 1) → ℝ) : Prop :=
  P.cmp a.2 ∈ I.G.completeC ∧
  Module.finrank ℝ (colSp (coneMatK I.G P hd a) ⊓ Kc I.G hd : Submodule ℝ (En K.d)) = s ∧
  IsUnit ((labFrame I.G P a).transpose * labFrame I.G P a').det ∧
  (∀ v ∈ colSp (coneMatK I.G P hd a), ∀ q ∈ relQ I.G P hd s a, ‖q‖ ≤ Cπ * ‖q + v‖) ∧
  (∀ v ∈ colSp (coneMatK I.G P hd a), ∃ (a₀ : ℝ) (a : Fin (pc + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖) ∧
  (∀ u ∈ colSp (coneMatK I.G P hd a),
    u - (WithLp.ofLp u ⬝ᵥ omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a)) •
        (x₀ + ∑ k, t k • w k) +
      (WithLp.ofLp u ⬝ᵥ omK I.G hd *ᵥ WithLp.ofLp (x₀ + ∑ k, t k • w k)) •
        WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a)) ∈ colSp (Rf a)) ∧
  ‖WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a))‖ ≤ CY ∧
  WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a)) ∈ colSp (coneMatK I.G P hd a) ∧
  WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a')) ∈ colSp (coneMatK I.G P hd a') ∧
  ‖WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a'))‖ ≤ CY ∧
  (∀ v ∈ colSp (coneMatK I.G P hd a), ‖mCLM (relHm I.G P hd j a a') v‖ ≤ CG * c * ‖v‖) ∧
  t ∈ Icc (0 : Fin (pc + 1) → ℝ) 1 ∧
  x₀ + ∑ k, t k • w k ∈ colSp (coneMatK I.G P hd a) ∧ ‖x₀ + ∑ k, t k • w k‖ ≤ Cx ∧
  WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a) = 1 ∧
  0 < WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a') ∧
  (dsp t).1 = -Real.log (WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a')) ∧
  mCLM (relHm I.G P hd j a a') (x₀ + ∑ k, t k • w k) - ∑ i, (dsp t).2.2 i • (b a i : En K.d) ∈
    colSp (coneMatK I.G P hd a)

/-- **`RowGeo` without the slope bound**: in rank one the angle of `D` and `Q` is bounded by the
bounds of the two rows `x, y` (`Sat11Com.hang_rankOne`), so it is not asked -/
def RowGeo0 (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cb Cx CG CY : ℝ) {pc : ℕ}
    (b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a))
    (j : ℕ) (a a' : ℕ × P.𝒜) (x₀ : En K.d) (w : Fin (pc + 1) → En K.d)
    (dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ I.G.V.K - s) → ℝ))
    (t : Fin (pc + 1) → ℝ) : Prop :=
  P.cmp a.2 ∈ I.G.completeC ∧
  Module.finrank ℝ (colSp (coneMatK I.G P hd a) ⊓ Kc I.G hd : Submodule ℝ (En K.d)) = s ∧
  IsUnit ((labFrame I.G P a).transpose * labFrame I.G P a').det ∧
  (∀ v ∈ colSp (coneMatK I.G P hd a), ∃ (a₀ : ℝ) (a : Fin (pc + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖) ∧
  (∀ u ∈ colSp (coneMatK I.G P hd a),
    u - (WithLp.ofLp u ⬝ᵥ omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a)) •
        (x₀ + ∑ k, t k • w k) +
      (WithLp.ofLp u ⬝ᵥ omK I.G hd *ᵥ WithLp.ofLp (x₀ + ∑ k, t k • w k)) •
        WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a)) ∈ colSp (Rf a)) ∧
  ‖WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a))‖ ≤ CY ∧
  WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a)) ∈ colSp (coneMatK I.G P hd a) ∧
  WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a')) ∈ colSp (coneMatK I.G P hd a') ∧
  ‖WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a'))‖ ≤ CY ∧
  (∀ v ∈ colSp (coneMatK I.G P hd a), ‖mCLM (relHm I.G P hd j a a') v‖ ≤ CG * c * ‖v‖) ∧
  t ∈ Icc (0 : Fin (pc + 1) → ℝ) 1 ∧
  x₀ + ∑ k, t k • w k ∈ colSp (coneMatK I.G P hd a) ∧ ‖x₀ + ∑ k, t k • w k‖ ≤ Cx ∧
  WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a) = 1 ∧
  0 < WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a') ∧
  (dsp t).1 = -Real.log (WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a')) ∧
  mCLM (relHm I.G P hd j a a') (x₀ + ∑ k, t k • w k) - ∑ i, (dsp t).2.2 i • (b a i : En K.d) ∈
    colSp (coneMatK I.G P hd a)

open scoped InnerProductSpace in
/-- a vector `∑ zᵢ bᵢ` of `Q` read in the orthonormal basis -/
theorem inner_sum_basis {d k : ℕ} {Q : Submodule ℝ (En d)} (b : OrthonormalBasis (Fin k) ℝ Q)
    (z : Fin k → ℝ) (i : Fin k) : ⟪(b i : En d), ∑ l, z l • (b l : En d)⟫_ℝ = z i := by
  have h : ∑ l, z l • (b l : En d) = ((∑ l, z l • b l : Q) : En d) := by
    simp
  rw [h, ← Submodule.coe_inner, ← b.repr_apply_apply]
  simp [Pi.single_apply]

open scoped InnerProductSpace in
/-- `|z| ≤ ‖Γ(Hx/d)‖ ≤ C_Γ B` (tex 4842: "`‖z_i‖ = O(c)`") -/
theorem norm_coord_le {d k : ℕ} {Q : Submodule ℝ (En d)} (b : OrthonormalBasis (Fin k) ℝ Q)
    {z : Fin k → ℝ} {u : En d} (hz : ∀ i, z i = ⟪(b i : En d), u⟫_ℝ) : ‖z‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [hz i, Real.norm_eq_abs]
  have h1 : ‖(b i : En d)‖ = 1 := b.orthonormal.1 i
  simpa [h1] using abs_real_inner_le_norm (b i : En d) u

/-- **`RowTies` from the geometry of the row**: the size of the displacement (tex 4842) and
`dist(y', D) ≤ δ` (tex 4844) are proved -/
theorem RowGeo.ties {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} {P : PlaqueAtlas I.G Wf p}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} (hN : I.G.V.N = 2) (hp : p = 1 + s)
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz Cπ Cb Cx CG CY κn δ : ℝ} {pc : ℕ}
    {b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a)}
    {j : ℕ} {a a' : ℕ × P.𝒜} {x₀ : En K.d} {w : Fin (pc + 1) → En K.d}
    {dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ I.G.V.K - s) → ℝ)}
    {t : Fin (pc + 1) → ℝ} (hc : 0 ≤ c) (hCπ : 0 ≤ Cπ) (hCG : 0 ≤ CG)
    (hCz : ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * (Cπ * (CG * Cx)) ≤ Cz)
    (hδ : CG * c * Real.exp (-(j : ℝ)) * CY ≤ δ)
    (hκ0 : 0 ≤ κn) (hκ : κn * (2 * (Cx * CY)) ≤ 1)
    (h : RowGeo I P hd Rf c Cπ Cb Cx CG CY b j a a' x₀ w dsp t) :
    Sat6RelRankOne.RowTies I P hd hN hp Rf c Cz Cπ Cb κn δ b j a a' x₀ w dsp t := by
  obtain ⟨ha, hs, htr, hang, hbas, hrk, hyn0, hyD, hyD', hyn, hH, ht, hx, hxn, hx1, hpos,
    htime, hz⟩ := h
  have hnd := Sat9Rel.nondeg_of_rank (Sat9Rel.omK_self I.G hd) hx hyD hxn hyn0 hκ0 hκ hrk
  have hc' := Sat6RelRankOne.isCompl_rankOne I P hd hN hp ha hs
  have hPr : ∀ v, ‖Sat6RelRankOne.projQ hc' v‖ ≤ Cπ * ‖v‖ := by
    intro v
    have h1 := hang _ (Sat6RelRankOne.sub_projQ_mem hc' v) _ (Sat6RelRankOne.projQ_mem hc' v)
    rwa [add_sub_cancel] at h1
  have hzz : ∀ i, (dsp t).2.2 i = ⟪(b a i : En K.d), Sat6RelRankOne.projQ hc'
      (mCLM (relHm I.G P hd j a a') (x₀ + ∑ k, t k • w k))⟫_ℝ := by
    intro i
    have h1 := Sat6RelRankOne.projQ_of_mem_D hc' hz
    rw [map_sub, sub_eq_zero] at h1
    have h2 : ∑ i, (dsp t).2.2 i • (b a i : En K.d) ∈ relQ I.G P hd s a :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b a i).2
    rw [h1, Sat6RelRankOne.projQ_of_mem_Q hc' h2, inner_sum_basis]
  refine ⟨ha, hs, hPr, hbas, hnd, hyD, ?_, ht, hx, hx1, hpos, htime, hzz, ?_⟩
  · refine (Sat9Rel.infDist_partner_row I.G P hd ha htr hyD' j (mul_nonneg hCG hc) hH).trans
      (le_trans ?_ hδ)
    exact mul_le_mul_of_nonneg_left hyn (by positivity)
  · have h1 := norm_coord_le (b a) hzz
    have h2 : ‖(dsp t).2.2‖ ≤ Cπ * (CG * c * Cx) :=
      h1.trans ((hPr _).trans (mul_le_mul_of_nonneg_left ((hH _ hx).trans
        (mul_le_mul_of_nonneg_left hxn (mul_nonneg hCG hc))) hCπ))
    calc ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * ‖(dsp t).2.2‖
        ≤ ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * (Cπ * (CG * c * Cx)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * (Cπ * (CG * Cx)) * c := by ring
      _ ≤ Cz * c := mul_le_mul_of_nonneg_right hCz hc

/-- a bound that holds at the first late visit holds at all later ones -/
theorem late_le {B CY δ : ℝ} {j₀ j : ℕ} (hj : j₀ ≤ j) (hB : 0 ≤ B) (hCY : 0 ≤ CY)
    (h : B * Real.exp (-(j₀ : ℝ)) * CY ≤ δ) : B * Real.exp (-(j : ℝ)) * CY ≤ δ := by
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hB) hCY
  exact neg_le_neg (Nat.cast_le.2 hj)

/-- **The data of Lemma 11.6 on one patch in rank one, from the retained rows** (`n = 0`: "there
is only a strip test", tex 4880–4881; Remark "Rank one", tex 4953–4957). Fields:
* `b` (C) an orthonormal basis of `Q` at each label (tex 4849–4850); `x₀`, `w` (D) the section
  basis of the pair; `Cπ, Cb, κn, δ` (G) the compact constants;
* `Rt₀, hRt₀` (C) the retained rows of the hit experiment;
* `Cx, CG, CY` (G): the compact constants of `RowGeo`; `hCz`, `hδj` (C): `C_z` after the compact
  constants, and `δ` reached at the late visits `j ≥ j₀`;
* `hrows` (D + G): **each retained row** has a label in the compact set of the list model, a
  possible parameter at the level `e`, and the geometry `RowGeo` (`RowTies`, with the size of the
  displacement and `dist(y', D) ≤ δ`, is proved); nothing is asked at other rows;
* `LC` the averaged cost of the other rows (`Sat9Rel.LateSrc`);
* the rest (C): order of choices ("First choose the compact bounds, then `m`, then sufficiently
  late visits", tex 4890–4891); jointly possible: the constants exist. -/
structure RelFcIn0T (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s pc : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (hN : I.G.V.N = 2) (hp : p = 1 + s)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (R : ChartRestV2 P ρ W Bst) (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) (h : ℕ)
    (Dl C₁ c₂ Ck : ℝ) (mm j₀ : ℕ) {𝒜p : Type} [MeasurableSpace 𝒜p]
    (H : ℕ → Set (unitAreaLocus A)) (labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p)
    (hlab : ∀ N j, Measurable (labp N j))
    (κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜)
    (cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ)
    (gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜) (εF : ℝ≥0∞)
    {Yb : Type} [MeasurableSpace Yb]
    (Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb) (Bad : Set Yb)
    (Md : RelDisp76 ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)) (ζ : ℝ) (e : Md.E) where
  b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a)
  x₀ : (ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜 → En K.d
  w : (ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Fin (pc + 1) → En K.d
  Cπ : ℝ
  Cb : ℝ
  Cx : ℝ
  CG : ℝ
  CY : ℝ
  κn : ℝ
  δ : ℝ
  hCπ : 0 ≤ Cπ
  hCG : 0 ≤ CG
  hCY : 0 ≤ CY
  hCz : ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * (Cπ * (CG * Cx)) ≤ Cz
  hδj : CG * c * Real.exp (-(j₀ : ℝ)) * CY ≤ δ
  hκn : 0 ≤ κn
  hκ1 : κn ≤ 1
  hκc : κn * (2 * (Cx * CY)) ≤ 1
  hδ : 0 ≤ δ
  Rt₀ : ℕ → ℕ → Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ))
  hRt₀ : ∀ N j, MeasurableSet (Rt₀ N j)
  N₀ : ℕ
  hrows : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ Rt₀ N j →
    (Md.lbl l ∈ Md.C ∧ Md.par l t ∈ Md.W e (Md.lbl l)) ∧
    RowGeo I P hd Rf c Cπ Cb Cx CG CY b j (gl l.1.2) l.2 (x₀ l) (w l) (Md.dsp l) t
  m₀ : ℝ≥0∞
  sG : ℝ≥0∞
  sR : ℝ≥0∞
  LC : Sat9Rel.LateSrc ρ H labp hlab κp cube Φ Bad j₀ Rt₀ m₀ fun _ => univ
  hCk : (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) + 1) * max 1 Cπ ≤ Ck
  hCb : (pc : ℝ) + 2 ≤ Cb
  hζ1 : ζ ≤ 1
  hζ : ζ ≤ Real.exp (-(Dl + 2) * mm)
  hC₁ : 6 * c₂ * ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) ≤ C₁
  hσ : 0 < κn * (tauRel h - δ) - ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * δ
  hsG : Md.M₀ * (ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * Real.exp (-(mm : ℝ)) /
    (tauRel h * c / Cb)) + (Module.finrank ℝ I.G.V.K - s : ℕ) *
      ENNReal.ofReal (4 * Real.exp (-(mm : ℝ)))) ≤ sG
  hsR : ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
    ((κn * (tauRel h - δ) - ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * δ) / Cb)) ≤ sR
  hshare : m₀ + (sG + sR) ≤ εF

/-- **The forecast data `RelFcIn0` of a patch in rank one, constructed** (wiring of
`Sat6RelRankOne.relFcIn0_of_ties`; the averaged cost from its parts) -/
theorem RelFcIn0T.toRelFcIn0 {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s pc : ℕ} {P : PlaqueAtlas I.G Wf p}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {hN : I.G.V.N = 2} {hp : p = 1 + s}
    (hpc : p = pc + 1)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {R : ChartRestV2 P ρ W Bst} {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ} {h : ℕ}
    {Dl C₁ c₂ Ck : ℝ} {mm j₀ : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)} (hH : ∀ j, MeasurableSet (H j))
    {labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜}
    [hκ : ∀ N j, IsMarkovKernel (κp N j)]
    {cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ} (hcube : ∀ j, Measurable (cube j))
    {gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb]
    {Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    {Md : RelDisp76 ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)} {ζ : ℝ} {e : Md.E}
    (hc : 0 < c) (hC₁0 : 0 ≤ C₁) (hζ0 : 0 ≤ ζ)
    (F : RelFcIn0T I P hd hN hp hρM hρC R Rf c Cz h Dl C₁ c₂ Ck mm j₀ H labp hlab κp cube gl εF
      Φ Bad Md ζ e) :
    Nonempty (RelFcIn0 (relObj I.G P hd hρM hρC R s Rf c Cz) h Dl C₁ c₂ Ck mm pc j₀ H labp hlab κp
      cube gl εF Φ Bad Md ζ e) := by
  have h0 : (0 : ℝ) ≤ ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) + 1 := by positivity
  have hCb0 : (0 : ℝ) < F.Cb := lt_of_lt_of_le (by positivity) F.hCb
  obtain ⟨LC⟩ := F.LC.toLateCost (by simp)
  refine Sat6RelRankOne.relFcIn0_of_ties I P hd hN hp hpc hρM hρC R Rf hcube Md e F.b F.x₀ F.w
    F.hCπ F.hκn F.Rt₀ F.hRt₀ F.N₀ (fun N j hN' hj l t ht => ⟨(F.hrows N j hN' hj l t ht).1,
      (F.hrows N j hN' hj l t ht).2.ties hN hp hc.le F.hCπ F.hCG F.hCz (late_le hj
        (mul_nonneg F.hCG hc.le) F.hCY F.hδj) F.hκn F.hκc⟩) (LC.hlateA hH)
    (mul_pos (tauRel_pos h) hc) hC₁0
    (le_trans ?_ F.hCk) (le_trans (mul_le_mul_of_nonneg_left (le_max_right _ _) h0) F.hCk)
    F.hCb hζ0 F.hζ1 F.hζ F.hC₁ F.hσ F.hsG (le_trans ?_ F.hsR) F.hsR F.hshare
  · nlinarith [le_max_left (1 : ℝ) F.Cπ]
  · refine ENNReal.ofReal_le_ofReal ?_
    have hω := norm_nonneg (Sat6RelRankOne.formCLM (omK I.G hd))
    have h1 : F.κn * (tauRel h - F.δ) - ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * F.δ ≤
        tauRel h := by
      nlinarith [mul_nonneg hω F.hδ, mul_nonneg F.hκn F.hδ, tauRel_pos h, F.hκ1]
    have hp' : (0 : ℝ) < (pc : ℝ) + 2 := by positivity
    have h2 : (F.κn * (tauRel h - F.δ) - ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * F.δ) / F.Cb ≤
        tauRel h / ((pc : ℝ) + 2) := by
      rw [div_le_div_iff₀ hCb0 hp']
      nlinarith [F.hσ, F.hCb]
    exact div_le_div_of_nonneg_left (by positivity) (div_pos F.hσ hCb0) h2

/-! ## Rank at least two -/

/-- the graph data at labels without rows, from the bound with the constants of the stage -/
theorem graphData_of_empty' {dd nB r nP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ} {sG : ℝ≥0∞}
    (Dsub : Submodule ℝ (En dd)) (hD : Module.finrank ℝ Dsub ≤ p + 2) (πD Hd : En dd →L[ℝ] En dd)
    (φ : En dd →L[ℝ] ℝ) (Q : Submodule ℝ (En dd)) {τ c Cz : ℝ} {qk kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList ∅ dsp M₀ ζ) {δ Cb hl : ℝ}
    {M : ℕ} (E : Exc115 Λn Dl δ L m dd (iPpin nB r))
    (ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z)
    (act : SL(2, ℝ) → E.Z → E.Z) (Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ) {qS : ℕ}
    (Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ) (Cθ : ℝ) (eV : Fin dd ≃ Fin (nB + r + 2))
    (Eh : E.Z → Matrix (Fin (nB + r)) (Fin nP) ℝ) (Kv : Submodule ℝ (En dd))
    (hτc : 0 < τ * c) (hC₁ : 0 ≤ C₁) (hCk : (qk : ℝ) + 1 ≤ Ck) (hCb : (p : ℝ) + 2 ≤ Cb)
    (hhl : 0 < hl) (hM : 1 ≤ M * hl)
    (hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
      (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG) :
    Nonempty (RelGraphDataUPS dd nB r Λn lam ε Dl C₁ c₂ Ck L m p ∅ sG Dsub πD Hd φ Q τ c Cz qk CL
      δ E ctr act Tr Sc Cθ eV Eh Kv) := by
  have hp : (0 : ℝ) < (p : ℝ) + 2 := by positivity
  have hCb0 : 0 < Cb := lt_of_lt_of_le hp hCb
  refine Sat6RelStage.graphData_of_empty Dsub hD πD Hd φ Q CL E ctr act Tr Sc Cθ eV Eh Kv hτc hC₁
    hCk (le_trans ?_ hsG)
  have h1 : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
      (τ * c / ((p : ℝ) + 2))) ≤ ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) *
        Real.exp (-(m : ℝ)) / (τ * c / Cb)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    refine div_le_div_of_nonneg_left (by positivity) (div_pos hτc hCb0) ?_
    exact div_le_div_of_nonneg_left hτc.le hp hCb
  have h2 : ((1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 * δ) ≤ M * ENNReal.ofReal (hl * δ) := by
    rw [Nat.cast_one, one_mul, one_mul, ENNReal.ofReal_mul hhl.le, ← mul_assoc]
    refine le_mul_of_one_le_left bot_le ?_
    rw [← ENNReal.ofReal_natCast M, ← ENNReal.ofReal_mul (Nat.cast_nonneg M)]
    exact ENNReal.one_le_ofReal.2 hM
  gcongr

/-- **The transports of Lemma 11.5 at a visit fix the kernel** (tex 782, 4876; the hypothesis `hTK`
of `Sat6RelGraph.graphDataUPS_of_stage`): from the pin `hTrpin` of the transports to the relative
cocycle, which has the block form `[[A_B, 0], [C, 1]]` -/
theorem kernel_fixed {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {hr : 1 ≤ G.V.r} {d : ℕ} {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    (EX : Exc115InPenB RW BL Λn Dl δ L mm d PS hr hnP hPSm hPSi) (HL : L114 RW Λn)
    (z : (EX.toA.toInS.C.B.toIn.toExc HL).Z) (σ : ℝ) {u : Fin (G.V.N - 2 + G.V.r) → ℝ}
    (hu : u ∈ Kspace (G.V.N - 2) G.V.r) :
    (EX.toA.toInS.C.B.toIn.toExc HL).T z σ *ᵥ aug EX.toA.toInS.eV u 0 =
      aug EX.toA.toInS.eV u 0 := by
  have h0 : FrameDensity.pi0 G u = 0 := by
    funext i
    rw [FrameDensity.pi0_apply]
    exact (mem_Kspace_iff u).1 hu i
  have key : ∀ (z' : EX.Z) (σ' : ℝ), EX.T z' σ' *ᵥ aug EX.eV u 0 = aug EX.eV u 0 := by
    intro z' σ'
    rw [EX.hT, EX.hTrpin, blk_mulVec_aug]
    congr 1
    exact FrameDensity.relArel_of_pi0_eq_zero G _ _ h0
  exact key z σ

/-- **The geometry of the rows retained at one pair of plaque labels** `l = ((·, a), a')` at the
visit `j`, in rank at least two (hypotheses of `Sat6RelGraph.graphDataUPS_of_stage` and of
`Sat6RelRankOne.rowData_of_plane`). `Ret` are the retained rows, `ctr` their earlier centers. Asked
only when `Ret` is not empty.
* `ha`, `hs` (D): the source label is on a complete component and `dim (K ⊖ (D ∩ K)) = dim K - s`;
* `Pd ≤ D` (D): the plane `P₊ = Ê_n` with `x, y` (tex 4693, 4745–4751);
* `PrQ` (G): a projection to `Q` that kills `D`, bounded ("using compact lift slopes", tex
  4861–4862);
* `x₀, w, hbasis` (G): the section basis (tex 2936–2942); `hcube, hrow` (D): the rows are in the
  cube and in `D`, `Ω(x, y) = 1` (tex 4506);
* `hH` (G): `‖H x / d‖ ≤ C_H` on the retained rows (same cell of `D`, tex 4783–4788);
* `Γ` (D + G): `Γ_j`, "the identity on `Q` and zero on `D + C_j`" (tex 4795–4798), bounded on
  compact earlier hits (tex 4748–4749); `hz` (D): the second component of the displacement is
  `Γ_j(Hx/d)` (tex 4828–4830), `hzc` (G): of size `O(c)` (tex 4842);
* `Xc` (G): the period chart at the center of the row, bounded with its inverse; `hXK, hXP, hXP'`
  (D/G): it maps the kernel to `K` and the lifted flag of the center, with the axes of `x` and `y`,
  to `P₊`. The rows of one pair differ by vectors of `span(y, Ê_n, S)`; one plane `P₊` for all of
  them needs the axis of `x` in the chart corrected by a vector of `S` (constant along the chords);
  `hΓS` (D): `Γ_j` kills the splitting `C_j`; `hsplit` (D): "subtracting the splitting leaves a
  vector in `P₊ + K`" (tex 4769–4773; from the Lagrangian property);
* `hl, hhl, hlH, hlM` (D/G): the half length, in the cube coordinate, of a chord of unit horocycle
  time; **it depends on the label** (`|y| / L` for an isometric frame, tex 2939–2942) and is
  bounded above by `Hl` and below by `1 / M` on the compact patches ("intervals of horocycle length
  at most one", tex 4866);
* `hctrU, hflat` (G/D): the chords parallel to `y` are horocycle arcs and the charts are flat along
  them (tex 4866–4867, 4875–4876, 782); that the transports fix the kernel is proved
  (`kernel_fixed`);
* `hyD, hy', hnd, hpos, htime` (D/G): the row part (tex 4842–4848): `y ∈ D`, `dist(y', D) ≤ δr`,
  the form is nondegenerate on `D` modulo its radical, `Ω(x, y') > 0`, and the first component of
  the displacement is `-log Ω(x, y')`. -/
structure PairGeom {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (s : ℕ) {p : ℕ}
    (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {hr : 1 ≤ G.V.r}
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ)
    (j : ℕ) (l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜))
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    (EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi) (HL : L114 RW Λn)
    (Ret : Set (Fin (p + 1) → ℝ))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2))
    (dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ))
    (ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z)
    (Cπ Cb CH CΓ CX Hl κn δr : ℝ) (M : ℕ) : Type where
  ha : P.cmp l.1.2.2 ∈ G.completeC
  hs : Module.finrank ℝ (relQnat G P hd l.1.2) = Module.finrank ℝ G.V.K - s
  Pd : Submodule ℝ (En K.d)
  hPD : Pd ≤ colSp (coneMatK G P hd l.1.2)
  PrQ : En K.d →L[ℝ] En K.d
  hPrD : ∀ v ∈ colSp (coneMatK G P hd l.1.2), PrQ v = 0
  hPrQ : ∀ v ∈ relQ G P hd s l.1.2, PrQ v = v
  hPrm : ∀ v, PrQ v ∈ relQ G P hd s l.1.2
  hPrn : ‖PrQ‖ ≤ Cπ
  x₀ : En K.d
  w : Fin (p + 1) → En K.d
  hbasis : ∀ v ∈ colSp (coneMatK G P hd l.1.2), ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hcube : Ret ⊆ Icc 0 1
  hrow : ∀ t ∈ Ret, x₀ + ∑ k, t k • w k ∈ colSp (coneMatK G P hd l.1.2) ∧
    WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P l.1.2) = 1
  hH : ∀ t ∈ Ret, ‖mCLM (relHm G P hd j l.1.2 l.2) (x₀ + ∑ k, t k • w k)‖ ≤ CH
  Γ : (Fin (p + 1) → ℝ) → En K.d →L[ℝ] En K.d
  hΓn : ∀ t ∈ Ret, ‖Γ t‖ ≤ CΓ
  hΓD : ∀ t ∈ Ret, ∀ v ∈ colSp (coneMatK G P hd l.1.2), Γ t v = 0
  hΓQ : ∀ t ∈ Ret, ∀ v ∈ relQ G P hd s l.1.2, Γ t v = v
  hΓm : ∀ t ∈ Ret, ∀ v, Γ t v ∈ relQ G P hd s l.1.2
  hz : ∀ t ∈ Ret, ∀ i, (dsp t).2.2 i = ⟪(b i : En K.d),
    Γ t (mCLM (relHm G P hd j l.1.2 l.2) (x₀ + ∑ k, t k • w k))⟫_ℝ
  hzc : ∀ t ∈ Ret, ((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) * ‖(dsp t).2.2‖ ≤ Cz * c
  Xc : (Fin (p + 1) → ℝ) → (Fin K.d → ℝ) ≃ₗ[ℝ] En K.d
  hXn : ∀ t ∈ Ret, ∀ v, ‖Xc t v‖ ≤ CX * eucl v
  hXi : ∀ t ∈ Ret, ∀ v, eucl ((Xc t).symm v) ≤ CX * ‖v‖
  hXK : ∀ t ∈ Ret, (Kspace (G.V.N - 2) G.V.r).map
    ((Xc t).toLinearMap ∘ₗ Sat6RelGraph.augL EX.toA.toInS.eV) = Kc G hd
  hXP : ∀ t ∈ Ret, ∀ u ∈ colSpan (hatFrame G.relCocycle (EX.toA.toInS.pz (ctr t))
    (PS (EX.toA.toInS.pz (ctr t)))), ∀ s, Xc t (aug EX.toA.toInS.eV u s) ∈ Pd
  hXP' : ∀ t ∈ Ret, ∀ v ∈ Pd, ∃ u ∈ colSpan (hatFrame G.relCocycle
    (EX.toA.toInS.pz (ctr t)) (PS (EX.toA.toInS.pz (ctr t)))), ∃ s,
      v = Xc t (aug EX.toA.toInS.eV u s)
  hΓS : ∀ t ∈ Ret, ∀ θ, Γ t (Xc t (EX.toA.toInS.C.Sc (ctr t) *ᵥ θ)) = 0
  hsplit : ∀ t ∈ Ret, ∀ v : En K.d, ‖v‖ ≤ CH + Cz * c → ∃ θ, eucl θ ≤ EX.toA.toInS.C.Cθ ∧
    v - Xc t (EX.toA.toInS.C.Sc (ctr t) *ᵥ θ) ∈ Pd ⊔ Kc G hd
  hl : ℝ
  hhl : 0 < hl
  hlH : hl ≤ Hl
  hlM : 1 ≤ M * hl
  hctrU : ∀ t ∈ Ret, ∀ s ∈ Icc (-hl) hl, t + s • Pi.single 0 1 ∈ Ret →
    ctr (t + s • Pi.single 0 1) = EX.toA.toInS.C.act (SL2.uSL (s / hl)) (ctr t)
  hflat : ∀ t ∈ Ret, ∀ s ∈ Icc (-hl) hl, t + s • Pi.single 0 1 ∈ Ret → ∀ v,
    Xc (t + s • Pi.single 0 1) (EX.toA.toInS.C.Tr (SL2.uSL (s / hl)) (ctr t) *ᵥ v) = Xc t v
  hyD : WithLp.toLp 2 (rowCast G hd (labRow G P l.1.2)) ∈ colSp (coneMatK G P hd l.1.2)
  hy' : infDist (WithLp.toLp 2 (rowCast G hd (labRow G P l.2)))
    (colSp (coneMatK G P hd l.1.2) : Set (En K.d)) ≤ δr
  hnd : ∀ v ∈ colSp (coneMatK G P hd l.1.2), ∃ x ∈ colSp (coneMatK G P hd l.1.2), ‖x‖ ≤ 1 ∧
    κn * infDist v (colSp (Rf l.1.2) : Set (En K.d)) ≤
      |WithLp.ofLp x ⬝ᵥ omK G hd *ᵥ WithLp.ofLp v|
  hpos : ∀ t ∈ Ret, 0 < WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK G hd *ᵥ rowCast G hd (labRow G P l.2)
  htime : ∀ t ∈ Ret, (dsp t).1 = -Real.log (WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK G hd *ᵥ rowCast G hd (labRow G P l.2))

/-- **`PairGeo` with the charts and the plane of the centers written out** (intermediate).  It is
**proved** from the marked points of the centers, `PairGeo.toPairGeoX` -/
structure PairGeoX {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (s : ℕ) {p : ℕ}
    (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {hr : 1 ≤ G.V.r}
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c : ℝ)
    (j : ℕ) (l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜))
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    (EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi) (HL : L114 RW Λn)
    (Ret : Set (Fin (p + 1) → ℝ))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2))
    (dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ))
    (ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z)
    (Cπ Cb Cx CG CY CS CX Hl : ℝ) (M : ℕ) : Type where
  ha : P.cmp l.1.2.2 ∈ G.completeC
  hs : Module.finrank ℝ (relQnat G P hd l.1.2) = Module.finrank ℝ G.V.K - s
  htr : IsUnit ((labFrame G P l.1.2).transpose * labFrame G P l.2).det
  Pd : Submodule ℝ (En K.d)
  hPD : Pd ≤ colSp (coneMatK G P hd l.1.2)
  hDP : colSp (coneMatK G P hd l.1.2) ≤ Pd ⊔ Kc G hd
  hang : ∀ v ∈ colSp (coneMatK G P hd l.1.2), ∀ q ∈ relQ G P hd s l.1.2, ‖q‖ ≤ Cπ * ‖q + v‖
  x₀ : En K.d
  w : Fin (p + 1) → En K.d
  hbasis : ∀ v ∈ colSp (coneMatK G P hd l.1.2), ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hcube : Ret ⊆ Icc 0 1
  hrow : ∀ t ∈ Ret, x₀ + ∑ k, t k • w k ∈ colSp (coneMatK G P hd l.1.2) ∧
    WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P l.1.2) = 1
  hxn : ∀ t ∈ Ret, ‖x₀ + ∑ k, t k • w k‖ ≤ Cx
  hHc : ∀ v ∈ colSp (coneMatK G P hd l.1.2), ‖mCLM (relHm G P hd j l.1.2 l.2) v‖ ≤ CG * c * ‖v‖
  Xc : (Fin (p + 1) → ℝ) → (Fin K.d → ℝ) ≃ₗ[ℝ] En K.d
  hXn : ∀ t ∈ Ret, ∀ v, ‖Xc t v‖ ≤ CX * eucl v
  hXi : ∀ t ∈ Ret, ∀ v, eucl ((Xc t).symm v) ≤ CX * ‖v‖
  hXK : ∀ t ∈ Ret, (Kspace (G.V.N - 2) G.V.r).map
    ((Xc t).toLinearMap ∘ₗ Sat6RelGraph.augL EX.toA.toInS.eV) = Kc G hd
  hXP : ∀ t ∈ Ret, ∀ u ∈ colSpan (hatFrame G.relCocycle (EX.toA.toInS.pz (ctr t))
    (PS (EX.toA.toInS.pz (ctr t)))), ∀ s, Xc t (aug EX.toA.toInS.eV u s) ∈ Pd
  hXP' : ∀ t ∈ Ret, ∀ v ∈ Pd, ∃ u ∈ colSpan (hatFrame G.relCocycle
    (EX.toA.toInS.pz (ctr t)) (PS (EX.toA.toInS.pz (ctr t)))), ∃ s,
      v = Xc t (aug EX.toA.toInS.eV u s)
  hSc : ∀ t ∈ Ret, ∀ θ, eucl (EX.toA.toInS.C.Sc (ctr t) *ᵥ θ) ≤ CS * eucl θ
  hz : ∀ t ∈ Ret, mCLM (relHm G P hd j l.1.2 l.2) (x₀ + ∑ k, t k • w k) -
      ∑ i, (dsp t).2.2 i • (b i : En K.d) ∈
    colSp (coneMatK G P hd l.1.2) ⊔
      LinearMap.range ((Xc t).toLinearMap ∘ₗ (EX.toA.toInS.C.Sc (ctr t)).mulVecLin)
  hl : ℝ
  hhl : 0 < hl
  hlH : hl ≤ Hl
  hlM : 1 ≤ M * hl
  hctrU : ∀ t ∈ Ret, ∀ s ∈ Icc (-hl) hl, t + s • Pi.single 0 1 ∈ Ret →
    ctr (t + s • Pi.single 0 1) = EX.toA.toInS.C.act (SL2.uSL (s / hl)) (ctr t)
  hflat : ∀ t ∈ Ret, ∀ s ∈ Icc (-hl) hl, t + s • Pi.single 0 1 ∈ Ret → ∀ v,
    Xc (t + s • Pi.single 0 1) (EX.toA.toInS.C.Tr (SL2.uSL (s / hl)) (ctr t) *ᵥ v) = Xc t v
  hyD : WithLp.toLp 2 (rowCast G hd (labRow G P l.1.2)) ∈ colSp (coneMatK G P hd l.1.2)
  hyD' : WithLp.toLp 2 (rowCast G hd (labRow G P l.2)) ∈ colSp (coneMatK G P hd l.2)
  hyn : ‖WithLp.toLp 2 (rowCast G hd (labRow G P l.2))‖ ≤ CY
  hyn0 : ‖WithLp.toLp 2 (rowCast G hd (labRow G P l.1.2))‖ ≤ CY
  hrk : ∀ t ∈ Ret, ∀ u ∈ colSp (coneMatK G P hd l.1.2),
    u - (WithLp.ofLp u ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P l.1.2)) •
        (x₀ + ∑ k, t k • w k) +
      (WithLp.ofLp u ⬝ᵥ omK G hd *ᵥ WithLp.ofLp (x₀ + ∑ k, t k • w k)) •
        WithLp.toLp 2 (rowCast G hd (labRow G P l.1.2)) ∈ colSp (Rf l.1.2)
  hpos : ∀ t ∈ Ret, 0 < WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK G hd *ᵥ rowCast G hd (labRow G P l.2)
  htime : ∀ t ∈ Ret, (dsp t).1 = -Real.log (WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK G hd *ᵥ rowCast G hd (labRow G P l.2))

/-- **The geometry of the rows retained at one pair of plaque labels, without any step of Section
11** (`PairGeom` is **proved** from it, `PairGeo.toPairGeom`).  Quotes as in `PairGeom`; all fields
are (D) or (G):
* labels (D): `ha`, `hs`; `htr` the partner plane is a graph over the source plane (tex 4783–4788);
  `hyD`, `hyD'`: `y ∈ D`, `y' ∈ D'` (tex 4503);
* `Pd` (D): `P₊ = Ê_n` with `x, y`; `hPD`, `hDP`: `Pd ≤ D ≤ Pd + K` ("`D = span(x, y, Ê_n, S)`", tex
  4503);
* compact bounds (G, tex 4784–4785): `hbasis`, `hxn` (`‖x‖ ≤ C_x`), `hyn` (`‖y'‖ ≤ C_Y`),
  `hHc` (`‖H/d‖ ≤ C_G c` on `D`: cells of side `cd`), `hyn0`;
* `hrk` (D): `Rf` spans the radical modulo which `D = span(x, y)`: `u - Ω(u, y) x + Ω(u, x) y` is in
  it for `u ∈ D`; the nondegeneracy `hnd` of `PairGeom` (tex 4844–4846) is proved from it
  (`Sat9Rel.nondeg_of_rank`), with a constant `κn` such that `2 κn C_x C_Y ≤ 1` (`hκc`, C);
* **the centers (D)**: `pt t` is the marked point of the row `t`: the point of the component of the
  plaque with first row the section row (`hptc, hptx`), over the center (`hpt`). The period chart
  at the center is **defined** from it, `Sat10Rel.mChart`: the harmonic frame of `𝓑` at `pt t` and
  two fixed axes, `y` and a vector `xs` with `Ω(y, xs) ≠ 0` (C: for example the first row of one
  retained point); `hXn, hXi` (G) bound it with its inverse on the compact earlier hits;
* **`p₀, hp₀, hp₀c, hPd, hR57`**: `Pd = span(x_*, y, Ê_n)` with `Ê_n` read at **one** regular
  center `p₀` of the component (D), and the centers of the rows are regular points of Lemma 5.7 (C:
  `P57.R` has full measure on the stratum, `Sat11Rel.ae_mem_reg57`).  That the plane is the same
  for all retained rows of the pair ("the wedge `p₀` is the same in flat coordinates", tex
  4872–4874) is **proved** from Lemma 5.7 (`Sat11Rel.Plane57`, constructed on the stratum by
  `Sat11Rel.plane57`);
* `hw0` (D): the first cube direction is `y` ("chords parallel to `y`", tex 4865), `1/hl` the side
  of the cube in units of `y`; the chords `hl, hhl, hlH, hlM` (C/G);
* the rows (D): `hcube, hrow, hpos, htime`; `hz`: the second component of the displacement read by
  the list model is `Γ_j(Hx/d)`, written with the definition of `Γ_j`, "the identity on `Q` and
  zero on `D + C_j`" (tex 4797): `Hx/d - ∑ zᵢ bᵢ ∈ D + C_j`, `C_j` the image of the splitting.
  **Not asked any more**: `Γ_j` and its properties, its norm, `hzc` (the size of the displacement),
  `hΓS`, `hsplit`, `hy'` (the steps tex 4769–4773, 4842–4844): the charts `Xc`, that they map the
  kernel to `K`, that the centers of a chord are a horocycle arc and that the charts are flat along
  it (`PairGeo.toPairGeoX`).

Classes: `ha, hs, htr, hcube, hrow, hz, hyD, hyD', hpos, htime, hw0` (D); `hpt, hptc, hptx, hxs`
(D); `hPD, hDP, hp₀c, hPd` (D); `hbasis, hxn, hHc, hXn, hXi, hyn, hyn0` (G); `hrk` (G); `hhl, hlH,
hlM, hp₀, hR57`
(C). -/
structure PairGeo0 {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (s : ℕ) {p : ℕ}
    (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {hr : 1 ≤ G.V.r}
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c : ℝ)
    (j : ℕ) (l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜))
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    (EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi) (HL : L114 RW Λn)
    (P57 : Sat11Rel.Plane57 G PS)
    (Ret : Set (Fin (p + 1) → ℝ))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2))
    (dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ))
    (ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z)
    (Cb Cx CG CY CX Hl : ℝ) (M : ℕ) : Type where
  ha : P.cmp l.1.2.2 ∈ G.completeC
  hs : Module.finrank ℝ (relQnat G P hd l.1.2) = Module.finrank ℝ G.V.K - s
  htr : IsUnit ((labFrame G P l.1.2).transpose * labFrame G P l.2).det
  Pd : Submodule ℝ (En K.d)
  hPD : Pd ≤ colSp (coneMatK G P hd l.1.2)
  hDP : colSp (coneMatK G P hd l.1.2) ≤ Pd ⊔ Kc G hd
  x₀ : En K.d
  w : Fin (p + 1) → En K.d
  hbasis : ∀ v ∈ colSp (coneMatK G P hd l.1.2), ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hcube : Ret ⊆ Icc 0 1
  hrow : ∀ t ∈ Ret, x₀ + ∑ k, t k • w k ∈ colSp (coneMatK G P hd l.1.2)
  hxn : ∀ t ∈ Ret, ‖x₀ + ∑ k, t k • w k‖ ≤ Cx
  hHc : ∀ v ∈ colSp (coneMatK G P hd l.1.2), ‖mCLM (relHm G P hd j l.1.2 l.2) v‖ ≤ CG * c * ‖v‖
  xs : Fin G.V.dV → ℝ
  hxs : G.V.Ωf (labRow G P l.1.2) xs ≠ 0
  pt : (Fin (p + 1) → ℝ) → G.Mt
  hpt : ∀ t ∈ Ret, G.pr (pt t) = EX.toA.toInS.pz (ctr t)
  hptc : ∀ t ∈ Ret, G.comp (pt t) = P.cmp l.1.2.2
  hptx : ∀ t ∈ Ret, WithLp.toLp 2 (rowCast G hd (G.dev (pt t)).1) = x₀ + ∑ k, t k • w k
  p₀ : G.Mt
  hp₀ : G.pr p₀ ∈ P57.R
  hp₀c : G.comp p₀ = P.cmp l.1.2.2
  hPd : Pd = (Sat11Rel.cenPl G PS p₀ ⊔ Submodule.span ℝ {xs}).map
    ((toE K.d).toLinearMap ∘ₗ (rowCastL G hd).toLinearMap)
  hR57 : ∀ t ∈ Ret, G.pr (pt t) ∈ P57.R
  hXn : ∀ t ∈ Ret, ∀ v, ‖Sat10Rel.mChart G hd EX.toA.toInS.eV (pt t) xs v‖ ≤ CX * eucl v
  hXi : ∀ t ∈ Ret, ∀ v, eucl ((Sat10Rel.mChart G hd EX.toA.toInS.eV (pt t) xs).symm v) ≤ CX * ‖v‖
  hz : ∀ t ∈ Ret, mCLM (relHm G P hd j l.1.2 l.2) (x₀ + ∑ k, t k • w k) -
      ∑ i, (dsp t).2.2 i • (b i : En K.d) ∈
    colSp (coneMatK G P hd l.1.2) ⊔
      LinearMap.range ((Sat10Rel.mChart G hd EX.toA.toInS.eV (pt t) xs).toLinearMap ∘ₗ
        (EX.toA.toInS.C.Sc (ctr t)).mulVecLin)
  hl : ℝ
  hhl : 0 < hl
  hlH : hl ≤ Hl
  hlM : 1 ≤ M * hl
  hw0 : w 0 = hl⁻¹ • WithLp.toLp 2 (rowCast G hd (labRow G P l.1.2))
  hyD : WithLp.toLp 2 (rowCast G hd (labRow G P l.1.2)) ∈ colSp (coneMatK G P hd l.1.2)
  hyD' : WithLp.toLp 2 (rowCast G hd (labRow G P l.2)) ∈ colSp (coneMatK G P hd l.2)
  hyn : ‖WithLp.toLp 2 (rowCast G hd (labRow G P l.2))‖ ≤ CY
  hyn0 : ‖WithLp.toLp 2 (rowCast G hd (labRow G P l.1.2))‖ ≤ CY
  hrk : ∀ t ∈ Ret, ∀ u ∈ colSp (coneMatK G P hd l.1.2),
    u - (WithLp.ofLp u ⬝ᵥ omK G hd *ᵥ rowCast G hd (labRow G P l.1.2)) •
        (x₀ + ∑ k, t k • w k) +
      (WithLp.ofLp u ⬝ᵥ omK G hd *ᵥ WithLp.ofLp (x₀ + ∑ k, t k • w k)) •
        WithLp.toLp 2 (rowCast G hd (labRow G P l.1.2)) ∈ colSp (Rf l.1.2)
  hpos : ∀ t ∈ Ret, 0 < WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK G hd *ᵥ rowCast G hd (labRow G P l.2)
  htime : ∀ t ∈ Ret, (dsp t).1 = -Real.log (WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK G hd *ᵥ rowCast G hd (labRow G P l.2))

/-- **The geometry of the retained rows with the two bounds of the paper at the earlier centers**:
`PairGeo0` with `hang` the angle of `D` and `Q` ("compact lift slopes", tex 4861; it replaces the
projection `PrQ`) and `hSc` the norm of `S^{[j]}` at the center ("A uniform moment controls its
norm at the earlier center", tex 4747–4749).  Both are proved at the rows whose source is in
`Sat11Com.SrcBd` (`Sec11_Relative/EarlierPointBounds.lean`)-/
structure PairGeo {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (s : ℕ) {p : ℕ}
    (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV) {hr : 1 ≤ G.V.r}
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c : ℝ)
    (j : ℕ) (l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜))
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    (EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi) (HL : L114 RW Λn)
    (P57 : Sat11Rel.Plane57 G PS)
    (Ret : Set (Fin (p + 1) → ℝ))
    (b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2))
    (dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ))
    (ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z)
    (Cπ Cb Cx CG CY CS CX Hl : ℝ) (M : ℕ) extends
    PairGeo0 s P hd Rf c j l EX HL P57 Ret b dsp ctr Cb Cx CG CY CX Hl M where
  hang : ∀ v ∈ colSp (coneMatK G P hd l.1.2), ∀ q ∈ relQ G P hd s l.1.2, ‖q‖ ≤ Cπ * ‖q + v‖
  hSc : ∀ t ∈ Ret, ∀ θ, eucl (EX.toA.toInS.C.Sc (ctr t) *ᵥ θ) ≤ CS * eucl θ

/-- **Lemma 5.7: one plane for all retained rows of the pair** (tex 1807–1845, used at tex
4872–4874) -/
theorem PairGeo0.plane_eq {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G}
    {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s p : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {hr : 1 ≤ G.V.r}
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c : ℝ}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)}
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {P57 : Sat11Rel.Plane57 G PS}
    {Ret : Set (Fin (p + 1) → ℝ)}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {Cb Cx CG CY CX Hl : ℝ} {M : ℕ}
    (Q : PairGeo0 s P hd Rf c j l EX HL P57 Ret b dsp ctr Cb Cx CG CY CX Hl M) :
    ∀ t ∈ Ret, Q.Pd = ((colSpan (hatFrame G.relCocycle (G.pr (Q.pt t))
      (PS (G.pr (Q.pt t))))).map (Sat10Rel.frV G (Q.pt t)) ⊔
        Submodule.span ℝ {Q.xs, labRow G P l.1.2}).map
      ((toE K.d).toLinearMap ∘ₗ (rowCastL G hd).toLinearMap) := by
  intro t ht
  have hy2 : (G.dev (Q.pt t)).2 = labRow G P l.1.2 :=
    G.comp_fiber _ _ ((Q.hptc t ht).trans
      (P.comp_plaqueEv (y := (l.1.2.2, 0)) (show P.cmp l.1.2.2 ∈ G.completeC from Q.ha)).symm)
  have h1 : Sat11Rel.cenPl G PS Q.p₀ = Sat11Rel.cenPl G PS (Q.pt t) :=
    P57.hR _ _ Q.hp₀ (Q.hR57 t ht) (Q.hp₀c.trans (Q.hptc t ht).symm)
      (by rw [Q.hp₀c]; exact Q.ha)
  rw [Q.hPd, h1, Sat11Rel.cenPl, hy2, sup_assoc, sup_comm (Submodule.span ℝ {labRow G P _}),
    ← Submodule.span_insert]

/-- **The charts at the centers are the marked frames**: `PairGeoX` proved from `PairGeo`. `hinj`,
`hzg` (proved for the visits of Lemma 11.5): a center is a point of the good locus -/
noncomputable def PairGeo.toPairGeoX {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G}
    {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s p : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {hr : 1 ≤ G.V.r}
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c : ℝ}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)}
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {P57 : Sat11Rel.Plane57 G PS}
    {Ret : Set (Fin (p + 1) → ℝ)}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {Cπ Cb Cx CG CY CS CX Hl : ℝ} {M : ℕ}
    (Q : PairGeo s P hd Rf c j l EX HL P57 Ret b dsp ctr Cπ Cb Cx CG CY CS CX Hl M)
    (hinj : Function.Injective EX.toA.toInS.pz) (hzg : ∀ z, EX.toA.toInS.pz z ∈ G.good) :
    PairGeoX s P hd Rf c j l EX HL Ret b dsp ctr Cπ Cb Cx CG CY CS CX Hl M := by
  have hgd : ∀ t ∈ Ret, G.pr (Q.pt t) ∈ G.good := fun t ht => by rw [Q.hpt t ht]; exact hzg _
  have hy2 : ∀ t ∈ Ret, (G.dev (Q.pt t)).2 = labRow G P l.1.2 := fun t ht =>
    G.comp_fiber _ _ ((Q.hptc t ht).trans
      (P.comp_plaqueEv (y := (l.1.2.2, 0)) (show P.cmp l.1.2.2 ∈ G.completeC from Q.ha)).symm)
  have hxs : ∀ t ∈ Ret, G.V.Ωf (G.dev (Q.pt t)).2 Q.xs ≠ 0 := fun t ht => by
    rw [hy2 t ht]; exact Q.hxs
  -- Lemma 5.7: one plane for all retained rows of the pair
  have hPd' := Q.plane_eq
  have hplane : ∀ t ∈ Ret, ∀ v, v ∈ Q.Pd ↔ ∃ u ∈ colSpan (hatFrame G.relCocycle
      (EX.toA.toInS.pz (ctr t)) (PS (EX.toA.toInS.pz (ctr t)))), ∃ s,
        v = Sat10Rel.mChart G hd EX.toA.toInS.eV (Q.pt t) Q.xs (aug EX.toA.toInS.eV u s) := by
    intro t ht v
    rw [hPd' t ht, ← hy2 t ht, Sat10Rel.mem_mChart_plane hd _ (hgd t ht) (hxs t ht), Q.hpt t ht]
  -- the marked points of a chord are a horocycle arc
  have hU : ∀ t ∈ Ret, ∀ s : ℝ, t + s • Pi.single 0 1 ∈ Ret →
      Q.pt (t + s • Pi.single 0 1) = SL2.uSL (s / Q.hl) • Q.pt t := by
    intro t ht s hts
    have hcc : G.comp (SL2.uSL (s / Q.hl) • Q.pt t) = P.cmp l.1.2.2 := by
      rw [G.comp_u, Q.hptc t ht]
    refine G.eq_of_dev_fst_eq (by rw [hcc]; exact Q.ha) ((Q.hptc _ hts).trans hcc.symm) ?_
    have h1 := Q.hptx _ hts
    have h2 := Q.hptx t ht
    have h3 : Q.x₀ + ∑ k, (t + s • Pi.single 0 1 : Fin (p + 1) → ℝ) k • Q.w k =
        (Q.x₀ + ∑ k, t k • Q.w k) + s • Q.w 0 := by
      have : ∑ k, (t + s • Pi.single 0 1 : Fin (p + 1) → ℝ) k • Q.w k =
          ∑ k, t k • Q.w k + s • Q.w 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      rw [this, add_assoc]
    have h4 : (G.dev (SL2.uSL (s / Q.hl) • Q.pt t)).1 =
        (G.dev (Q.pt t)).1 + (s / Q.hl) • labRow G P l.1.2 := by
      rw [← hy2 t ht, G.dev_smul]; simp [SL2.uSL, SL2.u]
    rw [h4]
    refine (rowCastL G hd).injective ((toE K.d).injective ?_)
    refine h1.trans ?_
    rw [h3, ← h2, Q.hw0, smul_smul, ← div_eq_mul_inv, map_add, map_add, map_smul, map_smul]
    rfl
  exact {
    ha := Q.ha
    hs := Q.hs
    htr := Q.htr
    Pd := Q.Pd
    hPD := Q.hPD
    hDP := Q.hDP
    hang := Q.hang
    x₀ := Q.x₀
    w := Q.w
    hbasis := Q.hbasis
    hcube := Q.hcube
    hrow := fun t ht => ⟨Q.hrow t ht, by
      rw [← Q.hptx t ht, ← hy2 t ht]
      exact (omK_apply G hd _ _).trans (G.dev_area _)⟩
    hxn := Q.hxn
    hHc := Q.hHc
    Xc := fun t => Sat10Rel.mChart G hd EX.toA.toInS.eV (Q.pt t) Q.xs
    hXn := Q.hXn
    hXi := Q.hXi
    hXK := fun t ht => Sat10Rel.mChart_K hd _ (hgd t ht) (hxs t ht)
    hXP := fun t ht u hu s => (hplane t ht _).2 ⟨u, hu, s, rfl⟩
    hXP' := fun t ht v hv => (hplane t ht v).1 hv
    hSc := Q.hSc
    hz := Q.hz
    hl := Q.hl
    hhl := Q.hhl
    hlH := Q.hlH
    hlM := Q.hlM
    hctrU := fun t ht s _ hts => hinj ((Q.hpt _ hts).symm.trans
      ((congrArg G.pr (hU t ht s hts)).trans ((G.pr_smul _ _).trans
        ((congrArg (SL2.uSL (s / Q.hl) • ·) (Q.hpt t ht)).trans
          (EX.toA.toInS.hpzact _ (ctr t)).symm))))
    hflat := fun t ht s _ hts v => by
      have h1 : EX.toA.toInS.C.Tr (SL2.uSL (s / Q.hl)) (ctr t) =
          blk EX.toA.toInS.eV (G.relCocycle.M (SL2.uSL (s / Q.hl)) (G.pr (Q.pt t))) :=
        (EX.toA.toInS.hTrpin _ (ctr t)).trans (by rw [Q.hpt t ht])
      rw [hU t ht s hts, h1]
      exact Sat10Rel.mChart_smul hd _ (hgd t ht) (hxs t ht) _ v
    hyD := Q.hyD
    hyD' := Q.hyD'
    hyn := Q.hyn
    hyn0 := Q.hyn0
    hrk := Q.hrk
    hpos := Q.hpos
    htime := Q.htime }

open Classical in
/-- **`PairGeom` proved from the geometry of the rows** (tex 4745–4773, 4795–4798, 4842–4848): `Γ_j`
is `Sat9Rel.gammaR` for the pinned splitting (`Pn`) at centers with the flag property (`hFl`), of
norm at most `C_π(1 + C_X² C_S)`; the displacement is `O(c)`; "subtracting the splitting leaves a
vector in `P₊ + K`"; `dist(y', D) = O(cd)`.  `Ret'` may be smaller than `Ret` -/
theorem PairGeoX.toPairGeom {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s p : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} {hr : 1 ≤ G.V.r}
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)}
    {Λn Dl : ℝ} {L mm : ℕ} {δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {Ret Ret' : Set (Fin (p + 1) → ℝ)}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (p + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {Cπ Cb Cx CG CY CS CX Hl κn δr : ℝ} {M : ℕ} {Mt : ℝ} (Pn : PinS EX.toA.toInS PS Mt)
    (Q : PairGeoX s P hd Rf c j l EX HL Ret b dsp ctr Cπ Cb Cx CG CY CS CX Hl M)
    (hsub : Ret' ⊆ Ret) (hne : Ret'.Nonempty) (hκ0 : 0 ≤ κn) (hκ : κn * (2 * (Cx * CY)) ≤ 1)
    (hFl : ∀ t ∈ Ret', Sat9Rel.FlagAt G PS EX.toA.toInS.Jv (EX.toA.toInS.pz (ctr t)))
    (hc : 0 ≤ c) (hCπ : 0 ≤ Cπ) (hCG : 0 ≤ CG) (hCS : 0 ≤ CS) (hCX : 0 ≤ CX)
    (hCz : ((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) *
      (Cπ * (1 + CX * (CS * CX)) * (CG * Cx)) ≤ Cz)
    (hCθ : CX * (CG * c * Cx + Cz * c) ≤ EX.toA.toInS.C.Cθ)
    (hδ : CG * c * Real.exp (-(j : ℝ)) * CY ≤ δr) :
    Nonempty (PairGeom s P hd Rf c Cz j l EX HL Ret' b dsp ctr Cπ Cb (CG * c * Cx)
      (Cπ * (1 + CX * (CS * CX))) CX Hl κn δr M) := by
  obtain ⟨Pr, hPrD, hPrQ, hPrm, hPrn⟩ := Sat9Rel.exists_slopeProj hCπ Q.hang
  have hCΓ : 0 ≤ Cπ * (1 + CX * (CS * CX)) := by positivity
  have hQK : relQ G P hd s l.1.2 ≤ Q.Pd ⊔ Kc G hd := (relQ_le G P hd s l.1.2).trans le_sup_right
  set Γ : (Fin (p + 1) → ℝ) → En K.d →L[ℝ] En K.d := fun t =>
    Sat9Rel.gammaR Pn (ctr t) (Q.Xc t) Pr with hΓ
  have hΓn : ∀ t ∈ Ret', ‖Γ t‖ ≤ Cπ * (1 + CX * (CS * CX)) := fun t ht =>
    Sat9Rel.gammaR_le Pn (hFl t ht) hCX hCS (Q.hXn t (hsub ht)) (Q.hXi t (hsub ht))
      (Q.hSc t (hsub ht)) hPrn
  have hΓD : ∀ t ∈ Ret', ∀ v ∈ colSp (coneMatK G P hd l.1.2), Γ t v = 0 := fun t ht v hv => by
    rw [← hPrD v hv]
    exact Sat9Rel.gammaR_of_mem Pn (hFl t ht) (Q.hXK t (hsub ht)) (Q.hXP' t (hsub ht)) Pr
      (Q.hDP hv)
  have hΓQ : ∀ t ∈ Ret', ∀ v ∈ relQ G P hd s l.1.2, Γ t v = v := fun t ht v hv =>
    (Sat9Rel.gammaR_of_mem Pn (hFl t ht) (Q.hXK t (hsub ht)) (Q.hXP' t (hsub ht)) Pr
      (hQK hv)).trans (hPrQ v hv)
  have hΓS : ∀ t ∈ Ret', ∀ θ, Γ t (Q.Xc t (EX.toA.toInS.C.Sc (ctr t) *ᵥ θ)) = 0 :=
    fun t ht θ => Sat9Rel.gammaR_split Pn (hFl t ht) Pr θ
  have hz : ∀ t ∈ Ret', ∀ i, (dsp t).2.2 i = ⟪(b i : En K.d),
      Γ t (mCLM (relHm G P hd j l.1.2 l.2) (Q.x₀ + ∑ k, t k • Q.w k))⟫_ℝ := by
    intro t ht i
    obtain ⟨d', hd', e, ⟨θ, rfl⟩, he⟩ := Submodule.mem_sup.1 (Q.hz t (hsub ht))
    have h0 : Γ t (mCLM (relHm G P hd j l.1.2 l.2) (Q.x₀ + ∑ k, t k • Q.w k) -
        ∑ i, (dsp t).2.2 i • (b i : En K.d)) = 0 := by
      rw [← he, map_add, hΓD t ht d' hd', zero_add]
      exact hΓS t ht θ
    rw [map_sub, sub_eq_zero] at h0
    have h2 : ∑ i, (dsp t).2.2 i • (b i : En K.d) ∈ relQ G P hd s l.1.2 :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).2
    rw [h0, hΓQ t ht _ h2, inner_sum_basis]
  have hH : ∀ t ∈ Ret', ‖mCLM (relHm G P hd j l.1.2 l.2) (Q.x₀ + ∑ k, t k • Q.w k)‖ ≤
      CG * c * Cx := fun t ht => (Q.hHc _ (Q.hrow t (hsub ht)).1).trans
    (mul_le_mul_of_nonneg_left (Q.hxn t (hsub ht)) (mul_nonneg hCG hc))
  refine ⟨{
    ha := Q.ha
    hs := Q.hs
    Pd := Q.Pd
    hPD := Q.hPD
    PrQ := Pr
    hPrD := hPrD
    hPrQ := hPrQ
    hPrm := hPrm
    hPrn := hPrn
    x₀ := Q.x₀
    w := Q.w
    hbasis := Q.hbasis
    hcube := hsub.trans Q.hcube
    hrow := fun t ht => Q.hrow t (hsub ht)
    hH := hH
    Γ := Γ
    hΓn := hΓn
    hΓD := hΓD
    hΓQ := hΓQ
    hΓm := fun t _ v => hPrm _
    hz := hz
    hzc := fun t ht => ?_
    Xc := Q.Xc
    hXn := fun t ht => Q.hXn t (hsub ht)
    hXi := fun t ht => Q.hXi t (hsub ht)
    hXK := fun t ht => Q.hXK t (hsub ht)
    hXP := fun t ht => Q.hXP t (hsub ht)
    hXP' := fun t ht => Q.hXP' t (hsub ht)
    hΓS := hΓS
    hsplit := fun t ht v hv => Sat9Rel.split_exists Pn (hFl t ht) (Q.hXK t (hsub ht))
      (Q.hXP t (hsub ht)) hCX (Q.hXi t (hsub ht)) hCθ v hv
    hl := Q.hl
    hhl := Q.hhl
    hlH := Q.hlH
    hlM := Q.hlM
    hctrU := fun t ht s hs hts => Q.hctrU t (hsub ht) s hs (hsub hts)
    hflat := fun t ht s hs hts => Q.hflat t (hsub ht) s hs (hsub hts)
    hyD := Q.hyD
    hy' := ?_
    hnd := by
      obtain ⟨t, ht⟩ := hne
      exact Sat9Rel.nondeg_of_rank (Sat9Rel.omK_self G hd) (Q.hrow t (hsub ht)).1 Q.hyD
        (Q.hxn t (hsub ht)) Q.hyn0 hκ0 hκ (Q.hrk t (hsub ht))
    hpos := fun t ht => Q.hpos t (hsub ht)
    htime := fun t ht => Q.htime t (hsub ht) }⟩
  · have h1 := norm_coord_le b (hz t ht)
    have h2 : ‖(dsp t).2.2‖ ≤ Cπ * (1 + CX * (CS * CX)) * (CG * c * Cx) :=
      h1.trans (((Γ t).le_of_opNorm_le (hΓn t ht) _).trans
        (mul_le_mul_of_nonneg_left (hH t ht) hCΓ))
    calc ((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) * ‖(dsp t).2.2‖
        ≤ ((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) *
            (Cπ * (1 + CX * (CS * CX)) * (CG * c * Cx)) :=
          mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = ((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) *
            (Cπ * (1 + CX * (CS * CX)) * (CG * Cx)) * c := by ring
      _ ≤ Cz * c := mul_le_mul_of_nonneg_right hCz hc
  · refine (Sat9Rel.infDist_partner_row G P hd Q.ha Q.htr Q.hyD' j (mul_nonneg hCG hc)
      Q.hHc).trans (le_trans ?_ hδ)
    exact mul_le_mul_of_nonneg_left Q.hyn (by positivity)

/-- **the graph data of one pair of labels from the geometry of its retained rows** (if there are
none: `graphData_of_empty'`) -/
theorem graph_of_pair {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s pc : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} (hpc : p₁ = pc + 1)
    {hr : 1 ≤ G.V.r}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (R : ChartRestV2 P ρ W Bst) {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ}
    {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L mm M₀ : ℕ} {ζ τ δ : ℝ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)} {Ret : Set (Fin (pc + 1) → ℝ)} {sG : ℝ≥0∞}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (pc + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {Cπ Cb CH CΓ CX Hl κn δr : ℝ} {M : ℕ}
    (hpr : Ret.Nonempty → Nonempty (PairGeom s P hd Rf c Cz j l EX HL Ret b dsp ctr
      Cπ Cb CH CΓ CX Hl κn δr M))
    (hτc : 0 < τ * c) (hC₁ : 0 ≤ C₁) (hc₂ : 0 ≤ c₂) (hCπ : 0 ≤ Cπ) (hCb : (pc : ℝ) + 2 ≤ Cb)
    (hCX : 1 ≤ CX) (hHl : 0 < Hl) (hM : 1 ≤ M * Hl)
    (hCk : (((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) + 1) * (1 + Cπ) ≤ Ck) (hc₂X : c₂ * CX ≤ 1)
    (hsmall : CX * (CΓ * (((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) * (2 * ζ))) ≤
      Real.exp (-(Dl + 2) * mm))
    (hsG : M₀ * (ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * Real.exp (-(mm : ℝ)) /
      (τ * c / Cb)) + (Module.finrank ℝ G.V.K - s : ℕ) * (M * ENNReal.ofReal (Hl * δ))) ≤ sG)
    (CL : CoverList Ret dsp M₀ ζ) :
    Nonempty (RelGraphDataUPS K.d (G.V.N - 2) G.V.r Λn lam ε Dl C₁ c₂ Ck L mm pc Ret sG
      ((relObj G P hd hρM hρC R s Rf c Cz).Dsub j l) ((relObj G P hd hρM hρC R s Rf c Cz).πD j l)
      ((relObj G P hd hρM hρC R s Rf c Cz).Hd j l) ((relObj G P hd hρM hρC R s Rf c Cz).φ j l)
      ((relObj G P hd hρM hρC R s Rf c Cz).Q j l) τ c Cz
      (relObj G P hd hρM hρC R s Rf c Cz).Qd CL δ (EX.toA.toInS.C.B.toIn.toExc HL)
      (fun _ _ x => ctr x) EX.toA.toInS.C.act EX.toA.toInS.C.Tr EX.toA.toInS.C.Sc
      EX.toA.toInS.C.Cθ EX.toA.toInS.eV
      (fun z => hatFrame G.relCocycle (EX.toA.toInS.pz z) (PS (EX.toA.toInS.pz z))) (Kc G hd)) := by
  have hCb0 : (0 : ℝ) < Cb := lt_of_lt_of_le (by positivity) hCb
  rcases Ret.eq_empty_or_nonempty with hem | hne
  · clear hpr
    subst hem
    refine graphData_of_empty' (qk := Module.finrank ℝ G.V.K - s) (Cb := Cb) (hl := Hl) (M := M)
      (τ := τ) (c := c) (δ := δ) (p := pc) _ ?_ _ _ _ _ CL _ _ _ _ _ _ _ _ _ hτc hC₁ ?_ hCb
      hHl hM hsG
    · refine (Sat6RelStage.finrank_Dsub_le G P hd hρM hρC R s Rf c Cz j l).trans ?_
      omega
    · refine le_trans ?_ hCk
      have h0 : (0 : ℝ) ≤ ((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) + 1 := by positivity
      have := mul_nonneg h0 hCπ
      change (((Module.finrank ℝ G.V.K - s : ℕ) : ℝ)) + 1 ≤ _
      linarith
  · obtain ⟨Gm⟩ := hpr hne
    have hsG' : M₀ * (ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * Real.exp (-(mm : ℝ)) /
        (τ * c / Cb)) + (Module.finrank ℝ G.V.K - s : ℕ) * (M * ENNReal.ofReal (Gm.hl * δ))) ≤
          sG := by
      refine le_trans ?_ hsG
      have : ENNReal.ofReal (Gm.hl * δ) ≤ ENNReal.ofReal (Hl * δ) := by
        rcases le_or_gt 0 δ with h0 | h0
        · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right Gm.hlH h0)
        · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos Gm.hhl.le h0.le)]
          exact bot_le
      gcongr
    exact Sat6RelGraph.graphDataUPS_of_stage P hd hr hρM hρC R Rf j l Gm.ha Gm.hs
      EX HL Gm.hcube Gm.hPD b Gm.PrQ Gm.hPrD Gm.hPrQ Gm.hPrm Gm.hPrn CL
      ctr Gm.x₀ Gm.w hCb0 Gm.hbasis Gm.hrow Gm.hH Gm.Γ Gm.hΓn Gm.hΓD
      Gm.hΓQ Gm.hΓm Gm.hz Gm.hzc Gm.Xc hCX Gm.hXn Gm.hXi Gm.hXK Gm.hXP Gm.hXP' Gm.hΓS
      Gm.hsplit Gm.hhl Gm.hlM Gm.hctrU Gm.hflat
      (fun t _ σ u hu => kernel_fixed EX HL (ctr t) σ hu) hτc hCk hc₂ hc₂X
      (by rw [one_mul]; exact hsmall) hC₁ hsG'

/-- **the row data of one pair of labels from the geometry of its retained rows** -/
theorem row_of_pair {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s pc : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV}
    {hr : 1 ≤ G.V.r} {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ}
    {Λn Dl : ℝ} {L mm : ℕ} {ζ δ : ℝ} {nP h : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {EX : Exc115InPenB RW BL Λn Dl δ L mm K.d PS hr hnP hPSm hPSi} {HL : L114 RW Λn}
    {j : ℕ} {l : (ℤ × (ℕ × P.𝒜)) × (ℕ × P.𝒜)} {Ret : Set (Fin (pc + 1) → ℝ)} {sR : ℝ≥0∞}
    {b : OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s l.1.2)}
    {dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ G.V.K - s) → ℝ)}
    {ctr : (Fin (pc + 1) → ℝ) → (EX.toA.toInS.C.B.toIn.toExc HL).Z}
    {Cπ Cb CH CΓ CX Hl κn δr : ℝ} {M : ℕ}
    (hpr : Ret.Nonempty → Nonempty (PairGeom s P hd Rf c Cz j l EX HL Ret b dsp ctr
      Cπ Cb CH CΓ CX Hl κn δr M))
    (hCb : (pc : ℝ) + 2 ≤ Cb) (hκn : 0 ≤ κn) (hκ1 : κn ≤ 1) (hδr : 0 ≤ δr)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (hσ : 0 < κn * (tauRel h - δr) - ‖Sat6RelRankOne.formCLM (omK G hd)‖ * δr)
    (hsR : ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
      ((κn * (tauRel h - δr) - ‖Sat6RelRankOne.formCLM (omK G hd)‖ * δr) / Cb)) ≤ sR) :
    Nonempty (RelRowDataT K.d K.m pc Ret sR (rowCast G hd (labRow G P l.1.2))
      (rowCast G hd (labRow G P l.2)) (Rf l.1.2) (tauRel h) dsp ζ) := by
  have hCb0 : (0 : ℝ) < Cb := lt_of_lt_of_le (by positivity) hCb
  rcases Ret.eq_empty_or_nonempty with hem | hne
  · clear hpr
    subst hem
    exact rowData_of_empty' (ω := ‖Sat6RelRankOne.formCLM (omK G hd)‖) (δ := δr) (κn := κn)
      (τ := tauRel h) (Cb := Cb) (p := pc) _ _ _ (tauRel_pos h) _ hζ0 hζ1 hκ1 hδr
      (ContinuousLinearMap.opNorm_nonneg _) hκn hσ hCb hsR
  · obtain ⟨Gm⟩ := hpr hne
    exact Sat6RelRankOne.rowData_of_plane (omK G hd) _ _ (Rf l.1.2) _ Gm.hyD Gm.hy' hκn
      Gm.hnd Gm.x₀ Gm.w hCb0 Gm.hbasis hσ hζ0 hζ1
      (fun t ht => ⟨Gm.hcube ht, (Gm.hrow t ht).2, Gm.hpos t ht, Gm.htime t ht⟩) hsR

/-- **The free data of the visits of Lemma 11.5**: the size `δ` of the exceptional set of shears,
the slack `εv` with the two numerical conditions of the proof (tex 4697), `L ≥ 1`, `m` above the
threshold of the lemma ("`L, ε` first, then `m`"), the depth `Jv ≥ L m` of each visit, the
coordinates `eV` of `V = span(x, y) ⊕ 𝓑`, the terminal correction `Hc, Kc` of the splitting with
its bound `Mt` ("a terminal right inverse `σ_*` of norm at most `M`", tex 1995; `0` is allowed) and
the thresholds `Cθ, thrA, thrU`. The splitting of the centers is the paper's `𝒫 S^{[j]}`
(`Sat9Rel.splitOp`, tex 4745–4749), with the property `PinS` proved in `VisitFree.EP`. -/
structure VisitFree {G : Cover (g := g) (κ := κ) μ} (RW : RelWalk G) (BL : BaseLaw RW) (d : ℕ)
    (Λn Dl δ : ℝ) (L mm : ℕ) (HL : L114 RW Λn)
    (HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn) (HU : ShearTailU G BL.ρ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ) (hr : 1 ≤ G.V.r)
    (hnP : nP = (G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) (VP : Sat8Rel.VisitPrem RW BL PS) : Type where
  hδ : 0 < δ
  εv : ℝ
  hεv : 0 < εv
  hεv1 : εv * (L + 3) < (Dl - 1) / 2
  hεv2 : εv * L < (2 - Dl) / 2
  hL1 : 1 ≤ L
  hmv : m0_115 (Λ := Λn) (Sat8Rel.visC VP hr hnP hPSm hPSi HL HA HU hεv).hc₀
    (Sat8Rel.visC VP hr hnP hPSm hPSi HL HA HU hεv).hK one_pos
    (Sat8Rel.visC VP hr hnP hPSm hPSi HL HA HU hεv).hC₅.le hεv hεv1 hεv2 ≤ mm
  Jv : ℕ → ℕ → ℕ
  hJv : ∀ N j, L * mm ≤ Jv N j
  eV : ℕ → ℕ → (Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2))
  Mt : ℝ
  hMt : 0 ≤ Mt
  Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ
  Kc : unitAreaLocus A → Matrix (Fin G.V.r) (Fin nP) ℝ
  hcorr : ∀ Y b, eucl (PS Y *ᵥ (Hc Y *ᵥ b)) ≤ Mt * RelPrefix58.qY G PS 0 Y b ∧
    eucl (Kc Y *ᵥ b) ≤ Mt * RelPrefix58.qY G PS 0 Y b
  Cθ : ℕ → ℕ → ℝ
  thrA : ℕ → ℕ → ℝ
  thrU : ℕ → ℕ → ℝ
  hthrA : ∀ N j, 0 ≤ thrA N j
  hthrU : ∀ N j, 0 ≤ thrU N j

/-- **the inputs of Lemma 11.5 at the visits**, constructed (`Sat8Rel.visitOf`) -/
noncomputable def VisitFree.EX₀ {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {d : ℕ} {Λn Dl δ : ℝ} {L mm : ℕ} {HL : L114 RW Λn}
    {HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hr : 1 ≤ G.V.r}
    {hnP : nP = (G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP) (N j : ℕ) :
    Exc115InPenB RW BL Λn Dl δ L mm d PS hr hnP hPSm hPSi :=
  Sat8Rel.visitOf VP hr hnP hPSm hPSi (Sat8Rel.visC VP hr hnP hPSm hPSi HL HA HU V.hεv) V.hεv
    V.hεv1 V.hεv2 V.hmv V.hL1 V.hδ (V.hJv N j) (V.eV N j)
    (fun z => Sat9Rel.splitOp G PS V.Hc V.Kc (V.Jv N j) (V.eV N j) z.1) (V.Cθ N j) (V.hthrA N j)
    (V.hthrU N j)

/-- the same record behind a choice, so that the kernel does not unfold the construction in the
types of the later fields; it **is** the constructed one (`VisitFree.EX_eq`) -/
noncomputable def VisitFree.EX {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {d : ℕ} {Λn Dl δ : ℝ} {L mm : ℕ} {HL : L114 RW Λn}
    {HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hr : 1 ≤ G.V.r}
    {hnP : nP = (G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP) (N j : ℕ) :
    Exc115InPenB RW BL Λn Dl δ L mm d PS hr hnP hPSm hPSi :=
  Classical.choose (⟨V.EX₀ N j, rfl⟩ : ∃ E, E = V.EX₀ N j)

theorem VisitFree.EX_eq {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {d : ℕ} {Λn Dl δ : ℝ} {L mm : ℕ} {HL : L114 RW Λn}
    {HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hr : 1 ≤ G.V.r}
    {hnP : nP = (G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}
    (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP) (N j : ℕ) :
    V.EX N j = V.EX₀ N j :=
  Classical.choose_spec (⟨V.EX₀ N j, rfl⟩ : ∃ E, E = V.EX₀ N j)

section VisitFacts

variable {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {d : ℕ} {Λn Dl δ : ℝ} {L mm : ℕ} {HL : L114 RW Λn}
    {HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {hr : 1 ≤ G.V.r}
    {hnP : nP = (G.V.N - 2) / 2} {hPSm : Measurable PS}
    {hPSi : ∀ x, Function.Injective (PS x).mulVec} {VP : Sat8Rel.VisitPrem RW BL PS}

/-- **The splitting of the centers is the paper's `𝒫 S^{[j]}`** (tex 4745–4749), proved -/
theorem VisitFree.EP (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP)
    (N j : ℕ) : Nonempty (PinS (V.EX N j).toA.toInS PS V.Mt) := by
  rw [V.EX_eq]
  exact ⟨{ eθ := Equiv.refl _, Hc := V.Hc, Kc := V.Kc, hcorr := V.hcorr
           hScpin := fun z θ => Sat9Rel.splitOp_mulVec G PS V.Hc V.Kc (V.Jv N j) (V.eV N j) z.1 θ }⟩

/-- the centers of a visit are points of the good locus -/
theorem VisitFree.pz_emb (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP)
    (N j : ℕ) : MeasurableEmbedding (V.EX N j).toA.toInS.pz := by
  rw [V.EX_eq]
  exact MeasurableEmbedding.subtypeVal (Sheets717.measurableSet_good (G := G))

/-- the centers of a visit are good points -/
theorem VisitFree.pz_good (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP)
    (N j : ℕ) (z : (V.EX N j).toA.toInS.C.B.Z) : (V.EX N j).toA.toInS.pz z ∈ G.good := by
  revert z
  rw [V.EX_eq]
  exact fun z => z.2

/-- the depth of the visit is the chosen one -/
theorem VisitFree.EX_Jv (V : VisitFree RW BL d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP)
    (N j : ℕ) : (V.EX N j).toA.toInS.Jv = V.Jv N j := by
  rw [V.EX_eq]; rfl

end VisitFacts

/-- **The data of Lemmas 11.5, 11.6 on one patch in rank at least two, from the retained rows.**
The fields from `Vd` to `hεS` (Lemma 11.5 at the visits, the centers and their domination, the
thresholds) are those of `CocyclePinS.RelFcInL`, with the same classes and quotes; the thresholds
are jointly possible.  Changed:
* `Vd`: the free data of the visits instead of the record `EX` of the inputs of Lemma 11.5, which
  is constructed (`VisitFree.EX`);
* `hlblpar` (D/C): the rows of `Rt₀` have a label in the compact set of the list model and a
  possible parameter at the level `e`;
* **`hρd`, `hctr`** (D): `ρ ≤ C_d ρ₀`, and the center of a hit is the earlier point `a_{-J} ω` of
  its source (tex 4869–4870: "At one retained center"; the plaque label and the section coordinate
  determine the point).  The domination `hdom` of the law of the centers and the pin `EP` of the
  splitting are **proved** (`Sat9Rel.centers_dom`, `VisitFree.EP`);
* **`hpair`** (D + G): at a pair of labels **with a row retained in the end** the geometry
  `PairGeo` of these rows (`PairGeom` is proved from it), instead of the graph data
  `RelGraphDataUPS` and the row data `RelRowDataT` at every pair where a forecast fails;
* `hCz, hCθ, hδj` (C): `C_z` and `C_θ` after the compact constants, `δ_r` reached at the late
  visits;
* **`LC`**: the loss of the source restrictions and the retention of every hit, from some late
  visit on, whose source satisfies the two events of Section 11.4 (`Sat9Rel.LateSrc`).
* `Cπ … δr` (G): the compact constants, and the order of choices `hCk … hsR` (C). -/
structure RelFcInLT {G : Cover (g := g) (κ := κ) μ} (RW : RelWalk G) (BL : BaseLaw RW)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (s : ℕ) {pc : ℕ}
    (P : PlaqueAtlas G Wf p₁) {K : DiscreteConstants} (hd : K.d = G.V.dV)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC)
    (R : ChartRestV2 P ρ W Bst) (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz : ℝ) (h : ℕ)
    (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L mm j₀ : ℕ) {𝒜p : Type} [MeasurableSpace 𝒜p]
    (H : ℕ → Set (unitAreaLocus A)) (labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p)
    (hlab : ∀ N j, Measurable (labp N j))
    (κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜)
    (cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ)
    (gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜) (εF : ℝ≥0∞)
    {Yb : Type} [MeasurableSpace Yb]
    (Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb) (Bad : Set Yb)
    (Md : RelDisp76 ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ G.V.K - s)) (ζ : ℝ) (e : Md.E) (HL : L114 RW Λn)
    (HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn) (HU : ShearTailU G BL.ρ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ) (χ : ℝ)
    (HS : RelPrefixTail G PS BL.ρ χ) (hr : 1 ≤ G.V.r) (hnP : nP = (G.V.N - 2) / 2)
    (hPSm : Measurable PS) (hPSi : ∀ x, Function.Injective (PS x).mulVec)
    (VP : Sat8Rel.VisitPrem RW BL PS) :
    Type 1 where
  b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ G.V.K - s)) ℝ (relQ G P hd s a)
  Rt₀ : ℕ → ℕ → Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ))
  hRt₀ : ∀ N j, MeasurableSet (Rt₀ N j)
  sG : ℝ≥0∞
  sR : ℝ≥0∞
  m₀ : ℝ≥0∞
  εB : ℝ≥0∞
  N₀ : ℕ
  δ : ℝ
  Vd : VisitFree RW BL K.d Λn Dl δ L mm HL HA HU PS hr hnP hPSm hPSi VP
  ctrR : ∀ N j, ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ) →
    ((Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).Z
  hctrR : ∀ N j, Measurable (ctrR N j)
  Cd : ℝ≥0∞
  hρd : ρ ≤ Cd • BL.ρ
  hctr : ∀ N j, j₀ ≤ j → ∀ᵐ ω ∂(ρ.restrict (H j)), ∀ a,
    (Vd.EX N j).toA.toInS.pz (ctrR N j ((labp N j ω, a), cube j ω)) =
      SL2.aSL (-((Vd.EX N j).toA.toInS.Jv : ℝ)) • ω
  hbd : ∀ N j, j₀ ≤ j →
    Cd * ENNReal.ofReal ((Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).bound ≤ εB
  hthr : ∀ N j, j₀ ≤ j → (Vd.EX N j).toA.toInS.C.thrA * (Vd.EX N j).toA.toInS.C.thrU ≤
    C₁ * Real.exp ((Λn + ε) * (L * mm))
  εA : ℝ≥0∞
  εU : ℝ≥0∞
  εS : ℝ≥0∞
  εs : ℝ
  hεs : 0 < εs
  hAthr : ∀ N j, j₀ ≤ j → ((G.V.N - 2 + G.V.r + 2).choose (iPpin (G.V.N - 2) G.V.r) : ℝ) ^ 2 *
    Real.exp (((L * mm : ℕ) : ℝ) * (Λn + εs)) ≤ (Vd.EX N j).toA.toInS.C.thrA
  hεA : Cd * ENNReal.ofReal (tailA HA hεs (L * mm) (iPpin (G.V.N - 2) G.V.r)) ≤ εA
  TU : ℝ
  hTU : 1 ≤ TU
  hUthr : ∀ N j, j₀ ≤ j → 2 ^ (G.V.N - 2 + G.V.r + 2) * (((G.V.N - 2 + G.V.r + 2).factorial : ℝ) *
    TU ^ (G.V.N - 2 + G.V.r + 2)) ≤ (Vd.EX N j).toA.toInS.C.thrU
  hεU : Cd * ENNReal.ofReal (HU.bd TU) ≤ εU
  εP : ℝ
  hεP : 0 < εP
  hthrS : ∀ N j, j₀ ≤ j →
    (Vd.EX N j).toA.toInS.C.Cθ * Real.exp ((χ + εP) * ((L * mm : ℕ) : ℝ)) ≤
    Real.exp (-(lam - ε) * (L * mm))
  hεS : Cd * ENNReal.ofReal (tailS HS Vd.hMt hεP (L * mm)) ≤ εS
  hlblpar : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ Rt₀ N j →
    Md.lbl l ∈ Md.C ∧ Md.par l t ∈ Md.W e (Md.lbl l)
  Cπ : ℝ
  Cb : ℝ
  Cx : ℝ
  CG : ℝ
  CY : ℝ
  CS : ℝ
  CX : ℝ
  Hl : ℝ
  M : ℕ
  κn : ℝ
  δr : ℝ
  P57 : Sat11Rel.Plane57 G PS
  hpair : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l,
    {t | (l, t) ∈ retC (rt0 (Rt₀ N j) (ctrR N j) ((Vd.EX N j).toA.toInS.C.bc lam ε))
      (ctrR N j) ((Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).B}.Nonempty →
    Nonempty (PairGeo s P hd Rf c j (lwP gl l) (Vd.EX N j) HL P57
      {t | (l, t) ∈ retC (rt0 (Rt₀ N j) (ctrR N j) ((Vd.EX N j).toA.toInS.C.bc lam ε))
        (ctrR N j) ((Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).B} (b (gl l.1.2)) (Md.dsp l)
      (fun t => ctrR N j (l, t)) Cπ Cb Cx CG CY CS CX Hl M)
  hCdt : Cd ≠ ⊤
  LC : Sat9Rel.LateSrc ρ H labp hlab κp cube Φ Bad j₀ Rt₀ m₀ fun j =>
    Sat9Rel.PrefixGood G PS Vd.Hc Vd.Kc (χ + εP) j ∩ Sat9Rel.GrowGood G VP.grow.choose j
  hCπ : 0 ≤ Cπ
  hCb : (pc : ℝ) + 2 ≤ Cb
  hCX : 1 ≤ CX
  hHl : 0 < Hl
  hM : 1 ≤ M * Hl
  hCG : 0 ≤ CG
  hCY : 0 ≤ CY
  hCS : 0 ≤ CS
  hCz : ((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) *
    (Cπ * (1 + CX * (CS * CX)) * (CG * Cx)) ≤ Cz
  hCθ : ∀ N j, j₀ ≤ j → CX * (CG * c * Cx + Cz * c) ≤ (Vd.EX N j).toA.toInS.C.Cθ
  hδj : CG * c * Real.exp (-(j₀ : ℝ)) * CY ≤ δr
  hκn : 0 ≤ κn
  hκ1 : κn ≤ 1
  hκc : κn * (2 * (Cx * CY)) ≤ 1
  hδr : 0 ≤ δr
  hCk : (((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) + 1) * (1 + Cπ) ≤ Ck
  hc₂X : c₂ * CX ≤ 1
  hζ1 : ζ ≤ 1
  hsmall : CX * (Cπ * (1 + CX * (CS * CX)) * (((Module.finrank ℝ G.V.K - s : ℕ) : ℝ) * (2 * ζ))) ≤
    Real.exp (-(Dl + 2) * mm)
  hσ : 0 < κn * (tauRel h - δr) - ‖Sat6RelRankOne.formCLM (omK G hd)‖ * δr
  hsG : Md.M₀ * (ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * Real.exp (-(mm : ℝ)) /
    (tauRel h * c / Cb)) + (Module.finrank ℝ G.V.K - s : ℕ) *
      (M * ENNReal.ofReal (Hl * δ))) ≤ sG
  hsR : ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
    ((κn * (tauRel h - δr) - ‖Sat6RelRankOne.formCLM (omK G hd)‖ * δr) / Cb)) ≤ sR
  hshare : ((m₀ + (εA + εU + εS)) + εB) + (sG + sR) ≤ εF

/-- the averaged cost does not change when the rows with centers in null sets are dropped -/
theorem late_of_null {Z' 𝓛' Pt' T' Y' : Type} [MeasurableSpace Z'] [MeasurableSpace 𝓛']
    [MeasurableSpace Pt'] [MeasurableSpace T'] {ρ : Measure Z'} {H : ℕ → Set Z'}
    {labp : ℕ → ℕ → Z' → 𝓛'} {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel 𝓛' Pt'} {cube : ℕ → Z' → T'} {Φ : ℕ → ℕ → Z' × Pt' → Y'} {Bad : Set Y'}
    {j₀ : ℕ} {Rt₀ : ℕ → ℕ → Set ((𝓛' × Pt') × T')} {m₀ : ℝ≥0∞}
    (h : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
        ({q | ((labp N j q.1, q.2), cube j q.1) ∉ Rt₀ N j} ∩ (Φ N j ⁻¹' Bad)ᶜ) ≤ N * m₀)
    {Zc : ℕ → ℕ → Type} [∀ N j, MeasurableSpace (Zc N j)]
    {ctr : ∀ N j, (𝓛' × Pt') × T' → Zc N j} (hctr : ∀ N j, Measurable (ctr N j))
    (hlab' : ∀ N j, Measurable (labp N j)) (hcube : ∀ j, Measurable (cube j))
    {νc : ∀ N j, Measure (Zc N j)} {Bf : ∀ N j, Set (Zc N j)}
    (hBm : ∀ N j, MeasurableSet (Bf N j)) (hB0 : ∀ N j, νc N j (Bf N j) = 0) {Cd : ℝ≥0∞}
    (hdom : ∀ N j, j₀ ≤ j →
      ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).map
        (fun q => ctr N j ((labp N j q.1, q.2), cube j q.1)) ≤ Cd • νc N j) :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
        ({q | ((labp N j q.1, q.2), cube j q.1) ∉ rt0 (Rt₀ N j) (ctr N j) (Bf N j)} ∩
          (Φ N j ⁻¹' Bad)ᶜ) ≤ N * m₀ := by
  filter_upwards [h] with N hN
  refine le_trans (Finset.sum_le_sum fun j hj => ?_) hN
  have hf : Measurable fun q : Z' × Pt' => ctr N j ((labp N j q.1, q.2), cube j q.1) :=
    (hctr N j).comp ((((hlab' N j).comp measurable_fst).prodMk measurable_snd).prodMk
      ((hcube j).comp measurable_fst))
  have h0 : ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
      ((fun q : Z' × Pt' => ctr N j ((labp N j q.1, q.2), cube j q.1)) ⁻¹' Bf N j) = 0 := by
    rw [← Measure.map_apply hf (hBm N j)]
    refine le_antisymm ((hdom N j (Finset.mem_filter.1 hj).2 _).trans ?_) bot_le
    rw [FunLike.coe_smul, Pi.smul_apply, hB0, smul_zero]
  refine (measure_mono (t := ({q | ((labp N j q.1, q.2), cube j q.1) ∉ Rt₀ N j} ∩
    (Φ N j ⁻¹' Bad)ᶜ) ∪ ((fun q : Z' × Pt' => ctr N j ((labp N j q.1, q.2), cube j q.1)) ⁻¹'
      Bf N j)) ?_).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  rintro q ⟨hq, hb⟩
  by_cases h1 : ((labp N j q.1, q.2), cube j q.1) ∈ Rt₀ N j
  · exact Or.inr (not_not.1 fun h2 => hq ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, hb⟩

set_option maxHeartbeats 800000 in
/-- **The forecast data `RelFcInL` of a patch in rank at least two, constructed**: the graph data at
every pair where the graph forecast fails (`Sat6RelGraph.graphDataUPS_of_stage`, or
`graphData_of_empty'` when no row is retained), the row data (`rowData_of_plane`,
`rowData_of_empty'`), the averaged cost (`LateCost.hlateA`) -/
theorem RelFcInLT.toRelFcInL {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ s pc : ℕ}
    {P : PlaqueAtlas G Wf p₁} {K : DiscreteConstants} {hd : K.d = G.V.dV} (hpc : p₁ = pc + 1)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC}
    {R : ChartRestV2 P ρ W Bst} {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ} {h : ℕ}
    {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L mm j₀ : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)} (hH : ∀ j, MeasurableSet (H j))
    {labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜}
    [hκ : ∀ N j, IsMarkovKernel (κp N j)]
    {cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ} (hcube : ∀ j, Measurable (cube j))
    {gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb]
    {Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    {Md : RelDisp76 ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ G.V.K - s)} {ζ : ℝ} {e : Md.E} {HL : L114 RW Λn}
    {HA : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail G PS BL.ρ χ} {hr : 1 ≤ G.V.r} {hnP : nP = (G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {VP : Sat8Rel.VisitPrem RW BL PS}
    (hc : 0 < c) (hC₁ : 0 ≤ C₁) (hc₂ : 0 ≤ c₂) (hζ0 : 0 ≤ ζ)
    (F : RelFcInLT RW BL s P hd hρM hρC R Rf c Cz h Λn lam ε Dl C₁ c₂ Ck L mm j₀ H labp hlab κp
      cube gl εF Φ Bad Md ζ e HL HA HU PS χ HS hr hnP hPSm hPSi VP) :
    Nonempty (RelFcInL RW BL (relObj G P hd hρM hρC R s Rf c Cz) (Kc G hd) h Λn lam ε Dl C₁ c₂ Ck
      L mm pc j₀ H labp hlab κp cube gl εF Φ Bad Md ζ e HL HA HU PS χ HS hr hnP hPSm hPSi) := by
  have hτc : 0 < tauRel h * c := mul_pos (tauRel_pos h) hc
  -- the cost of the approximation errors at late visits (tex 4532, 4796–4815)
  obtain ⟨LC⟩ := F.LC.toLateCost
    (Sat9Rel.events_mass F.hCdt F.hρd HS F.Vd.hMt F.hεP F.Vd.hcorr VP.grow)
  -- the centers with the flag property (all but a null set of the visit)
  have hB : ∀ N j, ∃ B : Set (F.Vd.EX N j).toA.toInS.C.B.Z, MeasurableSet B ∧
      (F.Vd.EX N j).toA.toInS.C.B.ν B = 0 ∧ ∀ z, z ∉ B →
        Sat9Rel.FlagAt G PS (F.Vd.EX N j).toA.toInS.Jv ((F.Vd.EX N j).toA.toInS.pz z) :=
    fun N j => Sat9Rel.exists_flagSet _ (VP.flag _)
  choose Bf hBm hB0 hBf using hB
  have hdom : ∀ N j, j₀ ≤ j →
      ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)).map
        (fun q => F.ctrR N j ((labp N j q.1, q.2), cube j q.1)) ≤
      F.Cd • ((F.Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).ν := fun N j hj =>
    Sat9Rel.centers_dom F.hρd (F.Vd.pz_emb N j) (measurable_smul_unitArea _)
      (F.Vd.EX N j).toA.toInS.hνpin (H j) (hlab N j) (κp N j) (hcube j) (F.hctrR N j)
      (F.hctr N j hj)
  have hsub : ∀ N j, rt0 (F.Rt₀ N j) (F.ctrR N j) (Bf N j) ⊆ F.Rt₀ N j := fun N j =>
    inter_subset_left
  have hpair : ∀ N j, F.N₀ ≤ N → j₀ ≤ j → ∀ l,
      {t | (l, t) ∈ retC (rt0 (rt0 (F.Rt₀ N j) (F.ctrR N j) (Bf N j)) (F.ctrR N j)
        ((F.Vd.EX N j).toA.toInS.C.bc lam ε)) (F.ctrR N j)
          ((F.Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).B}.Nonempty →
      Nonempty (PairGeom s P hd Rf c Cz j (lwP gl l) (F.Vd.EX N j) HL
        {t | (l, t) ∈ retC (rt0 (rt0 (F.Rt₀ N j) (F.ctrR N j) (Bf N j)) (F.ctrR N j)
          ((F.Vd.EX N j).toA.toInS.C.bc lam ε)) (F.ctrR N j)
            ((F.Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).B} (F.b (gl l.1.2)) (Md.dsp l)
        (fun t => F.ctrR N j (l, t)) F.Cπ F.Cb (F.CG * c * F.Cx)
        (F.Cπ * (1 + F.CX * (F.CS * F.CX))) F.CX F.Hl F.κn F.δr F.M) := by
    intro N j hN hj l hne
    have hss : {t | (l, t) ∈ retC (rt0 (rt0 (F.Rt₀ N j) (F.ctrR N j) (Bf N j)) (F.ctrR N j)
          ((F.Vd.EX N j).toA.toInS.C.bc lam ε)) (F.ctrR N j)
            ((F.Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).B} ⊆
        {t | (l, t) ∈ retC (rt0 (F.Rt₀ N j) (F.ctrR N j) ((F.Vd.EX N j).toA.toInS.C.bc lam ε))
          (F.ctrR N j) ((F.Vd.EX N j).toA.toInS.C.B.toIn.toExc HL).B} :=
      fun t ht => ⟨⟨hsub N j ht.1.1, ht.1.2⟩, ht.2⟩
    obtain ⟨Q⟩ := F.hpair N j hN hj l (hne.mono hss)
    obtain ⟨Pn⟩ := F.Vd.EP N j
    exact (Q.toPairGeoX (F.Vd.pz_emb N j).injective (F.Vd.pz_good N j)).toPairGeom Pn hss hne F.hκn
      F.hκc (fun t ht => hBf N j _ ht.1.1.2) hc.le F.hCπ F.hCG
      F.hCS
      (zero_le_one.trans F.hCX) F.hCz (F.hCθ N j hj)
      (late_le hj (mul_nonneg F.hCG hc.le) F.hCY F.hδj)
  refine ⟨{
    Rt₀ := fun N j => rt0 (F.Rt₀ N j) (F.ctrR N j) (Bf N j)
    hRt₀ := fun N j => (F.hRt₀ N j).inter (F.hctrR N j (hBm N j).compl)
    hcube := hcube
    sG := F.sG
    sR := F.sR
    m₀ := F.m₀
    εB := F.εB
    N₀ := F.N₀
    δ := F.δ
    EX := F.Vd.EX
    ctrR := F.ctrR
    hctrR := F.hctrR
    Mt := F.Vd.Mt
    hMt := F.Vd.hMt
    EP := fun N j => (F.Vd.EP N j).some
    Cd := F.Cd
    hdom := hdom
    hbd := F.hbd
    hthr := F.hthr
    εA := F.εA
    εU := F.εU
    εS := F.εS
    εs := F.εs
    hεs := F.hεs
    hAthr := F.hAthr
    hεA := F.hεA
    TU := F.TU
    hTU := F.hTU
    hUthr := F.hUthr
    hεU := F.hεU
    εP := F.εP
    hεP := F.hεP
    hthrS := F.hthrS
    hεS := F.hεS
    hGdU := fun N j hN hj l _ => ⟨fun t ht =>
        F.hlblpar N j hN hj l t (hsub N j ht), fun CL =>
      graph_of_pair hpc hρM hρC R (hpair N j hN hj l) hτc hC₁ hc₂ F.hCπ F.hCb F.hCX F.hHl F.hM
        F.hCk F.hc₂X F.hsmall F.hsG CL⟩
    hRd := fun N j hN hj l _ _ => ⟨fun t ht =>
        F.hlblpar N j hN hj l t (hsub N j ht),
      row_of_pair (hpair N j hN hj l) F.hCb F.hκn F.hκ1 F.hδr hζ0 F.hζ1 F.hσ F.hsR⟩
    hlateA := late_of_null (LC.hlateA hH) F.hctrR hlab hcube hBm hB0 hdom
    hshare := F.hshare }⟩

end Sat7Rel
end RationalBilliards
