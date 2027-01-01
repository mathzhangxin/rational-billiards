/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.ListModelFromCompact
import RationalBilliards.Sec11_Relative.GraphDataRankOne

/-!
# The forecast data of Lemma 11.6 in rank one on a stage

Paper, Lemma 11.6 with `n = 0` (tex 4817–4896, 4880–4881, Remark "Rank one", tex 4953–4957).

* `rowData_of_plane`, `graphData0_of_empty`: the row data (any rank) from the plane, the
  form and the displacement of the rows; the rank-one graph data at labels without rows;
* `RowTies`: what a **retained row** of a pair of labels satisfies, in rank one, for the actual
  objects
  of a stage;
* `relFcIn0_of_ties`: the whole structure `CocyclePinS.RelFcIn0` for the actual test objects
  `relObj`, from the ties of the retained rows, the averaged cost of the other rows and the order of
  choices.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat6RelRankOne

open StageRelV6 StageMixRelV9 CocyclePinS MixedCase RelPins StageGraphObjs

/-- the form `Ω(u, v) = u ⬝ J v` as a continuous bilinear form on the Euclidean model -/
noncomputable def formCLM {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) : En d →L[ℝ] En d →L[ℝ] ℝ :=
  ((innerSL ℝ : En d →L[ℝ] En d →L[ℝ] ℝ).comp (mCLM J)).flip

lemma formCLM_apply {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) (u v : En d) :
    formCLM J u v = WithLp.ofLp u ⬝ᵥ J *ᵥ WithLp.ofLp v := by
  change ⟪mCLM J v, u⟫_ℝ = _
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [mCLM_apply]

/-- **The row data from the plane of the source** (any rank; tex 4843–4848).  Hypotheses: `hyD`,
`hy'`
("`dist(y', D) = O(cd)`"), `hnd` (G: "the restriction of the form has a uniformly bounded inverse
modulo its radical"), the frame `Rf` of the radical `R`, the section basis, the rows in the cube
with `Ω(x, y) = 1`, `Ω(x, y') > 0` and first displacement component `-log Ω(x, y')`, and the order
of choices `hσ`, `hsR`.  The splitting `y' - y = u + e` is constructed -/
theorem rowData_of_plane {d mR p kq : ℕ} {Ret : Set (Fin (p + 1) → ℝ)} {sR : ℝ≥0∞}
    (J : Matrix (Fin d) (Fin d) ℝ) (y y' : Fin d → ℝ) (Rf : Matrix (Fin d) (Fin mR) ℝ) {τ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {ζm κ δ Cb : ℝ} (D : Submodule ℝ (En d))
    (hyD : WithLp.toLp 2 y ∈ D) (hy' : infDist (WithLp.toLp 2 y') (D : Set (En d)) ≤ δ)
    (hκ : 0 ≤ κ) (hnd : ∀ v ∈ D, ∃ x ∈ D, ‖x‖ ≤ 1 ∧
      κ * infDist v (colSp Rf : Set (En d)) ≤ |WithLp.ofLp x ⬝ᵥ J *ᵥ WithLp.ofLp v|)
    (x₀ : En d) (w : Fin (p + 1) → En d) (hCb : 0 < Cb)
    (hbasis : ∀ v ∈ D, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
      v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖)
    (hσ : 0 < κ * (τ - δ) - ‖formCLM J‖ * δ) (hζ0 : 0 ≤ ζm) (hζ1 : ζm ≤ 1)
    (hRet : ∀ t ∈ Ret, t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
      WithLp.ofLp (x₀ + ∑ i, t i • w i) ⬝ᵥ J *ᵥ y = 1 ∧
      0 < WithLp.ofLp (x₀ + ∑ i, t i • w i) ⬝ᵥ J *ᵥ y' ∧
      (dsp t).1 = -Real.log (WithLp.ofLp (x₀ + ∑ i, t i • w i) ⬝ᵥ J *ᵥ y'))
    (hsR : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζm) /
      ((κ * (τ - δ) - ‖formCLM J‖ * δ) / Cb)) ≤ sR) :
    Nonempty (RelRowDataT d mR p Ret sR y y' Rf τ dsp ζm) := by
  refine ⟨{
    Ω := formCLM J
    Dsub := D
    R := colSp Rf
    hR := fun v hv => mem_colSp.1 hv
    u := D.starProjection (WithLp.toLp 2 y') - WithLp.toLp 2 y
    e := WithLp.toLp 2 y' - D.starProjection (WithLp.toLp 2 y')
    hu := D.sub_mem (Submodule.starProjection_apply_mem _ _) hyD
    hy' := by abel
    κ := κ
    δ := δ
    hκ := hκ
    he := ?_
    hnd := fun v hv => ?_
    x₀ := x₀
    w := w
    Cb := Cb
    hCb := hCb
    hbasis := fun v hv hv1 => ?_
    hσ := hσ
    ζ := ζm
    hζ0 := hζ0
    hζ1 := hζ1
    hRet := fun t ht => ?_
    el := 0
    htime := fun t ht => ?_
    hζm := by rw [add_zero]
    hsR := hsR }⟩
  · rw [← dist_eq_norm, Submodule.dist_starProjection_eq_infDist]; exact hy'
  · obtain ⟨x, h1, h2, h3⟩ := hnd v hv
    exact ⟨x, h1, h2, by rw [formCLM_apply]; exact h3⟩
  · obtain ⟨a₀, a, h1, h2⟩ := hbasis v hv
    exact ⟨a₀, a, h1, h2.trans (by nlinarith)⟩
  · obtain ⟨h1, h2, h3, -⟩ := hRet t ht
    exact ⟨h1, by rw [formCLM_apply]; exact h2, by rw [formCLM_apply]; exact h3⟩
  · obtain ⟨-, -, -, h4⟩ := hRet t ht
    rw [formCLM_apply, h4]
    simp

/-- the rank-one graph data hold at every pair of labels without retained rows, for every plane of
dimension `≤ p + 2` (as `Sat6RelStage.graphData_of_empty`) -/
theorem graphData0_of_empty {dd : ℕ} {Dl C₁ c₂ Ck : ℝ} {m p : ℕ} {sG : ℝ≥0∞}
    (Dsub : Submodule ℝ (En dd)) (hD : Module.finrank ℝ Dsub ≤ p + 2) (Hd : En dd →L[ℝ] En dd)
    (φ : En dd →L[ℝ] ℝ) (Q : Submodule ℝ (En dd)) {τ c Cz : ℝ} {qk kq M₀ : ℕ} {ζ Cb : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList ∅ dsp M₀ ζ)
    (hτc : 0 < τ * c) (hC₁ : 0 ≤ C₁) (hCk : (qk : ℝ) + 1 ≤ Ck) (hCb : (p : ℝ) + 2 ≤ Cb)
    (hζ : ζ ≤ Real.exp (-(Dl + 2) * m))
    (hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
      (τ * c / Cb)) + qk * ENNReal.ofReal (4 * Real.exp (-(m : ℝ)))) ≤ sG) :
    Nonempty (RelGraphData0 Dl C₁ c₂ Ck m p ∅ sG Dsub Hd φ Q τ c Cz qk CL) := by
  classical
  obtain ⟨x₀, w, hb⟩ := Sat6RelStage.exists_frame Dsub hD
  exact ⟨{
    hRc := empty_subset _
    ιQ := 0
    Cι := 0
    hιn := fun q => by simp
    hιQ := fun q => Submodule.zero_mem _
    hdspz := fun t ht => absurd ht (notMem_empty _)
    K₀ := fun _ => ⊥
    cξ := fun _ => 0
    e := fun _ => 0
    ab := Dsubᗮ.starProjection
    hdec := fun v => by
      have h := Submodule.sub_starProjection_mem_orthogonal (K := Dsubᗮ) v
      rw [Submodule.orthogonal_orthogonal] at h
      simpa only [_root_.zero_apply, zero_smul, Finset.sum_const_zero, zero_add] using h
    hcD := fun _ _ _ => rfl
    hcK := fun _ _ _ => rfl
    habD := fun v hv => by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
      exact hv
    habK := fun _ v hv => by rw [(Submodule.mem_bot ℝ).1 hv, map_zero]
    he := fun _ => by simp
    Cξ := 1
    hc := fun _ => by simp
    hab := Submodule.starProjection_norm_le _
    hCk := by rw [mul_one]; exact hCk
    hτc := hτc
    x₀ := x₀
    w := w
    Cb := Cb
    hCb := lt_of_lt_of_le (by positivity) hCb
    hbasis := fun v hv => by
      obtain ⟨a₀, a, h1, h2⟩ := hb v hv
      exact ⟨a₀, a, h1, h2.trans (mul_le_mul_of_nonneg_right hCb (norm_nonneg v))⟩
    hCι := le_rfl
    Cφ := 0
    hφ := fun t ht => absurd ht (notMem_empty _)
    Ce := 0
    hlink := fun t ht => absurd ht (notMem_empty _)
    hζ := hζ
    hCs := by simpa using hC₁
    hsG := hsG }⟩

section Stage

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open MixRel22 (lwP)

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **What a retained row of a pair of plaque labels `(a, a')` satisfies in rank one** (D + G; tex
4785–4848 with `n = 0`): the source label is on a complete component with `dim (D ∩ K) = s`; the
projection to `Q` along `D` is bounded by `Cπ`; `(x₀, w)` is a section basis of `D` with constant
`Cb`; `Rf a` spans a space `R` modulo which the form is nondegenerate on `D` with constant `κn`;
`y ∈ D`, `dist(y', D) ≤ δ`; the row `x = x₀ + ∑ t_k w_k` is in the cube and in `D`, `Ω(x, y) = 1`,
`Ω(x, y') > 0`; its parameter is `(-log Ω(x, y'), Γ(H x / d))`, the second component in the
orthonormal basis `b a` of `Q`, of size `O(c)` -/
def RowTies (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (hN : I.G.V.N = 2) (hp : p = 1 + s)
    (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) (c Cz Cπ Cb κn δ : ℝ) {pc : ℕ}
    (b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a))
    (j : ℕ) (a a' : ℕ × P.𝒜) (x₀ : En K.d) (w : Fin (pc + 1) → En K.d)
    (dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ I.G.V.K - s) → ℝ))
    (t : Fin (pc + 1) → ℝ) : Prop :=
  ∃ (ha : P.cmp a.2 ∈ I.G.completeC)
    (hs : Module.finrank ℝ
      (colSp (coneMatK I.G P hd a) ⊓ Kc I.G hd : Submodule ℝ (En K.d)) = s),
    (∀ v, ‖projQ (isCompl_rankOne I P hd hN hp ha hs) v‖ ≤ Cπ * ‖v‖) ∧
    (∀ v ∈ colSp (coneMatK I.G P hd a), ∃ (a₀ : ℝ) (a : Fin (pc + 1) → ℝ),
      v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖) ∧
    (∀ v ∈ colSp (coneMatK I.G P hd a), ∃ x ∈ colSp (coneMatK I.G P hd a), ‖x‖ ≤ 1 ∧
      κn * infDist v (colSp (Rf a) : Set (En K.d)) ≤
        |WithLp.ofLp x ⬝ᵥ omK I.G hd *ᵥ WithLp.ofLp v|) ∧
    WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a)) ∈ colSp (coneMatK I.G P hd a) ∧
    infDist (WithLp.toLp 2 (rowCast I.G hd (labRow I.G P a')))
      (colSp (coneMatK I.G P hd a) : Set (En K.d)) ≤ δ ∧
    t ∈ Icc (0 : Fin (pc + 1) → ℝ) 1 ∧
    x₀ + ∑ k, t k • w k ∈ colSp (coneMatK I.G P hd a) ∧
    WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
      omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a) = 1 ∧
    0 < WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
      omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a') ∧
    (dsp t).1 = -Real.log (WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
      omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a')) ∧
    (∀ i, (dsp t).2.2 i = ⟪(b a i : En K.d), projQ (isCompl_rankOne I P hd hN hp ha hs)
      (mCLM (relHm I.G P hd j a a') (x₀ + ∑ k, t k • w k))⟫_ℝ) ∧
    ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * ‖(dsp t).2.2‖ ≤ Cz * c

/-- **The forecast data of Lemma 11.6 in rank one for the actual test objects of a stage** (the
field `FcP0` of `Rel24.StageRelIn24` at one patch, one late start and one error level), from: the
ties `RowTies` of the retained rows and their possible parameters (`hrows`, D + G), the averaged
cost of the other rows (`hlateA`, G/E), and the order of choices of the constants.  Nothing is asked
at pairs of labels without retained rows.  The orbit closure is arbitrary -/
theorem relFcIn0_of_ties (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s pc : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (hN : I.G.V.N = 2) (hp : p = 1 + s)
    (hpc : p = pc + 1)
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    (hρM : ρ (μ.support)ᶜ = 0)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (R : ChartRestV2 P ρ W Bst) (Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ) {c Cz : ℝ} {h : ℕ}
    {Dl C₁ c₂ Ck : ℝ} {mm j₀ : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)} {labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜}
    {cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ} (hcube : ∀ j, Measurable (cube j))
    {gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb]
    {Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    (Md : RelDisp76 ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)) {ζ : ℝ} (e : Md.E)
    (b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a))
    (x₀ : (ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜 → En K.d)
    (w : (ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Fin (pc + 1) → En K.d)
    {Cπ Cb κn δ : ℝ} (hCπ : 0 ≤ Cπ) (hκn : 0 ≤ κn)
    -- the retained rows
    (Rt₀ : ℕ → ℕ → Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ)))
    (hRt₀ : ∀ N j, MeasurableSet (Rt₀ N j)) (N₀ : ℕ)
    (hrows : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ Rt₀ N j →
      (Md.lbl l ∈ Md.C ∧ Md.par l t ∈ Md.W e (Md.lbl l)) ∧
      RowTies I P hd hN hp Rf c Cz Cπ Cb κn δ b j (gl l.1.2) l.2 (x₀ l) (w l) (Md.dsp l) t)
    {m₀ sG sR : ℝ≥0∞}
    (hlateA : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
        ({q | ((labp N j q.1, q.2), cube j q.1) ∉ Rt₀ N j} ∩ (Φ N j ⁻¹' Bad)ᶜ) ≤ N * m₀)
    -- the order of choices
    (hτc : 0 < tauRel h * c) (hC₁0 : 0 ≤ C₁)
    (hCk0 : ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) + 1 ≤ Ck)
    (hCk : (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) + 1) * Cπ ≤ Ck)
    (hCb : (pc : ℝ) + 2 ≤ Cb) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hζ : ζ ≤ Real.exp (-(Dl + 2) * mm))
    (hC₁ : 6 * c₂ * ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) ≤ C₁)
    (hσ : 0 < κn * (tauRel h - δ) - ‖formCLM (omK I.G hd)‖ * δ)
    (hsG : Md.M₀ * (ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * Real.exp (-(mm : ℝ)) /
      (tauRel h * c / Cb)) + (Module.finrank ℝ I.G.V.K - s : ℕ) *
        ENNReal.ofReal (4 * Real.exp (-(mm : ℝ)))) ≤ sG)
    (hsR0 : ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
      (tauRel h / ((pc : ℝ) + 2))) ≤ sR)
    (hsR : ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
      ((κn * (tauRel h - δ) - ‖formCLM (omK I.G hd)‖ * δ) / Cb)) ≤ sR)
    (hshare : m₀ + (sG + sR) ≤ εF) :
    Nonempty (RelFcIn0 (relObj I.G P hd hρM hρC R s Rf c Cz) h Dl C₁ c₂ Ck mm pc j₀ H labp hlab κp
      cube gl εF Φ Bad Md ζ e) := by
  have hCb0 : 0 < Cb := lt_of_lt_of_le (by positivity) hCb
  refine ⟨{
    Rt₀ := Rt₀
    hRt₀ := hRt₀
    hcube := hcube
    sG := sG
    sR := sR
    m₀ := m₀
    N₀ := N₀
    hGd0 := fun N j hN' hj l _ => ⟨fun t ht => (hrows N j hN' hj l t ht).1, fun CL => ?_⟩
    hRd := fun N j hN' hj l _ _ => ⟨fun t ht => (hrows N j hN' hj l t ht).1, ?_⟩
    hlateA := hlateA
    hshare := hshare }⟩
  · by_cases hne : {t | (l, t) ∈ Rt₀ N j}.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨ha, hs, h1, h2, -⟩ := (hrows N j hN' hj l t₀ ht₀).2
      refine graphData0_of_stage I P hd hN hp hρM hρC R Rf j (lwP gl l) ha hs (fun t ht => ?_)
        (b (gl l.1.2)) CL (x₀ l) (w l) hCπ hCb0 h1 h2 (fun t ht => ?_) (fun t ht i => ?_)
        (fun t ht => ?_) hτc hCk hζ hC₁ hsG
      · obtain ⟨_, _, _, _, _, _, _, h, _⟩ := (hrows N j hN' hj l t ht).2
        exact h
      · obtain ⟨_, _, _, _, _, _, _, _, h, h', _⟩ := (hrows N j hN' hj l t ht).2
        exact ⟨h, h'⟩
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := (hrows N j hN' hj l t ht).2
        exact h i
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := (hrows N j hN' hj l t ht).2
        exact h
    · have hem : {t | (l, t) ∈ Rt₀ N j} = ∅ := not_nonempty_iff_eq_empty.1 hne
      revert CL
      rw [hem]
      intro CL
      refine graphData0_of_empty _ ?_ _ _ _ CL hτc hC₁0 hCk0 hCb hζ hsG
      refine (Sat6RelStage.finrank_Dsub_le I.G P hd hρM hρC R s Rf c Cz j (lwP gl l)).trans ?_
      omega
  · by_cases hne : {t | (l, t) ∈ Rt₀ N j}.Nonempty
    · obtain ⟨t₀, ht₀⟩ := hne
      obtain ⟨ha, hs, -, h2, h3, h4, h5, -⟩ := (hrows N j hN' hj l t₀ ht₀).2
      refine rowData_of_plane (omK I.G hd) _ _ (Rf (gl l.1.2)) _ h4 h5 hκn h3 (x₀ l) (w l) hCb0
        h2 hσ hζ0 hζ1 (fun t ht => ?_) hsR
      obtain ⟨_, _, _, _, _, _, _, h6, _, h7, h8, h9, _⟩ := (hrows N j hN' hj l t ht).2
      exact ⟨h6, h7, h8, h9⟩
    · have hem : {t | (l, t) ∈ Rt₀ N j} = ∅ := not_nonempty_iff_eq_empty.1 hne
      rw [hem]
      exact Sat6RelStage.rowData_of_empty _ _ _ (tauRel_pos h) _ hζ0 hζ1 hsR0

end Stage

end Sat6RelRankOne
end RationalBilliards
