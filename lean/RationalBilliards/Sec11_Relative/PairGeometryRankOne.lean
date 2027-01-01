/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PairGeometry
import RationalBilliards.Sec11_Relative.RetainedRowsRankOne

/-!
# The geometry of the matched rows from the stage data: rank one

Paper, tex 4497–4504, 4783–4812, 4880–4881, 4911–4917.  As `Sec11_Relative/PairGeometry.lean`, for
the
records `Sat7Rel.RowGeo0`, `Sat10Rel.RelFcGeo0` of rank one.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology
namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open MixRel22 (lwP)
open Sat7Rel Sat10Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-! ## Rank one -/

/-- **The geometry of one row in rank one, as asked**: `Sat7Rel.RowGeo0` (quotes there) without
what is proved at the matched rows of the experiment (`RowGeo1.toRowGeo0`): the cube coordinate,
the parameter and the displacement of the list model (D) -/
def RowGeo1 (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {pc : ℕ}
    (b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a))
    (j : ℕ) (a a' : ℕ × P.𝒜) (x₀ : En K.d) (w : Fin (pc + 1) → En K.d)
    (dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ I.G.V.K - s) → ℝ))
    (t : Fin (pc + 1) → ℝ) : Prop :=
  t ∈ Icc (0 : Fin (pc + 1) → ℝ) 1 ∧
  (dsp t).1 = -Real.log (WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ
    omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a')) ∧
  mCLM (relHm I.G P hd j a a') (x₀ + ∑ k, t k • w k) - ∑ i, (dsp t).2.2 i • (b a i : En K.d) ∈
    colSp (coneMatK I.G P hd a)

/-- **The geometry of a row in rank one, at a matched row of the experiment** -/
theorem RowGeo1.toRowGeo0 {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} {P : PlaqueAtlas I.G Wf p}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c C₀ Cb Cx CG CY : ℝ} {pc : ℕ}
    {b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a)}
    {j : ℕ} {a a' : ℕ × P.𝒜} {x₀ : En K.d} {w : Fin (pc + 1) → En K.d}
    {dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ I.G.V.K - s) → ℝ)}
    {t : Fin (pc + 1) → ℝ} (h : RowGeo1 I P hd b j a a' x₀ w dsp t) {n : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin n) ℝ} {Rr : Set (unitAreaLocus A)}
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) {z : I.G.Mt}
    (hr : RowReal PS Rr s P hd Rf c j a a' z (x₀ + ∑ k, t k • w k)) (hc : 0 ≤ c)
    (hCG : 2 * ((K.d : ℝ) * K.d) ≤ CG) (hC₀b : C₀ ≤ Cb) (hC₀x : C₀ ≤ Cx) (hC₀Y : C₀ ≤ CY)
    (hbd : RowBd I.G P hd C₀ a a' x₀ w (x₀ + ∑ k, t k • w k)) :
    RowGeo0 I P hd Rf c Cb Cx CG CY b j a a' x₀ w dsp t := by
  obtain ⟨h4, h7, h8⟩ := h
  have h1 : ∀ v ∈ colSp (coneMatK I.G P hd a), ∃ (a₀ : ℝ) (a : Fin (pc + 1) → ℝ),
      v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖ := fun v hv => by
    obtain ⟨a₀, e, h1, h2⟩ := hbd.basis v hv
    exact ⟨a₀, e, h1, h2.trans (mul_le_mul_of_nonneg_right hC₀b (norm_nonneg _))⟩
  have h2 := hbd.yn0.trans hC₀Y
  have h3 := hbd.yn.trans hC₀Y
  have h5 := hbd.xn.trans hC₀x
  refine ⟨hr.pln.2.2.2.1, hr.pln.finrank_inf (hPSi _) hd, hr.tr, h1, hr.rk, h2, ?_, hr.yD, h3,
    fun v hv => (hr.gr v hv).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCG hc) (norm_nonneg _)), h4, ?_, h5, ?_, hr.pos, h7, h8⟩
  · rw [colSp_eq_map]
    exact ⟨labRow I.G P a, by rw [← hr.pln.row]; exact hr.pln.row_mem, rfl⟩
  · rw [hr.row, colSp_eq_map]
    exact ⟨_, hr.pln.fst_mem, rfl⟩
  · rw [hr.row, ← hr.pln.row]
    exact (omK_apply I.G hd _ _).trans (I.G.dev_area _)

/-- **The data of Lemma 11.6 on one patch in rank one, as asked**: `Sat10Rel.RelFcGeo0` (classes
and quotes there) with `RowGeo1` in the place of `RowGeo0`; `hCGd` as in `RelFcGeoL1`.

Classes, those of `RelFcGeo0`: `hRtG` (D); `hrowsG` (kept at the unfavourable class, as `hpairG` of
`RelFcGeoL1`); `hcovG, hsrc` (kept at the unfavourable class);
`hmS, hCπ, hCG, hCGd, hC₀b, hC₀x, hC₀Y, hCY, hCz, hδj, hκn` (C); `hκ1, hκc, hδ, hCk, hCb, hζ1, hζ,
hC₁, hσ, hsG, hsR, hshare` (C, jointly possible for all large `m`). -/
structure RelFcGeo1 (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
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
    (GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)) (ζ : ℝ) (C₀ : ℝ) where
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
  hCπ : 1 + 2 * ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * |Cx| * CY ≤ Cπ
  hCG : 0 ≤ CG
  hCGd : 2 * ((K.d : ℝ) * K.d) ≤ CG
  hC₀b : C₀ ≤ Cb
  hC₀x : C₀ ≤ Cx
  hC₀Y : C₀ ≤ CY
  hCY : 0 ≤ CY
  hCz : ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) * (Cπ * (CG * Cx)) ≤ Cz
  hδj : CG * c * Real.exp (-(j₀ : ℝ)) * CY ≤ δ
  hκn : 0 ≤ κn
  hκ1 : κn ≤ 1
  hκc : κn * (2 * (Cx * CY)) ≤ 1
  hδ : 0 ≤ δ
  RtG : ℕ → ℕ → Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ))
  hRtG : ∀ N j, MeasurableSet (RtG N j)
  N₀ : ℕ
  hrowsG : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l t, (l, t) ∈ RtG N j →
    GM.lbl l ∈ GM.C ∧
    RowGeo1 I P hd b j (gl l.1.2) l.2 (x₀ l) (w l)
      (GM.model.model.toRelDisp76.dsp l) t ∧
    ParRow I Fm hd GM (b (gl l.1.2)) l t
  m₀ : ℝ≥0∞
  sG : ℝ≥0∞
  sR : ℝ≥0∞
  Gsr : ℕ → ℕ → Set (unitAreaLocus A)
  mS : ℝ≥0∞
  hsrc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ρ (H j ∩ (Gsr N j)ᶜ) ≤ N * mS
  hcovG : ∀ N j, j₀ ≤ j →
    ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
      q.1 ∈ Gsr N j → Φ N j q ∉ Bad →
        ((labp N j q.1, q.2), cube j q.1) ∈ RtG N j
  hmS : mS < m₀
  hCk : (((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) + 1) * max 1 Cπ ≤ Ck
  hCb : (pc : ℝ) + 2 ≤ Cb
  hζ1 : ζ ≤ 1
  hζ : ζ ≤ Real.exp (-(Dl + 2) * mm)
  hC₁ : 6 * c₂ * ((Module.finrank ℝ I.G.V.K - s : ℕ) : ℝ) ≤ C₁
  hσ : 0 < κn * (tauRel h - δ) - ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * δ
  hsG : GM.model.model.toRelDisp76.M₀ * (ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * Real.exp
    (-(mm : ℝ)) /
    (tauRel h * c / Cb)) + (Module.finrank ℝ I.G.V.K - s : ℕ) *
      ENNReal.ofReal (4 * Real.exp (-(mm : ℝ)))) ≤ sG
  hsR : ENNReal.ofReal ((4 * ((pc + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
    ((κn * (tauRel h - δ) - ‖Sat6RelRankOne.formCLM (omK I.G hd)‖ * δ) / Cb)) ≤ sR
  hshare : m₀ + (sG + sR) ≤ εF

set_option maxHeartbeats 800000 in
/-- **The data of the retained rows of a patch in rank one** (as `RelFcGeoL1.exists_geoL0`) -/
theorem RelFcGeo1.exists_geo0 {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s pc : ℕ} {P : PlaqueAtlas I.G Wf p}
    {K : DiscreteConstants} {hd : K.d = I.G.V.dV} {hN : I.G.V.N = 2} {hp : p = 1 + s}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {R : ChartRestV2 P ρ W Bst} {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ} {h : ℕ}
    {Dl C₁ c₂ Ck : ℝ} {mm j₀ : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)}
    {labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜}
    {cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ}
    {gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb]
    {Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    {GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)} {ζ C₀ : ℝ}
    [hκ : ∀ N j, IsMarkovKernel (κp N j)]
    [StandardBorelSpace 𝒜p] (hc : 0 ≤ c) (hcubem : ∀ j, Measurable (cube j)) {n : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin n) ℝ} {Rr : Set (unitAreaLocus A)}
    (hPSi : ∀ x, Function.Injective (PS x).mulVec)
    (F : RelFcGeo1 I Fm P hd hN hp hρM hρC R Rf c Cz h Dl C₁ c₂ Ck mm j₀ H labp hlab κp cube gl εF
      Φ Bad GM ζ C₀)
    (θ : ℕ → 𝒜p × (Fin (pc + 1) → ℝ) → unitAreaLocus A) (hθm : ∀ j, Measurable (θ j))
    (hθ : ∀ N j, j₀ ≤ j → ∀ᵐ ω ∂(ρ.restrict (H j)), θ j ((labp N j ω).2, cube j ω) = ω)
    (Dm : ℕ → Set (unitAreaLocus A)) (hDm : ∀ j, MeasurableSet (Dm j))
    (hGD : ∀ N j q, q.1 ∈ F.Gsr N j → Φ N j q ∉ Bad → q.1 ∈ Dm j)
    (hreal : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)), q.1 ∈ Dm j →
        RowReal PS Rr s P hd Rf c j (gl (labp N j q.1).2) q.2
          (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))
          (F.x₀ (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.w (labp N j q.1, q.2) k) ∧
        RowBd I.G P hd C₀ (gl (labp N j q.1).2) q.2 (F.x₀ (labp N j q.1, q.2))
          (F.w (labp N j q.1, q.2)) (F.x₀ (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.w (labp N j
              q.1, q.2) k)) :
    ∃ F' : RelFcGeo0 I Fm P hd hN hp hρM hρC R Rf c Cz h Dl C₁ c₂ Ck mm j₀ H labp hlab κp cube gl εF
      Φ Bad GM ζ,
      F'.x₀ = F.x₀ ∧ F'.w = F.w ∧ F'.Gsr = F.Gsr := by
  classical
  have hMk : ∀ N j, IsMarkovKernel ((κp N j).comap (labp N j) (hlab N j)) := fun N j =>
    Kernel.IsMarkovKernel.comap _ _
  set gm : ℕ → ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ) →
      unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 :=
    fun j x => (θ j (x.1.1.2, x.2), x.1.2) with hgm
  set fm : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 →
      ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ) :=
    fun N j q => ((labp N j q.1, q.2), cube j q.1) with hfm
  have hgmm : ∀ j, Measurable (gm j) := fun j =>
    ((hθm j).comp ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  have hfmm : ∀ N j, Measurable (fm N j) := fun N j =>
    (((hlab N j).comp measurable_fst).prodMk measurable_snd).prodMk
      ((hcubem j).comp measurable_fst)
  set Good : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Prop := fun N j q =>
    q.1 ∈ Dm j → RowReal PS Rr s P hd Rf c j (gl (labp N j q.1).2) q.2
          (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))
          (F.x₀ (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.w (labp N j q.1, q.2) k) ∧
        RowBd I.G P hd C₀ (gl (labp N j q.1).2) q.2 (F.x₀ (labp N j q.1, q.2))
          (F.w (labp N j q.1, q.2)) (F.x₀ (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.w (labp N j
              q.1, q.2) k) with hGood
  set Nl : ℕ → ℕ → Set (unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜) := fun N j =>
    toMeasurable ((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j))
      {q | ¬ Good N j q} with hNl
  set RtG' : ℕ → ℕ → Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) ×
      (Fin (pc + 1) → ℝ)) := fun N j =>
    F.RtG N j ∩ ((gm j ⁻¹' ((Nl N j)ᶜ ∩ Prod.fst ⁻¹' Dm j)) ∩ {x | fm N j (gm j x) = x}) with hRt
  have hrow : ∀ N j l t, (l, t) ∈ RtG' N j → ∃ z,
      RowReal PS Rr s P hd Rf c j (gl l.1.2) l.2 z (F.x₀ l + ∑ k, t k • F.w l k) ∧
        RowBd I.G P hd C₀ (gl l.1.2) l.2 (F.x₀ l) (F.w l) (F.x₀ l + ∑ k, t k • F.w l k) :=
    fun N j l t hx => by
    have h1 : Good N j (gm j (l, t)) := by
      by_contra h
      exact hx.2.1.1 (subset_toMeasurable _ _ h)
    have h3 : fm N j (gm j (l, t)) = (l, t) := hx.2.2
    have e1 : (labp N j (gm j (l, t)).1, (gm j (l, t)).2) = l := congrArg Prod.fst h3
    have e2 : cube j (gm j (l, t)).1 = t := congrArg Prod.snd h3
    have e3 : labp N j (gm j (l, t)).1 = l.1 := congrArg Prod.fst e1
    have h2 : RowReal PS Rr s P hd Rf c j (gl (labp N j (gm j (l, t)).1).2) (gm j (l, t)).2
        (I.G.sec (SL2.aSL (-(j : ℝ)) • (gm j (l, t)).1))
        (F.x₀ (labp N j (gm j (l, t)).1, (gm j (l, t)).2) +
          ∑ k, cube j (gm j (l, t)).1 k • F.w (labp N j (gm j (l, t)).1, (gm j (l, t)).2) k) ∧
        RowBd I.G P hd C₀ (gl (labp N j (gm j (l, t)).1).2) (gm j (l, t)).2
          (F.x₀ (labp N j (gm j (l, t)).1, (gm j (l, t)).2))
          (F.w (labp N j (gm j (l, t)).1, (gm j (l, t)).2))
        (F.x₀ (labp N j (gm j (l, t)).1, (gm j (l, t)).2) +
          ∑ k, cube j (gm j (l, t)).1 k • F.w (labp N j (gm j (l, t)).1, (gm j (l, t)).2) k) := h1
              hx.2.1.2
    rw [e1, e2, e3] at h2
    exact ⟨_, h2⟩
  refine ⟨{
    RtG := RtG'
    hRtG := fun N j => (F.hRtG N j).inter (((hgmm j)
      ((measurableSet_toMeasurable _ _).compl.inter (measurable_fst (hDm j)))).inter
      (measurableSet_eq_fun ((hfmm N j).comp (hgmm j)) measurable_id))
    hrowsG := fun N j hN hj l t hx => by
      obtain ⟨hlC, h1, hpar⟩ := F.hrowsG N j hN hj l t hx.1
      obtain ⟨z, h2⟩ := hrow N j l t hx
      exact ⟨hlC, h1.toRowGeo0 hPSi h2.1 hc F.hCGd F.hC₀b F.hC₀x F.hC₀Y h2.2, hpar⟩
    hcovG := fun N j hj => by
      have h1 : ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
          q ∉ Nl N j := by
        refine measure_eq_zero_iff_ae_notMem.1 ?_
        rw [hNl, measure_toMeasurable]
        exact hreal N j hj
      have h0 := ae_compProd_fst ((κp N j).comap (labp N j) (hlab N j)) (hθ N j hj)
      filter_upwards [F.hcovG N j hj, h1, h0] with q h2 h3 h4 hs hb
      have h5 : gm j (fm N j q) = q := Prod.ext h4 rfl
      refine ⟨h2 hs hb, ?_, ?_⟩
      · show gm j (fm N j q) ∈ (Nl N j)ᶜ ∩ Prod.fst ⁻¹' Dm j
        rw [h5]; exact ⟨h3, hGD N j q hs hb⟩
      · show fm N j (gm j (fm N j q)) = fm N j q
        rw [h5]
    b := F.b
    x₀ := F.x₀
    w := F.w
    Cπ := F.Cπ
    Cb := F.Cb
    Cx := F.Cx
    CG := F.CG
    CY := F.CY
    κn := F.κn
    δ := F.δ
    hCπ := F.hCπ
    hCG := F.hCG
    hCY := F.hCY
    hCz := F.hCz
    hδj := F.hδj
    hκn := F.hκn
    hκ1 := F.hκ1
    hκc := F.hκc
    hδ := F.hδ
    N₀ := F.N₀
    m₀ := F.m₀
    sG := F.sG
    sR := F.sR
    Gsr := F.Gsr
    mS := F.mS
    hsrc := F.hsrc
    hmS := F.hmS
    hCk := F.hCk
    hCb := F.hCb
    hζ1 := F.hζ1
    hζ := F.hζ
    hC₁ := F.hC₁
    hσ := F.hσ
    hsG := F.hsG
    hsR := F.hsR
    hshare := F.hshare
  }, rfl, rfl, rfl⟩

end Sat14Rel
end RationalBilliards
