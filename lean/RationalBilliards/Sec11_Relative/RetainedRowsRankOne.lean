/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.EarlierPointBounds

/-!
# The retained rows of a patch in rank one, with the terminal comparison proved

Paper, tex 4785–4815, 4880–4881, 4953–4957.  The rank-one form of
`Sec11_Relative/RetainedRows.lean`: `n = 0`,
`C_j = 0`, `𝓑 = K`, the correction `w` of the matched point is in `Q`, and the transport is the
identity on `K`, so no event of the source is used.

* `RelFcGeo0`: the data `Sat7Rel.RelFcIn0T` without error level and without the comparison of the
  terminal points (`hcov`);
* `RelFcGeo0.at`: `RelFcIn0T` at every level `e > 0`.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat10Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open MixRel22 (lwP)
open Sat7Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The matched point of a row and its terminal points in rank one** (as `TermRow`, with the
marked point `p` of the source: the point of the component of the plaque `a` with first row `x`;
`C_j = 0`, so the correction `w` is in `Q`) -/
def TermRow0 (G : Cover (g := g) (κ := κ) μ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (P : PlaqueAtlas G Wf p₁)
    {K : DiscreteConstants} (hd : K.d = G.V.dV) (s j : ℕ) (a a' : ℕ × P.𝒜) (x : En K.d) (r : ℝ)
    (Γg : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A))
    (η : ProbabilityMeasure (unitAreaLocus A)) : Prop :=
  ∃ p : G.Mt, G.comp p = P.cmp a.2 ∧ cst G hd (G.dev p).1 = x ∧
    (η, SL2.aSL (j : ℝ) • G.pr p) ∈ Γg ∧
    ∃ (σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt) (w : En K.d), ConeBox G p r σ ∧
      w ∈ relQ G P hd s a ∧
      (∃ u ∈ colSp (coneMatK G P hd a), x + w =
        u + Real.exp (-(j : ℝ)) • mCLM (relHm G P hd j a a') u) ∧
      |G.V.Ωf (G.dev p).1 (labRow G P a') - 1| * ‖(G.dev p).2‖ < r ∧
      (G.dev p).1 + (cst G hd).symm w ∈ ball (G.dev p).1 r ∧
      labRow G P a' ∈ ball (G.dev p).2 r ∧
      (η, SL2.aSL (j : ℝ) • G.pr (σ ((G.dev p).1 + (cst G hd).symm w, labRow G P a'))) ∈ Γg

/-- in rank one a vector orthogonal to both rows is in the kernel (tex 4953–4957) -/
theorem mem_K_of_rankOne {G : Cover (g := g) (κ := κ) μ} (hN : G.V.N = 2) (p : G.Mt)
    {v : Fin G.V.dV → ℝ} (h1 : G.V.Ωf (G.dev p).1 v = 0) (h2 : G.V.Ωf (G.dev p).2 v = 0) :
    v ∈ G.V.K := by
  set x := (G.dev p).1
  set y := (G.dev p).2
  have hxy : G.V.Ωf x y = 1 := G.dev_area p
  have hΩs : ∀ u v, G.V.Ωf u v = -G.V.Ωf v u := fun u v => by
    have h := G.V.Ωf_self (u + v)
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, G.V.Ωf_self, G.V.Ωf_self] at h
    linarith
  have hli : LinearIndependent ℝ ![G.V.absP x, G.V.absP y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h3 : s • x + t • y ∈ G.V.K := by
      change G.V.absP _ = 0
      rw [map_add, map_smul, map_smul]; exact hst
    have h4 := (G.V.mem_K_iff _).1 h3
    have h5 := h4 y
    have h6 := h4 x
    rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, hxy, G.V.Ωf_self, smul_zero, add_zero, smul_eq_mul, mul_one] at h5
    rw [map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, G.V.Ωf_self, hΩs y x, hxy, smul_zero, zero_add, smul_eq_mul] at h6
    exact ⟨h5, by linarith⟩
  have hsp := hli.span_eq_top_of_card_eq_finrank' (by simp [hN])
  have hv : G.V.absP v ∈ Submodule.span ℝ (Set.range ![G.V.absP x, G.V.absP y]) := by
    rw [hsp]; exact Submodule.mem_top
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, ← Set.insert_eq,
    Submodule.mem_span_pair] at hv
  obtain ⟨α, β, hab⟩ := hv
  have hk : v - (α • x + β • y) ∈ G.V.K := by
    change G.V.absP _ = 0
    rw [map_sub, map_add, map_smul, map_smul, hab, sub_self]
  have hk' := (G.V.mem_K_iff _).1 hk
  have h3 := hk' x
  have h4 := hk' y
  rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, G.V.Ωf_self, hΩs y x, hxy, hΩs v x, h1, smul_zero,
    smul_eq_mul] at h3
  rw [map_sub, LinearMap.sub_apply, map_add, LinearMap.add_apply, map_smul, map_smul,
    LinearMap.smul_apply, LinearMap.smul_apply, G.V.Ωf_self, hxy, hΩs v y, h2, smul_zero,
    smul_eq_mul] at h4
  have hβ : β = 0 := by linarith
  have hα : α = 0 := by linarith
  rw [hα, hβ, zero_smul, zero_smul, add_zero, sub_zero] at hk
  exact hk

/-- **The data of Lemma 11.6 on one patch in rank one, without error level**. The fields are those
of `Sat7Rel.RelFcIn0T` (classes and quotes there), except: `RtG` (C) replaces `Rt₀`; `hrowsG` (D +
G) asks at each row of `RtG` the label in the compact set, the geometry `RowGeo` and the parameter
`ParRow`; `Gsr, mS, hsrc, hmS, hcovG` as in `RelFcGeoL` (there is no splitting). In rank one the
slope bound follows from the bounds of the rows (`hCπ`, C; `Sat7Rel.RowGeo0.toRowGeo`). the matched
point `TermRow0` is no field; it is `RelFcGeo0.Term`, proved by the provider. **Removed**: the
level `e`, that the parameter of a row is possible, `LateSrc.hcov` (proved).

Classes: `hRtG` (D); `hrowsG` (G/D); `hcovG` (G/C); `hsrc` (C); `hmS, hCπ, hCG, hCY, hCz, hδj, hκn`
(C); `hκ1, hκc, hδ, hCk, hCb, hζ1, hζ, hC₁, hσ, hsG, hsR, hshare` (C, jointly possible for all
large `m`). -/
structure RelFcGeo0 (I : StratumInputs 𝔐 μ) (Fm : I.RelModelIn)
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
      (Module.finrank ℝ I.G.V.K - s)) (ζ : ℝ) where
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
    RowGeo0 I P hd Rf c Cb Cx CG CY b j (gl l.1.2) l.2 (x₀ l) (w l)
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

theorem RelFcGeo0.hCπ0 {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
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
      (Module.finrank ℝ I.G.V.K - s)} {ζ : ℝ}
    (F : RelFcGeo0 I Fm P hd hN hp hρM hρC R Rf c Cz h Dl C₁ c₂ Ck mm j₀ H labp hlab κp cube gl εF
      Φ Bad GM ζ) :
    0 ≤ F.Cπ :=
  le_trans (add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
    (ContinuousLinearMap.opNorm_nonneg _)) (abs_nonneg _)) F.hCY)) F.hCπ

/-- **The matched points of the retained rows and their terminal points in rank one** (as
`RelFcGeoL.Term`): a step of the paper, proved by the provider
(`Sec11_Relative/PartnerIsMatched.lean`) -/
def RelFcGeo0.Term {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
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
      (Module.finrank ℝ I.G.V.K - s)} {ζ : ℝ}
    (F : RelFcGeo0 I Fm P hd hN hp hρM hρC R Rf c Cz h Dl C₁ c₂ Ck mm j₀ H labp hlab κp cube gl εF
      Φ Bad GM ζ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ j₂ : ℕ, ∀ N j, F.N₀ ≤ N → j₀ ≤ j → j₂ ≤ j →
    ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
      q.1 ∈ F.Gsr N j → Φ N j q ∉ Bad → ((labp N j q.1, q.2), cube j q.1) ∈ F.RtG N j →
        TermRow0 I.G P hd s j (gl (labp N j q.1).2) q.2
          (F.x₀ (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.w (labp N j q.1, q.2) k) r GM.Γg
          (GM.lbl (labp N j q.1, q.2))

/-- the hypotheses of the terminal comparison at a matched row in rank one -/
theorem exists_matchRow0 (I : StratumInputs 𝔐 μ)
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p s : ℕ} (P : PlaqueAtlas I.G Wf p)
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (hN : I.G.V.N = 2) (hp : p = 1 + s)
    {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cπ Cb Cx CG CY : ℝ} {pc : ℕ}
    {b : ∀ a, OrthonormalBasis (Fin (Module.finrank ℝ I.G.V.K - s)) ℝ (relQ I.G P hd s a)}
    {j : ℕ} {a a' : ℕ × P.𝒜} {x₀ : En K.d} {w : Fin (pc + 1) → En K.d}
    {dsp : (Fin (pc + 1) → ℝ) → ℝ × ℝ × (Fin (Module.finrank ℝ I.G.V.K - s) → ℝ)}
    {t : Fin (pc + 1) → ℝ} (hR : RowGeo I P hd Rf c Cπ Cb Cx CG CY b j a a' x₀ w dsp t)
    {r : ℝ} {Γg : Set (ProbabilityMeasure (unitAreaLocus A) × unitAreaLocus A)}
    {η : ProbabilityMeasure (unitAreaLocus A)}
    (hT : TermRow0 I.G P hd s j a a' (x₀ + ∑ k, t k • w k) r Γg η)
    {Q₀ : Set I.G.Mt}
    (hQl : ∀ q ∈ Γg, ∀ p, I.G.pr p = q.2 → ∃ γ : I.G.Γ, γ • p ∈ Q₀)
    {B : Set (ℝ × (Fin I.G.V.dV → ℝ))} {zV : Fin I.G.V.dV → ℝ}
    (hB : ((dsp t).1, zV) ∈ B) (hzV : cst I.G hd zV = ∑ i, (dsp t).2.2 i • (b a i : En K.d)) :
    ∃ (p : I.G.Mt) (γ : I.G.Γ) (σ : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) → I.G.Mt) (w : En K.d)
      (Sp Γ : En K.d →ₗ[ℝ] En K.d),
      (dsp t).1 = -Real.log (I.G.V.Ωf (I.G.dev p).1 (labRow I.G P a')) ∧
      γ • SL2.aSL (j : ℝ) • p ∈ Q₀ ∧ (η, SL2.aSL (j : ℝ) • I.G.pr p) ∈ Γg ∧
      MatchRow I.G hd Q₀ B r 0 Cπ (CG * c) (max Cx 0) (max CY 0) 1 (-1) (1 / 2) j p γ
        (colSp (coneMatK I.G P hd a)) Sp Γ (mCLM (relHm I.G P hd j a a')) w zV (labRow I.G P a') σ ∧
      (η, SL2.aSL (j : ℝ) •
        I.G.pr (σ ((I.G.dev p).1 + (cst I.G hd).symm w, labRow I.G P a'))) ∈ Γg := by
  obtain ⟨ha, hs, htr, hang, hbas, hrk, hyn0, hyD, hyD', hyn, hH, ht, hx, hxn, hx1, hpos,
    htime, hz⟩ := hR
  obtain ⟨p, hpc, hpx, hpΓ, σ, w', hbox, hw, ⟨u, huD, hu⟩, hqr, hub, hyb, hY'⟩ := hT
  have hc' := Sat6RelRankOne.isCompl_rankOne I P hd hN hp ha hs
  have hPr : ∀ v, ‖Sat6RelRankOne.projQ hc' v‖ ≤ Cπ * ‖v‖ := by
    intro v
    have h1 := hang _ (Sat6RelRankOne.sub_projQ_mem hc' v) _ (Sat6RelRankOne.projQ_mem hc' v)
    rwa [add_sub_cancel] at h1
  have hy2 : (I.G.dev p).2 = labRow I.G P a :=
    I.G.comp_fiber _ _ (hpc.trans
      (P.comp_plaqueEv (y := (a.2, 0)) (show P.cmp a.2 ∈ I.G.completeC from ha)).symm)
  have hΩ : WithLp.ofLp (x₀ + ∑ k, t k • w k) ⬝ᵥ omK I.G hd *ᵥ rowCast I.G hd (labRow I.G P a') =
      I.G.V.Ωf (I.G.dev p).1 (labRow I.G P a') := by
    rw [← hpx]; exact omK_apply I.G hd _ _
  obtain ⟨γ, hγ⟩ := hQl _ hpΓ (SL2.aSL (j : ℝ) • p) (I.G.pr_smul _ _)
  refine ⟨p, γ, σ, w', 0, (Sat6RelRankOne.projQ hc').toLinearMap, by rw [htime, hΩ], hγ, hpΓ, ?_,
    hY'⟩
  exact {
    hpc := by rw [hpc]; exact ha
    hγ := hγ
    hSD := fun v _ => rfl
    hΓD := fun v hv => Sat6RelRankOne.projQ_of_mem_D hc' hv
    hSn := fun v => by simp
    hΓn := hPr
    hΓK := fun v => (mem_Kc_iff hd _).1 (relQ_le I.G P hd s a (Sat6RelRankOne.projQ_mem hc' v))
    hH := hH
    hxD := by rw [hpx]; exact hx
    hxn := by rw [hpx]; exact hxn.trans (le_max_left _ _)
    hyn := by rw [hy2]; exact hyn0.trans (le_max_left _ _)
    hyn' := hyn.trans (le_max_left _ _)
    hw := by
      rw [LinearMap.zero_apply, zero_add]
      exact (Sat6RelRankOne.projQ_of_mem_Q hc' hw).symm
    hD' := ⟨u, huD, by rw [hpx]; exact hu⟩
    hz := by
      have h1 := Sat6RelRankOne.projQ_of_mem_D hc' hz
      rw [map_sub, sub_eq_zero] at h1
      have h2 : ∑ i, (dsp t).2.2 i • (b a i : En K.d) ∈ relQ I.G P hd s a :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b a i).2
      rw [hpx, hzV]
      exact h1.trans (Sat6RelRankOne.projQ_of_mem_Q hc' h2)
    hpos := by rw [← hΩ]; exact hpos
    hB := by rw [← hΩ, ← htime]; exact hB
    hbox := hbox
    hqr := hqr
    hu := hub
    hy := hyb
    hSp := ⟨0, by simp, by simp [Real.exp_nonneg, mul_nonneg]⟩
    hgr := fun v hv1 hv2 => by
      rw [I.G.ρ_K γ v (mem_K_of_rankOne hN p hv1 hv2), one_mul]
      have h1 : (1 : ℝ) ≤ Real.exp ((1 - 1 / 2) * j) := Real.one_le_exp (by positivity)
      calc ‖v‖ ≤ ‖cst I.G hd v‖ := norm_le_cst hd v
        _ ≤ _ := le_mul_of_one_le_left (norm_nonneg _) h1 }

set_option maxHeartbeats 800000 in
/-- **The forecast data in rank one at every error level, constructed** (see `RelFcGeoL.at`) -/
theorem RelFcGeo0.at {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn} (hG : Sat7.ProperMod I.G)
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
      (Module.finrank ℝ I.G.V.K - s)} {ζ : ℝ} (hc : 0 < c)
    (F : RelFcGeo0 I Fm P hd hN hp hρM hρC R Rf c Cz h Dl C₁ c₂ Ck mm j₀ H labp hlab κp cube gl εF
      Φ Bad GM ζ) (hT : F.Term) {e : ℝ} (he : 0 < e) :
    Nonempty (RelFcIn0T I P hd hN hp hρM hρC R Rf c Cz h Dl C₁ c₂ Ck mm j₀ H labp hlab κp cube gl εF
      Φ Bad GM.model.model.toRelDisp76 ζ e) := by
  obtain ⟨r, hr0, j₂, hTm⟩ := hT
  obtain ⟨Q₀, hQ₀, hQc, hQl⟩ := GM.exists_liftCompact hG
  obtain ⟨j₁, hj₁⟩ := row_terminal hd hQ₀ (fun p hp => (hQc p hp).1) (isCompact_parV I Fm GM.hB)
    (by rintro _ ⟨q, -, rfl⟩; exact (Fm.eK q.2).2) (isOpen_near I e)
    (fun p => by change dU (g := g) (κ := κ) A _ _ < e; rw [dU_self]; exact he) hr0
    (CSp := 0) (CΓ := F.Cπ) (CH := F.CG * c)
    (Cx := max F.Cx 0) (CY := max F.CY 0) (CC := 1) (a := -1) (δG := 1 / 2)
    le_rfl F.hCπ0 (mul_nonneg F.hCG hc.le) (le_max_right _ _) (le_max_right _ _) zero_le_one
    (by norm_num) (by norm_num)
  set Pos : Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ)) :=
    {q | GM.lbl q.1 ∈ GM.C ∧ GM.par q.1 q.2 ∈ GM.model.W e (GM.lbl q.1)} with hPos
  have hPosm : MeasurableSet Pos := GM.measurableSet_pos e
  set Rt : ℕ → ℕ → Set (((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) × (Fin (pc + 1) → ℝ)) :=
    fun N j => if F.N₀ ≤ N then F.RtG N j ∩ Pos else F.RtG N j with hRt
  refine ⟨{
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
    hCπ := F.hCπ0
    hCG := F.hCG
    hCY := F.hCY
    hCz := F.hCz
    hδj := F.hδj
    hκn := F.hκn
    hκ1 := F.hκ1
    hκc := F.hκc
    hδ := F.hδ
    Rt₀ := Rt
    hRt₀ := fun N j => by
      simp only [hRt]; split_ifs; exacts [(F.hRtG N j).inter hPosm, F.hRtG N j]
    N₀ := F.N₀
    hrows := fun N j hN' hj l t hlt => by
      simp only [hRt, hN', ↓reduceIte] at hlt
      exact ⟨hlt.2, (F.hrowsG N j hN' hj l t hlt.1).2.1.toRowGeo hd hN F.hCY F.hCπ⟩
    m₀ := F.m₀
    sG := F.sG
    sR := F.sR
    LC := {
      Gsr := F.Gsr
      mS := F.mS
      hsrc := F.hsrc
      j₁ := max j₁ j₂
      hcov := fun N j hj hj1 => ?_
      hm := F.hmS }
    hCk := F.hCk
    hCb := F.hCb
    hζ1 := F.hζ1
    hζ := F.hζ
    hC₁ := F.hC₁
    hσ := F.hσ
    hsG := F.hsG
    hsR := F.hsR
    hshare := F.hshare }⟩
  by_cases hN' : F.N₀ ≤ N
  swap
  · filter_upwards [F.hcovG N j hj] with q h1 hs _ hb
    simp only [hRt, hN', ↓reduceIte]; exact h1 hs hb
  filter_upwards [F.hcovG N j hj, hTm N j hN' hj ((le_max_right _ _).trans hj1)] with q h1 hTq hs _ hb
  have hin := h1 hs hb
  simp only [hRt, hN', ↓reduceIte]
  refine ⟨hin, ?_⟩
  obtain ⟨hlC, hR0, hpB, hpQ, hpc⟩ := F.hrowsG N j hN' hj _ _ hin
  have hR := hR0.toRowGeo hd hN F.hCY F.hCπ
  have hT := hTq hs hb hin
  refine ⟨hlC, ?_⟩
  obtain ⟨p', γ, σ, w', Sp, Γ, htime, hγ, hpΓ, hMR, hY'⟩ := exists_matchRow0 I P hd hN hp hR hT hQl
    (B := (fun q : ℝ × EuclideanSpace ℝ (Fin Fm.dk) =>
      (q.1, ((Fm.eK q.2 : I.G.V.K) : Fin I.G.V.dV → ℝ))) '' GM.B)
    ⟨_, hpB, rfl⟩ hpc
  have hn := hj₁ j ((le_max_left _ _).trans hj1) _ _ _ _ _ _ _ _ _ _ hMR
  rw [← htime] at hn
  have hgood : I.G.pr (SL2.aSL (j : ℝ) • p') ∈ I.G.good := by
    rw [← I.G.pr_deck γ]; exact (hQc _ hγ).2
  refine mem_W_of_near I Fm GM hpB hpQ (p := SL2.aSL (j : ℝ) • p')
    (p' := SL2.aSL (j : ℝ) • σ ((I.G.dev p').1 + (cst I.G hd).symm w', labRow I.G P q.2)) hgood γ
    (hQc _ hγ).1 ?_ ?_ hn
  · rw [I.G.pr_smul]; exact hpΓ
  · rw [I.G.pr_smul]; exact hY'

end Sat10Rel
end RationalBilliards
