/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PartnerIsMatched

/-!
# The matched points of the retained rows of a relative stage

`term_of_ties` (tex 4785–4815): for almost every hit of the experiment with a retained row, the
first row of the earlier point is `xr + ∑ t_k wr_k` at the cube coordinate `t`
("`x = x_*(a) + L 𝖴(a) z`", tex 2939), source and partner lie in one box, the corrected partner
satisfies the equation of the matched point, and both terminal points lie in the terminal graph
over the label of the row; so the parameter of the row is a possible one.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory Metric
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat11Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageIncV3 StageGraphObjs
  StageGoodBlocks StageDiscV7 DiscreteAssembly StageMixedV7 LabelMeas StageTestsV4 RelLists76
open StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase RelPins StageMixRelV9
  RelCocyclePin CocyclePinS Pencils115 RelFlat RelPrefix58
open MixRel22 (lwP)
open Sat7Rel Sat10Rel

/-- `cd` is small at late visits -/
theorem exists_late_match (a b C : ℝ) {r : ℝ} (hr : 0 < r) : ∃ j₂ : ℕ, ∀ j : ℕ, j₂ ≤ j →
    a * (C * Real.exp (-(j : ℝ))) ≤ 1 / 2 ∧ 2 * (1 + a) * (C * Real.exp (-(j : ℝ))) * b < r := by
  have h1 := tendsto_exp_nat (by norm_num : (-1 : ℝ) < 0) (a * C)
  have h2 := tendsto_exp_nat (by norm_num : (-1 : ℝ) < 0) (2 * (1 + a) * C * b)
  obtain ⟨j₂, h⟩ := eventually_atTop.1 ((h1.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).and
    (h2.eventually_lt_const hr))
  refine ⟨j₂, fun j hj => ?_⟩
  obtain ⟨k1, k2⟩ := h j hj
  rw [neg_one_mul] at k1 k2
  exact ⟨by nlinarith [k1], by nlinarith [k2]⟩

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the terminal point of the marked earlier point of a hit is the source -/
theorem aSL_pr_ptOf {G : Cover (g := g) (κ := κ) μ}
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (P : PlaqueAtlas G Wf p₁) {j : ℕ}
    {ω : unitAreaLocus A}
    (h : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j) :
    SL2.aSL (j : ℝ) • G.pr (ptOf P (PlaqueAtlasT.earlyPt P j ω)) = ω :=
  PlaqueAtlasT.toZero_earlyPt P j ω h

set_option maxHeartbeats 800000 in
/-- **The matched points of the retained rows** (tex 4785–4815), see the module docstring -/
theorem term_of_ties {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
    {RW : RelWalk I.G} {BL : BaseLaw RW}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p₁ s pc : ℕ}
    {P : PlaqueAtlas I.G Wf p₁} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
    {ρ : Measure (unitAreaLocus A)} [IsFiniteMeasure ρ] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ}
    {hρM : ρ (μ.support)ᶜ = 0}
    {hρC : ∀ᵐ x ∂ρ, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
    {R : ChartRestV2 P ρ W Bst} {Rf : ℕ × P.𝒜 → Matrix (Fin K.d) (Fin K.m) ℝ} {c Cz : ℝ} {h : ℕ}
    {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L mm j₀ : ℕ} {𝒜p : Type} [MeasurableSpace 𝒜p]
    {H : ℕ → Set (unitAreaLocus A)}
    {labp : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p}
    {hlab : ∀ N j, Measurable (labp N j)}
    {κp : ℕ → ℕ → Kernel (ℤ × 𝒜p) (chartsROfAtlas P ρ hρM hρC R).𝒜}
    [hκ : ∀ N j, IsMarkovKernel (κp N j)]
    {cube : ℕ → unitAreaLocus A → Fin (pc + 1) → ℝ}
    {gl : 𝒜p → (chartsROfAtlas P ρ hρM hρC R).𝒜} {εF : ℝ≥0∞}
    {Yb : Type} [MeasurableSpace Yb]
    {Φ' : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    {GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)} {ζ : ℝ} {HL : L114 RW Λn}
    {HA : RelTailsUp I.G.relCocycle (backwardClass BL.ρ) Λn} {HU : ShearTailU I.G BL.ρ} {nP : ℕ}
    {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {χ : ℝ}
    {HS : RelPrefixTail I.G PS BL.ρ χ} {hr : 1 ≤ I.G.V.r} {hnP : nP = (I.G.V.N - 2) / 2}
    {hPSm : Measurable PS} {hPSi : ∀ x, Function.Injective (PS x).mulVec}
    {VP : Sat8Rel.VisitPrem RW BL PS}
    (F : RelFcGeoL I Fm RW BL s P hd hρM hρC R Rf c Cz h Λn lam ε Dl C₁ c₂ Ck L mm j₀ H labp hlab κp
      cube gl εF Φ' Bad GM ζ HL HA HU PS χ HS hr hnP hPSm hPSi VP)
    (Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 →
      (ℕ × P.𝒜) × (Fin p₁ → ℝ))
    (hc : 0 ≤ c)
    {r : ℝ} (hr0 : 0 < r)
    (h1 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        PlaqueAtlasT.earlyPt P j q.1 ∈ PlaqueAtlasT.hitReg P j ∧
          (PlaqueAtlasT.earlyPt P j q.1).1 = gl (labp N j q.1).2)
    (h2 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        cst I.G hd (I.G.dev (ptOf P (PlaqueAtlasT.earlyPt P j q.1))).1 =
          F.xr (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.wr (labp N j q.1, q.2) k)
    (h3 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        PatchBox P r (ptOf P (PlaqueAtlasT.earlyPt P j q.1)) q.2)
    (h4 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        q.1 ∈ F.Gsr N j → Φ' N j q ∉ Bad → MatchEq P s PS F.Vd.Hc F.Vd.Kc j (PlaqueAtlasT.earlyPt
            P j q.1) q.2
          (Φ N j q))
    (h5 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        q.1 ∈ F.Gsr N j → Φ' N j q ∉ Bad → (GM.lbl (labp N j q.1, q.2), q.1) ∈ GM.Γg)
    (h6 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        q.1 ∈ F.Gsr N j → Φ' N j q ∉ Bad →
          (GM.lbl (labp N j q.1, q.2), PlaqueAtlasT.toZero P (Φ N j q).1.1 (Φ N j q)) ∈ GM.Γg ∧
            P.cmp (Φ N j q).1.2 ∈ I.G.completeC) :
    F.Term := by
  have hCX : 0 ≤ F.CX := zero_le_one.trans F.hCX
  obtain ⟨j₂, hj₂⟩ := exists_late_match (1 + F.CX * (F.CS * F.CX) +
    F.Cπ * (1 + F.CX * (F.CS * F.CX))) (max F.Cx 0) (F.CG * c) hr0
  refine ⟨r, hr0, j₂, fun N j hN hj hj2 => ?_⟩
  have hflag : ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
      (∀ a, (F.Vd.EX N j).toA.toInS.pz (F.ctrR N j ((labp N j q.1, a), cube j q.1)) =
        SL2.aSL (-((F.Vd.EX N j).toA.toInS.Jv : ℝ)) • q.1) ∧
      Sat9Rel.FlagAt I.G PS (F.Vd.EX N j).toA.toInS.Jv
        (SL2.aSL (-((F.Vd.EX N j).toA.toInS.Jv : ℝ)) • q.1) := by
    refine ae_compProd_fst (ν := ρ.restrict (H j)) (p := fun ω => (∀ a, (F.Vd.EX N j).toA.toInS.pz
        (F.ctrR N j ((labp N j ω, a), cube j ω)) =
          SL2.aSL (-((F.Vd.EX N j).toA.toInS.Jv : ℝ)) • ω) ∧
        Sat9Rel.FlagAt I.G PS (F.Vd.EX N j).toA.toInS.Jv
          (SL2.aSL (-((F.Vd.EX N j).toA.toInS.Jv : ℝ)) • ω)) ((κp N j).comap (labp N j) (hlab N j))
            ?_
    refine (F.hctr N j hj).and (ae_restrict_of_ae ?_)
    have hac : ρ ≪ BL.ρ := Measure.absolutelyContinuous_of_le_smul F.hρd
    exact hac.ae_le (VP.flag _)
  filter_upwards [hflag, h1 N j hj, h2 N j hj, h3 N j hj, h4 N j hj, h5 N j hj, h6 N j hj]
    with q ⟨k0, kF⟩ ⟨k1, k1'⟩ k2 k3 k4 k5 k6 hs hb hin Q hQx hQw
  obtain ⟨Pn, hPH, hPK⟩ := visitFree_EP F.Vd N j
  have hJ : (F.Vd.EX N j).toA.toInS.Jv = j := (F.Vd.EX_Jv N j).trans (F.hJj N j hj)
  have hac : P.cmp (gl (labp N j q.1).2).2 ∈ I.G.completeC := Q.ha
  have hcc : I.G.comp (ptOf P (PlaqueAtlasT.earlyPt P j q.1)) = P.cmp (gl (labp N j q.1).2).2 := by
    rw [← k1']
    exact P.comp_plaqueEv (y := PlaqueAtlasT.untime P (PlaqueAtlasT.earlyPt P j q.1)) k1.2
  have hpp : ptOf P (PlaqueAtlasT.earlyPt P j q.1) = Q.pt (cube j q.1) := by
    refine I.G.eq_of_dev_fst_eq (by rw [Q.hptc _ hin]; exact hac)
      (hcc.trans (Q.hptc _ hin).symm) ((cst I.G hd).injective (k2.trans ?_))
    refine Eq.trans ?_ (Q.hptx _ hin).symm
    rw [hQx, hQw]
  obtain ⟨l1, l2⟩ := hj₂ j hj2
  obtain ⟨m1, m2⟩ := k6 hs hb
  refine termRow_of_match Q hin Pn (F.Vd.pz_emb N j).injective (F.Vd.pz_good N j)
    (by rw [k0 q.2]; exact kF) hJ F.hCπ F.hCS hCX F.hCG hc l1 l2 (hpp ▸ k3) hpp k1'
    (by rw [hPH, hPK]; exact k4 hs hb) m2 ?_ m1
  rw [← hpp, aSL_pr_ptOf P k1]
  exact k5 hs hb

/-- **The matched points of the retained rows in rank one** (tex 4785–4815, 4953–4957) -/
theorem term_of_ties0 {I : StratumInputs 𝔐 μ} {Fm : I.RelModelIn}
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
    {Φ' : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 → Yb} {Bad : Set Yb}
    {GM : GraphModel I Fm ((ℤ × 𝒜p) × (chartsROfAtlas P ρ hρM hρC R).𝒜) pc
      (Module.finrank ℝ I.G.V.K - s)} {ζ : ℝ}
    (F : RelFcGeo0 I Fm P hd hN hp hρM hρC R Rf c Cz h Dl C₁ c₂ Ck mm j₀ H labp hlab κp cube gl εF
      Φ' Bad GM ζ)
    (Φ : ℕ → ℕ → unitAreaLocus A × (chartsROfAtlas P ρ hρM hρC R).𝒜 →
      (ℕ × P.𝒜) × (Fin p → ℝ))
    (hc : 0 ≤ c) {nP : ℕ} (hnP : nP = (I.G.V.N - 2) / 2)
    (PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ)
    (Hc : unitAreaLocus A → Matrix (Fin nP) (Fin nP) ℝ)
    (Kc : unitAreaLocus A → Matrix (Fin I.G.V.r) (Fin nP) ℝ)
    {r : ℝ} (hr0 : 0 < r)
    (h1 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        PlaqueAtlasT.earlyPt P j q.1 ∈ PlaqueAtlasT.hitReg P j ∧
          (PlaqueAtlasT.earlyPt P j q.1).1 = gl (labp N j q.1).2)
    (h2 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        cst I.G hd (I.G.dev (ptOf P (PlaqueAtlasT.earlyPt P j q.1))).1 =
          F.x₀ (labp N j q.1, q.2) + ∑ k, cube j q.1 k • F.w (labp N j q.1, q.2) k)
    (h3 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        PatchBox P r (ptOf P (PlaqueAtlasT.earlyPt P j q.1)) q.2)
    (h4 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        q.1 ∈ F.Gsr N j → Φ' N j q ∉ Bad → MatchEq P s PS Hc Kc j (PlaqueAtlasT.earlyPt P j q.1) q.2
          (Φ N j q))
    (h5 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        q.1 ∈ F.Gsr N j → Φ' N j q ∉ Bad → (GM.lbl (labp N j q.1, q.2), q.1) ∈ GM.Γg)
    (h6 : ∀ N j, j₀ ≤ j →
      ∀ᵐ q ∂((ρ.restrict (H j)) ⊗ₘ (κp N j).comap (labp N j) (hlab N j)),
        q.1 ∈ F.Gsr N j → Φ' N j q ∉ Bad →
          (GM.lbl (labp N j q.1, q.2), PlaqueAtlasT.toZero P (Φ N j q).1.1 (Φ N j q)) ∈ GM.Γg ∧
            P.cmp (Φ N j q).1.2 ∈ I.G.completeC) :
    F.Term := by
  obtain ⟨j₂, hj₂⟩ := exists_late_match (1 + 0 + F.Cπ) (max F.Cx 0) (F.CG * c) hr0
  refine ⟨r, hr0, j₂, fun N j hN' hj hj2 => ?_⟩
  filter_upwards [h1 N j hj, h2 N j hj, h3 N j hj, h4 N j hj, h5 N j hj, h6 N j hj]
    with q ⟨k1, k1'⟩ k2 k3 k4 k5 k6 hs hb hin
  obtain ⟨-, hR0, -⟩ := F.hrowsG N j hN' hj _ _ hin
  have hR := hR0.toRowGeo hd hN F.hCY F.hCπ
  have hcc : I.G.comp (ptOf P (PlaqueAtlasT.earlyPt P j q.1)) = P.cmp (gl (labp N j q.1).2).2 := by
    rw [← k1']
    exact P.comp_plaqueEv (y := PlaqueAtlasT.untime P (PlaqueAtlasT.earlyPt P j q.1)) k1.2
  obtain ⟨l1, l2⟩ := hj₂ j hj2
  obtain ⟨m1, m2⟩ := k6 hs hb
  refine termRow0_of_match I P hd hN hp hR hnP PS Hc Kc F.hCπ0 F.hCG hc l1 l2 hcc k2 k3 k1' (k4
      hs hb)
    m2
    ?_ m1
  rw [aSL_pr_ptOf P k1]
  exact k5 hs hb

end Sat11Rel
end RationalBilliards
