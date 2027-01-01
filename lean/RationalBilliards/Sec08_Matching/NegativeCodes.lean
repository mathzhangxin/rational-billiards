/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.TerminalEndsNearNegative
import RationalBilliards.Sec08_Matching.LimitPositionPositive

/-!
# Codes and coordinates of the pairs at the negative stages

Paper, tex 2492–2499, 3404–3438: `exists_neg_close`, the pairs of a negative stage at late
visits are close to the limiting position in the codes and coordinates.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat10Rel Sat14Com Sat15Com Sat10Geom Sat13Rel
open Thm18.Cover Thm18.Cover.FlatBundle Thm18.GeomCoords Thm18.CanonStage Thm18.CanonPlanes
open SheetInputs Sat16Disc Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **codes and coordinates of the pairs at late visits, negative stages** (tex 3404–3438); as
`Sat17Com.exists_pos_close`, at the stage `k = r + 1` with `S = K`, `Q = 0`.  The exceptional
terminal points depend on the precision `e` (through eq:FYGY for `G_Y`). -/
theorem exists_neg_close [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0} (hY : YTail I ν δ cy Cy) (hδ1 : δ.1 ≤ 1)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl)
    {r k : ℕ} (hkr : k = r + 1) (hrn : r + 1 ≤ (I.G.V.N - 2) / 2) (hr1 : r + 1 ≤ I.G.V.N - 2)
    {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {κ₂ : ℝ} (hκ₂ : 0 ≤ κ₂) {c₁ : ℝ} (hc₁ : 0 ≤ c₁) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (Pc : CaseParam.PCoord I (Measure (unitAreaLocus A)) (I.dwn k) 0)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hZ0 : ∀ η q, (Pc.D η).A (Z0 I q) = (Pc.D η).A q ∧ (Pc.D η).e (Z0 I q) = (Pc.D η).e q)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    {T : Set I.G.Mt} (hT : IsCompact T)
    (hN : ∀ q ∈ T, NFrame (Pc.D (lab (I.G.pr q))) q ∧
      Pf (Z0 I q) = (Pc.D (lab (I.G.pr q))).Mm (Z0 I q) ∧ IsProbabilityMeasure (lab (I.G.pr q)))
    (hc1 : ContinuousOn (cenCode I GD Pf lab) T)
    (hc2 : ContinuousOn (fun q => (coordsN (Pc.D (lab (I.G.pr q))) q).1) T)
    (hc3 : ContinuousOn (frZ Pc lab) T) {e : ℝ} (he : 0 < e) :
    ∃ (j₁ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), (∀ j, j₁ ≤ j → ν (Bad j) ≤ ε) ∧
      ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
        (a a' : ℕ × P.𝒜) (x : Fin q → ℝ) (j : ℕ) (Y : unitAreaLocus A),
        j₁ ≤ j → P.cmp a.2 ∈ I.G.completeC → P.cmp a'.2 ∈ I.G.completeC →
        ‖labRow I.G P a' - (I.G.dev (P.plaqueEv (a.2, x))).2‖ ≤ 1 →
        (∀ w, I.G.V.Ωf w (I.G.dev (P.plaqueEv (a.2, x))).2 = 0 → ‖w‖ ≤ 1 →
          |I.G.V.Ωf ((I.G.dev (P.plaqueEv (a.2, x))).1 + w) (labRow I.G P a') - 1| ≤ 1 / 2) →
        IsUnit (annL I.G.V (labFrame I.G P a) (labFrame I.G P a')).det →
        (∀ c, (∀ z, I.G.V.absP (labFrame I.G P a *ᵥ z) = 0 → c ⬝ᵥ z = 0) →
          eucl (labFrame I.G P a *ᵥ c) ≤
            κ₂ * eucl (I.G.V.incl (I.G.V.absP (labFrame I.G P a *ᵥ c)))) →
        P.plaqueEv (a.2, x) ∈ K → I.G.pr (P.plaqueEv (a.2, x)) ∈ I.G.good →
        I.G.sec (I.G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x) →
        Y = SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a.2, x)) → Y ∉ Bad j → I.G.sec Y ∈ L →
        LinearMap.range (labFrame I.G P a).mulVecLin =
          Submodule.span ℝ {(I.G.dev (P.plaqueEv (a.2, x))).1} ⊔ I.omegaPerp
            (LinearMap.range (I.relPl FI Fl k (P.plaqueEv (a.2, x))).mulVecLin) →
        FrNeg FI Fl k (Pc.D (lab Y)) (I.G.sec Y) →
        (∀ c, eucl (absProj I.G *ᵥ (gIncL I.G P a a' *ᵥ c)) ≤ c₁ * (Real.exp (-(j : ℝ)) *
          bT I FI Fl hr1 j Y) * eucl (labFrame I.G P a *ᵥ c)) →
        I.G.pr (P.plaqueEv (a'.2, PhiB P j a a' x)) ∈ I.G.good →
        Sat13Rel.trMat I.G j (P.plaqueEv (a'.2, PhiB P j a a' x)) =
          Sat13Rel.trMat I.G j (P.plaqueEv (a.2, x)) →
        ∀ q₂ : I.G.Mt,
          q₂ = I.G.sec (SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a'.2, PhiB P j a a' x))) →
        I.G.sec Y ∈ T → q₂ ∈ T → lab (I.G.pr q₂) = lab Y → LiftSeg (I.G.sec Y) q₂ →
        0 < bT I FI Fl hr1 j Y ∧
        dist (cenCode I GD Pf lab (I.G.sec Y)) (cenCode I GD Pf lab q₂) +
          dist (relC (coordsN (Pc.D (lab (I.G.pr (I.G.sec Y)))) (I.G.sec Y)).1
            (coordsN (Pc.D (lab (I.G.pr q₂))) q₂).1)
          (-Real.log (I.G.V.Ωf (rowX P a.2 x) (labRow I.G P a')),
            Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
              (P.plaqueEv (a.2, x)))⁻¹ (HmB P a a' (rowX P a.2 x))) (fN I FI Fl hr1 Y) /
                I.G.V.Ωf ((Pc.D (lab Y)).e (I.G.sec Y)) (fN I FI Fl hr1 Y),
            zCo I.G.V (labFrame I.G P a) (Pc.D (lab Y)).ιQ
              (Real.exp j • DeB P a a' (rowX P a.2 x))) ≤ e := by
  subst hkr
  obtain ⟨Cw, H⟩ := exists_near_neg hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O
    hrow ν hU hsys hheight hgood hY hδ1 hRd hgap hFl hrn hr1 hK hL hκ₂ hc₁ hε
  obtain ⟨δ', hδ', hcl⟩ := exists_close (Pc := Pc) (lab := lab) I7 GD hT hN hc1 hc2 hc3 Cw he
  obtain ⟨j₁, Bad, hBad, hj₁⟩ := H δ' hδ'
  refine ⟨j₁, Bad, hBad, ?_⟩
  intro Wf q P a a' x j Y hj ha ha' hr1' hrs htr hlow hpK hpg hps hYd hYB hYL hpl hFr h7
    hp'g hT' q₂ hq₂ hT1 hT2 hlab hS
  obtain ⟨ω, w, u, g1, g2, g3, g4, g5, -, g6, g7⟩ := hj₁ P a a' x j Y (Pc.D (lab Y)) hj ha
    ha' hr1' hrs htr hlow hpK hpg hps hYd hYB hYL hpl hFr h7 hp'g hT'
  refine ⟨g6, ?_⟩
  rw [← hq₂] at g4 g5
  have hYg : Y ∈ I.G.good := by rw [hYd]; exact (I.G.smul_mem_good_iff _ _).2 hpg
  have hprY : I.G.pr (I.G.sec Y) = Y := I.G.pr_sec _ hYg.2
  obtain ⟨u', hu'⟩ := cz_Z0 (hZ0 (lab Y) (I.G.sec Y)).1 (hZ0 (lab Y) (I.G.sec Y)).2
    (Real.exp j * I.G.V.Ωf (I.G.ρ (Sat13Rel.trMat I.G j
      (P.plaqueEv (a.2, x)))⁻¹ (HmB P a a' (rowX P a.2 x))) (fN I FI Fl hr1 Y) /
        I.G.V.Ωf ((Pc.D (lab Y)).e (I.G.sec Y)) (fN I FI Fl hr1 Y))
    (zCo I.G.V (labFrame I.G P a) (Pc.D (lab Y)).ιQ (Real.exp j • DeB P a a' (rowX P a.2 x))) u
  rw [hu'] at g7
  have h1 := abs_le.1 g1
  have h2 := hcl (I.G.sec Y) hT1 q₂ hT2 (by rw [hlab, hprY]) hS _ ω w _
    ⟨by linarith [h1.1], by linarith [h1.2]⟩ g2 g3 g4 g5 (by
      rw [frZ, hprY]; exact g7)
  exact h2

end Sat17Com
end RationalBilliards
