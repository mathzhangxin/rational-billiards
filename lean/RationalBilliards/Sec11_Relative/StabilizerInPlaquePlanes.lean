/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.StagePlanesTransport

/-!
# The stabilizer lies in the planes of the plaques

`Sat14Rel.ae_relStab_le`: for almost every source the stabilizer `S` of its label lies in the plane
`D = span(x, y, Ê_n, S)` of the plaque of every complete earlier point (tex 4497), as the
decomposition of the displacements needs.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Rel

open Dynamics Moduli Thm18 StratumCharts GeomAtlas StratumDisc StratumDisc2 StageChartsV2
  CanonData CanonFr FlatGr GeomCoords CanonPlanes StratumInputs Sat8Rel Sat13Rel StageRelV7 RelPins
  CocyclePinS

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

section Final

variable (I7 : Sec7Inputs I.G) (GD : GeomData I) (FI : FlatInputs I.G)
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **the stabilizer of the label lies in the planes of the plaques** (tex 4497) -/
theorem ae_relStab_le (hFl : ∀ k hk, Measurable (Fl k hk))
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hlabE : ∀ j : ℕ, IsLabelling (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) lab)
    (hlab : IsLabelling ν lab)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hRν : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hνg : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    {s : ℕ} (hp : 1 + s + (I.G.V.N - 2) / 2 ≤ I.G.V.dV - 1)
    (D : AtlasData I.G lab (stgPlane I7 GD FI Fl ν lab s ((I.G.V.N - 2) / 2))
      (1 + s + (I.G.V.N - 2) / 2))
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) :
    ∀ᵐ ω ∂ν, Module.finrank ℝ (I.relStab (lab ω)) = s → ∀ i : ℕ,
      PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω ∈ PlaqueAtlasT.hitReg (Sat10Inc.atl D Wf) i →
      I.relStab (lab ω) ≤ LinearMap.range (StageIncV3.coneV I.G (Sat10Inc.atl D Wf)
        (PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω).1.2) := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  have hm : ∀ i : ℕ, Measurable fun y : unitAreaLocus A => SL2.aSL (-(i : ℝ)) • y := fun i =>
    (continuous_const_smul _).measurable
  filter_upwards [ae_all_iff.2 fun i => ae_of_ae_map (hm i).aemeasurable
    (ae_stgProj_point I7 GD FI ν hFl hU hlabE Kc Γm Γp hRd hgap hRν hνC (s := s) le_rfl i),
    ae_all_iff.2 fun i => ae_of_ae_map (hm i).aemeasurable (hRν i),
    Sat10Inc.label_at_visit hlab hlabE, hνg] with ω k1 k2 k3 k4 hs i hi
  have hst : I.relStab (lab (SL2.aSL (-(i : ℝ)) • ω)) = I.relStab (lab ω) := by
    rw [k3 i, Sat10Inc.bwd, FlagFlow.relStab_map_aSL]
  have hg : ω ∈ goodAt I.G i := ((Sat10Inc.atl D Wf).earlyPt_mem_iff i ω).1 hi.2
  have hgd : SL2.aSL (-(i : ℝ)) • ω ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 k4
  set q := I.G.sec (SL2.aSL (-(i : ℝ)) • ω) with hq
  have hpr : I.G.pr q = SL2.aSL (-(i : ℝ)) • ω := I.G.pr_sec _ hgd.2
  have h3 : (Sat10Inc.atl D Wf).earlyPt i ω = D.rd q := by
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  rw [D.rd_of_complete hg.2] at h3
  have h5 : (PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω).1.2 = D.codeOf q := congrArg Prod.fst h3
  have _h6 : (Sat10Inc.atl D Wf).cmp (PlaqueAtlasT.earlyPt (Sat10Inc.atl D Wf) i ω).1.2 =
      I.G.comp q := by rw [h5]; exact D.cmpOf_codeOf q
  have h4 := k1 i (by rw [hst]; exact hs) _ hpr hg.2
  rw [range_coneV_codeOf D Wf hg.2 (finrank_stgPlane I7 GD FI ν s _ hp _ _) h5, hpr, h4, hst]
  exact le_sup_left.trans le_sup_right

end Final

end Sat14Rel
namespace Rel24

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StratumSkel StratumDisc StratumDisc2
  DiscreteAssembly Thm18 Thm18.StratumInputs LabelMeas PatchCharts DiscreteBuilder21
  DiscreteBuilder24 StageMixedV6 ChartRestStage GeomAtlas GeomCharts Sat10Inc Sat11Com Sat12Rel
  PlaqueLabel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {εunc : ℝ≥0∞}
  {Cr : Set (unitAreaLocus A)} {nP : ℕ}
  {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin nP) ℝ} {P57 : Sat11Rel.Plane57 I.G PS}
  {s : ℕ} {Lo : Sat15Rel.SrcLo I.G PS (stageMeas ν lab S)}

/-- **the premise `DecOk` holds for the patches of the clause**, see the module docstring -/
theorem PatchAsk.decOk (Q : PatchAsk D Wf ν S εunc Cr P57 s Lo)
    (F : StageFacts D Wf ν S PS s εunc Cr) (hPSm : Measurable PS)
    (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hna : Sat7Rel.SecNoAtom (atl D Wf) (stageMeas ν lab S)) (I7 : Sec7Inputs I.G)
    (hL : LabelData ν lab)
    (hsrc : ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Sat14Rel.PlnSet I.G PS P57.R s (atl D Wf))
    (hst : ∀ᵐ ω ∂(stageMeas ν lab S), ∀ j : ℕ,
      PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
      I.relStab (lab ω) ≤ LinearMap.range (StageIncV3.coneV I.G (atl D Wf)
        (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2)) :
    (Q.pt F hνM hνC hna I7 hL).DecOk PS Q.Hc Q.Kc := by
  refine ⟨Sat15Rel.measurable_borH hPSm Q.Cσ, Sat15Rel.measurable_borK hPSm Q.Cσ, Q.B85.M,
    Q.B85.Cx, Q.B85.pos.1, Q.B85.pos.2.2.1, fun i N j hj => ?_⟩
  have hψ := fun m => measurable_cellBin Q.C (Q.hcp i N j) m
  have hHm := PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)
  have hv := (measurable_mjOf (W := W0 A) (fun _ => measurable_const) Q.Bst
    (fun j => PlaqueAtlasT.measurable_earlyPt (atl D Wf) j (measurableSet_hitD D Wf (Q.hAp i)
      (fun _ => measurableSet_lblG0 ν _ Q.C lab) j)) N j).prodMk
      (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j))
  have hY : ∀ᵐ q ∂((Q.pt F hνM hνC hna I7 hL).Ex i N j),
      Sat13Rel.LabBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85
        (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1 q.2 :=
    ae_ex_of_match (Good := fun q => Sat13Rel.LabBd (atl D Wf) (K := Sat13Rel.K85 I.G) rfl Q.B85
        q.1 q.2) ((stageMeas ν lab S).restrict
      (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i)) j))
    (measurable_fst.comp (PlaqueAtlasT.measurable_earlyPt (atl D Wf) j)) hv (fun _ => rfl)
    (PatchIn.lawP_eq Q.C (Q.hAp i) j) hψ (fun m => Q.hlab i N j m)
    (comap_cellKernel _ hψ (fun _ _ => rfl) _ fun _ _ => rfl)
  have h2 : ∀ᵐ q ∂((Q.pt F hνM hνC hna I7 hL).Ex i N j),
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ hitP D Wf ν Q.C (Q.Ap i) j ∧
      PlaqueAtlasT.earlyPt (atl D Wf) j q.1 ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
        q.1 ∈ Sat14Rel.PlnSet I.G PS P57.R s (atl D Wf) ∧
        I.relStab (lab q.1) ≤ LinearMap.range (StageIncV3.coneV I.G (atl D Wf)
          (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1.2) ∧
        IsProbabilityMeasure (lab q.1) ∧
        Sat9Rel.FlagAt I.G PS j (SL2.aSL (-(j : ℝ)) • q.1) := by
    have h3 : ∀ᵐ ω ∂((stageMeas ν lab S).restrict
        (patchHs (fun j => PlaqueAtlasT.earlyPt (atl D Wf) j) (hitP D Wf ν Q.C (Q.Ap i)) j)),
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ hitP D Wf ν Q.C (Q.Ap i) j ∧
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j ∧
        ω ∈ Sat14Rel.PlnSet I.G PS P57.R s (atl D Wf) ∧
        I.relStab (lab ω) ≤ LinearMap.range (StageIncV3.coneV I.G (atl D Wf)
          (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2) ∧
        IsProbabilityMeasure (lab ω) ∧
        Sat9Rel.FlagAt I.G PS j (SL2.aSL (-(j : ℝ)) • ω) := by
      filter_upwards [ae_restrict_mem (μ := stageMeas ν lab S) hHm, ae_restrict_of_ae hsrc,
        ae_restrict_of_ae hst, ae_restrict_of_ae (ae_stageMeas_of_ae ν F.prob),
        ae_restrict_of_ae F.src] with ω h4 h5 h6 h7 h8
      have h9 : PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j :=
        ⟨h4.1, (Q.hfull i h4.2.1).1⟩
      exact ⟨h4, h9, h5, h6 j h9, h7, h8.1 j⟩
    have hk : IsMarkovKernel (Q.kapP i N j) := Kernel.IsMarkovKernel.comap _ _
    have hk' := Kernel.IsMarkovKernel.comap (Q.kapP i N j) hv
    exact Sat10Rel.ae_compProd_fst ((Q.kapP i N j).comap _ hv) h3
  filter_upwards [h2, hY] with q h4 hlb hRg
  obtain ⟨hitq, hhit, hR3, hS1, hpr, hfl⟩ := h4
  have hB := (Q.shr_srcOK F hνM hνC I7 hL).toSrcOK0.srcBd i j _ ⟨hitq, hRg⟩
  have hc := hhit.2
  have hg : q.1 ∈ goodAt I.G j := ((atl D Wf).earlyPt_mem_iff j q.1).1 hc
  have hz : (atl D Wf).plaqueEv ((PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1.2,
      (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).2) = I.G.sec (SL2.aSL (-(j : ℝ)) • q.1) :=
    (atl D Wf).plaqueEv_earlyPt hg
  have hxn := hB.xn
  have htr := hB.tr
  rw [hz] at htr
  have hxn' : ‖Sat10Rel.cst I.G (K := Sat13Rel.K85 I.G) rfl
      (I.G.dev (I.G.sec (SL2.aSL (-(j : ℝ)) • q.1))).1‖ ≤ Q.B85.Cx := by
    rw [← hz]; exact hxn
  refine ⟨by rw [Sat10Rel.labPM_coe hpr]; exact hS1, hfl, ?_, fun K hd => ?_⟩
  · set z := I.G.sec (SL2.aSL (-(j : ℝ)) • q.1) with hzd
    set a := (PlaqueAtlasT.earlyPt (atl D Wf) j q.1).1 with had
    have hry : (I.G.dev z).2 = StageTestsV4.labRow I.G (atl D Wf) a := (hR3 j hhit).row
    have k1 : I.G.V.Ωf (I.G.dev z).1 (StageTestsV4.labRow I.G (atl D Wf) a) = 1 := by
      rw [← hry]; exact I.G.dev_area _
    have k2 := Sat10Rel.abs_Ωf_le (G := I.G) (K := Sat13Rel.K85 I.G) rfl (I.G.dev z).1
      (StageTestsV4.labRow I.G (atl D Wf) q.2 - StageTestsV4.labRow I.G (atl D Wf) a)
    rw [map_sub, k1, map_sub] at k2
    obtain ⟨-, -, hCx, -, -, -⟩ := Q.B85.pos
    have k3 := Q.B85.small.2.2.1
    have hη : 0 ≤ Q.B85.ηp := (norm_nonneg _).trans hlb.nearY
    set ω₀ := ‖Sat6RelRankOne.formCLM (StageDiscV7.omK I.G (K := Sat13Rel.K85 I.G) rfl)‖ with hω
    have hω0 : 0 ≤ ω₀ := by rw [hω]; positivity
    have k4 := k2.trans (mul_le_mul (mul_le_mul_of_nonneg_left hxn' hω0) hlb.nearY
      (norm_nonneg _) (by positivity))
    have k5 : ω₀ * Q.B85.Cx * Q.B85.ηp ≤ 1 / 2 := by nlinarith [mul_nonneg (mul_nonneg hω0 hCx) hη]
    exact k4.trans k5
  · cases K
    simp only at hd
    subst hd
    exact ⟨htr, hxn'⟩

end Rel24
end RationalBilliards
