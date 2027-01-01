/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.SplittingAtStage
import RationalBilliards.Sec08_Matching.ChartLayer

/-!
# The charts of a stage with the norm `‖q_j‖` of the paper

`‖q_j‖ ≥ 1` almost surely (`one_le_qnPin_ae`, tex 3167); with this norm the global charts of the
discrete stages (`exists_chartRestIn_qnPin`) and of the mixed and relative stages
(`exists_chartRestZ_qnPin`) exist, for any orbit closure.
-/

open MeasureTheory Set Filter Matrix Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat6Charts

open Dynamics Moduli Thm18 Cor59Alg MixedCase Cover Cover.FlatBundle StageChartsV2 StratumDisc2
  StratumCharts ChartRestStage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)

/-- **`‖q_j‖ ≥ 1` almost surely for the pinned norm** (tex 3167: `dist(q_j, G) = 1`): where the
lifted flag is nested, the quotient length `D_j` is positive and at most `|A_j w|`. -/
theorem one_le_qnPin_ae (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2) :
    ∀ᵐ x ∂ν, ∀ j, 1 ≤ I.qnPin FI Fl hr1 j x := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  set ρB : Measure (FlatBundle FI 0) := ν.map (τB FI) with hρB
  have hρ : ∀ t : ℝ, ρB.map (fun x => SL2.uSL t • x) = ρB := map_τB_uSL FI ν hU hgoodν
  have hX : ∀ h : SL(2, ℝ), Measurable fun x : unitAreaLocus A => h • x := fun h =>
    (continuous_const_smul h).measurable
  have hZ : ∀ h : SL(2, ℝ), Measurable fun z : FlatBundle FI 0 => h • z := fun h =>
    (continuous_const_smul h).measurable
  have hHB : ∀ (s : ℕ) (a : 𝔐.excludedLoci x₀),
      ∫⁻ x, F a (proj FI 0 x) ∂(ρB.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a := by
    intro s a
    have hFm : Measurable (F a) := (hF a).lsc.measurable
    have hfπ : Measurable fun z : FlatBundle FI 0 => F a (proj FI 0 z) :=
      hFm.comp (continuous_proj FI 0).measurable
    rw [hρB, Measure.map_map (hZ _) (measurable_τB FI),
      lintegral_map hfπ ((hZ _).comp (measurable_τB FI))]
    calc ∫⁻ x, F a (proj FI 0 (((fun z => SL2.aSL (-(s : ℝ)) • z) ∘ τB FI) x)) ∂ν
        = ∫⁻ x, F a (SL2.aSL (-(s : ℝ)) • x) ∂ν := by
          refine lintegral_congr_ae (hgoodν.mono fun x hx => ?_)
          simp only [Function.comp_apply]
          rw [proj_smul, proj_τB FI hx]
      _ = ∫⁻ y, F a y ∂(ν.map fun y => SL2.aSL (-(s : ℝ)) • y) :=
          (lintegral_map hFm (hX _)).symm
      _ ≤ Cb a := hH a s
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  have hr' : r ≤ I.G.V.N - 2 := Nat.le_of_succ_le hr1
  have hnest := Cover.FlatBundle.ae_nested_stratum FI r (fun a : 𝔐.excludedLoci x₀ => a.1) F hF
    ⟨∅, Or.inl rfl⟩ hr1 Cb hCb ρB hρ hHB (hm r hr') (hπ r hr') (hun r hr') (hm (r + 1) hr1)
    (hπ (r + 1) hr1) (hun (r + 1) hr1)
  have h1 : ∀ᵐ ω ∂ρB, ∀ j, 1 ≤ theta (Abw FI) (fun ω => frS FI r (Fl r hr' ω).1)
      (I.wCan FI (Fl r hr') (Fl (r + 1) hr1)) j ω := by
    filter_upwards [hnest] with ω ⟨c, hc⟩ j
    obtain ⟨E, hE, hwE⟩ := termRep_frame (frS_pos FI r (Fl r hr' ω))
      (frS_pos FI (r + 1) (Fl (r + 1) hr1 ω)) hc
    have hD : 0 < DqΩ (Abw FI) (fun ω => frS FI r (Fl r hr' ω).1)
        (I.wCan FI (Fl r hr') (Fl (r + 1) hr1)) j ω :=
      (log_eucl_res_eq (A := Abw FI j ω) hE hwE (gramDet_Abw_pos FI j ω (Fl r hr' ω))
        (gramDet_Abw_pos FI j ω (Fl (r + 1) hr1 ω))).1
    rw [theta, one_le_div hD]
    exact Dq_le_eucl (fun n => Abw FI n ω) _ _ (gramDet_Abw_pos FI j ω (Fl r hr' ω))
  exact ae_of_ae_map (measurable_τB FI).aemeasurable h1

/-- **The global chart input of the stage on the stratum, with the norm of the paper and in the
order of choices of the top theorem**: for every plaque atlas with charts of compact closure
(`hPP`), every stage set `S` of positive mass, every share `η` and **every** level `C_q` with
`ρ{C_q < ‖q_j‖} ≤ η` at every visit (such levels exist by Corollary 5.9), every measurable depth
`W`, every timed set `R'` of loss `≤ ε'` (margins and operator bounds; `univ` allowed), every
message code `C` and every share `ε > 0`: a `ChartRestIn` with the pins `qn = qnPin`, `Cq = C_q`,
`η_q = η` asked by `hgeom`, `ε_G = ε + ε'` and retained set `untime⁻¹ K₀ ∩ R' ∩ {qn ≥ 1}`, `K₀`
compact. The other hypotheses are those of Theorem 1.10, the canonical flag and `hmb`. Nothing is
assumed about `μ.support` beyond `hsupp`: it may be a proper orbit closure. -/
theorem exists_chartRestIn_qnPin (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [h0 : Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (hPP : DiscreteBuilder.PlaqueProper P) {W : ℕ → unitAreaLocus A → ℝ}
    (hW : ∀ i, Measurable (W i)) {η : ℝ≥0∞} (Cq : ℝ)
    (hCq : ∀ j, stageMeas ν lab S {ω | Cq < I.qnPin FI Fl hr1 j ω} ≤ η)
    (R' : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hR' : MeasurableSet R')
    {ε' : ℝ≥0∞} (hε' : ∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' R'ᶜ) ≤ ε') (j₀ : ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε) (Bst : ℝ) (C : CodeIn P) :
    ∃ (R : ChartRestIn P (stageMeas ν lab S) W Bst C) (K₀ : Set (P.𝒜 × (Fin p → ℝ))),
      IsCompact K₀ ∧ R.qn = I.qnPin FI Fl hr1 ∧ R.Cq = Cq ∧ R.j₀ = j₀ ∧ R.ηq = η ∧
      R.εG = ε + ε' ∧
      R.Rg = PlaqueAtlasT.untime P ⁻¹' K₀ ∩ R' ∩ geOne P (I.qnPin FI Fl hr1) := by
  have hreg := 𝔐.isRegularHeight_height hg hκ
    (Or.inl rfl : (∅ : Set (unitAreaLocus A)) = ∅ ∨ _)
  have h1 := one_le_qnPin_ae I FI hg hκ x₀ hμ hsupp hmb ν hνM hU hheight Fl hFl hr1
  exact exists_chartRestIn P hPP ν _ hreg.lsc.measurable
    (fun ℓ hℓ => (hreg.compact_sublevel ℓ hℓ).1) (hheight ∅ (Or.inl rfl)) lab S
    (by rw [hsupp]; exact hνM) hνC hW _ (fun j => I.measurable_qnPin FI hFl.1 hr1 j)
    (fun j => h1.mono fun x hx => hx j) Cq hCq R' hR' hε' j₀ hε Bst C

/-- **The global charts of the mixed and relative stages on the stratum, with the norm of the
paper**: as `exists_chartRestIn_qnPin`, with the pins `qn = qnPin`, `Cq = C_q`, `η_q = η` asked by
`hgeomMix` for every level `C_q` of loss `≤ η`.  The additional hypothesis `hna` (tex 2945–2946):
the section coordinate has no atoms given the plaque label; it is derived for the standard atlas in
`Sat6AtomsStage.hna_stage`. -/
theorem exists_chartRestZ_qnPin (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) [𝔐.CoverFacts]
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [h0 : Fact (ν (lab ⁻¹' S) ≠ 0)]
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (hPP : DiscreteBuilder.PlaqueProper P) {η : ℝ≥0∞} (Cq : ℝ)
    (hCq : ∀ j, stageMeas ν lab S {ω | Cq < I.qnPin FI Fl hr1 j ω} ≤ η)
    (R' : Set ((ℕ × P.𝒜) × (Fin p → ℝ))) (hR' : MeasurableSet R')
    {ε' : ℝ≥0∞} (hε' : ∀ j, stageMeas ν lab S (PlaqueAtlasT.earlyPt P j ⁻¹' R'ᶜ) ≤ ε') (j₀ : ℕ)
    {ε : ℝ≥0∞} (hε : 0 < ε)
    (hna : ∀ j, ∀ᵐ a ∂(StratumDisc.outerLaw (stageMeas ν lab S) (PlaqueAtlasT.earlyPt P j)
        univ).fst,
      NullSingletonClass ((StratumDisc.outerLaw (stageMeas ν lab S) (PlaqueAtlasT.earlyPt P j)
        univ).condKernel a)) :
    ∃ (Z : ChartRestZ P (stageMeas ν lab S)) (K₀ : Set (P.𝒜 × (Fin p → ℝ))),
      IsCompact K₀ ∧ Z.qn = I.qnPin FI Fl hr1 ∧ Z.Cq = Cq ∧ Z.j₀ = j₀ ∧ Z.ηq = η ∧
      Z.εG = ε + ε' ∧
      Z.Rg = PlaqueAtlasT.untime P ⁻¹' K₀ ∩ R' ∩ geOne P (I.qnPin FI Fl hr1) := by
  have hreg := 𝔐.isRegularHeight_height hg hκ
    (Or.inl rfl : (∅ : Set (unitAreaLocus A)) = ∅ ∨ _)
  have h1 := one_le_qnPin_ae I FI hg hκ x₀ hμ hsupp hmb ν hνM hU hheight Fl hFl hr1
  obtain ⟨R, K₀, hK, e1, e2, e3, e4, e5, e6, e7⟩ := exists_chartRestS P hPP ν _
    hreg.lsc.measurable (fun ℓ hℓ => (hreg.compact_sublevel ℓ hℓ).1) (hheight ∅ (Or.inl rfl)) lab S
    h0.out (by rw [hsupp]; exact hνM) hνC (W := StageMixedV6.W0 A) (fun _ => measurable_const) _
    (fun j => I.measurable_qnPin FI hFl.1 hr1 j) (fun j => h1.mono fun x hx => hx j) Cq hCq R' hR'
    hε' j₀ hε
  exact ⟨R.toZ e7 hna, K₀, hK, e1, e2, e3, e4, e5, e6⟩

end Sat6Charts
end RationalBilliards
