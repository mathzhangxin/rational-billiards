/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.DiscretePatches

/-!
# Averaged mass of the pairs off the limiting position

Paper, tex 2894–2910, 3404–3413 ("For fixed `ζ` these requirements cost vanishing averaged mass
on the retained bounds"), 3677–3691.

* `hitE_le_of_cell`: in the hit experiment, a set of pairs that contains no pair of a matching cell
  whose source lies off `Bd` has mass at most that of `Bd` (the labels of the partners are read
  through a Borel map, the image of a Borel set is universally measurable);
* `hitE_patch`: the same for the constructed patches (`Sat14Disc.DiscPatchIn`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat17Com

open Sat10Inc Sat11Com ChartRestStage DiscreteBuilder24 DiscreteBuilder21
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 StratumSkel PatchCharts StageCodingV3 Meas77 Sat14Disc Sat12Rel

section Abs

variable {Ω 𝒜 Pt : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace 𝒜]
  [StandardBorelSpace 𝒜] [MeasurableSpace Pt] [StandardBorelSpace Pt]

/-- **the pairs off the matching cells and off good sources** (tex 2903–2910, 3687–3689) -/
theorem hitE_le_of_cell (ρ : Measure Ω) [IsFiniteMeasure ρ] {H : ℕ → ℕ → Set Ω}
    {v : ℕ → ℕ → Ω → ℤ × 𝒜} (hv : ∀ N j, Measurable (v N j)) (κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt)
    (N j : ℕ) {κ₀ : Kernel (ℤ × 𝒜) 𝒜} [IsMarkovKernel κ₀] {gl : 𝒜 → Pt} (hgl : Measurable gl)
    (hκ : κ N j = κ₀.map gl) {F : Set (Ω × 𝒜)} (hF : MeasurableSet F) {Bd : Set Ω}
    (hBd : MeasurableSet Bd)
    (hfib : ∀ᵐ ω ∂(ρ.restrict (H N j)), ω ∉ Bd → ∀ᵐ a ∂(κ₀ (v N j ω)), (ω, a) ∈ F)
    {E : Set (Ω × Pt)} (hE : ∀ ω a, (ω, a) ∈ F → (ω, gl a) ∉ E) :
    hitE ρ H v hv κ N j E ≤ ρ (Bd ∩ H N j) := by
  set κf := κ₀.comap (v N j) (hv N j) with hκf
  set g : Ω × 𝒜 → Ω × Pt := Prod.map id gl with hg
  have hgm : Measurable g := measurable_id.prodMap hgl
  have e : hitE ρ H v hv κ N j = ((ρ.restrict (H N j)) ⊗ₘ κf).map g := by
    have h1 : (κ N j).comap (v N j) (hv N j) = κf.map gl := by
      ext ω s hs
      rw [Kernel.comap_apply, hκ, Kernel.map_apply _ hgl, Kernel.map_apply _ hgl,
        Kernel.comap_apply]
    rw [hitE, h1, Measure.compProd_map hgl]
  set μf := (ρ.restrict (H N j)) ⊗ₘ κf with hμf
  let _ := upgradeStandardBorel Ω
  let _ := upgradeStandardBorel Pt
  have hJ : NullMeasurableSet (g '' F) (μf.map g) :=
    StratumMixed.Analytic.nullMeasurableSet_of_analyticSet (hF.analyticSet_image hgm) _
  have hsub : E ⊆ (g '' F)ᶜ := by
    rintro q hq ⟨⟨ω, a⟩, h1, rfl⟩
    exact hE ω a h1 hq
  rw [e]
  calc μf.map g E ≤ μf.map g (g '' F)ᶜ := measure_mono hsub
    _ = μf (g ⁻¹' (g '' F)ᶜ) := Measure.map_apply₀ hgm.aemeasurable hJ.compl
    _ ≤ μf Fᶜ := measure_mono fun q hq hF' => hq ⟨q, hF', rfl⟩
    _ = ∫⁻ ω in H N j, κf ω (Prod.mk ω ⁻¹' Fᶜ) ∂ρ := Measure.compProd_apply hF.compl
    _ ≤ ∫⁻ ω in H N j, Bd.indicator 1 ω ∂ρ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hfib] with ω hω
        by_cases h : ω ∈ Bd
        · rw [indicator_of_mem h]; exact prob_le_one
        · rw [indicator_of_notMem h, Kernel.comap_apply]
          exact (ae_iff.1 (hω h)).le
    _ = ρ (Bd ∩ H N j) := by rw [lintegral_indicator_one hBd, Measure.restrict_apply hBd]

end Abs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

attribute [local instance] Sat14Disc.stdBorelLab

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν] {hνM : ν (μ.support)ᶜ = 0}
  {hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC}
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]
  {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn (atl D Wf)}
  {CI : ChartRestIn (atl D Wf) (stageMeas ν lab S) W Bst C}
  {Kc : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))}
  {Ln : Sat8Depth.FlatLineIn (unitAreaLocus A) (ℕ × (atl D Wf).𝒜) I.G.V.N}
  {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  {hod : ℕ → unitAreaLocus A → ℝ} {hWD : Sat8Depth.FlatDepth Ln hod W} {hp : 1 ≤ p}
  {δy cy : {c : ℝ // 0 < c}} {Gs : {s : Set (unitAreaLocus A) // MeasurableSet s}}

omit [IsFiniteMeasure ν] [Fact (ν (lab ⁻¹' S) ≠ 0)] in
/-- the labels of the outer sections of a patch at the visit `j`: of the patch, with the time `j` -/
lemma ae_lawQ_time {HL : ℕ → Set (unitAreaLocus A)} (hHL : ∀ j, MeasurableSet (HL j)) (n : ℕ)
    {A₀ : Set (Code I.G)} (hA : MeasurableSet A₀) (j : ℕ) :
    ∀ᵐ a ∂(lawQ D Wf ν S C HL n A₀ j), a.1 = j ∧ a.2 ∈ A₀ := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl (sub D n) Wf) j
  have hO := measurableSet_outQ D Wf ν C n hHL hA j
  have e : lawQ D Wf ν S C HL n A₀ j = ((stageMeas ν lab S).restrict
      (rdQ D Wf n j ⁻¹' outQ D Wf ν C HL n A₀ j)).map fun ω => (rdQ D Wf n j ω).1 := by
    rw [lawQ, outerLaw, Measure.restrict_map hι hO, Measure.fst, Measure.map_map measurable_fst hι]
    rfl
  rw [e]
  exact (ae_map_iff (measurable_fst.comp hι).aemeasurable
    ((measurable_fst (measurableSet_singleton j)).inter (measurable_snd hA))).2
      ((ae_restrict_mem (hι hO)).mono fun ω h => ⟨rfl, h.2.1⟩)

/-- a property of almost every label of the outer sections holds at the partners drawn at almost
every hit, for every integer (tex 2903–2910) -/
lemma ae_drawn (Q : DiscPatchIn D Wf ν S C Ln W Bst Rs j₀ Kc δy cy Gs) (i : Fin Q.Kp) (j : ℕ)
    {Pr : Lb D Wf Q.n → Prop}
    (h : ∀ᵐ a ∂(lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j), Pr a) :
    ∀ᵐ ω ∂((stageMeas ν lab S).restrict (patchHs (Q.layer.ιp i) (Q.layer.Hcp i) j)), ∀ mz : ℤ,
      ∀ᵐ a' ∂(expKernel (lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j) (binQ D Wf C Q.n Q.pt j)
        (measurable_binQ D Wf C Q.n Q.hpt j) (mz, (rdQ D Wf Q.n j ω).1)), Pr a' := by
  have hι := PlaqueAtlasT.measurable_earlyPt (atl (sub D Q.n) Wf) j
  have hO := measurableSet_outQ D Wf ν C Q.n (measurableSet_HLn Gs Ln) (Q.hAp i) j
  have e : lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j = ((stageMeas ν lab S).restrict
      (rdQ D Wf Q.n j ⁻¹' outQ D Wf ν C (HLn Gs Ln) Q.n (Q.Ap i) j)).map
        fun ω => (rdQ D Wf Q.n j ω).1 := by
    rw [lawQ, outerLaw, Measure.restrict_map hι hO, Measure.fst, Measure.map_map measurable_fst hι]
    rfl
  have h1 : ∀ᵐ a ∂(lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j), ∀ mz : ℤ,
      ∀ᵐ a' ∂(expKernel (lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j) (binQ D Wf C Q.n Q.pt j)
        (measurable_binQ D Wf C Q.n Q.hpt j) (mz, a)), Pr a' := by
    refine ae_all_iff.2 fun mz => ?_
    exact Measure.ae_ae_of_ae_compProd (Rel24.PatchIn.ae_snd_match
      (measurable_binQ D Wf C Q.n Q.hpt j mz) h)
  have h2 : ∀ᵐ ω ∂((stageMeas ν lab S).restrict
      (rdQ D Wf Q.n j ⁻¹' outQ D Wf ν C (HLn Gs Ln) Q.n (Q.Ap i) j)), ∀ mz : ℤ,
      ∀ᵐ a' ∂(expKernel (lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j) (binQ D Wf C Q.n Q.pt j)
        (measurable_binQ D Wf C Q.n Q.hpt j) (mz, (rdQ D Wf Q.n j ω).1)), Pr a' := by
    have h1' := h1.filter_mono (congrArg ae e).ge
    exact ae_of_ae_map (measurable_fst.comp hι).aemeasurable h1'
  exact ae_restrict_of_ae_restrict_of_subset
    (fun ω hω => hitQ_sub D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i j hω) h2

/-- the partners drawn at a hit lie in the matching bin of the source (tex 2903–2904; the null set
of labels is taken out of the hits) -/
lemma drawn_bin (Q : DiscPatchIn D Wf ν S C Ln W Bst Rs j₀ Kc δy cy Gs) (i : Fin Q.Kp) (j : ℕ)
    {ω : unitAreaLocus A} (h : ω ∈ patchHs (Q.layer.ιp i) (Q.layer.Hcp i) j) (mz : ℤ) :
    ∀ᵐ a' ∂(expKernel (lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j) (binQ D Wf C Q.n Q.pt j)
        (measurable_binQ D Wf C Q.n Q.hpt j) (mz, (rdQ D Wf Q.n j ω).1)),
      binQ D Wf C Q.n Q.pt j mz a' = binQ D Wf C Q.n Q.pt j mz (rdQ D Wf Q.n j ω).1 := by
  have h1 : ω ∈ GdQ D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap j :=
    ((earlyPt_mem_hitD (sub D Q.n) Wf (Q.hfull i) j ω).1 h).2
  have h2 := mem_iInter.1 h1.2 i (hitQ_sub D Wf ν S C (HLn Gs Ln) Q.n Q.hpt Q.Ap i j h)
  have h3 := not_not.1 fun h3 => h2 (subset_toMeasurable _ _ h3)
  exact h3 mz

/-- the kernel of a patch at (integer, label) is the kernel of the experiment (8.1) with the labels
read as global labels (tex 3684–3689) -/
lemma kernel_eq (Q : DiscPatchIn D Wf ν S C Ln W Bst Rs j₀ Kc δy cy Gs) (i : Fin Q.Kp) (N j : ℕ) :
    (Q.layer.κc i N j).comap (Q.layer.ψp C i N j) (Q.layer.measurable_ψp C i N j) =
      (expKernel (lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j) (binQ D Wf C Q.n Q.pt j)
        (measurable_binQ D Wf C Q.n Q.hpt j)).map (glT D Wf Q.n) := by
  have h := comap_cellKernel (lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j)
    (measurable_binQ D Wf C Q.n Q.hpt j) (fun _ _ => rfl) (Q.layer.measurable_ψp C i N j)
    fun _ _ => rfl
  refine Eq.trans ?_ (congrArg (fun K => Kernel.map K (glT D Wf Q.n)) h)
  exact Kernel.comap_map_comm _ (Q.layer.measurable_ψp C i N j) (measurable_glT D Wf Q.n)

/-- **the pairs of one patch at one visit**: a set of pairs without the pairs of the matching cells
at the hits off `Bd` has mass at most that of `Bd` -/
theorem hitE_patch (Q : DiscPatchIn D Wf ν S C Ln W Bst Rs j₀ Kc δy cy Gs)
    (i : Fin Q.Kp) (N j : ℕ) {H : ℕ → ℕ → Set (unitAreaLocus A)}
    (hH : H N j ⊆ patchHs (Q.layer.ιp i) (Q.layer.Hcp i) j) (hHm : MeasurableSet (H N j))
    (hv : ∀ N j, Measurable (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i) N j))
    {κ' : ℕ → ℕ → Kernel (ℤ × Lb D Wf Q.n) (ℕ × (atl D Wf).𝒜)}
    (hκ' : κ' N j = (Q.layer.κc i N j).comap (Q.layer.ψp C i N j) (Q.layer.measurable_ψp C i N j))
    {Bd : Set (unitAreaLocus A)} (hBd : MeasurableSet Bd)
    {E : Set (unitAreaLocus A × (ℕ × (atl D Wf).𝒜))}
    (hE : ∀ ω ∉ Bd, ∀ a' : Lb D Wf Q.n, a'.1 = j → a'.2 ∈ Q.Ap i →
      binQ D Wf C Q.n Q.pt j (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i) N j ω).1 a' =
        binQ D Wf C Q.n Q.pt j (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i) N j ω).1
          (rdQ D Wf Q.n j ω).1 → ω ∈ H N j →
      (ω, glT D Wf Q.n a') ∉ E) :
    hitE (stageMeas ν lab S) H (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i)) hv κ' N j E ≤
      stageMeas ν lab S Bd := by
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  set v : ℕ → ℕ → unitAreaLocus A → ℤ × Lb D Wf Q.n :=
    patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i) with hvd
  have hv' : ∀ N j, Measurable (v N j) := hv
  have hm : Measurable fun q : unitAreaLocus A × Lb D Wf Q.n => (v N j q.1).1 :=
    measurable_fst.comp ((hv' N j).comp measurable_fst)
  have hb : Measurable fun q : ℤ × Lb D Wf Q.n => binQ D Wf C Q.n Q.pt j q.1 q.2 :=
    measurable_from_prod_countable_right fun mz => measurable_binQ D Wf C Q.n Q.hpt j mz
  have hι := PlaqueAtlasT.measurable_earlyPt (atl (sub D Q.n) Wf) j
  set F : Set (unitAreaLocus A × Lb D Wf Q.n) :=
    ((fun q => q.1) ⁻¹' (Bdᶜ ∩ H N j)) ∩
      (((fun q => q.2.1) ⁻¹' {j} ∩ (fun q => q.2.2) ⁻¹' Q.Ap i) ∩
      {q | binQ D Wf C Q.n Q.pt j (v N j q.1).1 q.2 =
        binQ D Wf C Q.n Q.pt j (v N j q.1).1 (rdQ D Wf Q.n j q.1).1}) with hF
  have hFm : MeasurableSet F := by
    refine (measurable_fst (hBd.compl.inter hHm)).inter
      ((((measurable_fst.comp measurable_snd) (measurableSet_singleton j)).inter
        ((measurable_snd.comp measurable_snd) (Q.hAp i))).inter ?_)
    exact measurableSet_eq_fun (hb.comp (hm.prodMk measurable_snd))
      (hb.comp (hm.prodMk ((measurable_fst.comp hι).comp measurable_fst)))
  have hMk : IsMarkovKernel (expKernel (lawQ D Wf ν S C (HLn Gs Ln) Q.n (Q.Ap i) j)
      (binQ D Wf C Q.n Q.pt j) (measurable_binQ D Wf C Q.n Q.hpt j)) := inferInstance
  refine (hitE_le_of_cell (𝒜 := Lb D Wf Q.n) (stageMeas ν lab S) hv' κ' N j
    (κ₀ := expKernel (lawQ D Wf ν S C
    (HLn Gs Ln) Q.n (Q.Ap i) j) (binQ D Wf C Q.n Q.pt j) (measurable_binQ D Wf C Q.n Q.hpt j))
    (measurable_glT D Wf Q.n)
    (hκ'.trans (kernel_eq Q i N j)) hFm hBd ?_ (fun ω a h => hE ω h.1.1 a h.2.1.1 h.2.1.2 h.2.2
      h.1.2)).trans (measure_mono inter_subset_left)
  have h1 := ae_restrict_of_ae_restrict_of_subset hH (ae_drawn Q i j
    (ae_lawQ_time (measurableSet_HLn Gs Ln) Q.n (Q.hAp i) j))
  have hmem : ∀ᵐ ω ∂((stageMeas ν lab S).restrict (H N j)), ω ∈ H N j := ae_restrict_mem hHm
  filter_upwards [h1, hmem] with ω h2 h3 h4
  filter_upwards [h2 (v N j ω).1, drawn_bin Q i j (hH h3) (v N j ω).1] with a' h5 h6
  exact ⟨⟨h4, h3⟩, h5, h6⟩

end Sat17Com
end RationalBilliards
