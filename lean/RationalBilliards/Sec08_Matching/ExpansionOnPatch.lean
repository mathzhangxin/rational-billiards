/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.PatchCharts
import RationalBilliards.Sec08_Matching.ChartInterface
import RationalBilliards.Sec07_Leaves.CenteredOnStratum

/-!
# Lemma 8.5 on one patch

`PatchBranch` collects the data of one cube patch from which Lemma 8.5 (tex 3213–3300) is derived:
outer sections, matching bins and branches; `PatchBranch.hdom` is the lemma, the domination of the
law of the corrected partner by the outer law (tex 2937–2990, 3682–3687).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology BoundedContinuousFunction

namespace RationalBilliards
namespace DiscreteBuilder22

open ExperimentCore DiscreteAssembly DiscreteLoss StratumDisc StratumSkel PatchCharts
  StageChartsV2

section ExpLemmas

variable {X 𝒱 Pt Pt' : Type} [MeasurableSpace X] [MeasurableSpace 𝒱] [MeasurableSpace Pt]
  [MeasurableSpace Pt']

/-- a retained density vanishing off `S` makes the retained source measure live on `S` -/
lemma ae_mem_withDensity (ρ : Measure X) {u : X → ℝ} {S : Set X} (hS : MeasurableSet S)
    (hu0 : ∀ ω, ω ∉ S → u ω = 0) :
    ∀ᵐ ω ∂(ρ.withDensity fun ω => ENNReal.ofReal (u ω)), ω ∈ S := by
  rw [ae_iff, withDensity_apply _ (show MeasurableSet {ω | ω ∉ S} from hS.compl)]
  have e : ∫⁻ ω in Sᶜ, ENNReal.ofReal (u ω) ∂ρ = ∫⁻ _ω in Sᶜ, 0 ∂ρ :=
    setLIntegral_congr_fun hS.compl (fun ω hω => by simp only [hu0 ω hω, ENNReal.ofReal_zero])
  exact e.trans lintegral_zero

/-- the experiment lives on the sources where the retained density can be positive -/
lemma ae_fst_mem_experiment (ρ : Measure X) {u : X → ℝ} {S : Set X} (hS : MeasurableSet S)
    (hu0 : ∀ ω, ω ∉ S → u ω = 0) (v : X → 𝒱) (hv : Measurable v) (κ : Kernel 𝒱 Pt) :
    ∀ᵐ q ∂(experiment ρ u v hv κ), q.1 ∈ S :=
  Measure.ae_compProd_of_ae_fst (κ.comap v hv) hS (ae_mem_withDensity ρ hS hu0)

/-- restricting the source measure to a set off which the retained density vanishes does not
change the experiment -/
lemma experiment_restrict (ρ : Measure X) {u : X → ℝ} {S : Set X} (hS : MeasurableSet S)
    (hu0 : ∀ ω, ω ∉ S → u ω = 0) (v : X → 𝒱) (hv : Measurable v) (κ : Kernel 𝒱 Pt) :
    experiment (ρ.restrict S) u v hv κ = experiment ρ u v hv κ := by
  unfold experiment
  congr 1
  rw [← restrict_withDensity hS]
  exact Measure.restrict_eq_self_of_ae_mem (ae_mem_withDensity ρ hS hu0)

/-- the experiment with a pushed-forward partner kernel is the push-forward of the experiment -/
lemma experiment_kernel_map (ρ : Measure X) [SFinite ρ] {u : X → ℝ} (hu : Measurable u)
    (v : X → 𝒱) (hv : Measurable v) (κ : Kernel 𝒱 Pt) [IsSFiniteKernel κ] {f : Pt → Pt'}
    (hf : Measurable f) :
    experiment ρ u v hv (κ.map f) = (experiment ρ u v hv κ).map (fun q => (q.1, f q.2)) := by
  have hg : Measurable fun q : X × Pt => (q.1, f q.2) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  ext s hs
  rw [Measure.map_apply hg hs, experiment_apply ρ hu v hv _ hs,
    experiment_apply ρ hu v hv _ (hg hs)]
  refine lintegral_congr fun ω => ?_
  rw [Kernel.map_apply' κ hf _ (measurable_prodMk_left hs)]
  rfl

end ExpLemmas

section PatchDom

variable {X 𝒜 Xs Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace Pt]
  [MeasurableSpace Y]

/-- **The inputs of Lemma 8.5 on one patch** (the fields of `StageChartsV2.ChartsR` that enter
`ChartsR.hdom`, read in the patch `(ι, Hc, θ)`; same classification and quotes as there).
Parameters: the source measure `ρ`, the depths `W`, the reading `ι j` of the earlier point in the
patch, its hit region `Hc j` and the transport `θ j` back to the source (from the first-row
inputs of the patch), the patch kernel `κ` and the corrected earlier point `Φ` used by the
experiment of the patch (with values in the global earlier points `Y`), the global earlier point
`τ j` of a source, the retained sources `Rs j` with their quotient norm `qd` and level `Cq`
(Corollary 5.9 retention), the first visit `j₀`. -/
structure PatchBranch (ρ : Measure X) [IsFiniteMeasure ρ] (W : ℕ → X → ℝ) (Bst : ℝ)
    (ι : ℕ → X → 𝒜 × Xs) (Hc : ℕ → Set (𝒜 × Xs)) (θ : ℕ → 𝒜 × Xs → X)
    (κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt) (Φ : ℕ → ℕ → X × Pt → Y) (τ : ℕ → X → Y)
    (Rs : ℕ → Set X) (qd : ℕ → X → ℝ) (Cq : ℝ) (j₀ : ℕ) where
  /-- (D) the outer sections of the patch: "the restriction of `ρ_j` to the outer sections"
  (tex 2894), containing the hit region -/
  Outer : ℕ → Set (𝒜 × Xs)
  hO : ∀ j, MeasurableSet (Outer j)
  hHO : ∀ j, Hc j ⊆ Outer j
  /-- (D) the matching bins of the patch: "`ψ_m(a)` the tuple consisting of `η`, the common patch
  indices and the matching bins at the prescribed integer `m`" -/
  𝒲 : Type
  [m𝒲 : MeasurableSpace 𝒲]
  [s𝒲 : StandardBorelSpace 𝒲]
  ψ : ℕ → ℕ → ℤ → 𝒜 → 𝒲
  hψ : ∀ N j m, Measurable (ψ N j m)
  /-- (D) the partner label of a patch label (the partner labels of all patches are global
  plaque labels, `DiscreteBuilder21.PatchMsg`) -/
  gl : 𝒜 → Pt
  hgl : Measurable gl
  /-- (D) **the patch kernel is the outer label measure of the patch**: "Use the associated outer
  label measure in each one" (tex 3684), `K_m(a, ·) = κ_{m, ψ_m(a)}` (`expKernel`), labels
  transported by `gl` -/
  hκ : ∀ N j, κ N j = (expKernel (outerLaw ρ (ι j) (Outer j)).fst (ψ N j) (hψ N j)).map gl
  /-- (D) the first row of the corrected partner in the patch (Section 8.3) -/
  Φc : ℕ → ℕ → (𝒜 × Xs) × 𝒜 → Xs
  hΦc : ∀ N j, Measurable (Φc N j)
  /-- (G) the change of charts from the patch to the global earlier points, on the outer region
  of the patch (`hΓι`) -/
  Γ : ℕ → 𝒜 × Xs → Y
  hΓ : ∀ j, Measurable (Γ j)
  hΓι : ∀ j, ∀ ω ∈ ι j ⁻¹' Outer j, Γ j (ι j ω) = τ j ω
  /-- (D) the corrected earlier point of the experiment is the corrected partner of the patch,
  transported to the global earlier points ("the corrected partner's earlier point read in patch
  `i`", `PatchMsg.Φp`) -/
  hΦ : ∀ N j, ∀ ω ∈ ι j ⁻¹' Hc j, ∀ a', Φ N j (ω, gl a') = Γ j (a', Φc N j (ι j ω, a'))
  𝒯 : Type
  [c𝒯 : Countable 𝒯]
  C₁ : ℝ≥0∞
  /-- (G) **the branch cover of Lemma 8.5 at retained sources** of the patch ("Write
  `𝖣_{m,T}(a,a')` for the retained source domain on this branch", tex 3245; as
  `ChartsR.hbranch`) -/
  hbranch : ∀ N j m, j₀ ≤ j →
    ∀ᵐ p ∂((outerLaw ρ (ι j) (Outer j)).fst ⊗ₘ
      matchKernel (outerLaw ρ (ι j) (Outer j)).fst (hψ N j m)),
    ∃ (Dom : 𝒯 → Set Xs) (Φb : 𝒯 → Xs → Xs) (Im : 𝒯 → Set Xs), (∀ T, MeasurableSet (Im T)) ∧
      Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
      (∀ T (E : Set Xs), MeasurableSet E →
        (outerLaw ρ (ι j) (Outer j)).condKernel p.1 (Dom T ∩ Φb T ⁻¹' E) ≤
          C₁ * (outerLaw ρ (ι j) (Outer j)).condKernel p.2 E) ∧
      ∀ x, (p.1, x) ∈ Hc j → θ j (p.1, x) ∈ Rs j →
        ∃ T, x ∈ Dom T ∧ Φc N j ((p.1, x), p.2) = Φb T x
  β : ℕ → ℕ → 𝒜 × Xs → ℝ
  hβ : ∀ N j, Measurable (β N j)
  Nexc : ℕ → ℕ → Set (𝒜 × Xs)
  hNexc : ∀ N j, outerLaw ρ (ι j) (Outer j) (Nexc N j) = 0
  E₀ : Type
  [nE₀ : NormedAddCommGroup E₀]
  [sE₀ : NormedSpace ℝ E₀]
  E : Type
  [nE : NormedAddCommGroup E]
  [sE : NormedSpace ℝ E]
  /-- (G/D) **the configuration of Lemma 8.4** at matched pairs with a retained source, with the
  matching integer (8.4) of this patch (as `ChartsR.depth`) -/
  depth : ∀ N j, j₀ ≤ j → ∀ p : (𝒜 × Xs) × 𝒜, p.1 ∈ Hc j → θ j p.1 ∈ Rs j →
    ψ N j (mjOf W Bst (patchHs ι Hc) N j (θ j p.1)) p.2 =
      ψ N j (mjOf W Bst (patchHs ι Hc) N j (θ j p.1)) p.1.1 →
    (p.2, Φc N j p) ∉ Nexc N j →
    ∃ (c : DepthPre E₀ E) (d : ℝ), c.Cq = Cq ∧ ‖c.q‖ ≤ qd j (θ j p.1) ∧ 0 < d ∧
      W j (θ j p.1) = -Real.log (d * c.b) ∧ β N j (p.2, Φc N j p) = Real.log (d * c.b')

attribute [instance] PatchBranch.m𝒲 PatchBranch.s𝒲 PatchBranch.c𝒯 PatchBranch.nE₀
  PatchBranch.sE₀ PatchBranch.nE PatchBranch.sE

namespace PatchBranch

variable {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ} {ι : ℕ → X → 𝒜 × Xs}
  {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X} {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt}
  {Φ : ℕ → ℕ → X × Pt → Y} {τ : ℕ → X → Y} {Rs : ℕ → Set X} {qd : ℕ → X → ℝ} {Cq : ℝ}
  {j₀ : ℕ}

/-- the constant of Lemma 8.5 on the patch: `C₁ (2⌈C₂⌉ + 1)`, `C₂ = 2 + log 2` -/
noncomputable def Cdom (B : PatchBranch ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀) : ℝ≥0∞ :=
  B.C₁ * ((2 * ⌈(2 + Real.log 2 : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0∞)

/-- **Lemma 8.5 on one patch**: for a retained density supported in the retained hits of the patch,
the law of the corrected earlier point of the partner drawn from the patch kernel is at most
`C₁ (2⌈C₂⌉ + 1)` times the law `ρ_j` of the (global) earlier point.  Proof:
`partner_law_le_of_charts` for the source measure restricted to the outer region of the patch (same
outer law, same experiment), with hit region `Hc j ∩ θ j ⁻¹' Rs j` and the matching integer of the
patch; then the kernel identification `hκ` (`experiment_kernel_map`), the transport `hΦ` (a.e. on
the experiment, `ae_fst_mem_experiment`) and the change of charts `hΓι`.  Hypotheses besides `B`:
the (D/G) fields of the first-row inputs of the patch (`hι, hHc, hθm, hθ, hW`), the measurability
of `Rs, τ, Φ` (D) and `hqd` (the retention bounds `q_j`, Corollary 5.9). -/
theorem hdom (B : PatchBranch ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀)
    (hι : ∀ j, Measurable (ι j)) (hHc : ∀ j, MeasurableSet (Hc j))
    (hθm : ∀ j, Measurable (θ j)) (hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω)
    (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j))
    (hqd : ∀ j ω, ω ∈ Rs j → qd j ω ≤ Cq) (hτ : ∀ j, Measurable (τ j))
    (hΦm : ∀ N j, Measurable (Φ N j)) {N j : ℕ} (hj : j₀ ≤ j) {u : X → ℝ} (hu : Measurable u)
    (hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1)
    (huH : ∀ ω, u ω ≤ (patchHs ι Hc j ∩ Rs j).indicator 1 ω)
    (hv : Measurable (patchV W Bst ι Hc N j)) :
    (experiment ρ u (patchV W Bst ι Hc N j) hv (κ N j)).map (Φ N j) ≤
      B.Cdom • ρ.map (τ j) := by
  set O := B.Outer j with hOdef
  set L := (outerLaw ρ (ι j) O).fst with hLdef
  set ℓ := (outerLaw ρ (ι j) O).condKernel with hℓdef
  set K := expKernel L (B.ψ N j) (B.hψ N j) with hKdef
  have hOm : MeasurableSet (ι j ⁻¹' O) := hι j (B.hO j)
  have hHR : MeasurableSet (Hc j ∩ θ j ⁻¹' Rs j) := (hHc j).inter (hθm j (hRs j))
  -- the retained density vanishes off the retained hits of the patch
  have hu0 : ∀ ω, ω ∉ ι j ⁻¹' (Hc j ∩ θ j ⁻¹' Rs j) → u ω = 0 := by
    intro ω hω
    have h1 := huH ω
    rw [indicator_of_notMem] at h1
    · exact le_antisymm h1 (hu01 ω).1
    · rintro ⟨hH, hR⟩
      refine hω ⟨hH, ?_⟩
      show θ j (ι j ω) ∈ Rs j
      rw [hθ j ω hH]; exact hR
  have hu0O : ∀ ω, ω ∉ ι j ⁻¹' O → u ω = 0 := fun ω hω => hu0 ω fun h => hω (B.hHO j h.1)
  have hu0H : ∀ ω, ω ∉ ι j ⁻¹' Hc j → u ω = 0 := fun ω hω => hu0 ω fun h => hω h.1
  -- the outer law of the restricted source measure is the outer law
  have hρ' : (ρ.restrict (ι j ⁻¹' O)).map (ι j) = (ρ.map (ι j)).restrict O :=
    (Measure.restrict_map (hι j) (B.hO j)).symm
  have hdis : L ⊗ₘ ℓ = ((ρ.restrict (ι j ⁻¹' O)).map (ι j)).restrict O := by
    rw [hρ', Measure.restrict_restrict (B.hO j), inter_self]
    exact Measure.disintegrate _ _
  have hN0 : (L ⊗ₘ ℓ) (B.Nexc N j) = 0 := by
    rw [Measure.disintegrate]; exact B.hNexc N j
  have hbr : ∀ m, ∀ᵐ p ∂(L ⊗ₘ matchKernel L (B.hψ N j m)), ∃ (Dom : B.𝒯 → Set Xs)
      (Φb : B.𝒯 → Xs → Xs) (Im : B.𝒯 → Set Xs), (∀ T, MeasurableSet (Im T)) ∧
      Pairwise (Function.onFun Disjoint Im) ∧ (∀ T, MapsTo (Φb T) (Dom T) (Im T)) ∧
      (∀ T (E : Set Xs), MeasurableSet E → ℓ p.1 (Dom T ∩ Φb T ⁻¹' E) ≤ B.C₁ * ℓ p.2 E) ∧
      ∀ x, (p.1, x) ∈ Hc j ∩ θ j ⁻¹' Rs j → ∃ T, x ∈ Dom T ∧ B.Φc N j ((p.1, x), p.2) = Φb T x := by
    intro m
    filter_upwards [B.hbranch N j m hj] with p ⟨Dom, Φb, Im, h1, h2, h3, h4, h5⟩
    exact ⟨Dom, Φb, Im, h1, h2, h3, h4, fun x hx => h5 x hx.1 hx.2⟩
  have hdep : ∀ p : (𝒜 × Xs) × 𝒜, p.1 ∈ Hc j ∩ θ j ⁻¹' Rs j →
      B.ψ N j (mjOf W Bst (patchHs ι Hc) N j (θ j p.1)) p.2 =
        B.ψ N j (mjOf W Bst (patchHs ι Hc) N j (θ j p.1)) p.1.1 →
      (p.2, B.Φc N j p) ∉ B.Nexc N j →
      |W j (θ j p.1) + B.β N j (p.2, B.Φc N j p)| ≤ (2 + Real.log 2) - 2 := by
    intro p hp hm hN
    obtain ⟨c, d, hcq, hqq, hd, hWd, hβd⟩ := B.depth N j hj p hp.1 hp.2 hm hN
    have hCq : ‖c.q‖ ≤ c.Cq := by rw [hcq]; exact hqq.trans (hqd j _ hp.2)
    rw [hWd, hβd]
    have := (c.toDepthConfig hCq).abs_depth_add_le hd
    simp only [DepthPre.toDepthConfig] at this
    linarith
  have key := partner_law_le_of_charts (ρ.restrict (ι j ⁻¹' O)) hu hu01 (hι j) (hθm j) hHR
    (B.hO j) (fun y hy => B.hHO j hy.1) (fun ω hω => hθ j ω hω.1) hu0 L ℓ hdis (W j)
    (measurable_mjOf hW Bst (fun i => hι i (hHc i)) N j)
    (fun ω => mjOf_spec W Bst (patchHs ι Hc) N j ω) (B.ψ N j) (B.hψ N j) (B.Φc N j)
    (B.hΦc N j) B.C₁ hbr (B.β N j) (B.hβ N j) (B.Nexc N j) hN0 (2 + Real.log 2) hdep
  change (experiment (ρ.restrict (ι j ⁻¹' O)) u (patchV W Bst ι Hc N j) hv K).map
      (fun q => (q.2, B.Φc N j (ι j q.1, q.2))) ≤
    B.Cdom • (ρ.restrict (ι j ⁻¹' O)).map (ι j) at key
  rw [experiment_restrict ρ hOm hu0O] at key
  have hF : Measurable fun q : X × 𝒜 => (q.2, B.Φc N j (ι j q.1, q.2)) :=
    measurable_snd.prodMk ((B.hΦc N j).comp (((hι j).comp measurable_fst).prodMk measurable_snd))
  have hgl2 : Measurable fun q : X × 𝒜 => (q.1, B.gl q.2) :=
    measurable_fst.prodMk (B.hgl.comp measurable_snd)
  have hae : ∀ᵐ q ∂(experiment ρ u (patchV W Bst ι Hc N j) hv K),
      Φ N j (q.1, B.gl q.2) = B.Γ j (q.2, B.Φc N j (ι j q.1, q.2)) := by
    filter_upwards [ae_fst_mem_experiment ρ (hι j (hHc j)) hu0H _ hv K] with q hq
    exact B.hΦ N j q.1 hq q.2
  have hτae : ∀ᵐ ω ∂(ρ.restrict (ι j ⁻¹' O)), B.Γ j (ι j ω) = τ j ω := by
    filter_upwards [ae_restrict_mem hOm] with ω hω
    exact B.hΓι j ω hω
  calc (experiment ρ u (patchV W Bst ι Hc N j) hv (κ N j)).map (Φ N j)
      = ((experiment ρ u (patchV W Bst ι Hc N j) hv K).map fun q => (q.1, B.gl q.2)).map
          (Φ N j) := by rw [B.hκ N j, experiment_kernel_map ρ hu _ hv K B.hgl]
    _ = (experiment ρ u (patchV W Bst ι Hc N j) hv K).map
          (fun q => Φ N j (q.1, B.gl q.2)) := by
        rw [Measure.map_map (hΦm N j) hgl2]; rfl
    _ = (experiment ρ u (patchV W Bst ι Hc N j) hv K).map
          (fun q => B.Γ j (q.2, B.Φc N j (ι j q.1, q.2))) := Measure.map_congr hae
    _ = ((experiment ρ u (patchV W Bst ι Hc N j) hv K).map
          (fun q => (q.2, B.Φc N j (ι j q.1, q.2)))).map (B.Γ j) := by
        rw [Measure.map_map (B.hΓ j) hF]; rfl
    _ ≤ (B.Cdom • (ρ.restrict (ι j ⁻¹' O)).map (ι j)).map (B.Γ j) :=
        Measure.map_mono key (B.hΓ j)
    _ = B.Cdom • (ρ.restrict (ι j ⁻¹' O)).map (τ j) := by
        rw [Measure.map_smul _ (B.hΓ j).aemeasurable, Measure.map_map (B.hΓ j) (hι j)]
        congr 1
        exact Measure.map_congr hτae
    _ ≤ B.Cdom • ρ.map (τ j) := by
        refine Measure.le_iff.2 fun s hs => ?_
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
        exact mul_le_mul_right (Measure.le_iff'.1
          (Measure.map_mono Measure.restrict_le_self (hτ j)) s) _

end PatchBranch

end PatchDom

end DiscreteBuilder22
end RationalBilliards
