/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.RectangleIdentity

/-!
# Lemma 7.4 on the counting lift of one label

Tex 2280–2305 (Lemma 7.4), 2890–2896, 2937–2945.  For one label `η` with section volume:

* `rectS_lift`: a reading of the points of the marked cover that is a reading by cubes on almost
  every section leaf (`LeafRead`) satisfies the strong rectangle identity for the counting lift of
  `η` restricted to the complete components.  The planes may depend on the larger coset;
* `map_section_le`: the law of a lift chosen by any section of the cover is at most the counting
  lift.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the counting lift of a law, on the complete components -/
noncomputable def liftC (G : Cover (g := g) (κ := κ) μ) (η : Measure (unitAreaLocus A)) :
    Measure G.Mt :=
  (G.lift η).restrict (G.comp ⁻¹' G.completeC)

/-- **Reading a point through any section of the cover**: the lift counts every lift once, so the
law of the chosen lift is at most the counting lift (tex 2189–2192) -/
theorem map_section_le (G : Cover (g := g) (κ := κ) μ) (η : Measure (unitAreaLocus A))
    {σ : unitAreaLocus A → G.Mt} (hσ : Measurable σ) {H : Set (unitAreaLocus A)}
    (hH : MeasurableSet H) (hpr : ∀ x ∈ H, G.pr (σ x) = x)
    (hc : ∀ x ∈ H, G.comp (σ x) ∈ G.completeC) {F : Set G.Mt} (hF : MeasurableSet F) :
    (η.restrict H) (σ ⁻¹' F) ≤ liftC G η F := by
  have hC : MeasurableSet (G.comp ⁻¹' G.completeC) := G.measurable_comp G.measurableSet_completeC
  rw [liftC, Measure.restrict_apply hF, Measure.restrict_apply (hσ hF),
    G.lift_apply η _ (hF.inter hC), ← lintegral_indicator_one ((hσ hF).inter hH)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ σ ⁻¹' F ∩ H
  · rw [indicator_of_mem hx, Pi.one_apply]
    have h1 : (1 : ℕ∞) ≤ (G.pr ⁻¹' {x} ∩ (F ∩ G.comp ⁻¹' G.completeC)).encard := by
      rw [Set.one_le_encard_iff_nonempty]
      exact ⟨σ x, hpr x hx.2, hx.1, hc x hx.2⟩
    simpa using ENat.toENNReal_le.2 h1
  · rw [indicator_of_notMem hx]; exact zero_le

variable {I : StratumInputs 𝔐 μ} {𝒱 : Type*} [MeasurableSpace 𝒱] {p : ℕ}

/-- **Lemma 7.4 on the counting lift of a label, for planes that may depend on the larger coset** -/
theorem rectS_lift (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    {L : ℝ} (hL : L ≠ 0) {r : I.G.Mt → 𝒱 × (Fin p → ℝ)} (hr : Measurable r)
    (hleaf : ∀ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), SigmaFinite β →
      IsFiberDisintegration (I.G.lift η) I.G.comp β κ' →
      ∀ᵐ b ∂β, b ∈ I.G.completeC → κ' b ≠ 0 →
        LeafRead (I.G.secLeaf κ' b) L fun w => r (I.G.Φ b w)) :
    RectS (liftC I.G η) r := by
  classical
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β₀, κ₀, hβ₀, -, h₀⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  have := hβ₀
  have hCm := I.G.measurableSet_completeC
  have hEc : MeasurableSet (I.G.comp ⁻¹' I.G.completeC) := I.G.measurable_comp hCm
  have hval : ∀ (b : I.G.Cmp) (E : Set I.G.Mt),
      (if b ∈ I.G.completeC then κ₀ b else 0) E =
        I.G.completeC.indicator (fun b => κ₀ b E) b := by
    intro b E
    by_cases hb : b ∈ I.G.completeC <;> simp [hb]
  refine RectS.of_mixture (P := β₀) (F := fun b => if b ∈ I.G.completeC then κ₀ b else 0) hr
    (fun E hE => ?_) (fun E hE => ?_) ?_
  · simp only [hval]
    exact (h₀.measurable_leaf E hE).indicator hCm
  · rw [liftC, Measure.restrict_apply hE, h₀.measure_eq _ (hE.inter hEc)]
    refine lintegral_congr fun b => ?_
    rw [hval, h₀.leaf_inter_preimage _ hCm b]
  · filter_upwards [hleaf β₀ κ₀ inferInstance h₀] with b hb
    by_cases hbc : b ∈ I.G.completeC
    · simp only [hbc, ite_true]
      by_cases h0 : κ₀ b = 0
      · rw [h0]; intro E _; simp
      · rw [← I.G.map_secLeaf I7 h₀ hbc]
        exact RectS.map (I.G.measurable_Φ b) hr
          (rectS_of_leafRead hL (hr.comp (I.G.measurable_Φ b)) (hb hbc h0))
    · simp only [hbc, ite_false]
      intro E _; simp

/-- **Lemma 7.4 for the plaques along the stage planes, on the counting lift of a label**, without
the finiteness of the patch -/
theorem rectS_lift_atlas (I7 : Sec7Inputs I.G)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (D : AtlasData I.G lab Wst p) (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η]
    (hlabη : ∀ᵐ x ∂η, lab x = η) (hsec : I.SecAt (Wst η) η)
    (hdim : ∀ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), SigmaFinite β →
      IsFiberDisintegration (I.G.lift η) I.G.comp β κ' →
      ∀ᵐ b ∂β, b ∈ I.G.completeC → κ' b ≠ 0 → Module.finrank ℝ (Wst η b) = p) :
    RectS (liftC I.G η) D.rd := by
  refine rectS_lift I7 η D.hL.ne' D.measurable_rd fun β κ' hβ hdis => ?_
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hlabη)
  have hlN : I.G.lift η (I.G.pr ⁻¹' N) = 0 := lift_pr_null I.G η hNm hN0
  have hprN : MeasurableSet (I.G.pr ⁻¹' N) := I.G.pr_cont.measurable hNm
  have hleafN : ∀ᵐ b ∂β, κ' b (I.G.pr ⁻¹' N) = 0 := by
    rw [hdis.measure_eq _ hprN] at hlN
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf _ hprN)).1 hlN
  filter_upwards [hsec β κ' hβ hdis, hleafN, hdim β κ' hβ hdis,
    Cover.ae_isLocallyFiniteMeasure_leaf I7 η hdis] with b h1 h2 h3 h4 hb h0
  have h4' : IsLocallyFiniteMeasure (I.G.secLeaf κ' b) := by
    have := h4
    exact Cover.secLeaf_isLocallyFiniteMeasure I7 hb
  have hspan := D.F.span η b (h3 hb h0)
  have hinv : ∀ t' : Fin p → ℝ, (I.G.secLeaf κ' b).map (· + sh (D.F.fr η b) D.L t') =
      I.G.secLeaf κ' b := by
    intro t'
    refine (h1 hb).map_add_eq ?_
    rw [← hspan]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => ?_)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hae : ∀ᵐ w ∂(I.G.secLeaf κ' b), lab (I.G.pr (I.G.Φ b w)) = η := by
    have h5 : I.G.secLeaf κ' b (I.G.Φ b ⁻¹' (I.G.pr ⁻¹' N)) = 0 := by
      rw [← Measure.map_apply (I.G.measurable_Φ b) hprN, I.G.map_secLeaf I7 hdis hb]; exact h2
    rw [ae_iff]
    exact measure_mono_null (fun w hw => hNsub hw) h5
  refine ⟨Unit, inferInstance, Measure.dirac (), fun _ => I.G.secLeaf κ' b,
    fun _ _ => measurable_const, fun E _ => by simp, Eventually.of_forall fun _ _ =>
    ⟨inferInstance, D.F.fr η b, datum D η b, D.F.orth η b, measurable_datum D η b, hinv, ?_⟩⟩
  filter_upwards [hae] with w hw
  exact rd_Φ D hb hw

end Sat10Inc
end RationalBilliards
