/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.ExpansionOnPatch
import RationalBilliards.Sec07_Leaves.GenericCompactGraph

/-!
# The label of the corrected partner

Paper, tex 4807–4812: "For the second marginal apply the fixed-matrix inverse volume rule of
Lemma 8.5 …, and the label kernel preserves the outer measure.  Thus both terminal labels are
genuine in joint limits."

`ae_partner_pair`: Lemma 8.5 on one patch for the **pair** (corrected earlier point, drawn label):
a property of the pair (earlier point of `ω`, plaque label of `ω` read in the patch) that holds at
almost every `ω` in the outer sections of the patch holds at (corrected partner, drawn label) for
almost every hit of the experiment with a retained source.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace RationalBilliards
namespace Sat11Rel

open DiscreteBuilder22 PatchCharts DiscreteLoss

/-- a null property of a restricted source is a null property where the source is in the set -/
theorem ae_compProd_restrict {Z Pt : Type*} [MeasurableSpace Z] [MeasurableSpace Pt] {ρ : Measure Z}
    [SFinite ρ] {H R : Set Z} (hR : MeasurableSet R) (κ : Kernel Z Pt)
    [IsSFiniteKernel κ] {p : Z × Pt → Prop} (h : ∀ᵐ q ∂((ρ.restrict (H ∩ R)) ⊗ₘ κ), p q) :
    ∀ᵐ q ∂((ρ.restrict H) ⊗ₘ κ), q.1 ∈ R → p q := by
  obtain ⟨N, hsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h2 : ((ρ.restrict H) ⊗ₘ κ) (N ∩ Prod.fst ⁻¹' R) = 0 := by
    have hm : MeasurableSet (N ∩ Prod.fst ⁻¹' R) := hNm.inter (measurable_fst hR)
    have hf : Measurable fun z => κ z (Prod.mk z ⁻¹' N) := Kernel.measurable_kernel_prodMk_left hNm
    rw [Measure.compProd_apply hNm] at hN0
    rw [Measure.compProd_apply hm]
    rw [inter_comm, ← Measure.restrict_restrict hR, ← lintegral_indicator hR] at hN0
    refine le_antisymm ((lintegral_mono fun z => ?_).trans_eq hN0) bot_le
    by_cases hz : z ∈ R
    · rw [indicator_of_mem hz]; exact measure_mono (preimage_mono inter_subset_left)
    · rw [indicator_of_notMem hz]
      have : Prod.mk z ⁻¹' (N ∩ Prod.fst ⁻¹' R) = ∅ := by
        ext y; simp [hz]
      rw [this, measure_empty]
  rw [ae_iff]
  refine measure_mono_null (fun q hq => ?_) h2
  simp only [mem_ofPred_eq, Classical.not_imp] at hq
  exact ⟨hsub hq.2, hq.1⟩

variable {X 𝒜 Xs Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace Pt]
  [MeasurableSpace Y]

open Classical in
/-- the branch data of a patch with target the pair (earlier point, plaque label) -/
noncomputable def pairBranch {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}
    {ι : ℕ → X → 𝒜 × Xs} {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X}
    {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt} {Φ : ℕ → ℕ → X × Pt → Y} {τ : ℕ → X → Y}
    {Rs : ℕ → Set X} {qd : ℕ → X → ℝ} {Cq : ℝ} {j₀ : ℕ}
    (B : PatchBranch ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀) :
    PatchBranch ρ W Bst ι Hc θ κ (Y := (Y × Pt) ⊕ Unit) (fun N j q => Sum.inl (Φ N j q, q.2))
      (fun j ω => if ι j ω ∈ B.Outer j then Sum.inl (τ j ω, B.gl (ι j ω).1) else Sum.inr ())
      Rs qd Cq j₀ :=
  { B with
    Γ := fun j p => Sum.inl (B.Γ j p, B.gl p.1)
    hΓ := fun j => measurable_inl.comp ((B.hΓ j).prodMk (B.hgl.comp measurable_fst))
    hΓι := fun j ω hω => by
      have h : ι j ω ∈ B.Outer j := hω
      simp only [h, ↓reduceIte, B.hΓι j ω hω]
    hΦ := fun N j ω hω a' => by simp only [B.hΦ N j ω hω a'] }

/-- **Lemma 8.5 for the pair (corrected partner, drawn label)**, see the module docstring -/
theorem ae_partner_pair {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}
    {ι : ℕ → X → 𝒜 × Xs} {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X}
    {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt} [∀ N j, IsMarkovKernel (κ N j)] {Φ : ℕ → ℕ → X × Pt → Y}
    {τ : ℕ → X → Y} {Rs : ℕ → Set X} {qd : ℕ → X → ℝ} {Cq : ℝ} {j₀ : ℕ}
    (B : PatchBranch ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀)
    (hι : ∀ j, Measurable (ι j)) (hHc : ∀ j, MeasurableSet (Hc j))
    (hθm : ∀ j, Measurable (θ j)) (hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω)
    (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j))
    (hqd : ∀ j ω, ω ∈ Rs j → qd j ω ≤ Cq) (hτ : ∀ j, Measurable (τ j))
    (hΦm : ∀ N j, Measurable (Φ N j)) {N j : ℕ} (hj : j₀ ≤ j)
    (hv : Measurable (patchV W Bst ι Hc N j)) {T : Set (Y × Pt)} (hT : MeasurableSet T)
    (h1 : ∀ᵐ ω ∂ρ, ι j ω ∈ B.Outer j → (τ j ω, B.gl (ι j ω).1) ∈ T) :
    ∀ᵐ q ∂((ρ.restrict (patchHs ι Hc j)) ⊗ₘ (κ N j).comap (patchV W Bst ι Hc N j) hv),
      q.1 ∈ Rs j → (Φ N j q, q.2) ∈ T := by
  classical
  have hHm : MeasurableSet (patchHs ι Hc j) := hι j (hHc j)
  have hHR := hHm.inter (hRs j)
  refine ae_compProd_restrict (hRs j) _ ?_
  set u : X → ℝ := (patchHs ι Hc j ∩ Rs j).indicator 1 with hu
  have hum : Measurable u := measurable_one.indicator hHR
  have hm1 : ∀ N j, Measurable fun q : X × Pt => (Sum.inl (Φ N j q, q.2) : (Y × Pt) ⊕ Unit) :=
    fun N j => measurable_inl.comp ((hΦm N j).prodMk measurable_snd)
  have hm2 : ∀ j, Measurable fun ω => if ι j ω ∈ B.Outer j then
      (Sum.inl (τ j ω, B.gl (ι j ω).1) : (Y × Pt) ⊕ Unit) else Sum.inr () := fun j =>
    Measurable.ite (hι j (B.hO j)) (measurable_inl.comp
      ((hτ j).prodMk (B.hgl.comp (measurable_fst.comp (hι j))))) measurable_const
  have key := (pairBranch B).hdom hι hHc hθm hθ hW hRs hqd
    hm2 hm1 hj hum
    (fun ω => by
      by_cases h : ω ∈ patchHs ι Hc j ∩ Rs j
      · rw [hu, indicator_of_mem h]; simp
      · rw [hu, indicator_of_notMem h]; simp) (fun ω => le_rfl) hv
  have hexp : experiment ρ u (patchV W Bst ι Hc N j) hv (κ N j) =
      (ρ.restrict (patchHs ι Hc j ∩ Rs j)) ⊗ₘ (κ N j).comap (patchV W Bst ι Hc N j) hv := by
    have h2 : (fun ω => ENNReal.ofReal (u ω)) = (patchHs ι Hc j ∩ Rs j).indicator 1 := by
      funext ω
      by_cases h : ω ∈ patchHs ι Hc j ∩ Rs j
      · rw [hu, indicator_of_mem h, indicator_of_mem h]; simp
      · rw [hu, indicator_of_notMem h, indicator_of_notMem h]; simp
    rw [experiment, h2, withDensity_indicator_one hHR]
  rw [hexp] at key
  set F : Set ((Y × Pt) ⊕ Unit) := Sum.inl '' Tᶜ with hF
  have hFm : MeasurableSet F := measurableSet_inl_image.2 hT.compl
  have h3 := key F
  rw [Measure.map_apply (hm1 N j) hFm, smul_apply, Measure.map_apply (hm2 j) hFm] at h3
  have h4 : ρ ((fun ω => if ι j ω ∈ B.Outer j then
      (Sum.inl (τ j ω, B.gl (ι j ω).1) : (Y × Pt) ⊕ Unit) else Sum.inr ()) ⁻¹' F) = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h1)
    simp only [mem_preimage, hF] at hω
    simp only [mem_ofPred_eq, Classical.not_imp]
    by_cases h : ι j ω ∈ B.Outer j
    · simp only [h, ↓reduceIte] at hω
      obtain ⟨q, hq, he⟩ := hω
      exact ⟨h, by rw [← Sum.inl_injective he]; exact hq⟩
    · simp only [h, ↓reduceIte] at hω
      obtain ⟨q, -, he⟩ := hω
      exact absurd he (by simp)
  rw [h4, smul_zero] at h3
  refine ae_iff.2 (measure_mono_null (fun q hq => ?_) (le_antisymm h3 bot_le))
  exact ⟨_, hq, rfl⟩

/-- equality of two measurable families of laws is a measurable condition -/
theorem measurableSet_eq_laws {T Y : Type*} [MeasurableSpace T] [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {f f' : T → ProbabilityMeasure Y} (hf : Measurable f)
    (hf' : Measurable f') : MeasurableSet {t | f t = f' t} := by
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  obtain ⟨ι, _, Ψ, -, hm, hi⟩ := Sat10Rel.exists_sep_map Y
  have h : {t | f t = f' t} = {t | Ψ (f t) = Ψ (f' t)} := by
    ext t; exact ⟨fun h => congrArg Ψ h, fun h => hi h⟩
  rw [h]
  exact measurableSet_eq_fun (hm.comp hf) (hm.comp hf')

end Sat11Rel
end RationalBilliards
