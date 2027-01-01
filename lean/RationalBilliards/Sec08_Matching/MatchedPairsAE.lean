/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.PatchOfMessage

/-!
# The pairs of the hit experiment are matched pairs off the exceptional set

Paper, tex 2903–2910, 3233–3260, 3687–3689.

`ae_matched`: at almost every pair of the hit experiment of one patch with a retained source the
partner label lies in the matching bin of the source and the corrected partner avoids the
exceptional null set.  Only the branch cover of Lemma 8.5 at each fixed integer is used
(`Disc38Repair.partner_law_le_of_charts_at` for the sources with one selected integer): a null set
of partners is null for each of the countably many integers, so the comparison of the depths
(Lemma 8.4) is not needed.
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace RationalBilliards
namespace Sat17Com

open StratumDisc StratumSkel StratumDisc2 PatchCharts DiscreteBuilder22 DiscreteBuilder21
  DiscreteLoss StageChartsV2 DiscreteBuilder24

variable {X 𝒜 Xs Pt Y : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace Pt]
  [MeasurableSpace Y] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}
  {ι : ℕ → X → 𝒜 × Xs} {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X}
  {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt} {Φ : ℕ → ℕ → X × Pt → Y} {τ : ℕ → X → Y}
  {Rs : ℕ → Set X} {qd : ℕ → X → ℝ} {Cq : ℝ} {j₀ : ℕ}

set_option maxHeartbeats 800000 in
/-- the sources with the selected integer `m₀` -/
lemma ae_matched_at (B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀)
    (hF : B.HitFibre)
    (hι : ∀ j, Measurable (ι j)) (hHc : ∀ j, MeasurableSet (Hc j))
    (hθm : ∀ j, Measurable (θ j)) (hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω)
    (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j))
    (hv : ∀ N j, Measurable (patchV W Bst ι Hc N j))
    {Ret : Set X} (hRm : MeasurableSet Ret) {N j : ℕ} (hj : j₀ ≤ j)
    (hRR : Ret ⊆ Rs j) {Pr : Set (X × Pt)} (hPr : MeasurableSet Pr)
    (h : ∀ ω ∈ patchHs ι Hc j ∩ Ret, ∀ a' : 𝒜,
      B.ψ N j (mjOf W Bst (patchHs ι Hc) N j ω) a' =
        B.ψ N j (mjOf W Bst (patchHs ι Hc) N j ω) (ι j ω).1 →
      (a', B.Φc N j (ι j ω, a')) ∉ B.Nexc N j →
      Φ N j (ω, B.gl a') = B.Γ j (a', B.Φc N j (ι j ω, a')) → (ω, B.gl a') ∈ Pr) (m₀ : ℤ) :
    ∀ᵐ q ∂(hitE ρ (fun _ _ => patchHs ι Hc j ∩ (Ret ∩ {ω | mjOf W Bst (patchHs ι Hc) N j ω = m₀}))
      (patchV W Bst ι Hc) hv κ N j), q ∈ Pr := by
  have hmm : MeasurableSet {ω | mjOf W Bst (patchHs ι Hc) N j ω = m₀} :=
    measurable_mjOf hW Bst (fun i => hι i (hHc i)) N j (measurableSet_singleton m₀)
  set RetM := Ret ∩ {ω | mjOf W Bst (patchHs ι Hc) N j ω = m₀} with hRetM
  set RsM := Rs j ∩ {ω | mjOf W Bst (patchHs ι Hc) N j ω = m₀} with hRsM
  have hRMm : MeasurableSet RetM := hRm.inter hmm
  have hRsMm : MeasurableSet RsM := (hRs j).inter hmm
  classical
  set O := B.Outer j with hOdef
  set L := (outerLaw ρ (ι j) O).fst with hLdef
  set ℓ := (outerLaw ρ (ι j) O).condKernel with hℓdef
  set K := expKernel L (B.ψ N j) (B.hψ N j) with hKdef
  set G := patchHs ι Hc j ∩ RetM with hG
  have hGm : MeasurableSet G := (hι j (hHc j)).inter hRMm
  set u : X → ℝ := G.indicator fun _ => 1 with hu'
  have hu : Measurable u := measurable_const.indicator hGm
  have hu01 : ∀ ω, u ω ∈ Icc (0 : ℝ) 1 := fun ω => by
    by_cases h : ω ∈ G
    · simp [hu', h]
    · simp [hu', h]
  have hOm : MeasurableSet (ι j ⁻¹' O) := hι j (B.hO j)
  have hHR : MeasurableSet (Hc j ∩ θ j ⁻¹' RsM) := (hHc j).inter (hθm j hRsMm)
  have hu0 : ∀ ω, ω ∉ ι j ⁻¹' (Hc j ∩ θ j ⁻¹' RsM) → u ω = 0 := by
    intro ω hω
    refine indicator_of_notMem (fun h : ω ∈ G => hω ⟨h.1, ?_⟩) _
    show θ j (ι j ω) ∈ RsM
    rw [hθ j ω h.1]; exact ⟨hRR h.2.1, h.2.2⟩
  have hu0O : ∀ ω, ω ∉ ι j ⁻¹' O → u ω = 0 := fun ω hω => hu0 ω fun h => hω (B.hHO j h.1)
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
      ∀ x, (p.1, x) ∈ Hc j ∩ θ j ⁻¹' RsM →
        mjOf W Bst (patchHs ι Hc) N j (θ j (p.1, x)) = m →
        ∃ T, x ∈ Dom T ∧ B.Φc N j ((p.1, x), p.2) = Φb T x := by
    intro m
    filter_upwards [B.hbranch N j m hj] with p ⟨Dom, Φb, Im, h1, h2, h3, h4, h5⟩
    exact ⟨Dom, Φb, Im, h1, h2, h3, h4, fun x hx hm => h5 x hx.1 hx.2.1 hm⟩
  have hmjm : Measurable (mjOf W Bst (patchHs ι Hc) N j) :=
    measurable_mjOf hW Bst (fun i => hι i (hHc i)) N j
  have key := Disc38Repair.partner_law_le_of_charts_at (ρ.restrict (ι j ⁻¹' O)) hu hu01 (hι j)
    (hθm j) hHR (B.hO j) (fun y hy => B.hHO j hy.1) (fun ω hω => hθ j ω hω.1) hu0 L ℓ hdis
    (fun ω => ((mjOf W Bst (patchHs ι Hc) N j ω : ℤ) : ℝ)) hmjm
    (fun ω => ⟨by simp, by simp⟩) (B.ψ N j) (B.hψ N j) (B.Φc N j)
    (B.hΦc N j) B.C₁ hbr (fun _ => -((m₀ : ℤ) : ℝ)) measurable_const (B.Nexc N j) hN0
    2 (fun p hp _ _ => by
      have : mjOf W Bst (patchHs ι Hc) N j (θ j p.1) = m₀ := hp.2.2
      rw [this]; simp)
  change (experiment (ρ.restrict (ι j ⁻¹' O)) u (patchV W Bst ι Hc N j) (hv N j) K).map
      (fun q => (q.2, B.Φc N j (ι j q.1, q.2))) ≤
    _ • (ρ.restrict (ι j ⁻¹' O)).map (ι j) at key
  rw [experiment_restrict ρ hOm hu0O] at key
  have hFm : Measurable fun q : X × 𝒜 => (q.2, B.Φc N j (ι j q.1, q.2)) :=
    measurable_snd.prodMk ((B.hΦc N j).comp (((hι j).comp measurable_fst).prodMk measurable_snd))
  have hgl2 : Measurable fun q : X × 𝒜 => (q.1, B.gl q.2) :=
    measurable_fst.prodMk (B.hgl.comp measurable_snd)
  -- the exceptional set is null for the partner
  have hNx : ∀ᵐ q ∂(experiment ρ u (patchV W Bst ι Hc N j) (hv N j) K),
      (q.2, B.Φc N j (ι j q.1, q.2)) ∉ B.Nexc N j := by
    have h1 : ∀ᵐ y ∂((experiment ρ u (patchV W Bst ι Hc N j) (hv N j) K).map
        (fun q => (q.2, B.Φc N j (ι j q.1, q.2)))), y ∉ B.Nexc N j := by
      refine measure_eq_zero_iff_ae_notMem.1 (le_antisymm ((Measure.le_iff'.1 key _).trans ?_)
        zero_le)
      have h2 : (ρ.restrict (ι j ⁻¹' O)).map (ι j) (B.Nexc N j) = 0 := by
        rw [hρ']; exact B.hNexc N j
      rw [smul_apply, h2, smul_zero]
    exact ae_of_ae_map hFm.aemeasurable h1
  have hEx : experiment ρ u (patchV W Bst ι Hc N j) (hv N j) K =
      (ρ.restrict G) ⊗ₘ K.comap (patchV W Bst ι Hc N j) (hv N j) := by
    unfold experiment
    congr 1
    have : (fun ω => ENNReal.ofReal (u ω)) = G.indicator 1 := by
      funext ω
      by_cases hω : ω ∈ G
      · simp [hu', hω]
      · simp [hu', hω]
    rw [this, withDensity_indicator_one hGm]
  have hfib : ∀ᵐ q ∂(experiment ρ u (patchV W Bst ι Hc N j) (hv N j) K), q.1 ∈ G ∧
      B.ψ N j (mjOf W Bst (patchHs ι Hc) N j q.1) q.2 =
        B.ψ N j (mjOf W Bst (patchHs ι Hc) N j q.1) (ι j q.1).1 := by
    have hmj := measurable_mjOf hW Bst (fun i => hι i (hHc i)) N j
    have hjm : Measurable fun w : ℤ × 𝒜 => B.ψ N j w.1 w.2 :=
      measurable_from_prod_countable_right fun m => B.hψ N j m
    have m1 : Measurable fun q : X × 𝒜 => B.ψ N j (mjOf W Bst (patchHs ι Hc) N j q.1) q.2 :=
      hjm.comp ((hmj.comp measurable_fst).prodMk measurable_snd)
    have m2 : Measurable fun q : X × 𝒜 =>
        B.ψ N j (mjOf W Bst (patchHs ι Hc) N j q.1) (ι j q.1).1 :=
      hjm.comp ((hmj.comp measurable_fst).prodMk
        (measurable_fst.comp ((hι j).comp measurable_fst)))
    have m3 : MeasurableSet {q : X × 𝒜 | q.1 ∈ G ∧
        B.ψ N j (mjOf W Bst (patchHs ι Hc) N j q.1) q.2 =
          B.ψ N j (mjOf W Bst (patchHs ι Hc) N j q.1) (ι j q.1).1} :=
      (measurable_fst hGm).inter ((m1.prodMk m2) measurableSet_diagonal)
    rw [hEx]
    refine Measure.ae_compProd_of_ae_ae m3 ?_
    filter_upwards [ae_restrict_mem hGm] with ω hω
    rw [Kernel.comap_apply]
    exact (hF N j ω hω.1).mono fun a ha => ⟨hω, ha⟩
  have hcomp : hitE ρ (fun _ _ => G) (patchV W Bst ι Hc) hv κ N j =
      (experiment ρ u (patchV W Bst ι Hc N j) (hv N j) K).map fun q => (q.1, B.gl q.2) := by
    rw [← experiment_kernel_map ρ hu _ (hv N j) K B.hgl, hitE, experiment, ← B.hκ N j]
    congr 1
    have : (fun ω => ENNReal.ofReal (u ω)) = G.indicator 1 := by
      funext ω
      by_cases hω : ω ∈ G
      · simp [hu', hω]
      · simp [hu', hω]
    rw [this, withDensity_indicator_one hGm]
  rw [hcomp]
  refine (ae_map_iff (p := fun q => q ∈ Pr) hgl2.aemeasurable hPr).2 ?_
  filter_upwards [hNx, hfib] with q h1 h2
  have h3 : q.1 ∈ ι j ⁻¹' Hc j := h2.1.1
  have h4 := hθ j q.1 h3
  exact h q.1 ⟨h2.1.1, h2.1.2.1⟩ q.2 h2.2 h1 (B.hΦ N j q.1 h3 q.2)

/-- **almost every pair with a retained source is a matched pair off the exceptional set** -/
theorem ae_matched (B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀)
    (hF : B.HitFibre)
    (hι : ∀ j, Measurable (ι j)) (hHc : ∀ j, MeasurableSet (Hc j))
    (hθm : ∀ j, Measurable (θ j)) (hθ : ∀ j, ∀ ω ∈ ι j ⁻¹' Hc j, θ j (ι j ω) = ω)
    (hW : ∀ i, Measurable (W i)) (hRs : ∀ j, MeasurableSet (Rs j))
    (hv : ∀ N j, Measurable (patchV W Bst ι Hc N j)) [∀ N j, IsMarkovKernel (κ N j)]
    {H : ℕ → ℕ → Set X}
    {Ret : Set X} (hRm : MeasurableSet Ret) {N j : ℕ} (hj : j₀ ≤ j)
    (hRR : Ret ⊆ Rs j) (hH : H N j = patchHs ι Hc j ∩ Ret) {Pr : Set (X × Pt)}
    (hPr : MeasurableSet Pr)
    (h : ∀ ω ∈ patchHs ι Hc j ∩ Ret, ∀ a' : 𝒜,
      B.ψ N j (mjOf W Bst (patchHs ι Hc) N j ω) a' =
        B.ψ N j (mjOf W Bst (patchHs ι Hc) N j ω) (ι j ω).1 →
      (a', B.Φc N j (ι j ω, a')) ∉ B.Nexc N j →
      Φ N j (ω, B.gl a') = B.Γ j (a', B.Φc N j (ι j ω, a')) → (ω, B.gl a') ∈ Pr) :
    ∀ᵐ q ∂(hitE ρ H (patchV W Bst ι Hc) hv κ N j), q ∈ Pr := by
  have h1 := fun m₀ => ae_matched_at B hF hι hHc hθm hθ hW hRs hv hRm hj hRR hPr h m₀
  have h2 : ∀ m₀ : ℤ, ∀ᵐ ω ∂(ρ.restrict (patchHs ι Hc j ∩ (Ret ∩
      {ω | mjOf W Bst (patchHs ι Hc) N j ω = m₀}))),
      ∀ᵐ a ∂((κ N j).comap (patchV W Bst ι Hc N j) (hv N j) ω), (ω, a) ∈ Pr := fun m₀ =>
    Measure.ae_ae_of_ae_compProd (h1 m₀)
  have e : H N j = ⋃ m₀ : ℤ, patchHs ι Hc j ∩ (Ret ∩
      {ω | mjOf W Bst (patchHs ι Hc) N j ω = m₀}) := by
    rw [hH]; ext ω; simp
  unfold hitE
  refine Measure.ae_compProd_of_ae_ae hPr ?_
  rw [e]
  exact (ae_restrict_iUnion_iff _ _).2 h2

end Sat17Com
end RationalBilliards
