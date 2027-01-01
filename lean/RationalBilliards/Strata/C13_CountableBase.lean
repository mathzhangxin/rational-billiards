/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C12_ChartChanges
import RationalBilliards.Strata.C00_ContinuousMaps

/-!
# Construction of a stratum, 13: the space has a countable base

The translation structures on `S₀`, with the uniform convergence of their forms in finitely many
smooth charts, embed in a product of spaces of continuous maps on closed discs.  So they have a
countable base, and the space `Sp` of `Strata/C07_Space.lean` is an open continuous image.

* `conv_pul_of_cover`, `conv_pul`: convergence in finitely many charts gives `Conv`, also for the
  pull-backs by a `C¹` map;
* `family_of_conv`: a first countable space of structures in which convergence implies `Conv` is a
  continuous family;
* **`secondCountable`**, `locallyCompact`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- the form of a pulled-back structure in charts -/
lemma cvL_pul {f : S₀ → S₀} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) {a b : TranslationStructure S₀ p₀ κ}
    (h : cv b = pul f (cv a)) {c c' : OpenPartialHomeomorph S₀ ℂ}
    (hc : c ∈ atlas ℂ S₀) (hc' : c' ∈ atlas ℂ S₀) {z : ℂ} (hz : z ∈ c'.target)
    (hy : f (c'.symm z) ∈ c.source) (v : ℂ) :
    cvL b c' z v = cvL a c (c (f (c'.symm z))) (fderiv ℝ (fun w => c (f (c'.symm w))) z v) := by
  have h1 := HD.of_contMDiffAt (contMDiffAt_cs hc' hz)
  have h2 := HD.of_contMDiffAt (hf (c'.symm z))
  have h2' := HD.of_contMDiffAt (contMDiffAt_c hc hy)
  have h3 : fderiv ℝ (fun w => c (f (c'.symm w))) z =
      (dm c (f (c'.symm z))).comp ((dm f (c'.symm z)).comp (dm c'.symm z)) :=
    (hd_iff.1 (HD.comp (f := fun w => f (c'.symm w)) h2' (h2.comp h1))).fderiv
  rw [← ch_cv, ← ch_cv, h3, h]
  change cv a (f (c'.symm z)) (dm f (c'.symm z) (dm c'.symm z v)) =
    cv a (c.symm (c (f (c'.symm z)))) (dm c.symm (c (f (c'.symm z)))
      (dm c (f (c'.symm z)) (dm f (c'.symm z) (dm c'.symm z v))))
  rw [dm_cs_c hc hy, c.left_inv hy]

/-- **uniform convergence in the charts of a cover gives the convergence of the pulled-back
structures** -/
theorem conv_pul_of_cover {f : S₀ → S₀} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f) {s : Set S₀}
    {r : S₀ → ℝ}
    (hcov : ∀ y : S₀, ∃ x ∈ s, y ∈ (chartAt ℂ x).source ∧
      chartAt ℂ x y ∈ ball (chartAt ℂ x x) (r x))
    {a b : ℕ → TranslationStructure S₀ p₀ κ} {a₀ b₀ : TranslationStructure S₀ p₀ κ}
    (hb : ∀ n, cv (b n) = pul f (cv (a n))) (hb₀ : cv b₀ = pul f (cv a₀))
    (h : ∀ x ∈ s, ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ closedBall (chartAt ℂ x x) (r x), ∀ v,
      ‖cvL (a n) (chartAt ℂ x) z v - cvL a₀ (chartAt ℂ x) z v‖ ≤ ε * ‖v‖) : Conv b b₀ := by
  intro c hc K hKt hK ε hε
  refine hK.induction_on (p := fun t => ∀ᶠ n in atTop, ∀ z ∈ t, ∀ v,
    ‖cvL (b n) c z v - cvL b₀ c z v‖ ≤ ε * ‖v‖) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun n z hz => absurd hz (notMem_empty z)
  · exact fun t t' htt' h => h.mono fun n hn z hz => hn z (htt' hz)
  · intro t t' h h'
    filter_upwards [h, h'] with n a1 a2 z hz
    rcases hz with hz | hz
    exacts [a1 z hz, a2 z hz]
  · intro z₀ hz₀
    obtain ⟨x, hxs, hx1, hx2⟩ := hcov (f (c.symm z₀))
    set c' := chartAt ℂ x with hc'd
    have hc' : c' ∈ atlas ℂ S₀ := chart_mem_atlas ℂ _
    let ψ : ℂ → ℂ := fun w => c' (f (c.symm w))
    have hψ : ContDiffAt ℝ 1 ψ z₀ := contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_c hc' hx1).comp z₀ ((hf _).comp z₀ (contMDiffAt_cs hc (hKt hz₀))))
    set C := ‖fderiv ℝ ψ z₀‖ + 1 with hC
    have hCp : 0 < C := by positivity
    have h1 : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ ψ z‖ < C :=
      (hψ.continuousAt_fderiv one_ne_zero).norm.eventually (gt_mem_nhds (by linarith))
    have h2 : ∀ᶠ z in 𝓝 z₀, f (c.symm z) ∈ c'.source ∩ c' ⁻¹' ball (c' x) (r x) :=
      (hf.continuous.continuousAt.comp (c.continuousAt_symm (hKt hz₀))).eventually
        ((c'.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hx1, hx2⟩)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds
      ((h1.and h2).and (c.open_target.mem_nhds (hKt hz₀))), ?_⟩
    filter_upwards [h x hxs (ε / C) (by positivity)] with n hn z ⟨⟨b1, b2⟩, b3⟩ v
    rw [cvL_pul hf (hb n) hc' hc b3 b2.1, cvL_pul hf hb₀ hc' hc b3 b2.1]
    refine (hn _ (ball_subset_closedBall b2.2) _).trans ?_
    calc ε / C * ‖fderiv ℝ ψ z v‖ ≤ ε / C * (C * ‖v‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact ((fderiv ℝ ψ z).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right b1.le (norm_nonneg _))
      _ = ε * ‖v‖ := by field_simp

lemma pul_id (η : FF S₀) : pul (fun x => x) η = η := by
  funext x
  have h : dm (fun x : S₀ => x) x = ContinuousLinearMap.id ℝ ℂ := (HD.id x).dm_eq
  rw [pul, h]; exact ContinuousLinearMap.comp_id _

/-- the pull-back is continuous -/
theorem conv_pul {f : S₀ → S₀} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f)
    {a b : ℕ → TranslationStructure S₀ p₀ κ} {a₀ b₀ : TranslationStructure S₀ p₀ κ}
    (hb : ∀ n, cv (b n) = pul f (cv (a n))) (hb₀ : cv b₀ = pul f (cv a₀)) (h : Conv a a₀) :
    Conv b b₀ := by
  have h1 : ∀ x : S₀, ∃ r > 0, closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
  choose r hr hrb using h1
  exact conv_pul_of_cover hf (s := univ) (r := r) (fun y => ⟨y, mem_univ y, mem_chart_source ℂ y,
    mem_ball_self (hr y)⟩) hb hb₀ fun x _ ε hε =>
      h _ (chart_mem_atlas ℂ x) _ (hrb x) (isCompact_closedBall _ _) ε hε

/-- a first countable space of structures in which convergence implies the convergence of the forms
is a continuous family -/
theorem family_of_conv {T : Type} [TopologicalSpace T] [FirstCountableTopology T]
    {β : T → TranslationStructure S₀ p₀ κ}
    (h : ∀ (t : ℕ → T) (t₀ : T), Tendsto t atTop (𝓝 t₀) → Conv (fun n => β (t n)) (β t₀)) :
    TranslationStructure.IsContinuousFamily β := by
  intro c hc v
  let G : T × ℂ → ℂ := fun q => cvL (β q.1) c q.2 v
  have hG : ContinuousOn G (univ ×ˢ c.target) := by
    rintro ⟨t₀, z₀⟩ ⟨-, hz₀⟩
    refine ContinuousAt.continuousWithinAt (tendsto_of_seq_tendsto fun q hq => ?_)
    obtain ⟨hq1, hq2⟩ := (Prod.tendsto_iff q (t₀, z₀)).1 hq
    obtain ⟨r, hr, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (c.open_target.mem_nhds hz₀)
    have h1 : Tendsto (fun n => cvL (β t₀) c (q n).2 v) atTop (𝓝 (cvL (β t₀) c z₀ v)) := by
      have h2 : ContinuousAt (cvL (β t₀) c) z₀ :=
        (continuousOn_cvL (β t₀) hc).continuousAt (c.open_target.mem_nhds hz₀)
      exact ((h2.clm_apply continuousAt_const).tendsto).comp hq2
    have h3 : Tendsto (fun n => cvL (β (q n).1) c (q n).2 v - cvL (β t₀) c (q n).2 v) atTop
        (𝓝 0) := by
      refine Metric.tendsto_atTop'.2 fun ε hε => ?_
      have h4 := (h _ _ hq1 c hc _ hb (isCompact_closedBall _ _) (ε / (‖v‖ + 1))
        (by positivity)).and (hq2.eventually (closedBall_mem_nhds z₀ hr))
      obtain ⟨N, hN⟩ := eventually_atTop.1 h4
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_zero_right]
      refine ((hN n hn.le).1 _ (hN n hn.le).2 v).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    have h5 := h3.add h1
    simp only [sub_add_cancel, zero_add] at h5
    exact h5
  refine continuousOn_pi.2 fun i => ?_
  fin_cases i
  · exact (Complex.continuous_re.comp_continuousOn hG).congr fun q _ => rfl
  · exact (Complex.continuous_im.comp_continuousOn hG).congr fun q _ => rfl

variable {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}

/-- **the space has a countable base** -/
theorem secondCountable (C : Coord p₀ γ θ) : SecondCountableTopology (Sp p₀ κ) := by
  classical
  -- a finite cover by discs of charts
  have h1 : ∀ x : S₀, ∃ r > 0, closedBall (chartAt ℂ x x) r ⊆ (chartAt ℂ x).target := fun x =>
    Metric.nhds_basis_closedBall.mem_iff.1 ((chartAt ℂ x).open_target.mem_nhds
      ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))
  choose r hr hb using h1
  obtain ⟨s, hs⟩ := isCompact_univ.elim_nhds_subcover
    (fun x : S₀ => (chartAt ℂ x).source ∩ chartAt ℂ x ⁻¹' ball (chartAt ℂ x x) (r x))
    fun x _ => ((chartAt ℂ x).isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨mem_chart_source ℂ x, mem_ball_self (x := chartAt ℂ x x) (hr x)⟩
  have hcov : ∀ y : S₀, ∃ x ∈ (s : Set S₀), y ∈ (chartAt ℂ x).source ∧
      chartAt ℂ x y ∈ ball (chartAt ℂ x x) (r x) := fun y => by
    obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 (hs.2 (mem_univ y))
    exact ⟨x, hx, h⟩
  -- the embedding
  have hcp : ∀ x : S₀, CompactSpace (closedBall (chartAt ℂ x x) (r x)) := fun x =>
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let Φ : TranslationStructure S₀ p₀ κ →
      ∀ x : s, C(closedBall (chartAt ℂ x.1 x.1) (r x.1), ℂ →L[ℝ] ℂ) := fun a x =>
    ⟨fun z => cvL a (chartAt ℂ x.1) z, continuousOn_iff_continuous_restrict.1
      ((continuousOn_cvL a (chart_mem_atlas ℂ x.1)).mono (hb x.1))⟩
  have hprop : ProperSpace (ℂ →L[ℝ] ℂ) := FiniteDimensional.proper ℝ _
  letI τ : TopologicalSpace (TranslationStructure S₀ p₀ κ) := TopologicalSpace.induced Φ inferInstance
  have hC : ∀ x : s, SecondCountableTopology
      C(closedBall (chartAt ℂ x.1 x.1) (r x.1), ℂ →L[ℝ] ℂ) := fun x => secondCountable_cmap
  have hτ : SecondCountableTopology (TranslationStructure S₀ p₀ κ) :=
    TopologicalSpace.secondCountableTopology_induced _ _ Φ
  have hiff : ∀ (a : ℕ → TranslationStructure S₀ p₀ κ) (a₀ : TranslationStructure S₀ p₀ κ),
      Tendsto a atTop (𝓝 a₀) ↔ Conv a a₀ := by
    intro a a₀
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
    simp only [ContinuousMap.tendsto_iff_tendstoUniformly, Metric.tendstoUniformly_iff]
    constructor
    · intro h
      refine conv_pul_of_cover contMDiff_id hcov (fun n => (pul_id _).symm) (pul_id _).symm
        fun x hx ε hε => ?_
      filter_upwards [h ⟨x, hx⟩ ε hε] with n hn z hz v
      have h2 := hn ⟨z, hz⟩
      rw [dist_comm, dist_eq_norm] at h2
      exact ((cvL (a n) (chartAt ℂ x) z - cvL a₀ (chartAt ℂ x) z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right h2.le (norm_nonneg v))
    · intro h x ε hε
      filter_upwards [h _ (chart_mem_atlas ℂ x.1) _ (hb x.1) (isCompact_closedBall _ _) (ε / 2)
        (by positivity)] with n hn z
      rw [dist_comm, dist_eq_norm]
      refine lt_of_le_of_lt ?_ (half_lt_self hε)
      exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => hn z z.2 v
  have hfam : TranslationStructure.IsContinuousFamily
      (fun a : TranslationStructure S₀ p₀ κ => a) :=
    family_of_conv fun t t₀ h => (hiff t t₀).1 h
  have hcont : Continuous fun a : TranslationStructure S₀ p₀ κ => (mkS a : Sp p₀ κ) :=
    continuous_family hfam
  have hopen : IsOpenMap fun a : TranslationStructure S₀ p₀ κ => (mkS a : Sp p₀ κ) := by
    intro U hU
    refine isOpen_of_seq fun a ⟨a₁, ha₁, he⟩ b hab => ?_
    obtain ⟨ε, B, hB⟩ := exists_linFam C.inj a₁ C.dual.1
    have h0 : ‖(0 : Fin d → ℂ)‖ < ε := by rw [norm_zero]; exact hB.pos
    have he' : (mkS a : Sp p₀ κ) = mkS (B 0) :=
      he.symm.trans (mkS_eq.2 ((Iso₀.of_cv hB.cv_zero.symm).isoL C.inj))
    obtain ⟨g, hg', hgL⟩ := mkS_eq.1 he'
    -- the members of the family near `0` are in `U`
    have hW : ∀ᶠ v in 𝓝 (0 : Fin d → ℂ), ‖v‖ < ε → B v ∈ U := by
      by_contra hcon
      obtain ⟨v, hv, hn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
      push Not at hn
      have h3 := (hiff _ _).2 (hB.conv_zero (fun n => (hn n).1) hv)
      obtain ⟨n, hn'⟩ := (h3.eventually (hU.mem_nhds ha₁)).exists
      exact (hn n).2 hn'
    filter_upwards [C.near_family hB h0 hg' hgL hab hW] with n ⟨v, hv, hvε, h4, _⟩
    exact ⟨B v, hv hvε, h4.symm⟩
  exact (IsOpenQuotientMap.mk mkS_surj hcont hopen).secondCountableTopology

/-- the space is locally compact -/
theorem locallyCompact (C : Coord p₀ γ θ) : LocallyCompactSpace (Sp p₀ κ) := by
  choose e he hx using fun x : Sp p₀ κ => exists_isPC C x
  let _ : ChartedSpace (Fin d → ℂ) (Sp p₀ κ) :=
    { atlas := Set.range e
      chartAt := e
      mem_chart_source := hx
      chart_mem_atlas := fun x => mem_range_self x }
  exact ChartedSpace.locallyCompactSpace (Fin d → ℂ) (Sp p₀ κ)

end Sat19
end RationalBilliards
