/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.PatchCharts

/-!
# The failure mass of the forecasts on the retained pairs

Sections 10 and 11: "Before restrictions, the cube coordinate is uniform given the two labels" (tex
4291). The failing pairs with a retained row are bounded by the forecasts
(`flat_fail_retained_le`), and the pairs whose corrected partner is not retained are charged to the
retention through Lemma 8.5 (tex 3353–3364). The averaged loss of the patches together is below the
budget along a subsequence (`PatchFlatLossR.frequently_meanLossN_lt`).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal

namespace RationalBilliards
namespace MixedFlatRet

variable {X 𝓛 Pt : Type*} [MeasurableSpace X] [MeasurableSpace 𝓛] [MeasurableSpace Pt]

/-- **The failing pairs with a retained row** (Lemma 10.2, Lemma 11.6: integration over the
labels; hypotheses: `hflat` (D + G) "Given the label at a hit, `z` is uniform on `I`", `hs` the
per-label volume bound of the retained rows at a failing pair of labels). In the hit experiment
`μ ⊗ₘ κ ∘ lab`, the pairs (source, partner label) whose labels fail a test **and** whose row is
retained have mass at most `s * μ univ`. -/
theorem flat_fail_retained_le {q : ℕ} (μ : Measure X) [IsFiniteMeasure μ] (lab : X → 𝓛)
    (hlab : Measurable lab) (cube : X → Fin q → ℝ) (hcube : Measurable cube) (κ : Kernel 𝓛 Pt)
    [IsMarkovKernel κ]
    (hflat : μ.map (fun ω => (lab ω, cube ω)) =
      (μ.map lab).prod (volume.restrict (Icc (0 : Fin q → ℝ) 1)))
    (Fail : Set (𝓛 × Pt)) (hF : MeasurableSet Fail)
    (Rt : Set ((𝓛 × Pt) × (Fin q → ℝ))) (hRt : MeasurableSet Rt) {s : ℝ≥0∞}
    (hs : ∀ l ∈ Fail, volume {t | (l, t) ∈ Rt} ≤ s) :
    (μ ⊗ₘ κ.comap lab hlab)
      {p | (lab p.1, p.2) ∈ Fail ∧ ((lab p.1, p.2), cube p.1) ∈ Rt} ≤ s * μ univ := by
  set U : Measure (Fin q → ℝ) := volume.restrict (Icc (0 : Fin q → ℝ) 1) with hU
  have hG : Measurable fun p : X × Pt => (lab p.1, p.2) :=
    (hlab.comp measurable_fst).prodMk measurable_snd
  -- `f (l, t) = κ l {a | (l, a) ∈ Fail ∧ ((l, a), t) ∈ Rt}`
  set S' : Set ((𝓛 × (Fin q → ℝ)) × Pt) :=
    {z | (z.1.1, z.2) ∈ Fail ∧ ((z.1.1, z.2), z.1.2) ∈ Rt} with hS'
  have hS'm : MeasurableSet S' :=
    (hF.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (hRt.preimage (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
        (measurable_snd.comp measurable_fst)))
  set f : 𝓛 × (Fin q → ℝ) → ℝ≥0∞ :=
    fun z => κ z.1 {a | (z.1, a) ∈ Fail ∧ ((z.1, a), z.2) ∈ Rt} with hf
  have hfm : Measurable f :=
    Kernel.measurable_kernel_prodMk_left (κ := κ.comap Prod.fst measurable_fst) hS'm
  set g : 𝓛 → ℝ≥0∞ := fun l => ∫⁻ t, f (l, t) ∂U with hg
  have hgm : Measurable g := hfm.lintegral_prod_right'
  -- Tonelli at a fixed source label, and the per-label volume bound
  have hgle : ∀ l, g l ≤ s := by
    intro l
    have hSl : MeasurableSet
        {z : Pt × (Fin q → ℝ) | (l, z.1) ∈ Fail ∧ ((l, z.1), z.2) ∈ Rt} :=
      (hF.preimage (measurable_const.prodMk measurable_fst)).inter
        (hRt.preimage ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    have h1 : g l = ∫⁻ a, U {t | (l, a) ∈ Fail ∧ ((l, a), t) ∈ Rt} ∂(κ l) :=
      calc g l = ∫⁻ t, κ l ((fun x => (x, t)) ⁻¹'
            {z : Pt × (Fin q → ℝ) | (l, z.1) ∈ Fail ∧ ((l, z.1), z.2) ∈ Rt}) ∂U := rfl
        _ = ((κ l).prod U) {z : Pt × (Fin q → ℝ) | (l, z.1) ∈ Fail ∧ ((l, z.1), z.2) ∈ Rt} :=
          (Measure.prod_apply_symm hSl).symm
        _ = ∫⁻ a, U {t | (l, a) ∈ Fail ∧ ((l, a), t) ∈ Rt} ∂(κ l) := Measure.prod_apply hSl
    have h2 : ∀ a, U {t | (l, a) ∈ Fail ∧ ((l, a), t) ∈ Rt} ≤ s := by
      intro a
      by_cases ha : (l, a) ∈ Fail
      · refine (Measure.restrict_le_self _).trans ((measure_mono fun t ht => ?_).trans (hs _ ha))
        exact ht.2
      · have he : {t : Fin q → ℝ | (l, a) ∈ Fail ∧ ((l, a), t) ∈ Rt} = ∅ :=
          eq_empty_of_forall_notMem fun t ht => ha ht.1
        rw [he, measure_empty]
        exact zero_le
    calc g l = ∫⁻ a, U {t | (l, a) ∈ Fail ∧ ((l, a), t) ∈ Rt} ∂(κ l) := h1
      _ ≤ ∫⁻ _, s ∂(κ l) := lintegral_mono h2
      _ = s := by rw [lintegral_const, measure_univ, mul_one]
  -- the cube coordinate is uniform given the source label
  have hm : MeasurableSet
      {p : X × Pt | (lab p.1, p.2) ∈ Fail ∧ ((lab p.1, p.2), cube p.1) ∈ Rt} :=
    (hF.preimage hG).inter (hRt.preimage (hG.prodMk (hcube.comp measurable_fst)))
  have hlc : Measurable fun ω => (lab ω, cube ω) := hlab.prodMk hcube
  calc (μ ⊗ₘ κ.comap lab hlab)
        {p | (lab p.1, p.2) ∈ Fail ∧ ((lab p.1, p.2), cube p.1) ∈ Rt}
      = ∫⁻ ω, f (lab ω, cube ω) ∂μ := by
        rw [Measure.compProd_apply hm]
        rfl
    _ = ∫⁻ ω, g (lab ω) ∂μ := by
        rw [← lintegral_map hfm hlc, hflat, lintegral_prod _ hfm.aemeasurable,
          lintegral_map hgm hlab]
    _ ≤ ∫⁻ _, s ∂μ := lintegral_mono fun ω => hgle (lab ω)
    _ = s * μ univ := lintegral_const s

/-- **The failure mass of the forecasts inside a set of pairs, with the non-retained rows counted
only inside that set** (the form needed to charge the pairs whose corrected partner is outside
the retained set to the retention, Lemma 8.5, and not to the forecast; `A` is the set of pairs
whose corrected partner is retained).  Same hypotheses as `flat_fail_retained_le`. -/
theorem flat_fail_inter_le {q : ℕ} (μ : Measure X) [IsFiniteMeasure μ] (lab : X → 𝓛)
    (hlab : Measurable lab) (cube : X → Fin q → ℝ) (hcube : Measurable cube) (κ : Kernel 𝓛 Pt)
    [IsMarkovKernel κ]
    (hflat : μ.map (fun ω => (lab ω, cube ω)) =
      (μ.map lab).prod (volume.restrict (Icc (0 : Fin q → ℝ) 1)))
    (Fail : Set (𝓛 × Pt)) (hF : MeasurableSet Fail)
    (Rt : Set ((𝓛 × Pt) × (Fin q → ℝ))) (hRt : MeasurableSet Rt) {s : ℝ≥0∞}
    (hs : ∀ l ∈ Fail, volume {t | (l, t) ∈ Rt} ≤ s) (A : Set (X × Pt)) :
    (μ ⊗ₘ κ.comap lab hlab) (((fun p => (lab p.1, p.2)) ⁻¹' Fail) ∩ A) ≤
      (μ ⊗ₘ κ.comap lab hlab) ({p | ((lab p.1, p.2), cube p.1) ∉ Rt} ∩ A) + s * μ univ := by
  have hsub : ((fun p : X × Pt => (lab p.1, p.2)) ⁻¹' Fail) ∩ A ⊆
      ({p | ((lab p.1, p.2), cube p.1) ∉ Rt} ∩ A) ∪
        {p | (lab p.1, p.2) ∈ Fail ∧ ((lab p.1, p.2), cube p.1) ∈ Rt} := by
    rintro p ⟨hp, hA⟩
    by_cases hr : ((lab p.1, p.2), cube p.1) ∈ Rt
    · exact Or.inr ⟨hp, hr⟩
    · exact Or.inl ⟨hr, hA⟩
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add le_rfl
    (flat_fail_retained_le μ lab hlab cube hcube κ hflat Fail hF Rt hRt hs)))

end MixedFlatRet

namespace PatchCharts

open DiscreteLoss

section FlatR

variable {X : Type*} [MeasurableSpace X]

/-- **The flat experiment of one patch, with the rows that are not retained counted only where the
corrected partner is retained** (all fields except `hret` are the same, with the same
classification and quotes). The changed field:
* `hret`: the averaged mass, in the unrestricted hit experiment of the patch, of the rows that are
  not retained **and whose corrected partner `Φ` is outside `Bad`**. The pairs whose corrected
  partner is in `Bad` are charged to the retention by Lemma 8.5 (`hdom`, `hcpt`; "Their
  simultaneous retention costs arbitrarily little, by inner regularity and Lemma 8.5", tex
  3362–3363), so the forecast is not asked to retain their rows ("The errors can be made smaller
  than any prescribed fixed threshold outside arbitrarily small mass", tex 4342–4344, is a
  statement on the retained bounds, tex 3411–3413). -/
structure PatchFlatVisitR (ρ : Measure X) (j₀ N₀ : ℕ) where
  /-- (D) partner labels -/
  Pt : Type
  [mPt : MeasurableSpace Pt]
  /-- (D) the labels revealed at a visit -/
  𝓛 : Type
  [m𝓛 : MeasurableSpace 𝓛]
  /-- (D) earlier points read in this patch -/
  Y : Type
  [mY : MeasurableSpace Y]
  /-- (D) the hit events of this patch -/
  H : ℕ → ℕ → Set X
  hH : ∀ N j, MeasurableSet (H N j)
  /-- (D) the density of the retained source within the hit event -/
  u : ℕ → ℕ → X → ℝ
  hu : ∀ N j, Measurable (u N j)
  hu01 : ∀ N j ω, u N j ω ∈ Icc (0 : ℝ) 1
  huH : ∀ N j ω, u N j ω ≤ (H N j).indicator 1 ω
  /-- (D) the source label and the partner kernel of the label (outer measure of this patch) -/
  lab : ℕ → ℕ → X → 𝓛
  hlab : ∀ N j, Measurable (lab N j)
  κ : ℕ → ℕ → Kernel 𝓛 Pt
  [κmk : ∀ N j, IsMarkovKernel (κ N j)]
  /-- (D) the success sets -/
  Suc : ℕ → ℕ → Set (X × Pt)
  hSuc : ∀ N j, MeasurableSet (Suc N j)
  /-- (D) the failures of the partner restrictions and of the forecast tests -/
  Fpart : ℕ → ℕ → Set (X × Pt)
  Ffore : ℕ → ℕ → Set (X × Pt)
  hFpart : ∀ N j, MeasurableSet (Fpart N j)
  hFfore : ∀ N j, MeasurableSet (Ffore N j)
  /-- (D + G) at late visits a retained source whose partner fails fails one of them -/
  hfail : ∀ N j, j₀ ≤ j → ∀ ω a, 0 < u N j ω → (ω, a) ∉ Suc N j →
    (ω, a) ∈ Fpart N j ∪ Ffore N j
  /-- (D) earlier points and the retained compact set of this patch -/
  τ : ℕ → X → Y
  hτ : ∀ j, Measurable (τ j)
  Φ : ℕ → ℕ → X × Pt → Y
  hΦ : ∀ N j, Measurable (Φ N j)
  Bad : Set Y
  hBad : MeasurableSet Bad
  hFpart_sub : ∀ N j, Fpart N j ⊆ Φ N j ⁻¹' Bad
  /-- **Lemma 8.5** (terminal domination) for this patch -/
  Cdom : ℝ≥0∞
  hdom : ∀ N j, j₀ ≤ j →
    (experiment ρ (u N j) (lab N j) (hlab N j) (κ N j)).map (Φ N j) ≤ Cdom • ρ.map (τ j)
  /-- (D) the section cube of this patch -/
  q : ℕ
  cube : ℕ → ℕ → X → Fin q → ℝ
  hcube : ∀ N j, Measurable (cube N j)
  /-- (D + G) "Given the label at a hit, `z` is uniform on `I`", on the hits of this patch -/
  hflat : ∀ N j, (ρ.restrict (H N j)).map (fun ω => (lab N j ω, cube N j ω)) =
    ((ρ.restrict (H N j)).map (lab N j)).prod (volume.restrict (Icc (0 : Fin q → ℝ) 1))
  /-- (D) the failing pairs of labels of the graph and row tests -/
  FailG : ℕ → ℕ → Set (𝓛 × Pt)
  FailR : ℕ → ℕ → Set (𝓛 × Pt)
  hFailG : ∀ N j, MeasurableSet (FailG N j)
  hFailR : ∀ N j, MeasurableSet (FailR N j)
  hFfore_sub : ∀ N j, j₀ ≤ j →
    Ffore N j ⊆ (fun p => (lab N j p.1, p.2)) ⁻¹' (FailG N j ∪ FailR N j)
  /-- (D) the retained rows -/
  Rt : ℕ → ℕ → Set ((𝓛 × Pt) × (Fin q → ℝ))
  hRt : ∀ N j, MeasurableSet (Rt N j)
  /-- **Lemma 10.2**, resp. **Lemmas 11.5, 11.6**, at a failing pair of labels -/
  sG : ℝ≥0∞
  sR : ℝ≥0∞
  hG : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l ∈ FailG N j, volume {t | (l, t) ∈ Rt N j} ≤ sG
  hR : ∀ N j, N₀ ≤ N → j₀ ≤ j → ∀ l ∈ FailR N j, volume {t | (l, t) ∈ Rt N j} ≤ sR
  /-- The earlier points outside the retained compact set of this patch -/
  εcpt : ℝ≥0∞
  hcpt : ∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ρ.map (τ j) Bad ≤ N * εcpt
  /-- The rows that are not retained **and whose corrected partner is retained**, in the
  unrestricted hit experiment of this patch -/
  εret : ℝ≥0∞
  hret : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ((ρ.restrict (H N j)) ⊗ₘ (κ N j).comap (lab N j) (hlab N j))
      ({p | ((lab N j p.1, p.2), cube N j p.1) ∉ Rt N j} ∩ (Φ N j ⁻¹' Bad)ᶜ) ≤ N * εret

attribute [instance] PatchFlatVisitR.mPt PatchFlatVisitR.m𝓛 PatchFlatVisitR.mY
  PatchFlatVisitR.κmk

namespace PatchFlatVisitR

variable {ρ : Measure X} {j₀ N₀ : ℕ} (P : PatchFlatVisitR ρ j₀ N₀)

/-- the probability of the success set, computed with the prescribed kernel -/
noncomputable def qs (N j : ℕ) (ω : X) : ℝ :=
  (P.κ N j (P.lab N j ω) (Prod.mk ω ⁻¹' P.Suc N j)).toReal

lemma measurable_qs (N j : ℕ) : Measurable (P.qs N j) :=
  (Kernel.measurable_kernel_prodMk_left (κ := (P.κ N j).comap (P.lab N j) (P.hlab N j))
    (P.hSuc N j)).ennreal_toReal

lemma qs_le_one (N j : ℕ) (ω : X) : P.qs N j ω ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- the mass, at one visit, of the rows that are not retained and whose corrected partner is
retained, in the unrestricted hit experiment of the patch -/
noncomputable def retLoss (N j : ℕ) : ℝ≥0∞ :=
  ((ρ.restrict (P.H N j)) ⊗ₘ (P.κ N j).comap (P.lab N j) (P.hlab N j))
    ({p | ((P.lab N j p.1, p.2), P.cube N j p.1) ∉ P.Rt N j} ∩ (P.Φ N j ⁻¹' P.Bad)ᶜ)

/-- **the failure mass of the patch at one late visit**, with the pairs whose corrected partner
is not retained charged once, to Lemma 8.5:
`∫_E u (1 - q^suc) ≤ C_dom ρ_j(Bad) + (ret_j + s_G + s_R)` (`fail_lintegral_le` for the split
`Φ⁻¹ Bad ∪ (F_fore \ Φ⁻¹ Bad)`, terminal domination, `experiment_le_hit` and
`MixedFlatRet.flat_fail_inter_le` with the flatness of this patch) -/
theorem visit_le [IsFiniteMeasure ρ] (hρ1 : ρ univ ≤ 1) (E : Set X) {N j : ℕ} (hN : N₀ ≤ N)
    (hj : j₀ ≤ j) :
    ∫⁻ ω in E, ENNReal.ofReal (P.u N j ω * (1 - P.qs N j ω)) ∂ρ ≤
      P.Cdom * ρ.map (P.τ j) P.Bad + (P.retLoss N j + (P.sG + P.sR)) := by
  have hΦB : MeasurableSet (P.Φ N j ⁻¹' P.Bad) := (P.hΦ N j) P.hBad
  have hfail' : ∀ ω a, 0 < P.u N j ω → (ω, a) ∉ P.Suc N j →
      (ω, a) ∈ (P.Φ N j ⁻¹' P.Bad) ∪ (P.Ffore N j \ P.Φ N j ⁻¹' P.Bad) := by
    intro ω a hu hs
    by_cases hb : (ω, a) ∈ P.Φ N j ⁻¹' P.Bad
    · exact Or.inl hb
    · rcases P.hfail N j hj ω a hu hs with h | h
      · exact absurd (P.hFpart_sub N j h) hb
      · exact Or.inr ⟨h, hb⟩
  refine (fail_lintegral_le ρ E (P.hu N j) (P.hu01 N j) (P.lab N j) (P.hlab N j) (P.κ N j)
    (P.hSuc N j) hΦB ((P.hFfore N j).diff hΦB) hfail').trans (add_le_add ?_ ?_)
  · calc experiment ρ (P.u N j) (P.lab N j) (P.hlab N j) (P.κ N j) (P.Φ N j ⁻¹' P.Bad)
        = (experiment ρ (P.u N j) (P.lab N j) (P.hlab N j) (P.κ N j)).map (P.Φ N j) P.Bad :=
          (Measure.map_apply (P.hΦ N j) P.hBad).symm
      _ ≤ (P.Cdom • ρ.map (P.τ j)) P.Bad := Measure.le_iff'.1 (P.hdom N j hj) _
      _ = P.Cdom * ρ.map (P.τ j) P.Bad := by rw [smul_apply, smul_eq_mul]
  · have hFail : MeasurableSet (P.FailG N j ∪ P.FailR N j) :=
      (P.hFailG N j).union (P.hFailR N j)
    have hs : ∀ l ∈ P.FailG N j ∪ P.FailR N j, volume {t | (l, t) ∈ P.Rt N j} ≤ P.sG + P.sR := by
      rintro l (hl | hl)
      · exact (P.hG N j hN hj l hl).trans le_self_add
      · exact (P.hR N j hN hj l hl).trans le_add_self
    have h1 := MixedRelLoss.experiment_le_hit ρ (P.hH N j) (P.hu N j) (P.hu01 N j) (P.huH N j)
      (P.lab N j) (P.hlab N j) (P.κ N j) ((P.hFfore N j).diff hΦB)
    have h2 := MixedFlatRet.flat_fail_inter_le (ρ.restrict (P.H N j)) (P.lab N j) (P.hlab N j)
      (P.cube N j) (P.hcube N j) (P.κ N j) (P.hflat N j) _ hFail (P.Rt N j) (P.hRt N j) hs
      (P.Φ N j ⁻¹' P.Bad)ᶜ
    have hmass : (ρ.restrict (P.H N j)) univ ≤ 1 := by
      rw [Measure.restrict_apply_univ]; exact (measure_mono (subset_univ _)).trans hρ1
    calc experiment ρ (P.u N j) (P.lab N j) (P.hlab N j) (P.κ N j)
          (P.Ffore N j \ P.Φ N j ⁻¹' P.Bad)
        ≤ ((ρ.restrict (P.H N j)) ⊗ₘ (P.κ N j).comap (P.lab N j) (P.hlab N j))
            (P.Ffore N j \ P.Φ N j ⁻¹' P.Bad) := h1
      _ ≤ ((ρ.restrict (P.H N j)) ⊗ₘ (P.κ N j).comap (P.lab N j) (P.hlab N j))
            (((fun p => (P.lab N j p.1, p.2)) ⁻¹' (P.FailG N j ∪ P.FailR N j)) ∩
              (P.Φ N j ⁻¹' P.Bad)ᶜ) :=
          measure_mono fun p hp => ⟨P.hFfore_sub N j hj hp.1, hp.2⟩
      _ ≤ P.retLoss N j + (P.sG + P.sR) * (ρ.restrict (P.H N j)) univ := h2
      _ ≤ P.retLoss N j + (P.sG + P.sR) * 1 := by gcongr
      _ = P.retLoss N j + (P.sG + P.sR) := by rw [mul_one]

/-- **the averaged part of the failure mass of the patch**: eventually
`∑_{late j ≤ N} (C_dom ρ_j(Bad) + ret_j) ≤ N (C_dom ε_cpt + ε_ret)` -/
theorem eventually_sum_le :
    ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
      (P.Cdom * ρ.map (P.τ j) P.Bad + P.retLoss N j) ≤ N * (P.Cdom * P.εcpt + P.εret) := by
  filter_upwards [P.hcpt, P.hret] with N h3 h4
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have e : (N : ℝ≥0∞) * (P.Cdom * P.εcpt + P.εret) = P.Cdom * (N * P.εcpt) + N * P.εret := by
    ring
  rw [e]
  gcongr
  · exact (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans h3
  · exact h4

end PatchFlatVisitR

/-- **The flat experiments of Propositions 10.3 and 11.1, one per patch, combined, with the weaker
retention field**. -/
structure PatchFlatLossR (ρ : Measure X) (E : Set X) (s : ℕ → ℕ → X → ℝ) (bud : ℝ) where
  K : ℕ
  j₀ : ℕ
  N₀ : ℕ
  P : Fin K → PatchFlatVisitR ρ j₀ N₀
  hsel : ∀ N j ω, ∑ i, (P i).u N j ω ≤ 1
  hs_ge : ∀ N j, ∀ ω ∈ E, ∑ i, (P i).u N j ω * (P i).qs N j ω ≤ s N j ω
  εsrc : ℝ≥0∞
  hsrc : ∀ᶠ N : ℕ in atTop, ∑ j ∈ (Finset.Icc 1 N).filter (fun j => j₀ ≤ j),
    ∫⁻ ω in E, ENNReal.ofReal (1 - ∑ i, (P i).u N j ω) ∂ρ ≤ N * εsrc
  hbud : εsrc + ∑ i, (((P i).Cdom * (P i).εcpt + (P i).εret) + ((P i).sG + (P i).sR)) <
    ENNReal.ofReal bud

namespace PatchFlatLossR

variable {ρ : Measure X} {E : Set X} {s : ℕ → ℕ → X → ℝ} {bud : ℝ}

/-- the combined flat patch experiments as a `PatchCore` -/
noncomputable def toCore [IsFiniteMeasure ρ] (D : PatchFlatLossR ρ E s bud) (hρ1 : ρ univ ≤ 1) :
    PatchCore ρ E s bud where
  K := D.K
  u := fun i => (D.P i).u
  hu := fun i => (D.P i).hu
  hu0 := fun i N j ω => ((D.P i).hu01 N j ω).1
  hsel := D.hsel
  q := fun i => (D.P i).qs
  hq := fun i => (D.P i).measurable_qs
  hq1 := fun i => (D.P i).qs_le_one
  hs_ge := D.hs_ge
  j₀ := D.j₀
  N₀ := D.N₀
  x := fun i N j => (D.P i).Cdom * ρ.map ((D.P i).τ j) (D.P i).Bad + (D.P i).retLoss N j
  c := fun i => (D.P i).sG + (D.P i).sR
  hvisit := fun i N j hN hj => ((D.P i).visit_le hρ1 E hN hj).trans (le_of_eq (by ring))
  ex := fun i => (D.P i).Cdom * (D.P i).εcpt + (D.P i).εret
  hx := fun i _ _ => (D.P i).eventually_sum_le.mono fun _ h => h.trans le_self_add
  εsrc := D.εsrc
  hsrc := D.hsrc
  hbud := D.hbud

/-- **The averaged loss of the flat patch experiments is below the budget, along arbitrarily
large `N`** (the field `hbudget` of `MixedExperiment`, `RelExperiment`), from the weaker
retention field -/
theorem frequently_meanLossN_lt [IsFiniteMeasure ρ] (D : PatchFlatLossR ρ E s bud)
    (hρ1 : ρ univ ≤ 1) (hE : MeasurableSet E) (hs : ∀ N j, Measurable (s N j))
    (hs01 : ∀ N j ω, s N j ω ∈ Icc (0 : ℝ) 1) :
    ∃ᶠ N : ℕ in atTop, DiscreteAssembly.meanLossN ρ E s N < bud :=
  (D.toCore hρ1).frequently_meanLossN_lt hρ1 hE hs hs01

end PatchFlatLossR

end FlatR

end PatchCharts

end RationalBilliards
