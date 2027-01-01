/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.ComponentConsequences
import RationalBilliards.Sec07_Leaves.L76_OnStratum

/-!
# The relative translation downstairs

"The action is continuous in the parameter, and locally continuous in the surface for each finite
path on its domain, by finite chart continuation" (tex 2266–2268).  Section 7 uses this through the
mapping theorem: for `z ∈ K` the translation by `z` on `M` is a Borel map, defined everywhere, that
is continuous **at** the complete single-branch points, jointly in `z` ("by joint continuity at its
complete points, which form a set of full measure … extending the action measurably outside its
open domain", tex 2338–2341). Here such is constructed for every marked cover that is
modulo the deck group: `exists_relTrans`.

* `isGδ_cset`: the set `C` of the single-branch points of `M` whose sheets are all complete is a
  `G_δ` set of the unit-area locus.
* `exists_retraction`: for a `G_δ` set `C ≠ ∅` of a separable metric space there is a Borel map onto
  `C`, the identity on `C`, continuous at every point of `C`.
* `exists_relTrans`: compose the translation read on any sheet (`Sat8.R_cont`; independent of the
  sheet because deck matrices fix `K`) with the retraction.

No open domain is asserted: on points of the unit-area locus outside `C` the map has no geometric
meaning ("extending the action measurably").
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat9Top

/-- **A Borel retraction onto a `G_δ` set, continuous at its points.** -/
theorem exists_retraction {Z : Type*} [PseudoMetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] {C : Set Z} (hC : IsGδ C) (hne : C.Nonempty) :
    ∃ r : Z → Z, Measurable r ∧ (∀ x, r x ∈ C) ∧ (∀ x ∈ C, r x = x) ∧
      ∀ x ∈ C, ContinuousAt r x := by
  classical
  obtain ⟨U, hUo, hCU⟩ := isGδ_iff_eq_iInter_nat.1 hC
  have : Nonempty C := hne.to_subtype
  let c : ℕ → Z := fun i => (TopologicalSpace.denseSeq C i : Z)
  have hcC : ∀ i, c i ∈ C := fun i => (TopologicalSpace.denseSeq C i).2
  -- the level of a point outside `C`
  let P : Z → ℕ → Prop := fun x n => x ∉ U n ∨ x ∈ C
  have hP : ∀ x, ∃ n, P x n := fun x => by
    by_cases hx : x ∈ C
    · exact ⟨0, Or.inr hx⟩
    · rw [hCU, mem_iInter] at hx
      push Not at hx
      exact hx.imp fun n hn => Or.inl hn
  let n : Z → ℕ := fun x => Nat.find (hP x)
  have hnm : Measurable n := measurable_find hP fun k =>
    ((hUo k).measurableSet.compl).union hC.measurableSet
  let ε : Z → ℝ := fun x => 1 / ((n x : ℝ) + 1)
  have hε : ∀ x, 0 < ε x := fun x => Nat.one_div_pos_of_nat
  have hεm : Measurable ε :=
    measurable_const.div (((measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp hnm).add_const 1)
  have hQ : ∀ x, ∃ i, dist x (c i) < Metric.infDist x C + ε x := fun x => by
    obtain ⟨y, hy, hxy⟩ := (Metric.infDist_lt_iff hne).1
      (lt_add_of_pos_right (Metric.infDist x C) (hε x))
    have ho : IsOpen {z : C | dist x (z : Z) < Metric.infDist x C + ε x} :=
      isOpen_lt (by fun_prop) continuous_const
    exact (TopologicalSpace.denseRange_denseSeq C).exists_mem_open ho ⟨⟨y, hy⟩, hxy⟩
  have him : Measurable fun x => Nat.find (hQ x) := measurable_find hQ fun i =>
    measurableSet_lt (by fun_prop) ((Metric.continuous_infDist_pt C).measurable.add hεm)
  let r : Z → Z := fun x => if x ∈ C then x else c (Nat.find (hQ x))
  have hr : ∀ x ∈ C, r x = x := fun x hx => ite_eq_left hx
  refine ⟨r, Measurable.ite hC.measurableSet measurable_id
    ((measurable_from_nat (f := c)).comp him),
    fun x => ?_, hr, fun x hx => ?_⟩
  · by_cases hx : x ∈ C
    · rw [hr x hx]; exact hx
    · show (if x ∈ C then x else _) ∈ C
      rw [ite_eq_right hx]; exact hcC _
  · rw [ContinuousAt, hr x hx, Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
    have h1 : ∀ᶠ y in 𝓝 x, ∀ k ∈ Finset.range (N + 1), y ∈ U k :=
      (Finset.eventually_all _).2 fun k _ => (hUo k).mem_nhds (mem_iInter.1 (hCU ▸ hx) k)
    filter_upwards [h1, Metric.ball_mem_nhds x (show 0 < δ / 4 by positivity)] with y hy hyx
    have hyx' : dist y x < δ / 4 := hyx
    by_cases hyC : y ∈ C
    · rw [hr y hyC]; linarith
    · have h2 : r y = c (Nat.find (hQ y)) := ite_eq_right hyC
      have h3 := Nat.find_spec (hQ y)
      have h4 : N < n y := by
        by_contra hcon
        rcases Nat.find_spec (hP y) with h | h
        · exact h (hy _ (Finset.mem_range.2 (Nat.lt_succ_of_le (not_lt.1 hcon))))
        · exact hyC h
      have h5 : ε y < δ / 2 := by
        refine lt_of_le_of_lt ?_ hN
        exact one_div_le_one_div_of_le (by positivity) (by
          have : (N : ℝ) < n y := by exact_mod_cast h4
          linarith)
      have h6 : Metric.infDist y C ≤ dist y x := Metric.infDist_le_dist_of_mem hx
      rw [h2]
      have h7 := dist_triangle (c (Nat.find (hQ y))) y x
      rw [dist_comm _ y] at h7
      linarith

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- (D) the single-branch points of `M` whose sheets are all complete -/
def cset (G : Cover (g := g) (κ := κ) μ) : Set (unitAreaLocus A) :=
  {x | x ∈ G.good ∧ ∀ p, G.pr p = x → G.comp p ∈ G.completeC}

/-- deck transformations map complete components to complete components -/
theorem deck_mem_completeC (G : Cover (g := g) (κ := κ) μ) (γ : G.Γ) {p : G.Mt}
    (hp : G.comp p ∈ G.completeC) : G.comp (γ • p) ∈ G.completeC := by
  have hdeck := Sat8.deckPermutes G
  obtain ⟨p', hp', h1, h2⟩ := hp
  have hback : ∀ q, G.comp q = G.comp (γ • p) → G.comp (γ⁻¹ • q) = G.comp p := fun q hq => by
    rw [hdeck γ⁻¹ _ _ hq, inv_smul_smul]
  refine ⟨γ • p', hdeck γ _ _ hp', fun w hw => ?_, fun q q' hq hq' h => ?_⟩
  · rw [G.dev_deck] at hw ⊢
    have hw' : G.V.Ωf ((G.ρ γ).symm w) (G.dev p').2 = 0 := by
      rw [← G.ρ_symp γ, LinearEquiv.apply_symm_apply]; exact hw
    obtain ⟨q, hq, hqd⟩ := h1 _ hw'
    exact ⟨γ • q, hdeck γ _ _ hq, by rw [G.dev_deck, hqd, map_add, LinearEquiv.apply_symm_apply]⟩
  · exact MulAction.injective γ⁻¹ (h2 _ _ (hback q hq) (hback q' hq') (by
      rw [G.dev_deck, G.dev_deck, h]))

/-- the image of a closed set of the cover is a countable union of compact sets -/
lemma isGδ_compl_image (G : Cover (g := g) (κ := κ) μ) {S : Set G.Mt} (hS : IsClosed S) :
    IsGδ (G.pr '' S)ᶜ := by
  have := G.locallyCompactSpace_Mt
  obtain ⟨K, hK, hKU⟩ := (isSigmaCompact_univ.of_isClosed_subset hS (subset_univ _)).image G.pr_cont
  rw [← hKU, compl_iUnion]
  exact IsGδ.iInter_of_isOpen fun n => (hK n).isClosed.isOpen_compl

theorem isGδ_cset (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G) : IsGδ (cset G) := by
  obtain ⟨O, hO, hOC⟩ := isGδ_iff_eq_iInter_nat.1 (Sat8.isGδ_complete G)
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus A)
  have h : cset G = (G.multBranchᶜ ∩ μ.support) ∩ ⋂ n, (G.pr '' (O n)ᶜ)ᶜ := by
    ext x
    simp only [cset, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr Iff.rfl ⟨fun hx n => ?_, fun hx p hp => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp (mem_iInter.1 (hOC ▸ (show p ∈ G.comp ⁻¹' G.completeC from hx p rfl)) n)
    · show p ∈ G.comp ⁻¹' G.completeC
      rw [hOC]
      refine mem_iInter.2 fun n => ?_
      by_contra hcon
      exact hx n ⟨p, hcon, hp⟩
  rw [h]
  exact ((G.isClosed_multBranch hG).isOpen_compl.isGδ.inter
    Measure.isClosed_support.isGδ).inter
      (IsGδ.iInter fun n => isGδ_compl_image G (hO n).isClosed_compl)

/-- **The relative translation downstairs** (tex 2266–2268, 2338–2341): a Borel map of `(z, x)`,
`z ∈ K`, that is continuous at `(z, pr p)` and equals `pr (R_z p)` there, for every complete
single-branch point `p`. -/
theorem exists_relTrans (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G) :
    ∃ F : G.V.K × unitAreaLocus A → unitAreaLocus A, Measurable F ∧
      ∀ (z : G.V.K) (p : G.Mt), G.comp p ∈ G.completeC → G.pr p ∈ G.Ωs →
        ContinuousAt F (z, G.pr p) ∧ F (z, G.pr p) = G.pr (G.Rw z p) := by
  classical
  have hdeck := Sat8.deckPermutes G
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus A)
  have hmem : ∀ p : G.Mt, G.comp p ∈ G.completeC → G.pr p ∈ G.Ωs → G.pr p ∈ cset G := by
    intro p hp hpΩ
    refine ⟨⟨hpΩ, G.pr_mem p⟩, fun p' hp' => ?_⟩
    obtain ⟨γ, rfl⟩ := G.fiber p p' hp'.symm hpΩ
    exact deck_mem_completeC G γ hp
  rcases (cset G).eq_empty_or_nonempty with hempty | hne
  · refine ⟨Prod.snd, measurable_snd, fun z p hp hpΩ => ?_⟩
    exact absurd (hmem p hp hpΩ) (by rw [hempty]; exact notMem_empty _)
  obtain ⟨r, hrm, hrC, hrid, hrc⟩ := exists_retraction (isGδ_cset G hG) hne
  have hS : MeasurableSet ((univ : Set G.V.K) ×ˢ (G.comp ⁻¹' G.completeC)) :=
    MeasurableSet.univ.prod (G.measurable_comp G.measurableSet_completeC)
  have hRc : ContinuousOn (fun q : G.V.K × G.Mt => G.Rw q.1 q.2)
      ((univ : Set G.V.K) ×ˢ (G.comp ⁻¹' G.completeC)) :=
    (Sat8.R_cont G).comp (f := fun q : G.V.K × G.Mt => ((q.1 : Fin G.V.dV → ℝ), q.2))
      (by fun_prop) fun q hq => ⟨q.1.2, hq.2⟩
  let H : G.V.K × G.Mt → G.Mt := ((univ : Set G.V.K) ×ˢ (G.comp ⁻¹' G.completeC)).piecewise
    (fun q => G.Rw q.1 q.2) Prod.snd
  have hHm : Measurable H := hRc.measurable_piecewise continuous_snd.continuousOn hS
  have hH : ∀ z p, G.comp p ∈ G.completeC → H (z, p) = G.Rw z p := fun z p hp =>
    piecewise_eq_of_mem _ _ _ ⟨mem_univ _, hp⟩
  let F : G.V.K × unitAreaLocus A → unitAreaLocus A := fun q => G.pr (H (q.1, G.sec (r q.2)))
  -- the value does not depend on the sheet
  have hF : ∀ (z : G.V.K) (x : unitAreaLocus A) (q : G.Mt), G.pr q = r x →
      F (z, x) = G.pr (G.Rw z q) := by
    intro z x q hq
    have h1 := hrC x
    have h2 : G.pr (G.sec (r x)) = r x := G.pr_sec _ h1.1.2
    have hc1 := h1.2 _ h2
    have hc2 := h1.2 _ hq
    show G.pr (H (z, G.sec (r x))) = _
    rw [hH _ _ hc1]
    obtain ⟨γ, hγ⟩ := G.fiber q (G.sec (r x)) (hq.trans h2.symm) (hq ▸ h1.1.1)
    rw [← hγ] at hc1 ⊢
    rw [G.Rw_deck hdeck hc2 hc1 z.2, G.pr_deck]
  refine ⟨F, G.pr_cont.measurable.comp (hHm.comp (measurable_fst.prodMk
    (G.sec_meas.comp (hrm.comp measurable_snd)))), fun z p hp hpΩ => ?_⟩
  have hx := hmem p hp hpΩ
  have hFz : F (z, G.pr p) = G.pr (G.Rw z p) := hF z _ p (hrid _ hx).symm
  refine ⟨?_, hFz⟩
  rw [ContinuousAt, hFz]
  intro O hO
  have h1 := hRc (z, p) ⟨mem_univ _, hp⟩
  have h2 : ∀ᶠ q in 𝓝[(univ : Set G.V.K) ×ˢ (G.comp ⁻¹' G.completeC)] (z, p),
      G.pr (G.Rw q.1 q.2) ∈ O := h1 (G.pr_cont.continuousAt hO)
  rw [eventually_nhdsWithin_iff, nhds_prod_eq, eventually_prod_iff] at h2
  obtain ⟨Pz, hPz, Pp, hPp, h3⟩ := h2
  have h4 := Sat7.eventually_lift G hG p hpΩ hPp
  have h5 : Tendsto r (𝓝 (G.pr p)) (𝓝 (G.pr p)) := by
    have := hrc _ hx
    rwa [ContinuousAt, hrid _ hx] at this
  show ∀ᶠ q in 𝓝 (z, G.pr p), F q ∈ O
  rw [nhds_prod_eq]
  filter_upwards [hPz.prod_mk (h5.eventually h4)] with q hq
  obtain ⟨q', hq', hq'r⟩ := hq.2 (hrC q.2).1.2
  rw [show q = (q.1, q.2) from rfl, hF q.1 q.2 q' hq'r]
  exact h3 hq.1 hq' ⟨mem_univ _, (hrC q.2).2 _ hq'r⟩

/-- **`Cover.RelTransJoint` for every cover that is proper modulo the deck group**, chosen -/
noncomputable def relTransJoint (G : Cover (g := g) (κ := κ) μ) (hG : Sat7.ProperMod G) :
    G.RelTransJoint where
  F := (exists_relTrans G hG).choose
  measurable_F := (exists_relTrans G hG).choose_spec.1
  cont z p hp hpΩ := ((exists_relTrans G hG).choose_spec.2 z p hp hpΩ).1
  descend z p hp hpΩ := ((exists_relTrans G hG).choose_spec.2 z p hp hpΩ).2

end Sat9Top
end RationalBilliards
