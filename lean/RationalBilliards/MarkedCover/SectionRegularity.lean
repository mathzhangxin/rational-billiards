/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.AtlasOfStage

/-!
# The regularity of the Borel section of the marked cover

`Cover.sec` is an arbitrary Borel section of `pr : M̃ → M`.  The readings of the earlier point
`a_{-j} ω` go through the marked lift `sec (a_{-j} ω)`.  The paper reads them in **fixed marked
charts**: "Cover almost all mass by countably many inner patches in the charts of the enlarged
cosets … Thus any inner point is covered" and "Use one fixed patch at a time" (tex 2937–2955); at
Lemma 8.5 "In the marked charts" (tex 3227 ff.).  With an arbitrary Borel section a whole cube of a
patch need not consist of marked lifts `sec x`; this file names the condition once.

* `SecReg G`: `sec` is continuous, along `M = supp μ`, on an open `μ`-conull set (G/C: a choice of
  the section);
* `SecReg.fdom_mem_nhds`: at such a point the fundamental domain `GeomAtlas.fdom G` is a
  neighbourhood of the marked lift, so every small chart box around it consists of marked lifts.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat9Sec

open Dynamics Moduli Thm18 GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The regularity of a section of `pr`** (G/C; tex 2937–2955): it is continuous along the support
of `μ` on an open set of full measure. -/
def RegularOn (μ : Measure (unitAreaLocus A)) {Y : Type} [TopologicalSpace Y]
    (s : unitAreaLocus A → Y) : Prop :=
  ∃ U : Set (unitAreaLocus A), IsOpen U ∧ μ Uᶜ = 0 ∧ ContinuousOn s (U ∩ μ.support)

/-- **The marked section of the cover is regular** (G/C), see the head of the file -/
def SecReg (G : Cover (g := g) (κ := κ) μ) : Prop := RegularOn μ G.sec

/-- **Near a point of continuity of the section every point of `M̃` is a marked lift**: the
fundamental domain of `sec` is a neighbourhood of `sec x`. -/
theorem fdom_mem_nhds {G : Cover (g := g) (κ := κ) μ} {U : Set (unitAreaLocus A)} (hU : IsOpen U)
    (hc : ContinuousOn G.sec (U ∩ μ.support)) {x : unitAreaLocus A} (hx : x ∈ U)
    (hxs : x ∈ μ.support) : fdom G ∈ 𝓝 (G.sec x) := by
  obtain ⟨V, hVo, hpV, hinj⟩ := G.pr_injPatch (G.sec x)
  have h1 : Tendsto (fun q : G.Mt => G.sec (G.pr q)) (𝓝 (G.sec x)) (𝓝 (G.sec x)) := by
    have h2 : Tendsto G.pr (𝓝 (G.sec x)) (𝓝[U ∩ μ.support] x) := by
      have h3 : Tendsto G.pr (𝓝 (G.sec x)) (𝓝 x) := by
        have := G.pr_cont.tendsto (G.sec x)
        rwa [G.pr_sec x hxs] at this
      exact tendsto_nhdsWithin_iff.2 ⟨h3, (h3.eventually (hU.mem_nhds hx)).mono fun q hq =>
        ⟨hq, G.pr_mem q⟩⟩
    exact (hc x ⟨hx, hxs⟩).tendsto.comp h2
  filter_upwards [h1.eventually (hVo.mem_nhds hpV), hVo.mem_nhds hpV] with q h2 h3
  exact hinj h2 h3 (G.pr_sec _ (G.pr_mem q))

/-! ## Existence -/

/-- **Local continuous sections at a single-branch point**: near `x`, on the support, the lifts in a
compact neighbourhood of a given lift form a continuous section. -/
theorem exists_local_section (G : Cover (g := g) (κ := κ) μ) (FI : FlatInputs G)
    {x : unitAreaLocus A} (hx : x ∈ G.good) :
    ∃ (O : Set (unitAreaLocus A)) (s : unitAreaLocus A → G.Mt), IsOpen O ∧ x ∈ O ∧
      ContinuousOn s (O ∩ μ.support) ∧ ∀ y ∈ O ∩ μ.support, G.pr (s y) = y := by
  have := G.locallyCompactSpace_Mt
  have : IsQuadraticConeScaling A := hS.periodManifold.isQuadraticConeScaling
  have : LocallyCompactSpace (unitAreaLocus A) :=
    (isClosed_unitAreaLocus A).isClosedEmbedding_subtypeVal.locallyCompactSpace
  obtain ⟨V, hVo, hpV, hinj⟩ := G.pr_injPatch (G.sec x)
  obtain ⟨K, hK, hpK, hKV⟩ := exists_compact_subset hVo hpV
  obtain ⟨N, hN, hxN, -⟩ := exists_compact_subset isOpen_univ (mem_univ x)
  obtain ⟨L, hL, hLN⟩ := FI.proper N hN
  -- the lifts in `L` away from the translates of the interior of `K`
  set D : Set G.Mt := L \ ⋃ γ : G.Γ, (fun p => γ • p) ⁻¹' interior K with hD
  have hDc : IsCompact D := hL.diff (isOpen_iUnion fun γ =>
    isOpen_interior.preimage (G.deck_cont γ))
  have hxD : x ∉ G.pr '' D := by
    rintro ⟨p, ⟨-, hp⟩, hpx⟩
    obtain ⟨γ, hγ⟩ := G.fiber p (G.sec x) (by rw [hpx, G.pr_sec x hx.2]) (by rw [hpx]; exact hx.1)
    exact hp (mem_iUnion.2 ⟨γ, by simpa only [mem_preimage, hγ] using hpK⟩)
  set O : Set (unitAreaLocus A) := interior N \ G.pr '' D with hO
  have hOo : IsOpen O := isOpen_interior.sdiff (hDc.image G.pr_cont).isClosed
  have hlift : ∀ y ∈ O ∩ μ.support, ∃ q ∈ K, G.pr q = y := by
    rintro y ⟨⟨hyN, hyD⟩, hys⟩
    obtain ⟨p, rfl⟩ := G.pr_surj y hys
    obtain ⟨γ, hγ⟩ := hLN p (interior_subset hyN)
    have h1 : γ • p ∉ D := fun h => hyD ⟨_, h, G.pr_deck γ p⟩
    have h2 : γ • p ∈ ⋃ γ : G.Γ, (fun p => γ • p) ⁻¹' interior K := by
      by_contra h
      exact h1 ⟨hγ, h⟩
    obtain ⟨γ', hγ'⟩ := mem_iUnion.1 h2
    exact ⟨γ' • γ • p, interior_subset hγ', by rw [G.pr_deck, G.pr_deck]⟩
  classical
  set s : unitAreaLocus A → G.Mt := fun y =>
    if h : y ∈ O ∩ μ.support then (hlift y h).choose else G.sec y with hs
  have hsK : ∀ y ∈ O ∩ μ.support, s y ∈ K ∧ G.pr (s y) = y := fun y hy => by
    simp only [hs, hy, ↓reduceDIte]
    exact (hlift y hy).choose_spec
  refine ⟨O, s, hOo, ⟨hxN, hxD⟩, ?_, fun y hy => (hsK y hy).2⟩
  -- continuity: `pr` restricted to the compact set `K` is a closed embedding
  have hemb : IsClosedEmbedding fun q : K => G.pr q := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK
    exact (G.pr_cont.comp continuous_subtypeVal).isClosedEmbedding
      fun q q' h => Subtype.ext (hinj (hKV q.2) (hKV q'.2) h)
  rw [continuousOn_iff_continuous_domRestrict]
  have hf : Continuous fun y : (O ∩ μ.support : Set (unitAreaLocus A)) =>
      (⟨s y, (hsK y y.2).1⟩ : K) := by
    rw [hemb.isInducing.continuous_iff]
    refine continuous_subtypeVal.congr fun y => ?_
    exact ((hsK y y.2).2).symm
  exact continuous_subtypeVal.comp hf

/-- **A Borel section from local ones, continuous on an open conull set** (covering argument: balls
with null spheres, made disjoint). -/
theorem exists_regular_of_local {Z Y : Type} [MetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (ν : Measure Z) [SFinite ν] {C X₀ : Set Z} (hC : MeasurableSet C) (hX₀ : ∀ᵐ z ∂ν, z ∈ X₀)
    (Good : Z → Y → Prop) (s₀ : Z → Y) (hs₀ : Measurable s₀) (hs₀g : ∀ z ∈ C, Good z (s₀ z))
    (hloc : ∀ z ∈ X₀, ∃ (O : Set Z) (s : Z → Y), IsOpen O ∧ z ∈ O ∧ ContinuousOn s (O ∩ C) ∧
      ∀ y ∈ O ∩ C, Good y (s y)) :
    ∃ s : Z → Y, Measurable s ∧ (∀ z ∈ C, Good z (s z)) ∧
      ∃ U : Set Z, IsOpen U ∧ ν Uᶜ = 0 ∧ ContinuousOn s (U ∩ C) := by
  classical
  -- a ball with null sphere in each `O`
  have hball : ∀ z : X₀, ∃ (B : Set Z) (s : Z → Y), IsOpen B ∧ (z : Z) ∈ B ∧ ν (frontier B) = 0 ∧
      ContinuousOn s (B ∩ C) ∧ ∀ y ∈ B ∩ C, Good y (s y) := by
    rintro ⟨z, hz⟩
    obtain ⟨O, s, hO, hzO, hsc, hsg⟩ := hloc z hz
    obtain ⟨R, hR, hRO⟩ := Metric.isOpen_iff.1 hO z hzO
    obtain ⟨r, hr, hr0⟩ := exists_null_frontier_thickening ν {z} hR
    rw [thickening_singleton] at hr0
    have hsub : ball z r ⊆ O := (ball_subset_ball hr.2.le).trans hRO
    exact ⟨ball z r, s, isOpen_ball, mem_ball_self hr.1, hr0,
      hsc.mono (inter_subset_inter_left _ hsub), fun y hy => hsg y ⟨hsub hy.1, hy.2⟩⟩
  choose B σ hBo hzB hBn hσc hσg using hball
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : X₀ => B z) fun z => hBo z
  by_cases hTne : T.Nonempty
  swap
  · -- nothing to cover: the measure vanishes
    have hT0 : T = ∅ := not_nonempty_iff_eq_empty.1 hTne
    have hX : X₀ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      have h1 : z ∈ ⋃ z : X₀, B z := mem_iUnion.2 ⟨⟨z, hz⟩, hzB ⟨z, hz⟩⟩
      rw [← hTU, hT0] at h1
      simp at h1
    refine ⟨s₀, hs₀, hs₀g, ∅, isOpen_empty, ?_, by simp⟩
    rw [compl_empty]
    have : ∀ᵐ z ∂ν, False := hX₀.mono fun z hz => by rw [hX] at hz; exact hz
    simpa using ae_iff.1 this
  obtain ⟨e, he⟩ := hTc.exists_eq_range hTne
  set Bn : ℕ → Set Z := fun n => B (e n) with hBndef
  have hBno : ∀ n, IsOpen (Bn n) := fun n => hBo (e n)
  have hcov : ∀ z ∈ X₀, ∃ n, z ∈ Bn n := fun z hz => by
    have h1 : z ∈ ⋃ z : X₀, B z := mem_iUnion.2 ⟨⟨z, hz⟩, hzB ⟨z, hz⟩⟩
    rw [← hTU] at h1
    obtain ⟨t, ht, hzt⟩ := mem_iUnion₂.1 h1
    rw [he] at ht
    obtain ⟨n, rfl⟩ := ht
    exact ⟨n, hzt⟩
  -- the pieces and the glued section
  set tn : ℕ → Set Z := fun n => (Bn n \ ⋃ m ∈ Finset.range n, Bn m) ∩ C with htn
  have htm : ∀ n, MeasurableSet (tn n) := fun n =>
    ((hBno n).measurableSet.diff (Finset.measurableSet_biUnion _ fun m _ =>
      (hBno m).measurableSet)).inter hC
  have hdisj : ∀ n m z, z ∈ tn n → z ∈ tn m → n = m := by
    intro n m z hn hm
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hm.1.2 (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 h, hn.1.1⟩)
    · exact hn.1.2 (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 h, hm.1.1⟩)
  have hrm : ∀ n, Measurable ((tn n).domRestrict (σ (e n))) := fun n =>
    (continuousOn_iff_continuous_domRestrict.1 ((hσc (e n)).mono fun z (hz : z ∈ tn n) =>
      ⟨hz.1.1, hz.2⟩)).measurable
  set s : Z → Y := fun z => if h : ∃ n, z ∈ tn n then σ (e h.choose) z else s₀ z with hs
  have hsn : ∀ n, ∀ z ∈ tn n, s z = σ (e n) z := fun n z hz => by
    have h : ∃ n, z ∈ tn n := ⟨n, hz⟩
    simp only [hs, h, ↓reduceDIte]
    rw [hdisj _ _ z h.choose_spec hz]
  have hs0 : ∀ z, (∀ n, z ∉ tn n) → s z = s₀ z := fun z hz => by
    have h : ¬ ∃ n, z ∈ tn n := fun ⟨n, hn⟩ => hz n hn
    simp only [hs, h, ↓reduceDIte]
  have hsm : Measurable s := by
    intro F hF
    have h1 : s ⁻¹' F = (⋃ n, tn n ∩ σ (e n) ⁻¹' F) ∪ ((⋃ n, tn n)ᶜ ∩ s₀ ⁻¹' F) := by
      ext z
      by_cases h : ∃ n, z ∈ tn n
      · obtain ⟨n, hn⟩ := h
        have h2 : z ∈ ⋃ n, tn n := mem_iUnion.2 ⟨n, hn⟩
        simp only [mem_preimage, hsn n z hn, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff,
          h2, not_true_eq_false, false_and, or_false]
        exact ⟨fun h => ⟨n, hn, h⟩, fun ⟨m, hm, h⟩ => hdisj _ _ z hm hn ▸ h⟩
      · push Not at h
        simp only [mem_preimage, hs0 z h, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, h,
          false_and, exists_false, not_false_eq_true, true_and, false_or]
    rw [h1]
    refine (MeasurableSet.iUnion fun n => ?_).union
      ((MeasurableSet.iUnion htm).compl.inter (hs₀ hF))
    have h2 := (htm n).subtype_image (hrm n hF)
    have h3 : tn n ∩ σ (e n) ⁻¹' F = Subtype.val '' ((tn n).domRestrict (σ (e n)) ⁻¹' F) := by
      ext z
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨⟨z, h⟩, h', rfl⟩
      · rintro ⟨y, h', rfl⟩
        exact ⟨y.2, h'⟩
    rw [h3]
    exact h2
  refine ⟨s, hsm, fun z hz => ?_, ⋃ n, Bn n \ ⋃ m ∈ Finset.range n, closure (Bn m), ?_, ?_, ?_⟩
  · by_cases h : ∃ n, z ∈ tn n
    · obtain ⟨n, hn⟩ := h
      rw [hsn n z hn]
      exact hσg (e n) z ⟨hn.1.1, hn.2⟩
    · push Not at h
      rw [hs0 z h]
      exact hs₀g z hz
  · exact isOpen_iUnion fun n => (hBno n).sdiff
      ((Finset.range n).finite_toSet.isClosed_biUnion fun m _ => isClosed_closure)
  · -- a point of `X₀` outside the pieces lies on a sphere
    have h1 : ν (⋃ n, frontier (Bn n)) = 0 := measure_iUnion_null fun n => hBn (e n)
    refine measure_mono_null (t := X₀ᶜ ∪ ⋃ n, frontier (Bn n)) (fun z hz => ?_)
      (measure_union_null (by simpa [compl_def] using ae_iff.1 hX₀) h1)
    by_contra hcon
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hcon
    obtain ⟨hzX, hzf⟩ := hcon
    have hex := hcov z hzX
    refine hz (mem_iUnion.2 ⟨Nat.find hex, Nat.find_spec hex, fun hcl => ?_⟩)
    obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.1 hcl
    have h2 : z ∉ Bn m := Nat.find_min hex (Finset.mem_range.1 hm)
    exact hzf (mem_iUnion.2 ⟨m, by rw [(hBno m).frontier_eq]; exact ⟨hzm, h2⟩⟩)
  · rintro z ⟨hz, hzC⟩
    obtain ⟨n, hzn, hzc⟩ := mem_iUnion.1 hz
    set V : Set Z := Bn n \ ⋃ m ∈ Finset.range n, closure (Bn m) with hV
    have hVo : IsOpen V := (hBno n).sdiff
      ((Finset.range n).finite_toSet.isClosed_biUnion fun m _ => isClosed_closure)
    have hVt : V ∩ C ⊆ tn n := fun y hy => ⟨⟨hy.1.1, fun h => hy.1.2 (by
      obtain ⟨m, hm, hym⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨m, hm, subset_closure hym⟩)⟩, hy.2⟩
    have h1 : ContinuousWithinAt s (V ∩ C) z :=
      (((hσc (e n)) z ⟨hzn, hzC⟩).mono fun y hy => ⟨(hVt hy).1.1, hy.2⟩).congr
        (fun y hy => hsn n y (hVt hy)) (hsn n z (hVt ⟨⟨hzn, hzc⟩, hzC⟩))
    refine h1.mono_of_mem_nhdsWithin ?_
    refine mem_nhdsWithin.2 ⟨V, hVo, ⟨hzn, hzc⟩, fun y hy => ⟨hy.1, hy.2.2⟩⟩

end Sat9Sec
end RationalBilliards
