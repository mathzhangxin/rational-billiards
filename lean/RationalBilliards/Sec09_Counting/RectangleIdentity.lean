/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.HitUniformity

/-!
# The strong rectangle identity of a reading by cubes

`RectS λ r`: given the label, the cube coordinate of a reading `r = (V, z)` is uniform on
`[0,1)^p`, for every measurable set of pairs. It is linear in the measure, so it passes from the
section leaves (`rectS_leaf`) to mixtures over components, larger cosets and labels; and it gives
the density of a law read through a section (`RectS.density`, tex 2890–2896, 3658–3673).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas

variable {Y 𝒱 𝒱' : Type*} [MeasurableSpace Y] [MeasurableSpace 𝒱] [MeasurableSpace 𝒱'] {p : ℕ}

/-- the volume of the part of the unit cube at the label `v` in `E` -/
noncomputable def secVol (E : Set (𝒱 × (Fin p → ℝ))) (v : 𝒱) : ℝ≥0∞ :=
  (volume.restrict (Ib p)) (Prod.mk v ⁻¹' E)

lemma measurable_secVol {E : Set (𝒱 × (Fin p → ℝ))} (hE : MeasurableSet E) :
    Measurable (secVol E) := by
  have : IsFiniteMeasure ((volume : Measure (Fin p → ℝ)).restrict (Ib p)) :=
    ⟨by rw [Measure.restrict_apply_univ, volume_Ib]; exact ENNReal.one_lt_top⟩
  exact measurable_measure_prodMk_left hE

instance : IsProbabilityMeasure ((volume : Measure (Fin p → ℝ)).restrict (Ib p)) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_Ib]⟩

/-- **The strong rectangle identity** of a reading `r = (V, z)`: given the label, the cube
coordinate is uniform on `[0,1)^p` ("Given the label at a hit, `z` is uniform on `I`", tex 2945) -/
def RectS (lam : Measure Y) (r : Y → 𝒱 × (Fin p → ℝ)) : Prop :=
  ∀ E, MeasurableSet E → lam (r ⁻¹' E) = ∫⁻ q, secVol E (r q).1 ∂lam

namespace RectS

variable {lam : Measure Y} {r : Y → 𝒱 × (Fin p → ℝ)}

/-- mixtures (components, larger cosets, ergodic labels) -/
theorem of_mixture {ι : Type*} [MeasurableSpace ι] {P : Measure ι} {F : ι → Measure Y}
    (hr : Measurable r) (hF : ∀ E, MeasurableSet E → Measurable fun i => F i E)
    (hmix : ∀ E, MeasurableSet E → lam E = ∫⁻ i, F i E ∂P)
    (h : ∀ᵐ i ∂P, RectS (F i) r) : RectS lam r := by
  intro E hE
  have hFm : AEMeasurable F P := (Measure.measurable_of_measurable_coe F hF).aemeasurable
  have hb : lam = P.bind F := by
    ext S hS; rw [Measure.bind_apply hS hFm, hmix S hS]
  have hm : Measurable fun q => secVol E (r q).1 :=
    (measurable_secVol hE).comp (measurable_fst.comp hr)
  rw [hmix _ (hr hE), hb, Measure.lintegral_bind hFm hm.aemeasurable]
  exact lintegral_congr_ae (h.mono fun i hi => hi E hE)

/-- the reading matters almost everywhere only -/
theorem congr {r' : Y → 𝒱 × (Fin p → ℝ)} (h : RectS lam r) (he : r' =ᵐ[lam] r) :
    RectS lam r' := by
  intro E hE
  have h1 : lam (r' ⁻¹' E) = lam (r ⁻¹' E) := by
    refine measure_congr ?_
    filter_upwards [he] with q hq
    show r' q ∈ E ↔ r q ∈ E
    rw [hq]
  rw [h1, h E hE]
  exact lintegral_congr_ae (he.mono fun q hq => by dsimp only; rw [hq])

/-- a function of the label is a label -/
theorem map_label {f : 𝒱 → 𝒱'} (hf : Measurable f) (h : RectS lam r) :
    RectS lam fun q => (f (r q).1, (r q).2) := by
  intro E hE
  exact h ((fun y : 𝒱 × (Fin p → ℝ) => (f y.1, y.2)) ⁻¹' E)
    (((hf.comp measurable_fst).prodMk measurable_snd) hE)

/-- restriction to a set of labels -/
theorem restrict {R : Set 𝒱} (hr : Measurable r) (hR : MeasurableSet R) (h : RectS lam r) :
    RectS (lam.restrict (r ⁻¹' (R ×ˢ univ))) r := by
  intro E hE
  have hRm : MeasurableSet (r ⁻¹' (R ×ˢ (univ : Set (Fin p → ℝ)))) :=
    hr (hR.prod MeasurableSet.univ)
  rw [Measure.restrict_apply (hr hE), ← preimage_inter,
    h _ (hE.inter (hR.prod MeasurableSet.univ)), ← lintegral_indicator hRm]
  refine lintegral_congr fun q => ?_
  by_cases hq : (r q).1 ∈ R
  · rw [indicator_of_mem (show q ∈ r ⁻¹' (R ×ˢ univ) from ⟨hq, mem_univ _⟩)]
    unfold secVol
    congr 1
    ext z; simp [hq]
  · rw [indicator_of_notMem (show q ∉ r ⁻¹' (R ×ˢ univ) from fun h => hq h.1)]
    unfold secVol
    have : Prod.mk (r q).1 ⁻¹' (E ∩ R ×ˢ (univ : Set (Fin p → ℝ))) = ∅ := by
      ext z; simp [hq]
    rw [this, measure_empty]

/-- image of the base measure: if `r = r' ∘ T` -/
theorem of_map {Y' : Type*} [MeasurableSpace Y'] {T : Y → Y'} (hT : Measurable T)
    {r' : Y' → 𝒱 × (Fin p → ℝ)} (hr' : Measurable r') (h : RectS (lam.map T) r') :
    RectS lam (r' ∘ T) := by
  intro E hE
  have h1 := h E hE
  have hm : Measurable fun q => secVol E (r' q).1 :=
    (measurable_secVol hE).comp (measurable_fst.comp hr')
  rw [Measure.map_apply hT (hr' hE), lintegral_map hm hT] at h1
  exact h1

/-- and conversely -/
theorem map {Y' : Type*} [MeasurableSpace Y'] {T : Y → Y'} (hT : Measurable T)
    {r' : Y' → 𝒱 × (Fin p → ℝ)} (hr' : Measurable r') (h : RectS lam (r' ∘ T)) :
    RectS (lam.map T) r' := by
  intro E hE
  have hm : Measurable fun q => secVol E (r' q).1 :=
    (measurable_secVol hE).comp (measurable_fst.comp hr')
  rw [Measure.map_apply hT (hr' hE), lintegral_map hm hT]
  exact h E hE

/-- the law of the reading is the product of the law of the label and the volume of the cube -/
theorem map_eq_prod (hr : Measurable r) (h : RectS lam r)
    [SFinite (lam.map fun q => (r q).1)] :
    lam.map r = (lam.map fun q => (r q).1).prod (volume.restrict (Ib p)) := by
  ext E hE
  have hV : Measurable fun q => (r q).1 := measurable_fst.comp hr
  rw [Measure.map_apply hr hE, h E hE, Measure.prod_apply hE]
  exact (lintegral_map (measurable_secVol hE) hV).symm

/-- the closed cube -/
theorem _root_.RationalBilliards.Sat10Inc.restrict_Icc_eq :
    (volume : Measure (Fin p → ℝ)).restrict (Icc 0 1) = volume.restrict (Ib p) := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.restrict_apply ht, volume_inter_Icc_eq]

/-- **the field `hflatU`** (`GeomAtlas.FlatLaw`) for a finite measure -/
theorem flatLaw [IsFiniteMeasure lam] (hr : Measurable r) (h : RectS lam r) :
    FlatLaw lam (fun q => (r q).1) fun q => (r q).2 := by
  unfold FlatLaw
  rw [restrict_Icc_eq]
  exact h.map_eq_prod hr

end RectS

/-! ## The identity on a section leaf -/

section Leaf

variable {n : ℕ} {fr : Fin p → Fin n → ℝ} {L : ℝ}

/-- `‖w‖` is bounded by `‖w₀‖` up to a constant: compactness of the cubes over a bounded set of
base points -/
lemma preimage_ball_subset (R : ℝ) :
    w0f fr L ⁻¹' Metric.closedBall 0 R ⊆
      Metric.closedBall 0 (R + |L| * ∑ k, ‖fr k‖) := by
  intro w hw
  rw [mem_preimage, mem_closedBall_zero_iff] at hw
  rw [mem_closedBall_zero_iff]
  have h1 : w = w0f fr L w + L • ∑ k, zf fr L w k • fr k := by simp [w0f]
  have h2 : ‖L • ∑ k, zf fr L w k • fr k‖ ≤ |L| * ∑ k, ‖fr k‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg _)
    refine Finset.sum_le_sum fun k _ => ?_
    have hz := zf_mem (fr := fr) (L := L) w k (mem_univ _)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hz.2.le
  calc ‖w‖ = ‖w0f fr L w + L • ∑ k, zf fr L w k • fr k‖ := by rw [← h1]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hw h2)

/-- **The strong rectangle identity on a leaf**: a Radon measure on the section leaf, invariant
along the span of the orthonormal frame, read by the grid cubes of the frame (Lemma 7.4 on one
leaf). -/
theorem rectS_leaf {θ : Measure (Fin n → ℝ)} [IsFiniteMeasureOnCompacts θ]
    (horth : ∀ k l, fr k ⬝ᵥ fr l = if k = l then 1 else 0) (hL : L ≠ 0)
    (hinv : ∀ t : Fin p → ℝ, θ.map (· + sh fr L t) = θ) :
    RectS θ fun w => (w0f fr L w, zf fr L w) := by
  have hr : Measurable fun w => (w0f fr L w, zf fr L w) := measurable_w0f.prodMk measurable_zf
  -- the disjoint shells of base points
  set A : ℕ → Set (Fin n → ℝ) := fun k => disjointed (fun k : ℕ => Metric.closedBall 0 (k : ℝ)) k
    with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    MeasurableSet.disjointed (fun _ => Metric.isClosed_closedBall.measurableSet) k
  have hAsub : ∀ k, A k ⊆ Metric.closedBall 0 (k : ℝ) := fun k => disjointed_subset _ k
  have hAfin : ∀ k, θ (w0f fr L ⁻¹' A k) ≠ ∞ := fun k =>
    ((measure_mono ((preimage_mono (hAsub k)).trans (preimage_ball_subset _))).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne
  have hAU : ⋃ k, A k = univ := by
    rw [hA, iUnion_disjointed, eq_univ_iff_forall]
    intro w
    obtain ⟨k, hk⟩ := exists_nat_ge ‖w‖
    exact mem_iUnion.2 ⟨k, by rwa [mem_closedBall_zero_iff]⟩
  have hAd : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed _
  -- the pieces
  have hpiece : ∀ k, RectS (θ.restrict (w0f fr L ⁻¹' A k)) fun w => (w0f fr L w, zf fr L w) := by
    intro k
    have : IsFiniteMeasure (θ.restrict (w0f fr L ⁻¹' A k)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hAfin k).lt_top⟩
    have hprod : (θ.restrict (w0f fr L ⁻¹' A k)).map (fun w => (w0f fr L w, zf fr L w)) =
        ((θ.restrict (w0f fr L ⁻¹' A k)).map (w0f fr L)).prod (volume.restrict (Ib p)) := by
      symm
      refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply hr (hs.prod ht), Measure.map_apply measurable_w0f hs,
        Measure.restrict_apply ht, mk_preimage_prod,
        Measure.restrict_apply ((measurable_w0f hs).inter (measurable_zf ht)),
        Measure.restrict_apply (measurable_w0f hs), inter_right_comm, ← preimage_inter]
      exact rect horth hL hinv (hAfin k) (hs.inter (hAm k)) inter_subset_right ht
    intro E hE
    rw [← Measure.map_apply hr hE, hprod, Measure.prod_apply hE,
      lintegral_map (measurable_measure_prodMk_left hE) measurable_w0f]
    rfl
  refine RectS.of_mixture (P := Measure.count) (F := fun k => θ.restrict (w0f fr L ⁻¹' A k)) hr
    (fun E _ => measurable_of_countable _) (fun E hE => ?_)
    (Eventually.of_forall hpiece)
  rw [lintegral_count]
  have h1 : E = ⋃ k, E ∩ w0f fr L ⁻¹' A k := by
    rw [← inter_iUnion, ← preimage_iUnion, hAU, preimage_univ, inter_univ]
  conv_lhs => rw [h1]
  rw [measure_iUnion (fun i k hik => ((hAd hik).preimage _).mono inter_subset_right
    inter_subset_right) fun k => hE.inter (measurable_w0f (hAm k))]
  exact tsum_congr fun k => (Measure.restrict_apply hE).symm

/-- **A measure on a section leaf read by cubes along planes that depend on an index** (the index
is trivial for the stage planes `W_ℓ`, the larger coset for the enlarged planes `D̃`, tex
4117–4126): the measure is an integral of leaves, and on almost every leaf there is one orthonormal
frame such that the leaf measure is Radon and invariant along the frame, and the reading is by the
grid cubes of this frame with a label that is a function of the base point of the cube. -/
def LeafRead (θ : Measure (Fin n → ℝ)) (L : ℝ) (r : (Fin n → ℝ) → 𝒱 × (Fin p → ℝ)) : Prop :=
  ∃ (Ix : Type) (_ : MeasurableSpace Ix) (β : Measure Ix) (κ : Ix → Measure (Fin n → ℝ)),
    (∀ E, MeasurableSet E → Measurable fun i => κ i E) ∧
    (∀ E, MeasurableSet E → θ E = ∫⁻ i, κ i E ∂β) ∧
    ∀ᵐ i ∂β, κ i ≠ 0 → IsFiniteMeasureOnCompacts (κ i) ∧
      ∃ (F : Fin p → Fin n → ℝ) (dat : (Fin n → ℝ) → 𝒱),
      (∀ k l, F k ⬝ᵥ F l = if k = l then 1 else 0) ∧ Measurable dat ∧
      (∀ t : Fin p → ℝ, (κ i).map (· + sh F L t) = κ i) ∧
      ∀ᵐ w ∂(κ i), r w = (dat (w0f F L w), zf F L w)

theorem rectS_of_leafRead {θ : Measure (Fin n → ℝ)} (hL : L ≠ 0)
    {r : (Fin n → ℝ) → 𝒱 × (Fin p → ℝ)} (hr : Measurable r) (h : LeafRead θ L r) :
    RectS θ r := by
  obtain ⟨Ix, _, β, κ, h1, h2, h3⟩ := h
  refine RectS.of_mixture hr h1 h2 ?_
  filter_upwards [h3] with i hi
  by_cases h0 : κ i = 0
  · rw [h0]; intro E _; simp
  obtain ⟨hfin, F, dat, horth, hdat, hinv, hread⟩ := hi h0
  exact ((rectS_leaf horth hL hinv).map_label hdat).congr hread

end Leaf

/-! ## The density of hits -/

section Density

variable {lam : Measure Y} {r : Y → 𝒱 × (Fin p → ℝ)}

/-- the labels whose cube has at least the portion `c` in the set `G`, seen through the evaluation
`ev` of the reading -/
def bigLab (ev : 𝒱 × (Fin p → ℝ) → Y) (G : Set Y) (c : ℝ≥0∞) : Set 𝒱 :=
  {v | c ≤ secVol (ev ⁻¹' G) v}

lemma measurableSet_bigLab {ev : 𝒱 × (Fin p → ℝ) → Y} (hev : Measurable ev) {G : Set Y}
    (hG : MeasurableSet G) (c : ℝ≥0∞) : MeasurableSet (bigLab ev G c) :=
  measurable_secVol (hev hG) measurableSet_Ici

/-- **The mass of the labels** ("Its normalizing volume lies between two positive patch
constants", tex 2891–2892): the labels at least the portion `c` of whose cubes lies in `G` have
mass at most `λ(G) / c` -/
theorem RectS.mass_le (hr : Measurable r) (h : RectS lam r) {ev : 𝒱 × (Fin p → ℝ) → Y}
    (hev : Measurable ev) (hre : ∀ᵐ q ∂lam, ev (r q) = q) {G : Set Y} (hG : MeasurableSet G)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) :
    lam (r ⁻¹' (bigLab ev G c ×ˢ univ)) ≤ lam G / c := by
  have hB := measurableSet_bigLab hev hG c
  rw [ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hct), mul_comm]
  have hS : MeasurableSet (r ⁻¹' (bigLab ev G c ×ˢ (univ : Set (Fin p → ℝ)))) :=
    hr (hB.prod MeasurableSet.univ)
  calc c * lam (r ⁻¹' (bigLab ev G c ×ˢ univ))
      = ∫⁻ q, (r ⁻¹' (bigLab ev G c ×ˢ univ)).indicator (fun _ => c) q ∂lam := by
        rw [lintegral_indicator_const hS]
    _ ≤ ∫⁻ q, secVol (ev ⁻¹' G) (r q).1 ∂lam := by
        refine lintegral_mono fun q => ?_
        by_cases hq : q ∈ r ⁻¹' (bigLab ev G c ×ˢ univ)
        · rw [indicator_of_mem hq]; exact hq.1
        · rw [indicator_of_notMem hq]; exact zero_le
    _ = lam (r ⁻¹' (ev ⁻¹' G)) := (h _ (hev hG)).symm
    _ ≤ lam G := by
        refine le_of_eq (measure_congr ?_)
        filter_upwards [hre] with q hq
        show ev (r q) ∈ G ↔ q ∈ G
        rw [hq]

/-- **The density of a law read through a section** (tex 2890–2896, 3658–3673).  `m` is a measure
(the law of the retained earlier points) that is dominated by `λ` when read through `σ`
(`hdom`: the counting lift counts every lift); the labels of the retained points lie in
`bigLab ev G c`, and `λ(G) ≤ M`.  Then the law of `(V, z)` has density at most `M / c` with respect
to `L ⊗ dz`, `L` of mass at most one. -/
theorem RectS.density {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {σ : Ω → Y}
    (hr : Measurable r) (h : RectS lam r) {ev : 𝒱 × (Fin p → ℝ) → Y}
    (hev : Measurable ev) (hre : ∀ᵐ q ∂lam, ev (r q) = q) {G : Set Y} (hG : MeasurableSet G)
    {c M : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ∞) (hM0 : M ≠ 0) (hMt : M ≠ ∞) (hGM : lam G ≤ M)
    (hσ : AEMeasurable σ m) (hdom : ∀ F, MeasurableSet F → m (σ ⁻¹' F) ≤ lam F)
    (hret : ∀ᵐ ω ∂m, (r (σ ω)).1 ∈ bigLab ev G c) :
    ∃ L : Measure 𝒱, L univ ≤ 1 ∧ m.map (fun ω => r (σ ω)) ≤ (M / c) • L.prod volume := by
  have hB := measurableSet_bigLab hev hG c
  set S := r ⁻¹' (bigLab ev G c ×ˢ (univ : Set (Fin p → ℝ))) with hS
  have hSm : MeasurableSet S := hr (hB.prod MeasurableSet.univ)
  have hmass : lam S ≤ M / c := (h.mass_le hr hev hre hG hc0 hct).trans
    (ENNReal.div_le_div_right hGM c)
  have hMc0 : M / c ≠ 0 := ENNReal.div_ne_zero.2 ⟨hM0, hct⟩
  have hMct : M / c ≠ ∞ := (ENNReal.div_lt_top hMt hc0).ne
  have : IsFiniteMeasure (lam.restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hmass.trans_lt hMct.lt_top⟩
  have hV : Measurable fun q => (r q).1 := measurable_fst.comp hr
  set L₀ := (lam.restrict S).map fun q => (r q).1 with hL₀
  refine ⟨(M / c)⁻¹ • L₀, ?_, ?_⟩
  · rw [smul_apply, smul_eq_mul, hL₀, Measure.map_apply hV MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ]
    calc (M / c)⁻¹ * lam S ≤ (M / c)⁻¹ * (M / c) := by gcongr
      _ = 1 := ENNReal.inv_mul_cancel hMc0 hMct
  · have hrS := (h.restrict hr hB).map_eq_prod hr
    rw [Measure.prod_smul_left, smul_smul, ENNReal.mul_inv_cancel hMc0 hMct, one_smul]
    refine Measure.le_iff.2 fun E hE => ?_
    have hrσ : AEMeasurable (fun ω => r (σ ω)) m := hr.comp_aemeasurable hσ
    rw [Measure.map_apply_of_aemeasurable hrσ hE]
    calc m ((fun ω => r (σ ω)) ⁻¹' E) ≤ m (σ ⁻¹' (r ⁻¹' E ∩ S)) := by
          refine measure_mono_ae ?_
          filter_upwards [hret] with ω hω hE'
          exact ⟨hE', hω, mem_univ _⟩
      _ ≤ lam (r ⁻¹' E ∩ S) := hdom _ ((hr hE).inter hSm)
      _ = (lam.restrict S).map r E := by
          rw [Measure.map_apply hr hE, Measure.restrict_apply (hr hE)]
      _ = (L₀.prod (volume.restrict (Ib p))) E := by rw [hS, hrS]
      _ ≤ (L₀.prod volume) E := by
          rw [Measure.prod_apply hE, Measure.prod_apply hE]
          exact lintegral_mono fun v => Measure.restrict_apply_le _ _

end Density

end Sat10Inc
end RationalBilliards
