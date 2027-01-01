/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.ComponentIndex
import RationalBilliards.MarkedCover.CoverStructure

/-!
# Lemma 7.2 for a developing map: Borel completeness and Borel evaluation

For a developing map `dev : Mt → V × V` that is a local homeomorphism onto the area-one locus (tex
768–769, 2202–2203): the second row has convex horizontal slices (`slices`), so the component index
of `Sec07_Leaves/ComponentIndex.lean` applies; the points on complete components form a `G_δ` set
(`isGδ_isCpl`,
tex 2249–2257); and the evaluation of a complete component at its section coordinates is Borel
(Lemma 7.2).
-/

open Set Filter Topology MeasureTheory

set_option linter.unusedSectionVars false

namespace RationalBilliards
namespace Sat9Top

open Thm18

variable {V : VModel} {Mt : Type} [TopologicalSpace Mt] [T2Space Mt]
  {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}

/-- (G) `dev` is a local homeomorphism onto the area-one locus of `V × V` (tex 768–769, 777). -/
structure IsDev (V : VModel) (dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)) : Prop where
  /-- continuity -/
  cont : Continuous dev
  /-- "Unit area means `Ω(x, y) = 1`" (tex 777) -/
  area : ∀ p, V.Ωf (dev p).1 (dev p).2 = 1
  /-- period coordinates (tex 768–769) -/
  loc : IsLocalHomeomorph fun p : Mt =>
    (⟨dev p, area p⟩ : {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1})

/-- (D) the component of `p`: the connected component in the fibre of the second row -/
noncomputable abbrev Cc (V : VModel) (dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)) (p : Mt) :
    Set Mt :=
  fibComp (fun r => (dev r).2) p

/-- (D) `p` lies on a complete component (tex 2207–2218) -/
def IsCpl (V : VModel) (dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)) (p : Mt) : Prop :=
  (∀ w, V.Ωf w (dev p).2 = 0 → ∃ q ∈ Cc V dev p, dev q = ((dev p).1 + w, (dev p).2)) ∧
    InjOn dev (Cc V dev p)

/-- the pairing is continuous -/
lemma cont_Ω (V : VModel) :
    Continuous fun z : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) => V.Ωf z.1 z.2 := by
  have habs : Continuous V.absP := LinearMap.continuous_of_finiteDimensional _
  simp only [VModel.Ωf_apply]
  exact (habs.comp continuous_fst).dotProduct
    (Continuous.matrix_mulVec continuous_const (habs.comp continuous_snd))

/-- the area-one locus -/
abbrev H (V : VModel) := {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1}

set_option maxHeartbeats 1600000 in
/-- **Convex horizontal slices** (tex 2355): the second row satisfies `Slices`. -/
theorem slices (h𝒟 : IsDev V dev) : Slices fun r => (dev r).2 := by
  classical
  intro p W hW
  obtain ⟨E, hpE, hfE⟩ := h𝒟.loc p
  have hEd : ∀ q, (E q).1 = dev q := fun q => by rw [← hfE]
  obtain ⟨W', hW'W, hW'o, hpW'⟩ := mem_nhds_iff.1 hW
  have hO : IsOpen (E '' (E.source ∩ W')) :=
    E.isOpen_image_of_subset_source (E.open_source.inter hW'o) inter_subset_left
  obtain ⟨B, hB, hBO⟩ := isOpen_induced_iff.1 hO
  have hBO' : ∀ z : H V, z.1 ∈ B ↔ z ∈ E '' (E.source ∩ W') := fun z => by rw [← hBO]; rfl
  have hpB : dev p ∈ B := by
    rw [← hEd]; exact (hBO' _).2 ⟨p, ⟨hpE, hpW'⟩, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hB _ hpB
  have hball' : ∀ x y, x ∈ Metric.ball (dev p).1 r → y ∈ Metric.ball (dev p).2 r →
      (x, y) ∈ B := fun x y hx hy => hball (by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hx hy)
  -- the section of the second row
  set x₀ := (dev p).1 with hx₀
  set y₀ := (dev p).2 with hy₀
  let l : (Fin V.dV → ℝ) → ℝ := fun y => V.Ωf x₀ y
  have hl : Continuous l := (cont_Ω V).comp (continuous_const.prodMk continuous_id)
  have hl0 : l y₀ = 1 := h𝒟.area p
  have hgc : ContinuousAt (fun y => (l y)⁻¹ • x₀) y₀ :=
    (hl.continuousAt.inv₀ (by rw [hl0]; exact one_ne_zero)).smul continuousAt_const
  have h1 : ∀ᶠ y in 𝓝 y₀, l y ≠ 0 ∧ (l y)⁻¹ • x₀ ∈ Metric.ball x₀ r := by
    refine (hl.continuousAt.eventually_ne (by rw [hl0]; exact one_ne_zero)).and
      (hgc.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_))
    rw [hl0, inv_one, one_smul]; exact Metric.mem_ball_self hr
  obtain ⟨r', hr', hr'b⟩ := Metric.mem_nhds_iff.1 h1
  set ρ := min r r' with hρ
  have hρ0 : 0 < ρ := lt_min hr hr'
  have hρy : ∀ y ∈ Metric.ball y₀ ρ, y ∈ Metric.ball y₀ r ∧ l y ≠ 0 ∧
      (l y)⁻¹ • x₀ ∈ Metric.ball x₀ r := fun y hy =>
    ⟨Metric.ball_subset_ball (min_le_left _ _) hy, hr'b (Metric.ball_subset_ball
      (min_le_right _ _) hy)⟩
  let τ : (Fin V.dV → ℝ) → H V := fun y =>
    if h : l y ≠ 0 then ⟨((l y)⁻¹ • x₀, y), by
      rw [LinearMap.map_smul₂, smul_eq_mul]; exact inv_mul_cancel₀ h⟩ else E p
  have hτ : ∀ y, l y ≠ 0 → (τ y).1 = ((l y)⁻¹ • x₀, y) := fun y hy => by
    simp only [τ, dite_eq_left hy]
  let U : Set Mt := {q | q ∈ E.source ∧ (dev q).1 ∈ Metric.ball x₀ r ∧ (dev q).2 ∈ Metric.ball y₀ ρ}
  -- points of the chart over a box
  have hbox : ∀ z : H V, z.1.1 ∈ Metric.ball x₀ r → z.1.2 ∈ Metric.ball y₀ ρ →
      z ∈ E.target ∧ E.symm z ∈ U ∧ dev (E.symm z) = z.1 := by
    intro z hz1 hz2
    obtain ⟨q, hq, hqz⟩ := (hBO' z).1 (hball' _ _ hz1 (hρy _ hz2).1)
    have hzt : z ∈ E.target := hqz ▸ E.map_source hq.1
    have hd : dev (E.symm z) = z.1 := by rw [← hEd, E.right_inv hzt]
    exact ⟨hzt, ⟨E.map_target hzt, by rw [hd]; exact hz1, by rw [hd]; exact hz2⟩, hd⟩
  have himg : (fun r => (dev r).2) '' U = Metric.ball y₀ ρ := by
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hq.2.2
    · intro hy
      have h2 := hρy y hy
      obtain ⟨-, h3, h4⟩ := hbox (τ y) (by rw [hτ y h2.2.1]; exact h2.2.2)
        (by rw [hτ y h2.2.1]; exact hy)
      exact ⟨_, h3, by show (dev _).2 = y; rw [h4, hτ y h2.2.1]⟩
  refine ⟨U, ?_, ⟨hpE, Metric.mem_ball_self hr, Metric.mem_ball_self hρ0⟩, ?_, ?_, ?_,
    fun y => E.symm (τ y), ?_, ?_⟩
  · exact E.open_source.inter ((Metric.isOpen_ball.preimage (continuous_fst.comp h𝒟.cont)).inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp h𝒟.cont)))
  · rintro q ⟨hq, hq1, hq2⟩
    have h2 : E q ∈ E '' (E.source ∩ W') := (hBO' _).1 (by
      rw [hEd]; exact hball' _ _ hq1 (hρy _ hq2).1)
    obtain ⟨q', hq', he⟩ := h2
    exact hW'W (E.injOn hq'.1 hq he ▸ hq'.2)
  · rw [himg]; exact Metric.isOpen_ball
  · intro y
    by_cases hy : y ∈ Metric.ball y₀ ρ
    · let Pl : Set (Fin V.dV → ℝ) := Metric.ball x₀ r ∩ {x | V.Ωf.flip y x = 1}
      have hconv : Convex ℝ Pl :=
        (convex_ball _ _).inter (convex_hyperplane (LinearMap.isLinear _) 1)
      have : PreconnectedSpace Pl := Subtype.preconnectedSpace hconv.isPreconnected
      let σ : Pl → H V := fun x => ⟨(x.1, y), x.2.2⟩
      have hσ : Continuous σ :=
        (continuous_subtypeVal.prodMk continuous_const).subtype_mk _
      have hc : Continuous fun x : Pl => E.symm (σ x) :=
        E.continuousOn_symm.comp_continuous hσ fun x => (hbox (σ x) x.2.1 hy).1
      convert isPreconnected_range hc using 1
      ext q
      constructor
      · rintro ⟨hq, hqy⟩
        have hqy' : (dev q).2 = y := hqy
        refine ⟨⟨(dev q).1, hq.2.1, by
          show V.Ωf (dev q).1 y = 1; rw [← hqy']; exact h𝒟.area q⟩, ?_⟩
        have h3 : σ ⟨(dev q).1, hq.2.1, by
            show V.Ωf (dev q).1 y = 1; rw [← hqy']; exact h𝒟.area q⟩ = E q :=
          Subtype.ext (by rw [hEd]; exact Prod.ext rfl hqy'.symm)
        show E.symm (σ _) = q
        rw [h3, E.left_inv hq.1]
      · rintro ⟨x, rfl⟩
        obtain ⟨-, h3, h4⟩ := hbox (σ x) x.2.1 hy
        exact ⟨h3, by show (dev (E.symm (σ x))).2 = y; rw [h4]⟩
    · convert isPreconnected_empty using 1
      rw [eq_empty_iff_forall_notMem]
      rintro q ⟨hq, hqy⟩
      exact hy ((show (dev q).2 = y from hqy) ▸ hq.2.2)
  · rw [himg]
    refine E.continuousOn_symm.comp ?_ fun y hy => (hbox (τ y) (by
      rw [hτ y (hρy y hy).2.1]; exact (hρy y hy).2.2) (by
      rw [hτ y (hρy y hy).2.1]; exact hy)).1
    have h5 : ContinuousOn (Subtype.val ∘ τ) (Metric.ball y₀ ρ) := by
      refine ContinuousOn.congr (f := fun y => ((l y)⁻¹ • x₀, y)) ?_ fun y hy =>
        hτ y (hρy y hy).2.1
      exact ((hl.continuousOn.inv₀ fun y hy => (hρy y hy).2.1).smul continuousOn_const).prodMk
        continuousOn_id
    exact fun y hy => tendsto_subtype_rng.2 (h5 y hy)
  · rw [himg]
    intro y hy
    have h2 := hρy y hy
    obtain ⟨-, h3, h4⟩ := hbox (τ y) (by rw [hτ y h2.2.1]; exact h2.2.2)
      (by rw [hτ y h2.2.1]; exact hy)
    exact ⟨h3, by show (dev _).2 = y; rw [h4, hτ y h2.2.1]⟩

/-- the developing map is locally injective -/
theorem isLocallyInjective_dev (h𝒟 : IsDev V dev) : IsLocallyInjective dev := by
  refine isLocallyInjective_iff_nhds.2 fun p => ?_
  obtain ⟨E, hE, hdE⟩ := h𝒟.loc p
  refine ⟨E.source, E.open_source.mem_nhds hE, fun q hq q' hq' h => E.injOn hq hq' ?_⟩
  rw [← hdE]
  exact Subtype.ext h

/-- **A global section gives a complete component** ("Its image is closed in the fiber as well …
Connectedness now identifies the image with exactly the component of `p`", tex 2242–2247). -/
theorem complete_of_section (h𝒟 : IsDev V dev) (p : Mt)
    (Φ : (Fin V.dV → ℝ) → Mt) (hΦc : ContinuousOn Φ {v | V.Ωf v (dev p).2 = 0})
    (hΦ0 : Φ 0 = p)
    (hΦd : ∀ v, V.Ωf v (dev p).2 = 0 → dev (Φ v) = ((dev p).1 + v, (dev p).2)) :
    IsCpl V dev p := by
  set Y : Set (Fin V.dV → ℝ) := {v | V.Ωf v (dev p).2 = 0} with hY
  have hYc : IsPreconnected Y := by
    have h1 : Convex ℝ Y := by
      have : Y = (LinearMap.ker (V.Ωf.flip (dev p).2) : Set _) := rfl
      rw [this]; exact Submodule.convex _
    exact h1.isPreconnected
  have h0Y : (0 : Fin V.dV → ℝ) ∈ Y := by simp [hY]
  set F : Set Mt := {r | (dev r).2 = (dev p).2} with hF
  set C : Set Mt := connectedComponentIn F p with hC
  have hpF : p ∈ F := rfl
  have hcY : ∀ q ∈ F, (dev q).1 - (dev p).1 ∈ Y := by
    intro q hq
    have h1 := h𝒟.area q
    rw [show (dev q).2 = (dev p).2 from hq] at h1
    show V.Ωf ((dev q).1 - (dev p).1) (dev p).2 = 0
    rw [map_sub, LinearMap.sub_apply, h1, h𝒟.area, sub_self]
  -- every point of the component is the value of the section at its displacement
  have key : ∀ q ∈ C, Φ ((dev q).1 - (dev p).1) = q := by
    have hsub : C ⊆ F := connectedComponentIn_subset _ _
    refine (T2Space.isSeparatedMap dev).eqOn_of_comp_eqOn (isLocallyInjective_dev h𝒟)
      isPreconnected_connectedComponentIn ?_ continuousOn_id ?_ (mem_connectedComponentIn hpF) ?_
    · exact hΦc.comp ((continuous_fst.comp h𝒟.cont).sub continuous_const).continuousOn
        fun q hq => hcY q (hsub hq)
    · intro q hq
      show dev (Φ _) = dev q
      rw [hΦd _ (hcY q (hsub hq)), add_sub_cancel]
      exact Prod.ext rfl (hsub hq).symm
    · show Φ _ = p
      rw [sub_self, hΦ0]
  refine ⟨fun w hw => ⟨Φ w, ?_, hΦd w hw⟩, fun q hq q' hq' h => ?_⟩
  · refine mem_fibComp_of_preconn (π := fun r => (dev r).2) (hYc.image Φ hΦc) ⟨0, h0Y, hΦ0⟩
      ⟨w, hw, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    show (dev (Φ v)).2 = _
    rw [hΦd v hv]
  · rw [← key q hq, ← key q' hq', h]

/-- (D) the developing map has a continuous section through `p` over the displacements `w ∈ y^⊥` of
norm less than `R` -/
def HasSection (V : VModel) (dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)) (p : Mt) (R : ℝ) : Prop :=
  ∃ σ : (Fin V.dV → ℝ) → Mt,
    ContinuousOn σ {v | ‖v‖ < R ∧ V.Ωf v (dev p).2 = 0} ∧ σ 0 = p ∧
    ∀ v, ‖v‖ < R → V.Ωf v (dev p).2 = 0 → dev (σ v) = ((dev p).1 + v, (dev p).2)

/-- **Sections over balls of every integer radius give a complete component** ("Gluing over integer
radii gives an injective local homeomorphism", tex 2239–2242). -/
theorem complete_of_balls (h𝒟 : IsDev V dev) (p : Mt)
    (h : ∀ n : ℕ, HasSection V dev p (n + 1)) : IsCpl V dev p := by
  choose σ hσc hσ0 hσd using h
  let D : ℕ → Set (Fin V.dV → ℝ) := fun n => {v | ‖v‖ < (n : ℝ) + 1 ∧ V.Ωf v (dev p).2 = 0}
  have hDc : ∀ n, IsPreconnected (D n) := fun n => by
    have h1 : D n = Metric.ball 0 ((n : ℝ) + 1) ∩
        (LinearMap.ker (V.Ωf.flip (dev p).2) : Set _) := by
      ext v; simp [D, LinearMap.mem_ker]
    rw [h1]
    exact ((convex_ball _ _).inter (Submodule.convex _)).isPreconnected
  have hD0 : ∀ n, (0 : Fin V.dV → ℝ) ∈ D n := fun n => ⟨by simp; positivity, by simp⟩
  have hmono : ∀ {a b : ℕ}, a ≤ b → D a ⊆ D b := fun h v hv =>
    ⟨hv.1.trans_le (by gcongr), hv.2⟩
  -- "Any two such maps agree on the smaller ball" (tex 2239–2241)
  have hag : ∀ {a b : ℕ}, a ≤ b → EqOn (σ a) (σ b) (D a) := by
    intro a b hab
    refine (T2Space.isSeparatedMap dev).eqOn_of_comp_eqOn (isLocallyInjective_dev h𝒟) (hDc a)
      (hσc a) ((hσc b).mono (hmono hab)) (fun v hv => ?_) (hD0 a) (by rw [hσ0, hσ0])
    show dev (σ a v) = dev (σ b v)
    rw [hσd a v hv.1 hv.2, hσd b v (hmono hab hv).1 hv.2]
  let N : (Fin V.dV → ℝ) → ℕ := fun v => ⌈‖v‖⌉₊
  have hN : ∀ v, V.Ωf v (dev p).2 = 0 → v ∈ D (N v) := fun v hv =>
    ⟨(Nat.le_ceil _).trans_lt (lt_add_one _), hv⟩
  refine complete_of_section h𝒟 p (fun v => σ (N v) v) ?_ (hσ0 _)
    fun v hv => hσd _ v (hN v hv).1 hv
  intro v hv
  have h1 := (hσc (N v)) v (hN v hv)
  have hn : ∀ᶠ u in 𝓝[{v | V.Ωf v (dev p).2 = 0}] v, u ∈ D (N v) := by
    have h2 : ∀ᶠ u in 𝓝 v, ‖u‖ < (N v : ℝ) + 1 :=
      continuous_norm.continuousAt.eventually_lt_const (hN v hv).1
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with u hu1 hu2
    exact ⟨hu1, hu2⟩
  have h3 : ContinuousWithinAt (σ (N v)) {v | V.Ωf v (dev p).2 = 0} v :=
    h1.mono_of_mem_nhdsWithin hn
  refine h3.congr_of_eventuallyEq ?_ rfl
  filter_upwards [hn, self_mem_nhdsWithin] with u hu1 hu2
  rcases le_total (N u) (N v) with h | h
  · exact hag h (hN u hu2)
  · exact (hag h hu1).symm

/-- a complete point has sections over balls of every radius -/
theorem hasSection_of_isCpl (h𝒟 : IsDev V dev) {p : Mt} (hp : IsCpl V dev p) (R : ℝ) :
    HasSection V dev p R := by
  classical
  have : Nonempty Mt := ⟨p⟩
  choose! σ hσC hσd using hp.1
  have hinj := hp.2
  refine ⟨σ, ContinuousOn.mono (s := {v | V.Ωf v (dev p).2 = 0}) ?_ fun v hv => hv.2, ?_,
    fun v _ hv => hσd v hv⟩
  · intro v₀ hv₀
    refine fun O hO => ?_
    obtain ⟨U, hUo, hpU, hUO, -, hsl, -⟩ := slices h𝒟 (σ v₀) O hO
    obtain ⟨E, hE, hfE⟩ := h𝒟.loc (σ v₀)
    have hEd : ∀ q, (E q).1 = dev q := fun q => by rw [← hfE]
    have ho : IsOpen (E '' (E.source ∩ U)) :=
      E.isOpen_image_of_subset_source (E.open_source.inter hUo) inter_subset_left
    obtain ⟨B, hB, hBO⟩ := isOpen_induced_iff.1 ho
    have hBO' : ∀ z : H V, z.1 ∈ B ↔ z ∈ E '' (E.source ∩ U) := fun z => by rw [← hBO]; rfl
    have h0 : ((dev p).1 + v₀, (dev p).2) ∈ B := by
      rw [← hσd v₀ hv₀, ← hEd]; exact (hBO' _).2 ⟨_, ⟨hE, hpU⟩, rfl⟩
    have h1 : ∀ᶠ v in 𝓝 v₀, ((dev p).1 + v, (dev p).2) ∈ B :=
      ((continuous_const.add continuous_id).prodMk continuous_const).continuousAt.preimage_mem_nhds
        (hB.mem_nhds h0)
    show ∀ᶠ v in 𝓝[_] v₀, σ v ∈ O
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with v hv hvY
    have hvY' : V.Ωf v (dev p).2 = 0 := hvY
    obtain ⟨q, hq, hqe⟩ := (hBO' ⟨((dev p).1 + v, (dev p).2), by
      rw [LinearMap.map_add₂, hvY', add_zero, h𝒟.area]⟩).1 hv
    have hqd : dev q = ((dev p).1 + v, (dev p).2) := by rw [← hEd, hqe]
    have hq2 : (dev q).2 = (dev (σ v₀)).2 := by rw [hqd, hσd v₀ hv₀]
    have hqC : q ∈ Cc V dev p := by
      have h2 : q ∈ Cc V dev (σ v₀) := mem_fibComp_of_preconn (hsl (dev (σ v₀)).2) ⟨hpU, rfl⟩
        ⟨hq.2, hq2⟩ fun r hr => hr.2
      rwa [Cc, fibComp_eq (hσC v₀ hv₀)] at h2
    rw [hinj (hσC v hvY') hqC (by rw [hσd v hvY', hqd])]
    exact hUO hq.2
  · have h0 : V.Ωf 0 (dev p).2 = 0 := by simp
    exact hinj (hσC 0 h0) (mem_fibComp_self p) (by rw [hσd 0 h0, add_zero])

/-- **Having a section over a ball larger than `R` is an open condition** ("Requiring this domain to
contain the whole closed ball of radius `m` over `p` is an open condition in `p`, by compactness in
a local trivialization", tex 2251–2254). -/
theorem isOpen_hasSection (h𝒟 : IsDev V dev) (R : ℝ) :
    IsOpen {p : Mt | ∃ R' > R, HasSection V dev p R'} := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨R', hR', σ, hσc, hσ0, hσd⟩
  by_cases hR0 : R < 0
  · refine Filter.mem_of_superset univ_mem fun q _ => ⟨0, hR0, fun _ => q, continuousOn_const, rfl,
      fun v hv => absurd hv (not_lt.2 (norm_nonneg _))⟩
  rw [not_lt] at hR0
  obtain ⟨R₁, hR₁, hR₁'⟩ := exists_between hR'
  have hR₁0 : 0 ≤ R₁ := hR0.trans hR₁.le
  let H := {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1}
  let F : Mt → H := fun p => ⟨dev p, h𝒟.area p⟩
  have hF : IsLocalHomeomorph F := h𝒟.loc
  -- the compact image of the closed ball
  set Bc : Set (Fin V.dV → ℝ) := Metric.closedBall 0 R₁ ∩ {v | V.Ωf v (dev p).2 = 0} with hBc
  have hcl : IsClosed {v : Fin V.dV → ℝ | V.Ωf v (dev p).2 = 0} :=
    isClosed_eq (V.Ωf.flip (dev p).2).continuous_of_finiteDimensional continuous_const
  have hBcc : IsCompact Bc := (isCompact_closedBall 0 R₁).inter_right hcl
  have hBs : Bc ⊆ {v | ‖v‖ < R' ∧ V.Ωf v (dev p).2 = 0} := fun v hv =>
    ⟨(mem_closedBall_zero_iff.1 hv.1).trans_lt hR₁', hv.2⟩
  have hKc : IsCompact (σ '' Bc) := hBcc.image_of_continuousOn (hσc.mono hBs)
  have hinj : InjOn F (σ '' Bc) := by
    rintro _ ⟨v, hv, rfl⟩ _ ⟨v', hv', rfl⟩ h
    have h1 : dev (σ v) = dev (σ v') := congrArg Subtype.val h
    rw [hσd v (hBs hv).1 hv.2, hσd v' (hBs hv').1 hv'.2, Prod.mk.injEq] at h1
    rw [add_left_cancel h1.1]
  obtain ⟨t, hto, hct, htinj⟩ := hinj.exists_isOpen_superset hKc
    (fun r _ => hF.continuous.continuousAt) (fun r _ => by
      obtain ⟨E, hE, hEF⟩ := hF r
      exact ⟨E.source, E.open_source.mem_nhds hE, by rw [hEF]; exact E.injOn⟩)
  have : Nonempty Mt := ⟨p⟩
  let τ : H → Mt := Function.invFunOn F t
  have hτ : LeftInvOn τ F t := htinj.leftInvOn_invFunOn
  have hTo : IsOpen (F '' t) := hF.isOpenMap t hto
  have hτc : ContinuousOn τ (F '' t) :=
    (hF.isOpenMap.domRestrict hto).continuousOn_image_of_leftInvOn hτ
  have hτF : ∀ z ∈ F '' t, F (τ z) = z := by rintro _ ⟨r, hr, rfl⟩; rw [hτ hr]
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 hTo
  have hOt' : ∀ z : H, z.1 ∈ O ↔ z ∈ F '' t := fun z => by rw [← hOt]; rfl
  have h0B : (0 : Fin V.dV → ℝ) ∈ Bc := ⟨by simpa using hR₁0, by simp⟩
  have hpt : p ∈ t := hct ⟨0, h0B, hσ0⟩
  -- the closed ball at a nearby point: displacements with small pairing stay near the plane
  have hΩc : Continuous fun z : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) => V.Ωf z.1 z.2 := cont_Ω V
  have h1 : ∀ᶠ q in 𝓝 p, ∀ v ∈ Metric.closedBall (0 : Fin V.dV → ℝ) R₁,
      V.Ωf v (dev q).2 = 0 → ((dev q).1 + v, (dev q).2) ∈ O := by
    refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun v hv => ?_
    by_cases hvy : V.Ωf v (dev p).2 = 0
    · have h2 : ((dev p).1 + v, (dev p).2) ∈ O := by
        have h3 := (hOt' (F (σ v))).2 ⟨σ v, hct ⟨v, ⟨hv, hvy⟩, rfl⟩, rfl⟩
        have h4 : (F (σ v)).1 = ((dev p).1 + v, (dev p).2) := hσd v (hBs ⟨hv, hvy⟩).1 hvy
        rwa [h4] at h3
      have h5 : Continuous fun z : Mt × (Fin V.dV → ℝ) =>
          ((dev z.1).1 + z.2, (dev z.1).2) := by
        have := h𝒟.cont
        fun_prop
      filter_upwards [h5.continuousAt.preimage_mem_nhds (hO.mem_nhds h2)] with z hz _
      exact hz
    · have h5 : Continuous fun z : Mt × (Fin V.dV → ℝ) => V.Ωf z.2 (dev z.1).2 :=
        hΩc.comp (continuous_snd.prodMk (continuous_snd.comp (h𝒟.cont.comp continuous_fst)))
      filter_upwards [h5.continuousAt.eventually_ne hvy] with z hz h
      exact absurd h hz
  filter_upwards [h1, hto.mem_nhds hpt] with q hq hqt
  refine ⟨R₁, hR₁, ?_⟩
  obtain ⟨s, hs⟩ : ∃ s : (Fin V.dV → ℝ) → H, ∀ v, V.Ωf v (dev q).2 = 0 →
      (s v).1 = ((dev q).1 + v, (dev q).2) := by
    classical
    refine ⟨fun v => if hv : V.Ωf v (dev q).2 = 0 then ⟨((dev q).1 + v, (dev q).2), by
      rw [LinearMap.map_add₂, hv, add_zero, h𝒟.area]⟩ else F q, fun v hv => ?_⟩
    simp only [hv, ↓reduceDIte]
  have hst : ∀ v, ‖v‖ < R₁ → V.Ωf v (dev q).2 = 0 → s v ∈ F '' t := fun v hv hvy => by
    rw [← hOt', hs v hvy]
    exact hq v (mem_closedBall_zero_iff.2 hv.le) hvy
  have hsc : ContinuousOn s {v | ‖v‖ < R₁ ∧ V.Ωf v (dev q).2 = 0} := by
    have h6 : ContinuousOn (Subtype.val ∘ s) {v | ‖v‖ < R₁ ∧ V.Ωf v (dev q).2 = 0} :=
      ContinuousOn.congr (f := fun v => ((dev q).1 + v, (dev q).2))
        ((continuous_const.add continuous_id).prodMk continuous_const).continuousOn
        fun v hv => hs v hv.2
    exact fun v hv => tendsto_subtype_rng.2 (h6 v hv)
  refine ⟨fun v => τ (s v), hτc.comp hsc fun v hv => hst v hv.1 hv.2, ?_, ?_⟩
  · have h7 : s 0 = F q := by
      refine Subtype.ext ?_
      rw [hs 0 (by rw [map_zero, LinearMap.zero_apply]), add_zero]
    show τ (s 0) = q
    rw [h7, hτ hqt]
  · intro v hv hvy
    have h8 : (F (τ (s v))).1 = (s v).1 := congrArg Subtype.val (hτF _ (hst v hv hvy))
    show dev (τ (s v)) = _
    rw [← hs v hvy, ← h8]

/-- **The points on complete components form a `G_δ` set** ("Intersect over positive integers `m` …
Thus completeness defines a Borel union of entire components", tex 2254–2257). -/
theorem isGδ_isCpl (h𝒟 : IsDev V dev) : IsGδ {p | IsCpl V dev p} := by
  have h : {p | IsCpl V dev p} = ⋂ n : ℕ, {p : Mt | ∃ R' > (n : ℝ), HasSection V dev p R'} := by
    ext p
    simp only [mem_iInter]
    constructor
    · exact fun hp n => ⟨n + 1, lt_add_one _, hasSection_of_isCpl h𝒟 hp _⟩
    · intro hp
      refine complete_of_balls h𝒟 p fun n => ?_
      obtain ⟨R', hR', σ, h1, h2, h3⟩ := hp (n + 1)
      push_cast at hR'
      exact ⟨σ, h1.mono fun v hv => ⟨hv.1.trans hR', hv.2⟩, h2,
        fun v hv => h3 v (hv.trans hR')⟩
  rw [h]
  exact IsGδ.iInter_of_isOpen fun n => isOpen_hasSection h𝒟 n

/-- completeness is a property of the component -/
lemma isCpl_of_mem (h𝒟 : IsDev V dev) {p q : Mt} (h : q ∈ Cc V dev p) (hp : IsCpl V dev p) :
    IsCpl V dev q := by
  have h2 : (dev q).2 = (dev p).2 := fibComp_fiber (π := fun r => (dev r).2) h
  have hC : Cc V dev q = Cc V dev p := fibComp_eq h
  refine ⟨fun w hw => ?_, by rw [hC]; exact hp.2⟩
  obtain ⟨r, hr, hrd⟩ := hp.1 ((dev q).1 - (dev p).1 + w) (by
    rw [h2] at hw
    have h3 := h𝒟.area q
    rw [h2] at h3
    rw [LinearMap.map_add₂, hw, map_sub, LinearMap.sub_apply, h3, h𝒟.area, sub_self, add_zero])
  exact ⟨r, by rw [hC]; exact hr, by rw [hrd, h2]; congr 1; abel⟩

end Sat9Top
end RationalBilliards
