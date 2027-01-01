/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.TripleCoverExists

/-!
# Section 13: the area of the triple cover

"Complete the cover, pull back the differential and divide lengths by `√3`, so that `X̃` has area
one" (tex 5101–5102): `IsTripleCover.flatArea_eq`: the two surfaces of a cyclic triple cover have
the same flat area.  Off the zeros every point has a neighbourhood with three disjoint sheets over
it, on each of which `π` multiplies the area by three.
-/

open Set Filter Topology MeasureTheory Dynamics
open scoped ENNReal Manifold

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13
open TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

/-- change of variables for the energy on a set on which the map is injective -/
theorem energy_piece {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    [BorelSpace X] [IsManifold 𝓘(ℂ) 1 X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [MeasurableSpace Y] [BorelSpace Y] [IsManifold 𝓘(ℂ) 1 Y] {η : OneForm X} {η' : OneForm Y}
    {ν : Measure X} {ν' : Measure Y} (h : IsEnergy η ν) (h' : IsEnergy η' ν') {f : X → Y} {c : ℝ}
    (hc : 0 ≤ c) {z : OpenPartialHomeomorph X ℂ} (hz : z ∈ atlas ℂ X)
    {w : OpenPartialHomeomorph Y ℂ} (hw : w ∈ atlas ℂ Y) {s : Set X} (hsz : s ⊆ z.source)
    (hsw : ∀ x ∈ s, f x ∈ w.source) (hi : InjOn f s) (hm : MeasurableSet s)
    (hfm : MeasurableSet (f '' s))
    (hD : ∀ u ∈ z.target, z.symm u ∈ s → ∃ D : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun u => w (f (z.symm u))) D u ∧
        |D.det| * ‖η'.coeff w (w (f (z.symm u)))‖ ^ 2 = c * ‖η.coeff z u‖ ^ 2) :
    ν' (f '' s) = ENNReal.ofReal c * ν s := by
  classical
  have hsub : f '' s ⊆ w.source := by rintro _ ⟨x, hx, rfl⟩; exact hsw x hx
  rw [h' w (IsManifold.subset_maximalAtlas hw) _ hsub hfm,
    h z (IsManifold.subset_maximalAtlas hz) _ hsz hm]
  let G : ℂ → ℂ := fun u => w (f (z.symm u))
  have h1 : w '' (f '' s) = G '' (z '' s) := by
    rw [image_image, image_image]
    exact image_congr fun y hy => by simp only [G]; rw [z.left_inv (hsz hy)]
  have h2 : InjOn G (z '' s) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    simp only [G, z.left_inv (hsz hx), z.left_inv (hsz hy)] at e
    rw [hi hx hy (w.injOn (hsw x hx) (hsw y hy) e)]
  have h3 : ∀ u ∈ z '' s, ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt G D u ∧
      |D.det| * ‖η'.coeff w (G u)‖ ^ 2 = c * ‖η.coeff z u‖ ^ 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hD _ (z.map_source (hsz hx)) (by rw [z.left_inv (hsz hx)]; exact hx)
  let G' : ℂ → ℂ →L[ℝ] ℂ := fun u => if hu : u ∈ z '' s then (h3 u hu).choose else 0
  have h4 : ∀ u ∈ z '' s, HasFDerivAt G (G' u) u ∧
      |(G' u).det| * ‖η'.coeff w (G u)‖ ^ 2 = c * ‖η.coeff z u‖ ^ 2 := fun u hu => by
    simp only [G', dite_eq_left hu]; exact (h3 u hu).choose_spec
  rw [h1, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (measurableSet_image z hsz hm)
    (fun u hu => (h4 u hu).1.hasFDerivWithinAt) h2,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun (measurableSet_image z hsz hm) fun u hu => ?_
  have e := congrArg ENNReal.ofReal (h4 u hu).2
  rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_mul hc,
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ofReal_norm] at e
  exact e

section Cover

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {α' : TranslationStructure T₀ q₀ (upOrder κ)} {α : TranslationStructure S₀ p₀ κ}
  {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀}

/-- the derivative of the projection in charts -/
lemma IsTripleCover.det_rel (h : IsTripleCover α' α π τ) {z : OpenPartialHomeomorph (Cx α') ℂ}
    (hz : z ∈ atlas ℂ (Cx α')) {w : OpenPartialHomeomorph (Cx α) ℂ} (hw : w ∈ atlas ℂ (Cx α))
    {u : ℂ} (hu : u ∈ z.target) (hq : Zs α' z u ∉ range q₀)
    (hfu : toC α (π (Zs α' z u)) ∈ w.source) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u => Z α w (π (Zs α' z u))) D u ∧
      |D.det| * ‖(om α).coeff w (Z α w (π (Zs α' z u)))‖ ^ 2 = 3 * ‖(om α').coeff z u‖ ^ 2 := by
  have h0 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 π (Zs α' z u) :=
    h.smooth.contMDiffAt ((isOpen_unmarked q₀).mem_nhds hq)
  have h1 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 := ((contMDiffAt_Z hw hfu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 := HasMFDerivAt.comp u (HasMFDerivAt.comp (Zs α' z u) h2
    (h0.mdifferentiableAt one_ne_zero).hasMFDerivAt) h1
  let D : ℂ →L[ℝ] ℂ := ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z α w) (π (Zs α' z u))).comp
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π (Zs α' z u))).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α' z) u)
  refine ⟨D, h3.hasFDerivAt, ?_⟩
  set b : ℂ := (om α).coeff w (Z α w (π (Zs α' z u))) with hb
  set a : ℂ := (om α').coeff z u with ha
  have key : ∀ v : ℂ, b * D v = ((√3 : ℝ) : ℂ) * a * v := by
    intro v
    let v' : ℂ := (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α' z) u) v
    have e1 := h.form (Zs α' z u) hq v'
    have e2 : α.complexCovector (π (Zs α' z u)) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π (Zs α' z u) v') =
        ((√3 : ℝ) : ℂ) * α'.complexCovector (Zs α' z u) v' := by
      have e3 := congrFun e1 0
      have e4 := congrFun e1 1
      apply Complex.ext
      · rw [Complex.re_ofReal_mul]; exact e3
      · rw [Complex.im_ofReal_mul]; exact e4
    have e5 : α'.complexCovector (Zs α' z u) v' = a * v := by
      rw [cov_coeff hz (Zs_mem hu), mfderiv_Z_Zs hz hu, Z_Zs hu]
    rw [e5, ← mul_assoc] at e2
    rw [← e2]
    exact (cov_coeff hw hfu _).symm
  have e3 : ((ContinuousLinearMap.toSpanSingleton ℂ b).restrictScalars ℝ : ℂ →L[ℝ] ℂ).comp D =
      ((ContinuousLinearMap.toSpanSingleton ℂ (((√3 : ℝ) : ℂ) * a)).restrictScalars ℝ) :=
    ContinuousLinearMap.ext fun v => by
      have := key v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [mul_comm, this, mul_comm v]
  have e4 := congrArg ContinuousLinearMap.det e3
  rw [det_mul_complex] at e4
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp] at e4
  have e5 := det_mul_complex b
  simp only [ContinuousLinearMap.det] at e5
  rw [e5, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (by norm_num)] at e4
  have h5 := congrArg abs e4
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖b‖),
      abs_of_nonneg (show 0 ≤ 3 * ‖a‖ ^ 2 by positivity)] at h5
  rw [mul_comm]; exact h5

/-- the projection is open -/
lemma IsTripleCover.isOpenMap (h : IsTripleCover α' α π τ) : IsOpenMap π := fun V hV => by
  rw [← h.isQuotientMap.isOpen_preimage]
  have e : π ⁻¹' (π '' V) = V ∪ (τ ⁻¹' V ∪ τ.symm ⁻¹' V) := by
    ext x
    constructor
    · rintro ⟨y, hy, e⟩
      rcases (h.fibre x y).1 e.symm with rfl | rfl | rfl
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
      · exact Or.inr (Or.inr (by rw [mem_preimage, h.deck.symm_apply]; exact hy))
    · rintro (hx | hx | hx)
      · exact ⟨x, hx, rfl⟩
      · exact ⟨τ x, hx, h.map_deck x⟩
      · exact ⟨τ.symm x, hx, h.symm.map_deck x⟩
  rw [e]
  exact hV.union ((hV.preimage τ.continuous).union (hV.preimage τ.symm.continuous))

/-- a point off the zeros has a small sheet -/
lemma IsTripleCover.exists_sheet (h : IsTripleCover α' α π τ) {x : T₀} (hx : x ∉ range q₀)
    {O : Set T₀} (hO : O ∈ 𝓝 x) : ∃ V : Set T₀, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧
      (∀ a ∈ V, τ a ∉ V) ∧ (∀ a ∈ V, τ (τ a) ∉ V) := by
  have key : ∀ g : T₀ → T₀, Continuous g → g x ≠ x → ∀ᶠ U in (𝓝 x).smallSets, ∀ a ∈ U, g a ∉ U := by
    intro g hg hne
    obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := t2_separation hne
    have h1 : B ∩ g ⁻¹' A ∈ 𝓝 x := (hB.inter (hA.preimage hg)).mem_nhds ⟨hxB, hxA⟩
    filter_upwards [eventually_smallSets_subset.2 h1] with U hU a ha ha'
    exact disjoint_left.1 hAB (hU ha).2 (hU ha').1
  have h1 := h.free x hx
  have h2 : τ (τ x) ≠ x := fun e => h1 (by
    have := congrArg τ e
    rw [h.deck.cube] at this; exact this.symm)
  obtain ⟨U, hU, h3⟩ := eventually_smallSets.1 ((key τ τ.continuous h1).and
    ((key (fun a => τ (τ a)) (τ.continuous.comp τ.continuous) h2).and
      (eventually_smallSets_subset.2 hO)))
  obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
  obtain ⟨h4, h5, h6⟩ := h3 V hVU
  exact ⟨V, hV, hxV, h6, h4, h5⟩

/-- the area of a small sheet -/
lemma IsTripleCover.sheet (h : IsTripleCover α' α π τ) {ν' : Measure (Cx α')} {ν : Measure (Cx α)}
    (hν' : IsEnergy (om α') ν') (hν : IsEnergy (om α) ν) {x : T₀}
    (hx : x ∉ range q₀) : ∃ O ∈ 𝓝 x, ∀ V : Set (Cx α'), IsOpen V → V ⊆ O →
      InjOn π V → ∀ D : Set (Cx α), MeasurableSet D →
        ν ((π '' V : Set S₀) ∩ D : Set S₀) = 3 * ν' (V ∩ (π ⁻¹' D : Set T₀) : Set T₀) := by
  let P : Cx α' → Cx α := π
  have hP : Continuous P := h.continuous
  have hPo : IsOpenMap P := h.isOpenMap
  set z := chartAt ℂ (toC α' x)
  set w := chartAt ℂ (toC α (π x))
  have hz : z ∈ atlas ℂ (Cx α') := chart_mem_atlas ℂ _
  have hw : w ∈ atlas ℂ (Cx α) := chart_mem_atlas ℂ _
  let O : Set (Cx α') := (z.source ∩ P ⁻¹' w.source) ∩ (range q₀)ᶜ
  have hO : IsOpen O := (z.open_source.inter (w.open_source.preimage hP)).inter
    (isOpen_unmarked q₀)
  refine ⟨O, hO.mem_nhds ⟨⟨mem_chart_source ℂ _, mem_chart_source ℂ (toC α (π x))⟩, hx⟩,
    fun V hV hVO hi D hD => ?_⟩
  have e1 : (P '' V ∩ D : Set (Cx α)) = P '' (V ∩ P ⁻¹' D) := (image_inter_preimage P V D).symm
  have h1 := energy_piece hν' hν (f := P) (c := 3) (by norm_num) hz hw (s := V ∩ P ⁻¹' D)
    (fun y hy => (hVO hy.1).1.1) (fun y hy => (hVO hy.1).1.2) (hi.mono inter_subset_left)
    (hV.measurableSet.inter (hP.measurable hD))
    (by rw [← e1]; exact (hPo V hV).measurableSet.inter hD)
    fun u hu hus => h.det_rel hz hw hu (hVO hus.1).2 (hVO hus.1).1.2
  rw [← e1, ENNReal.ofReal_ofNat] at h1
  exact h1

/-- **the triple cover has the area of the surface**: three sheets, lengths divided by `√3` -/
theorem IsTripleCover.flatArea_eq (h : IsTripleCover α' α π τ) : flatArea α' = flatArea α := by
  classical
  let P : Cx α' → Cx α := π
  have hP : Continuous P := h.continuous
  have hPo : IsOpenMap P := h.isOpenMap
  let t : Cx α' ≃ₜ Cx α' := τ
  let ν' : Measure (Cx α') := energyMeas (S₀ := T₀) α' α'.ω
  let ν : Measure (Cx α) := energyMeas (S₀ := S₀) α α.ω
  have hν' : IsEnergy (om α') ν' := energyMeas_spec α' α'.ω
  have hν : IsEnergy (om α) ν := energyMeas_spec α α.ω
  have : SecondCountableTopology (Cx α) := ChartedSpace.secondCountable_of_sigmaCompact ℂ (Cx α)
  -- small evenly covered sets
  have key : ∀ y : Cx α, y ∉ range p₀ → ∃ W : Set (Cx α), IsOpen W ∧ y ∈ W ∧
      ∀ D ⊆ W, MeasurableSet D → ν' (P ⁻¹' D) = ν D := by
    intro y hy
    obtain ⟨x, rfl⟩ := h.surjective y
    have hx : ∀ x', π x' = π x → x' ∉ range q₀ := by
      rintro _ he ⟨i, rfl⟩
      exact hy ⟨i, by rw [← he, h.map_marked]⟩
    have e1 := h.map_deck x
    have e2 := (h.map_deck (τ x)).trans e1
    obtain ⟨O₀, hO₀, H₀⟩ := h.sheet hν' hν (hx x rfl)
    obtain ⟨O₁, hO₁, H₁⟩ := h.sheet hν' hν (hx _ e1)
    obtain ⟨O₂, hO₂, H₂⟩ := h.sheet hν' hν (hx _ e2)
    obtain ⟨V, hV, hxV, hVO, hV1, hV2⟩ := h.exists_sheet (hx x rfl)
      (inter_mem hO₀ (inter_mem (τ.continuous.continuousAt.preimage_mem_nhds hO₁)
        ((τ.continuous.comp τ.continuous).continuousAt.preimage_mem_nhds hO₂)))
    have hi : InjOn π V := fun a ha b hb e => by
      rcases (h.fibre a b).1 e with h1 | h1 | h1
      · exact h1.symm
      · exact absurd (h1 ▸ hb) (hV1 a ha)
      · exact absurd (h1 ▸ hb) (hV2 a ha)
    let V₁ : Set T₀ := τ '' V
    let V₂ : Set T₀ := τ '' V₁
    have hV₁ : IsOpen V₁ := τ.isOpenMap V hV
    have hV₂ : IsOpen V₂ := τ.isOpenMap V₁ hV₁
    have hsh : ∀ A : Set T₀, π '' (τ '' A) = π '' A := fun A => by
      rw [image_image]; exact image_congr fun a _ => h.map_deck a
    have hin : ∀ A : Set T₀, InjOn π A → InjOn π (τ '' A) := by
      rintro A hA _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ e
      rw [h.map_deck, h.map_deck] at e
      rw [hA ha hb e]
    refine ⟨P '' V, hPo V hV, ⟨x, hxV, rfl⟩, fun D hDW hD => ?_⟩
    have g₀ := H₀ V hV (fun a ha => (hVO ha).1) hi D hD
    have g₁ := H₁ V₁ hV₁ (by rintro _ ⟨a, ha, rfl⟩; exact (hVO ha).2.1) (hin V hi) D hD
    have g₂ := H₂ V₂ hV₂ (by rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact (hVO ha).2.2)
      (hin V₁ (hin V hi)) D hD
    have f₁ : π '' V₁ = π '' V := hsh V
    have f₂ : π '' V₂ = π '' V := (hsh V₁).trans f₁
    rw [f₁] at g₁
    rw [f₂] at g₂
    have f₀ : (π '' V ∩ D : Set S₀) = D := inter_eq_right.2 hDW
    rw [f₀] at g₀ g₁ g₂
    have hDm : MeasurableSet (P ⁻¹' D) := hP.measurable hD
    have d1 : Disjoint V V₁ := disjoint_left.2 (by rintro _ ha ⟨a, ha', rfl⟩; exact hV1 a ha' ha)
    have d2 : Disjoint V V₂ := disjoint_left.2 (by
      rintro _ ha ⟨_, ⟨a, ha', rfl⟩, rfl⟩; exact hV2 a ha' ha)
    have d3 : Disjoint V₁ V₂ := (disjoint_image_iff τ.injective).2 d1
    have hun : P ⁻¹' D = (V ∩ π ⁻¹' D : Set T₀) ∪ ((V₁ ∩ π ⁻¹' D : Set T₀) ∪
        (V₂ ∩ π ⁻¹' D : Set T₀)) := by
      rw [← union_inter_distrib_right, ← union_inter_distrib_right]
      refine (inter_eq_right.2 ?_).symm
      intro a ha
      obtain ⟨b, hb, e⟩ := hDW ha
      rcases (h.fibre b a).1 e with rfl | rfl | rfl
      · exact Or.inl hb
      · exact Or.inr (Or.inl ⟨b, hb, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, ⟨b, hb, rfl⟩, rfl⟩)
    let A₀ : Set (Cx α') := V ∩ π ⁻¹' D
    let A₁ : Set (Cx α') := V₁ ∩ π ⁻¹' D
    let A₂ : Set (Cx α') := V₂ ∩ π ⁻¹' D
    have o₁ : @IsOpen (Cx α') _ V₁ := hV₁
    have o₂ : @IsOpen (Cx α') _ V₂ := hV₂
    have m₁ : MeasurableSet A₁ := o₁.measurableSet.inter hDm
    have m₂ : MeasurableSet A₂ := o₂.measurableSet.inter hDm
    have hun : P ⁻¹' D = A₀ ∪ (A₁ ∪ A₂) := hun
    have hsum : ν' (P ⁻¹' D) = ν' A₀ + (ν' A₁ + ν' A₂) := by
      have b1 : Disjoint A₀ (A₁ ∪ A₂) := disjoint_union_right.2
        ⟨d1.mono inter_subset_left inter_subset_left, d2.mono inter_subset_left inter_subset_left⟩
      have b2 : Disjoint A₁ A₂ := d3.mono inter_subset_left inter_subset_left
      rw [hun, measure_union b1 (m₁.union m₂), measure_union b2 m₂]
    have h3 : (3 : ℝ≥0∞) * ν' (P ⁻¹' D) = 3 * ν D := by
      rw [hsum, mul_add, mul_add]
      calc _ = ν D + (ν D + ν D) := congrArg₂ _ g₀.symm (congrArg₂ _ g₁.symm g₂.symm)
        _ = 3 * ν D := by ring
    exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).1 h3
  choose! W hW hyW hWD using key
  obtain ⟨c, hcs, hcc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (α := Cx α)
    (s := (range p₀)ᶜ) (f :=
        W) fun y hy => mem_nhdsWithin_of_mem_nhds ((hW y hy).mem_nhds (hyW y hy))
  obtain ⟨y₀, hy₀⟩ := exists_regular p₀
  have hcne : c.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.1 (hcov hy₀)
    exact ⟨y, hy⟩
  obtain ⟨φ, rfl⟩ := hcc.exists_eq_range hcne
  have hφ : ∀ n, φ n ∉ range p₀ := fun n => hcs (mem_range_self n)
  have hfin : (range p₀ : Set (Cx α)).Finite := finite_range p₀
  let D : ℕ → Set (Cx α) := disjointed fun n => W (φ n) ∩ (range p₀)ᶜ
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed fun n =>
    (hW _ (hφ n)).measurableSet.inter hfin.measurableSet.compl
  have hDd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed _
  have hDu : ⋃ n, D n = ((range p₀)ᶜ : Set (Cx α)) := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_right) fun y hy => ?_
    obtain ⟨_, ⟨n, rfl⟩, h1⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion.2 ⟨n, h1, hy⟩
  have hDW : ∀ n, D n ⊆ W (φ n) := fun n => (disjointed_subset _ n).trans inter_subset_left
  have a1 : ν univ = ∑' n, ν (D n) := by
    rw [← measure_iUnion hDd hDm, hDu, ← union_compl_self (range p₀ : Set (Cx α))]
    refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono subset_union_right)
    rw [hν.finite hfin, zero_add]
  have hpre : P ⁻¹' (range p₀ : Set (Cx α)) = (range q₀ : Set T₀) := by
    ext a
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, (h.fibre_marked i hi.symm).symm⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, (h.map_marked i).symm⟩
  have a2 : ν' univ = ∑' n, ν' (P ⁻¹' D n) := by
    rw [← measure_iUnion (fun i j hij => (hDd hij).preimage P) (fun n => hP.measurable (hDm n)),
      ← preimage_iUnion, hDu, preimage_compl, hpre, ← union_compl_self (range q₀ : Set (Cx α'))]
    have h0 : ν' (range q₀ : Set T₀) = 0 := hν'.finite (finite_range q₀)
    exact le_antisymm ((measure_union_le _ _).trans
      ((congrArg (· + _) h0).trans (zero_add _)).le) (measure_mono subset_union_right)
  change ν' univ = ν univ
  rw [a1, a2]
  exact tsum_congr fun n => hWD _ (hφ n) _ (hDW n) (hDm n)

end Cover

end Sec13
end RationalBilliards
