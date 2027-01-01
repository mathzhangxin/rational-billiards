/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.EarlierLaws
import RationalBilliards.Sec07_Leaves.L716_LargerCosetPerUnit
import RationalBilliards.Sec07_Leaves.LabelsGeneric
import RationalBilliards.Sec07_Leaves.L717_ErgodicityStep
import RationalBilliards.Sec07_Leaves.DeckActionOnFrames

/-!
# The closing argument of Section 12.1

Disintegrations are unique up to positive factors, so a deck map carries the leaves of the larger
cosets to multiples of leaves (`disint_comp_equiv`). `backward_moment_criterion_closingSK35`:
Theorem 1.10 from Propositions 9.8, 10.3 and 11.1, by the induction over the stages of Section 12.1.
Paper: tex 2623, 2532–2560, 2700–2702.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction CompactlySupported

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs

namespace Top35

/-! ## 1. Uniqueness of disintegrations along index maps invertible on a conull set -/

section Disint

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B] {m : Measure X}

/-- **A fiber disintegration transported by a measure-preserving bijection**: if `(β, κ)`
disintegrates `m` over `π` and `σ` preserves `m`, then `(β, b ↦ σ⁻¹_* κ b)` disintegrates `m`
over `π ∘ σ`. -/
theorem disint_comp_equiv {π : X → B} {β : Measure B} {κ : B → Measure X}
    (h : IsFiberDisintegration m π β κ) (σ : X ≃ᵐ X)
    (hσ : ∀ E, MeasurableSet E → m (σ ⁻¹' E) = m E) :
    IsFiberDisintegration m (π ∘ σ) β (fun b => (κ b).map σ.symm) where
  measurable_proj := h.measurable_proj.comp σ.measurable
  measurable_leaf E hE := by
    simp_rw [Measure.map_apply σ.symm.measurable hE]
    exact h.measurable_leaf _ (σ.symm.measurable hE)
  measure_eq E hE := by
    simp_rw [Measure.map_apply σ.symm.measurable hE]
    rw [← h.measure_eq _ (σ.symm.measurable hE), ← hσ _ (σ.symm.measurable hE)]
    congr 1
    ext x
    simp
  fiber b A hA hb := by
    rw [Measure.map_apply σ.symm.measurable ((h.measurable_proj.comp σ.measurable) hA)]
    have : σ.symm ⁻¹' ((π ∘ σ) ⁻¹' A) = π ⁻¹' A := by
      ext x
      simp
    rw [this]
    exact h.fiber b A hA hb

open Classical in
/-- **Changing the index map through measurable maps that are inverse to each other on a conull
set**: if `(β₂, κ₂)` disintegrates `m` over `π₂`, and on a measurable conull set `G` one has
`π₂ = τ ∘ π` and `π = σ ∘ π₂`, then `m` is disintegrated over `π` by the leaves
`b ↦ κ₂ (τ b)|_G` (on `{σ (τ b) = b}`, zero elsewhere). -/
theorem disint_of_factor {π π₂ : X → B} {β₂ : Measure B} {κ₂ : B → Measure X}
    (h₂ : IsFiberDisintegration m π₂ β₂ κ₂) (hπ : Measurable π) {τ σ : B → B}
    (hτ : Measurable τ) (hσ : Measurable σ) (hS : MeasurableSet {b | σ (τ b) = b})
    (hN : MeasurableSet {c | τ (σ c) = c}) {G : Set X} (hG : MeasurableSet G)
    (hG0 : m Gᶜ = 0) (hGπ : ∀ x ∈ G, π₂ x = τ (π x) ∧ π x = σ (π₂ x)) :
    IsFiberDisintegration m π ((β₂.restrict {c | τ (σ c) = c}).map σ)
      (fun b => if σ (τ b) = b then (κ₂ (τ b)).restrict G else 0) := by
  set S := {b | σ (τ b) = b}
  set N := {c | τ (σ c) = c}
  have hleaf : ∀ E, MeasurableSet E → ∀ b,
      (if σ (τ b) = b then (κ₂ (τ b)).restrict G else 0) E =
        S.indicator (fun b => κ₂ (τ b) (E ∩ G)) b := fun E hE b => by
    by_cases hb : σ (τ b) = b
    · simp only [hb, ↓reduceIte]
      rw [Measure.restrict_apply hE, indicator_of_mem (show b ∈ S from hb)]
    · simp only [hb, ↓reduceIte]
      rw [indicator_of_notMem (show b ∉ S from hb)]
      rfl
  have hmeasE : ∀ E, MeasurableSet E → Measurable fun b => S.indicator
      (fun b => κ₂ (τ b) (E ∩ G)) b := fun E hE =>
    ((h₂.measurable_leaf _ (hE.inter hG)).comp hτ).indicator hS
  have hGN : G ⊆ π₂ ⁻¹' N := fun x hx => by
    change τ (σ (π₂ x)) = π₂ x
    rw [← (hGπ x hx).2, ← (hGπ x hx).1]
  refine ⟨hπ, fun E hE => ?_, fun E hE => ?_, fun b A hA hb => ?_⟩
  · simp_rw [hleaf E hE]
    exact hmeasE E hE
  · simp_rw [hleaf E hE]
    have hz : ∀ c, c ∉ N → κ₂ c (E ∩ G) = 0 := fun c hc =>
      measure_mono_null (inter_subset_right.trans hGN) (h₂.fiber c N hN hc)
    rw [lintegral_map (hmeasE E hE) hσ, ← measure_inter_conull hG0,
      h₂.measure_eq _ (hE.inter hG), ← setLIntegral_eq_of_support_subset (s := N)]
    · refine setLIntegral_congr_fun hN fun c hc => ?_
      have hc' : τ (σ c) = c := hc
      symm
      rw [indicator_of_mem (show σ c ∈ S by change σ (τ (σ c)) = σ c; rw [hc']), hc']
    · intro c hc
      by_contra hcN
      exact hc (hz c hcN)
  · by_cases hb' : σ (τ b) = b
    · simp only [hb', ↓reduceIte]
      rw [Measure.restrict_apply (hπ hA)]
      refine measure_mono_null (fun x hx => ?_) (h₂.fiber (τ b) (σ ⁻¹' A) (hσ hA) ?_)
      · change σ (π₂ x) ∈ A
        rw [← (hGπ x hx.2).2]
        exact hx.1
      · change σ (τ b) ∉ A
        rw [hb']
        exact hb
    · simp only [hb', ↓reduceIte]
      rfl

/-- **Uniqueness of disintegrations, transported by a measure-preserving bijection along an
index map that is invertible on a conull set** (extension of `CaseMeas.ae_eq_smul_pos` and of
`ae_leaf_transport_sigma` to index maps that are not bijections of the index space): if `(β, κ)`
disintegrates `m` over `π`, `σ` preserves `m`, and almost everywhere `π ∘ σ = τ ∘ π` and
`π = ς ∘ π ∘ σ` for measurable `τ, ς`, then at almost every point the leaf through `σ x` is a
positive finite multiple of the image under `σ` of the leaf through `x`. -/
theorem ae_leaf_transport_factor [MeasurableSpace.CountablyGenerated X] [SigmaFinite m]
    {π : X → B} {β : Measure B} {κ : B → Measure X} (h : IsFiberDisintegration m π β κ)
    (σ : X ≃ᵐ X) (hσ : ∀ E, MeasurableSet E → m (σ ⁻¹' E) = m E) {τ ς : B → B}
    (hτ : Measurable τ) (hς : Measurable ς) (hS : MeasurableSet {b | ς (τ b) = b})
    (hN : MeasurableSet {c | τ (ς c) = c})
    (hπσ : ∀ᵐ x ∂m, π (σ x) = τ (π x) ∧ π x = ς (π (σ x))) :
    ∀ᵐ x ∂m, ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ κ (π (σ x)) = c • (κ (π x)).map σ := by
  have h₂ := disint_comp_equiv h σ hσ
  obtain ⟨G, hGsub, hGm, hG0⟩ := exists_measurable_superset_of_null (ae_iff.1 hπσ)
  have hGc : m (Gᶜ)ᶜ = 0 := by rwa [compl_compl]
  have hGπ : ∀ x ∈ Gᶜ, (π ∘ σ) x = τ (π x) ∧ π x = ς ((π ∘ σ) x) := fun x hx =>
    not_not.1 fun hc => hx (hGsub hc)
  have hlamD := disint_of_factor h₂ h.measurable_proj hτ hς hS hN hGm.compl hGc hGπ
  obtain ⟨gw, hgw0, hgwm, hgwlt⟩ := exists_pos_lintegral_lt_of_sigmaFinite m
    (one_ne_zero (α := ℝ≥0∞))
  have hsm := CaseMeas.ae_eq_smul_pos hlamD h (w := fun x => (gw x : ℝ≥0∞))
    hgwm.coe_nnreal_ennreal (fun x => by simpa using (hgw0 x).ne') (fun _ => ENNReal.coe_ne_top)
    (hgwlt.trans ENNReal.one_lt_top).ne
  -- the leaves of `h₂` are carried by `Gᶜ`
  have hβ : ∀ᵐ b ∂β, (κ b).map σ.symm G = 0 := by
    have h0 : ∫⁻ b, (κ b).map σ.symm G ∂β = 0 := by
      rw [← h₂.measure_eq G hGm]; exact hG0
    exact (lintegral_eq_zero_iff (h₂.measurable_leaf G hGm)).1 h0
  have hcar := F77.ae_comp_of_ae_base h₂ hβ
  have hnG : ∀ᵐ x ∂m, x ∉ G := measure_eq_zero_iff_ae_notMem.1 hG0
  filter_upwards [hsm, hcar, hnG] with x ⟨r, hr0, hrt, hr⟩ hxG hxGc
  refine ⟨r, hr0, hrt, ?_⟩
  have hx := hGπ x hxGc
  have hS' : ς (τ (π x)) = π x := by rw [← hx.1]; exact hx.2.symm
  simp only [hS', ↓reduceIte] at hr
  rw [show τ (π x) = π (σ x) from hx.1.symm] at hr
  change (κ (π (σ x))).map σ.symm G = 0 at hxG
  rw [Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hxG |>.mono
    fun y hy => hy)] at hr
  have := congrArg (fun μ' : Measure X => μ'.map σ) hr
  rw [Measure.map_map σ.measurable σ.symm.measurable,
    Measure.map_smul _ σ.measurable.aemeasurable] at this
  rw [← this]
  have : (σ ∘ σ.symm) = id := funext fun y => σ.apply_symm_apply y
  rw [this, Measure.map_id]

end Disint

/-! ## 2–3. The deck action on the larger-coset index and the leaf relation -/

section Coord

open StratumInputs ShortDirBoxes MixedCoset GeomCoords Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {dw dq : ℕ}

/-- **The deck action on component indices**, read at the origin of the flat chart of the
component: `b ↦ comp (γ • Φ_b 0)`.  On complete components it is the action of `γ` on components
(`cmpDeck_comp`); it is measurable by the joint measurability of the flat charts. -/
noncomputable def cmpDeck (γ : I.G.Γ) (b : I.G.Cmp) : I.G.Cmp := I.G.comp (γ • I.G.Φ b 0)

lemma measurable_Φ0 (GD : GeomData I) : Measurable fun b : I.G.Cmp => I.G.Φ b 0 :=
  GD.jointΦ.comp (measurable_id.prodMk measurable_const)

lemma measurable_cmpDeck (GD : GeomData I) (γ : I.G.Γ) : Measurable (cmpDeck (I := I) γ) :=
  I.G.measurable_comp.comp ((I.G.deck_cont γ).measurable.comp (measurable_Φ0 GD))

lemma cmpDeck_comp (hdeck : I.G.DeckPermutesComponents) (γ : I.G.Γ) {p : I.G.Mt}
    (hp : I.G.comp p ∈ I.G.completeC) : cmpDeck γ (I.G.comp p) = I.G.comp (γ • p) :=
  hdeck γ _ _ (I.G.comp_Φ _ hp 0)

/-- **The deck action on the larger-coset index** of coordinate data: the component goes to its
deck image, the projected first row `v` to `M_{γ b} ρ_γ v` (the projection killing `W⁺` at the
image component).  Measurable; on the larger cosets of centres whose planes `W⁺` are deck related
it is the map induced by `γ` (`qc_deck`). -/
noncomputable def idxDeck (D : I.CoordData dw dq) (γ : I.G.Γ)
    (b : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : I.G.Cmp × (Fin I.G.V.dV → ℝ) :=
  (cmpDeck γ b.1, D.Mm (I.G.Φ (cmpDeck γ b.1) 0) *ᵥ I.G.ρ γ b.2)

lemma measurable_idxDeck (GD : GeomData I) (D : I.CoordData dw dq) (γ : I.G.Γ) :
    Measurable (idxDeck D γ) := by
  have hc : Measurable fun b : I.G.Cmp × (Fin I.G.V.dV → ℝ) => cmpDeck γ b.1 :=
    (measurable_cmpDeck GD γ).comp measurable_fst
  have hρ : Measurable (I.G.ρ γ : (Fin I.G.V.dV → ℝ) → Fin I.G.V.dV → ℝ) :=
    (I.G.ρ γ).toLinearMap.continuous_of_finiteDimensional.measurable
  exact hc.prodMk (CoordData.measurable_mulVec_gen
    (D.measurable_Mm.comp ((measurable_Φ0 GD).comp hc)) (hρ.comp measurable_snd))

/-- **`ρ_γ W⁺(p) ⊆ W⁺(γ p)`** (the larger coset planes of coordinate data are deck related). -/
def PlusInc (D : I.CoordData dw dq) (p : I.G.Mt) (γ : I.G.Γ) : Prop :=
  ∀ c : IZ dw dq → ℝ, ∃ c' : IZ dw dq → ℝ, I.G.ρ γ (D.Z p *ᵥ c) = D.Z (γ • p) *ᵥ c'

/-- **The larger coset of `γ p` is the image of that of `p`**: at complete centres with
`W⁺` deck related and (7.3) direct at `γ p`, `qc (γ p) = idxDeck γ (qc p)`. -/
lemma qc_deck (hdeck : I.G.DeckPermutesComponents) (D : I.CoordData dw dq) {p : I.G.Mt}
    {γ : I.G.Γ} (hp : I.G.comp p ∈ I.G.completeC) (hq : I.G.comp (γ • p) ∈ I.G.completeC)
    (hF : D.Full (γ • p)) (hinc : PlusInc D p γ) : D.qc (γ • p) = idxDeck D γ (D.qc p) := by
  have hc := cmpDeck_comp hdeck γ hp
  have hM : D.Mm (I.G.Φ (I.G.comp (γ • p)) 0) = D.Mm (γ • p) :=
    D.Mm_eq_of_comp (I.G.comp_Φ _ hq 0)
  simp only [CoordData.qc, idxDeck, hc, hM, Prod.mk.injEq, true_and]
  obtain ⟨c', hc'⟩ := hinc (D.Lm p *ᵥ (I.G.dev p).1)
  have hx : (I.G.dev p).1 = D.Mm p *ᵥ (I.G.dev p).1 + D.Z p *ᵥ (D.Lm p *ᵥ (I.G.dev p).1) := by
    rw [CoordData.Mm, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
    abel
  rw [I.G.dev_deck]
  conv_lhs => rw [hx]
  rw [map_add, hc', Matrix.mulVec_add, D.Mm_Z_mulVec hF, add_zero]

/-- **The intrinsic leaf relation** ("deck maps carry leaves to leaves"; uniqueness of the
disintegration, `ae_leaf_transport_factor`): if at almost every centre the components of `p` and
`γ p` are complete, (7.3) is direct at both, and `ρ_γ`, `ρ_γ⁻¹` carry `W⁺` between `p` and
`γ p`, then the chosen larger-coset leaf of `γ p` is a positive finite multiple of the image
under `γ` of the chosen leaf of `p`, at almost every centre. -/
theorem ae_leaf_deck (I7 : Sec7Inputs I.G) (GD : GeomData I) (hdeck : I.G.DeckPermutesComponents)
    (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] (γ : I.G.Γ)
    (hgood : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC ∧
      I.G.comp (γ • p) ∈ I.G.completeC ∧ D.Full p ∧ D.Full (γ • p) ∧ PlusInc D p γ ∧
      PlusInc D (γ • p) γ⁻¹) :
    ∀ᵐ p ∂(I.G.lift η), ∃ r : ℝ≥0∞, r ≠ 0 ∧ r ≠ ∞ ∧
      (D.dis η).2 (D.qc (γ • p)) = r • ((D.dis η).2 (D.qc p)).map (γ • ·) := by
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  have := CoordData.measurableEq_index I7
  have hdis := D.dis_spec η I7
  have hτ := measurable_idxDeck GD D γ
  have hς := measurable_idxDeck GD D γ⁻¹
  refine ae_leaf_transport_factor hdis (StratumInputs.deckEquiv I γ)
    (fun E hE => I.lift_preimage_deck η γ hE) hτ hς
    (measurableSet_eq_fun (hς.comp hτ) measurable_id)
    (measurableSet_eq_fun (hτ.comp hς) measurable_id) ?_
  filter_upwards [hgood] with p ⟨hp, hq, hFp, hFq, h1, h2⟩
  refine ⟨qc_deck hdeck D hp hq hFq h1, ?_⟩
  have hp' : I.G.comp (γ⁻¹ • γ • p) ∈ I.G.completeC := by rwa [inv_smul_smul]
  have hF' : D.Full (γ⁻¹ • γ • p) := by rwa [inv_smul_smul]
  have := qc_deck hdeck D hq hp' hF' h2
  rw [inv_smul_smul] at this
  exact this

/-- `convL` as a linear equivalence (inverse `convInv`) -/
noncomputable def convE (dw dq : ℕ) : (IZ dw dq → ℝ) ≃ₗ[ℝ] Ew dw × Tq dq :=
  { convL dw dq with
    invFun := convInv dw dq
    left_inv := fun c => by
      funext j
      rcases j with (u | k) | (u | k) <;> rfl
    right_inv := fun z => convL_convInv z }

/-- every coordinate vector is a `cz` vector -/
lemma eq_cz (c : IZ dw dq → ℝ) :
    c = cz (c (Sum.inr (Sum.inl ()))) (fun k => c (Sum.inr (Sum.inr k)))
    (Fin.cons (c (Sum.inl (Sum.inl ()))) fun k => c (Sum.inl (Sum.inr k))) := by
  funext j
  rcases j with (u | k) | (u | k)
  · rfl
  · simp [cz]
  · rfl
  · rfl

/-- **The deck matrix read in the coordinates (7.3)**: `c ↦ L_{γp} ρ_γ Z_p c`. -/
noncomputable def lcLin (D : I.CoordData dw dq) (p : I.G.Mt) (γ : I.G.Γ) :
    (IZ dw dq → ℝ) →ₗ[ℝ] (IZ dw dq → ℝ) :=
  (D.Lm (γ • p)).mulVecLin ∘ₗ (I.G.ρ γ).toLinearMap ∘ₗ (D.Z p).mulVecLin

lemma Z_lcLin (D : I.CoordData dw dq) {p : I.G.Mt} {γ : I.G.Γ} (hFq : D.Full (γ • p))
    (hinc : PlusInc D p γ) (c : IZ dw dq → ℝ) :
    D.Z (γ • p) *ᵥ lcLin D p γ c = I.G.ρ γ (D.Z p *ᵥ c) := by
  obtain ⟨c', hc'⟩ := hinc c
  change D.Z (γ • p) *ᵥ (D.Lm (γ • p) *ᵥ I.G.ρ γ (D.Z p *ᵥ c)) = _
  rw [hc', D.Lm_Z_mulVec hFq]

lemma lcLin_injective (D : I.CoordData dw dq) {p : I.G.Mt} {γ : I.G.Γ} (hFp : D.Full p)
    (hFq : D.Full (γ • p)) (hinc : PlusInc D p γ) : Function.Injective (lcLin D p γ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  have h1 := Z_lcLin D hFq hinc c
  rw [hc, Matrix.mulVec_zero] at h1
  have h2 : D.Z p *ᵥ c = 0 := (I.G.ρ γ).injective (by rw [← h1, map_zero])
  rw [← D.Lm_Z_mulVec hFp c, h2, Matrix.mulVec_zero]

/-- **The leaf map** `Lc = convL ∘ lcLin ∘ convInv` as a linear equivalence. -/
noncomputable def leafMap (D : I.CoordData dw dq) {p : I.G.Mt} {γ : I.G.Γ} (hFp : D.Full p)
    (hFq : D.Full (γ • p)) (hinc : PlusInc D p γ) : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq) :=
  (convE dw dq).symm ≪≫ₗ LinearEquiv.ofInjectiveEndo (lcLin D p γ)
    (lcLin_injective D hFp hFq hinc) ≪≫ₗ convE dw dq

lemma leafMap_apply (D : I.CoordData dw dq) {p : I.G.Mt} {γ : I.G.Γ} (hFp : D.Full p)
    (hFq : D.Full (γ • p)) (hinc : PlusInc D p γ) (c : IZ dw dq → ℝ) :
    leafMap D hFp hFq hinc (convL dw dq c) = convL dw dq (lcLin D p γ c) := by
  change convE dw dq (lcLin D p γ ((convE dw dq).symm (convE dw dq c))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- **`CoordTie` for the leaf map** ("equivariance of the coordinates", tex 2623). -/
lemma coordTie_leafMap (D : I.CoordData dw dq) {p : I.G.Mt} {γ : I.G.Γ} (hFp : D.Full p)
    (hFq : D.Full (γ • p)) (hinc : PlusInc D p γ) :
    CoordTie D p γ (leafMap D hFp hFq hinc) := by
  intro c c' h
  rw [leafMap_apply] at h
  rw [convL_injective dw dq h, Z_lcLin D hFq hinc]

/-- **`FrameDeck` gives the deck relation of `W⁺`** and the quotient coordinates of the deck
matrix: if `ρ_γ W(p) ⊆ W(γp)`, `ρ_γ e_p ≡ λ e_{γp}` mod `W(γp)`, and the frame of `Q` lies in `K`
(fixed by deck matrices, `ρ_K`), then `ρ_γ Z_p (cz t q u) = Z_{γp} (cz (λ t) q u')`. -/
lemma rho_Z_cz (D : I.CoordData dw dq) {p : I.G.Mt} {γ : I.G.Γ} {lam : ℝ}
    (hfd : FrameDeck D p γ lam) (hQK : ∀ q, D.ιQ *ᵥ q ∈ I.G.V.K) (t : ℝ) (q : Fin dq → ℝ)
    (u : Fin (dw + 1) → ℝ) :
    ∃ u' : Fin (dw + 1) → ℝ, I.G.ρ γ (D.Z p *ᵥ cz t q u) = D.Z (γ • p) *ᵥ cz (lam * t) q u' := by
  obtain ⟨u₁, hu₁⟩ := hfd.1 u
  obtain ⟨u₂, hu₂⟩ := hfd.2
  change Mw D (γ • p) *ᵥ u₁ = _ at hu₁
  change Mw D (γ • p) *ᵥ u₂ = _ at hu₂
  refine ⟨u₁ + t • u₂, ?_⟩
  rw [Z_cz, Z_cz, map_add, map_add, map_smul, I.G.ρ_K γ _ (hQK q), ← hu₁,
    show I.G.ρ γ (D.e p) = lam • D.e (γ • p) + Mw D (γ • p) *ᵥ u₂ by rw [hu₂]; abel,
    Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, smul_smul, mul_comm t lam]
  abel

lemma plusInc_of_frameDeck (D : I.CoordData dw dq) {p : I.G.Mt} {γ : I.G.Γ} {lam : ℝ}
    (hfd : FrameDeck D p γ lam) (hQK : ∀ q, D.ιQ *ᵥ q ∈ I.G.V.K) : PlusInc D p γ := by
  intro c
  obtain ⟨u', hu'⟩ := rho_Z_cz D hfd hQK (c (Sum.inr (Sum.inl ())))
    (fun k => c (Sum.inr (Sum.inr k))) (Fin.cons (c (Sum.inl (Sum.inl ())))
      fun k => c (Sum.inl (Sum.inr k)))
  rw [← eq_cz c] at hu'
  exact ⟨_, hu'⟩

/-- the quotient part of the leaf map is `dilS λ` -/
lemma leafMap_snd (D : I.CoordData dw dq) {p : I.G.Mt} {γ : I.G.Γ} {lam : ℝ}
    (hfd : FrameDeck D p γ lam) (hQK : ∀ q, D.ιQ *ᵥ q ∈ I.G.V.K) (hFp : D.Full p)
    (hFq : D.Full (γ • p)) (z : Ew dw × Tq dq) :
    (leafMap D hFp hFq (plusInc_of_frameDeck D hfd hQK) z).2 = dilS lam z.2 := by
  rw [← convL_convInv z, leafMap_apply]
  set c := convInv dw dq z
  obtain ⟨u', hu'⟩ := rho_Z_cz D hfd hQK (c (Sum.inr (Sum.inl ())))
    (fun k => c (Sum.inr (Sum.inr k))) (Fin.cons (c (Sum.inl (Sum.inl ())))
      fun k => c (Sum.inl (Sum.inr k)))
  rw [← eq_cz c] at hu'
  have hl : lcLin D p γ c = cz (lam * c (Sum.inr (Sum.inl ()))) (fun k => c (Sum.inr (Sum.inr k)))
      u' := by
    change D.Lm (γ • p) *ᵥ I.G.ρ γ (D.Z p *ᵥ c) = _
    rw [hu', D.Lm_Z_mulVec hFq]
  rw [hl]
  rfl

/-- a linear equivalence whose quotient part is `dilS λ` has the block form `(N₁ ⊕ N₂, dilS λ)` -/
lemma block_of_snd (L : (Ew dw × Tq dq) ≃ₗ[ℝ] (Ew dw × Tq dq)) (lam : ℝ)
    (h : ∀ z, (L z).2 = dilS lam z.2) :
    ∃ (N₁ : Ew dw ≃ₗ[ℝ] Ew dw) (N₂ : Tq dq →ₗ[ℝ] Ew dw),
      ∀ z, L z = (N₁ z.1 + N₂ z.2, dilS lam z.2) := by
  set f₁ : Ew dw →ₗ[ℝ] Ew dw := LinearMap.fst ℝ _ _ ∘ₗ L.toLinearMap ∘ₗ LinearMap.inl ℝ _ _
  have hinj : Function.Injective f₁ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h0 : L (w, 0) = 0 := Prod.ext hw (by rw [h, map_zero]; rfl)
    have := L.injective (h0.trans (map_zero L).symm)
    exact congrArg Prod.fst this
  refine ⟨LinearEquiv.ofInjectiveEndo f₁ hinj,
    LinearMap.fst ℝ _ _ ∘ₗ L.toLinearMap ∘ₗ LinearMap.inr ℝ _ _, fun z => ?_⟩
  refine Prod.ext ?_ (h z)
  have hz : z = (z.1, 0) + (0, z.2) := by simp
  conv_lhs => rw [hz, map_add]
  rfl

/-- **(c) The leaf relation at the deck maps, in frame units, proved** (`LeafDeckAt`; "the proof
follows from Lemma 7.14 together with equivariance of the coordinates and of the disintegrations",
tex 2623; "Use one version on each fiber and take the common conull set for the countably many deck
maps", tex 2700–2702).  For coordinate data `D` of a finite measure `η` whose frame of `Q` lies in
`K` (`hQK`, D), at almost every centre: components complete (`hcompl`, E: Lemma 7.2 a.s.), (7.3)
direct (`hfull`, D), and the frames deck related with a unit.  Proof: the larger cosets are carried
by `γ` (`qc_deck`, with the measurable index map `idxDeck`), so the transported disintegration is a
disintegration over the same index map up to a conull set and the leaves are proportional
(`ae_leaf_deck`); in the coordinates (7.3) the deck matrix is the leaf map `leafMap`
(`coordTie_leafMap`), of block form with quotient part `dilS λ` (`leafMap_snd`, `block_of_snd`),
and `MixedCoset.θc_deck_of_leaves` gives the relation of the leaves `θc`. -/
theorem ae_leafDeckAt (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (hQK : ∀ q, D.ιQ *ᵥ q ∈ I.G.V.K)
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC)
    (hfull : ∀ᵐ p ∂(I.G.lift η), D.Full p)
    (hfd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck D p γ lam)
    (γ : I.G.Γ) : ∀ᵐ p ∂(I.G.lift η), LeafDeckAt D η γ p := by
  have hfdq : ∀ᵐ p ∂(I.G.lift η), ∃ lam : ℝ, lam ≠ 0 ∧ FrameDeck D (γ • p) γ⁻¹ lam :=
    I.ae_deck_of_ae η γ (hfd γ⁻¹)
  have hgood : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC ∧
      I.G.comp (γ • p) ∈ I.G.completeC ∧ D.Full p ∧ D.Full (γ • p) ∧ PlusInc D p γ ∧
      PlusInc D (γ • p) γ⁻¹ := by
    filter_upwards [hcompl, I.ae_deck_of_ae η γ hcompl, hfull, I.ae_deck_of_ae η γ hfull,
      hfd γ, hfdq] with p h1 h2 h3 h4 ⟨_, _, h5⟩ ⟨_, _, h6⟩
    exact ⟨h1, h2, h3, h4, plusInc_of_frameDeck D h5 hQK, plusInc_of_frameDeck D h6 hQK⟩
  filter_upwards [ae_leaf_deck I7 GD hdeck D η γ hgood, hfull, I.ae_deck_of_ae η γ hfull, hfd γ]
    with p ⟨r, hr0, hrt, hL⟩ hFp hFq ⟨lam, hlam, hfr⟩
  have hinc := plusInc_of_frameDeck D hfr hQK
  have hθ := θc_deck_of_leaves D η I7 hFp hFq (coordTie_leafMap D hFp hFq hinc) hL
  obtain ⟨N₁, N₂, hN⟩ := block_of_snd (leafMap D hFp hFq hinc) lam
    (leafMap_snd D hfr hQK hFp hFq)
  refine ⟨lam, hlam, fun _ => hfr, r, N₁, N₂, hr0, hrt, ?_⟩
  rw [hθ]
  congr 2
  funext z
  exact hN z

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **The leaf relation for the paper's positive data** at a label (`LeafDeckAt` for `Dpos`):
`ae_leafDeckAt` with `Q = K ⊖ S(η) ⊂ K` (`ιQr_spec`, D: Definition 7.4), directness (`ae_full_pos`)
and the frame relation.  Hypotheses: `hℓ, hs` (D: the stage); `hPD` (D: the paper's data exist);
`hbase` (good nested base points a.s.); `hcompl` (Lemma 7.2 a.s.); `I7, GD, hdeck` (G). -/
theorem ae_leafDeckAt_pos (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2)
    {η : Measure (unitAreaLocus A)} [IsFiniteMeasure η] (hs : finrank ℝ (I.relStab η) = s)
    (hPD : ∃ D, I.PosData FI Kc Γm Γp Fl s ℓ η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC) (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η), LeafDeckAt (I.Dpos FI Kc Γm Γp Fl s ℓ η) η γ p := by
  have hDs := I.Dpos_spec FI Kc Γm Γp hPD
  refine ae_leafDeckAt I7 GD hdeck _ η (fun q => ?_) hcompl
    (I.ae_full_pos FI Fl Kc Γm Γp hℓ hs hDs hbase)
    (fun γ' => Top34.ae_frameDeck_pos FI Fl Kc Γm Γp hℓ hs hDs hbase γ') γ
  rw [I.Dpos_ιQ FI Kc Γm Γp Fl s ℓ η]
  exact (I.ιQr_spec η hs).2.1 q

/-- **The leaf relation for the paper's negative data** at a label (`LeafDeckAt` for `Dneg`;
`Q = 0`).  Hypotheses as `ae_leafDeckAt_pos`, with the negative stage `1 ≤ k ≤ n`. -/
theorem ae_leafDeckAt_neg (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2)
    {η : Measure (unitAreaLocus A)} [IsFiniteMeasure η]
    (hND : ∃ D, I.NegData FI Kc Γm Γp Fl k η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p))
    (hcompl : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC) (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η), LeafDeckAt (I.Dneg FI Kc Γm Γp Fl k η) η γ p := by
  have hDs := I.Dneg_spec FI Kc Γm Γp hND
  refine ae_leafDeckAt I7 GD hdeck _ η (fun q => ?_) hcompl
    (I.ae_full_neg FI Fl Kc Γm Γp hk1 hkn hDs hbase)
    (fun γ' => Top34.ae_frameDeck_neg FI Fl Kc Γm Γp hk1 hkn hDs hbase γ') γ
  have hq : q = 0 := Subsingleton.elim _ _
  rw [hq, Matrix.mulVec_zero]
  exact I.G.V.K.zero_mem

end Coord

end Top35
end Thm18
end RationalBilliards

/-! ## 4. The deck action on the enlarged coset index of Lemma 7.17 (`τd`, `hτd` for `qcP`) -/

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs

namespace Top35

section QcPDeck

open GeomCoords

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

lemma nrm_eq_of_comp {p q : I.G.Mt} (h : I.G.comp p = I.G.comp q) : nrm I p = nrm I q := by
  simp only [nrm, I.G.comp_fiber _ _ h]

/-- the normalization shift `log ‖ρ_γ y_b‖` of a deck map, read at the chart origin of the
component -/
noncomputable def rN (γ : I.G.Γ) (b : I.G.Cmp) : ℝ := nrm I (γ • I.G.Φ b 0)

lemma measurable_rN (GD : GeomData I) (γ : I.G.Γ) : Measurable (rN (I := I) γ) :=
  measurable_nrm.comp ((I.G.deck_cont γ).measurable.comp (measurable_Φ0 GD))

lemma comp_deck_aSL (γ : I.G.Γ) (t : ℝ) (q : I.G.Mt) :
    I.G.comp (γ • SL2.aSL t • q) = I.G.τa t (I.G.comp (γ • q)) := by
  rw [I.G.deck_comm, I.G.comp_a]

/-- the matrix of a deck map -/
noncomputable def ρM (γ : I.G.Γ) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  LinearMap.toMatrix' (I.G.ρ γ).toLinearMap

lemma ρM_mulVec (γ : I.G.Γ) (v : Fin I.G.V.dV → ℝ) : ρM γ *ᵥ v = I.G.ρ γ v :=
  LinearMap.toMatrix'_mulVec _ v

variable (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)

/-- the projection of the component, read at the chart origin -/
noncomputable def PB (b : I.G.Cmp) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ := Pf (I.G.Φ b 0)

/-- the linear algebra of `Mq`: under the projection identities and the deck relation of the
kernels, `Mq` is invertible and maps `P_b x` to `e^s P_{b'} ρ_γ x` -/
lemma Mq_facts {P P' Rm : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} {s : ℝ}
    {Ri : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hRi : Ri * Rm = 1)
    (hP : P * P = P) (hP' : P' * P' = P')
    (hk : ∀ v, P *ᵥ v = 0 → P' *ᵥ (Rm *ᵥ v) = 0) (hk' : ∀ v, P' *ᵥ v = 0 → P *ᵥ (Ri *ᵥ v) = 0) :
    (Real.exp s • (P' * Rm * P + (1 - P') * Rm * (1 - P))).det ≠ 0 ∧
      ∀ x, (Real.exp s • (P' * Rm * P + (1 - P') * Rm * (1 - P))) *ᵥ (P *ᵥ x) =
        Real.exp s • (P' *ᵥ (Rm *ᵥ x)) := by
  have hPc : ∀ v, P *ᵥ ((1 - P) *ᵥ v) = 0 := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP, sub_self, Matrix.zero_mulVec]
  have hP'c : ∀ v, P' *ᵥ ((1 - P') *ᵥ v) = 0 := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hP', sub_self, Matrix.zero_mulVec]
  have hk1 : ∀ v, P' *ᵥ (Rm *ᵥ ((1 - P) *ᵥ v)) = 0 := fun v => hk _ (hPc v)
  have hsplit : ∀ v, v = P *ᵥ v + (1 - P) *ᵥ v := fun v => by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  refine ⟨?_, fun x => ?_⟩
  · rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    suffices hker : ∀ v, (Real.exp s • (P' * Rm * P + (1 - P') * Rm * (1 - P))) *ᵥ v = 0 →
        v = 0 from fun v w h => sub_eq_zero.1 (hker _ (by rw [Matrix.mulVec_sub, h, sub_self]))
    intro v hv
    rw [Matrix.smul_mulVec, Matrix.add_mulVec] at hv
    have hv' := (smul_eq_zero.1 hv).resolve_left (Real.exp_pos s).ne'
    simp only [← Matrix.mulVec_mulVec] at hv'
    -- the `(1 - P')` part
    have h1 : (1 - P') *ᵥ (Rm *ᵥ ((1 - P) *ᵥ v)) = Rm *ᵥ ((1 - P) *ᵥ v) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hk1, sub_zero]
    have hA := congrArg (fun w => (1 - P') *ᵥ w) hv'
    simp only [Matrix.mulVec_add, Matrix.mulVec_zero] at hA
    have hII : ∀ w, (1 - P') *ᵥ ((1 - P') *ᵥ w) = (1 - P') *ᵥ w := fun w => by
      rw [Matrix.mulVec_mulVec, show (1 - P') * (1 - P') = 1 - P' by
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP']; abel]
    have hIP : ∀ w, (1 - P') *ᵥ (P' *ᵥ w) = 0 := fun w => by
      rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hP', sub_self, Matrix.zero_mulVec]
    rw [hIP, zero_add, hII, h1] at hA
    have hB := congrArg (fun w => P' *ᵥ w) hv'
    simp only [Matrix.mulVec_add, Matrix.mulVec_zero] at hB
    have hP'P' : ∀ w, P' *ᵥ (P' *ᵥ w) = P' *ᵥ w := fun w => by rw [Matrix.mulVec_mulVec, hP']
    have hRR : ∀ w, Ri *ᵥ (Rm *ᵥ w) = w := fun w => by
      rw [Matrix.mulVec_mulVec, hRi, Matrix.one_mulVec]
    rw [hP'c, add_zero, hP'P'] at hB
    have hq : (1 - P) *ᵥ v = 0 := by
      have := congrArg (fun w => Ri *ᵥ w) hA
      simpa only [hRR, Matrix.mulVec_zero] using this
    have hp : P *ᵥ v = 0 := by
      have := hk' _ hB
      rwa [hRR, Matrix.mulVec_mulVec, hP] at this
    rw [hsplit v, hp, hq, add_zero]
  · rw [Matrix.smul_mulVec, Matrix.add_mulVec]
    simp only [← Matrix.mulVec_mulVec]
    have hPP : P *ᵥ (P *ᵥ x) = P *ᵥ x := by rw [Matrix.mulVec_mulVec, hP]
    have h0 : (1 - P) *ᵥ (P *ᵥ x) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hP, sub_self, Matrix.zero_mulVec]
    rw [hPP, h0, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    congr 1
    conv_rhs => rw [hsplit x, Matrix.mulVec_add, Matrix.mulVec_add, hk1, add_zero]

lemma ρ_inv_apply (γ : I.G.Γ) (v : Fin I.G.V.dV → ℝ) : I.G.ρ γ⁻¹ (I.G.ρ γ v) = v := by
  have h := congrArg (fun f : (Fin I.G.V.dV → ℝ) ≃ₗ[ℝ] (Fin I.G.V.dV → ℝ) => f v)
    (map_mul I.G.ρ γ⁻¹ γ)
  simp only [inv_mul_cancel, map_one] at h
  exact h.symm

lemma ρM_inv_mul (γ : I.G.Γ) : ρM γ⁻¹ * ρM γ = 1 := by
  have h : ∀ v, (ρM γ⁻¹ * ρM γ) *ᵥ v = (1 : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) *ᵥ v :=
    fun v => by rw [← Matrix.mulVec_mulVec, ρM_mulVec, ρM_mulVec, ρ_inv_apply, Matrix.one_mulVec]
  exact Matrix.toLin'.injective (LinearMap.ext h)

end QcPDeck

end Top35
end Thm18
end RationalBilliards

/-! ## 5. The consumers with the deck relation asked at the labels only -/

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Module

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

namespace StratumInputs

variable (I : StratumInputs 𝔐 μ)

open SectionToBox LabelMeas Centered Units2 in
/-- **The section conclusion on the leaves, with the deck equivariance of the centered measures at
the labels only** (`hζdeckU, hζndeckU`: for `ν`-almost every label `η = lab z` with `Ex η`, at the
stages actually entered; they are used in the trichotomy `trichotomy_label_units` and the dichotomy
`dichotomy_label_units`).

**Section 12.1 on the stratum with the negative stages entered only for labels with `S = K`** (as
in the paper: "Assume `S = K`, which Proposition 11.1 will establish", tex 2491–2493; the negative
stages come after the relative step). The section conclusion on the leaves, with the two hypotheses
of the negative stages, `hcosetn` (Lemma 7.16) and `hdisc'` (Proposition 9.8 at the negative
stages), asked only for labels with `SK` (= `S(η) = K` in the applications). The predicate of the
negative stages in `closing_induction` is `Ex → SK ∧ SecAt (W_k^-)`, which `hrel` (Proposition
11.1) and `hneg0` start at `k = n`. The other hypotheses are the exclusions of the stages. -/
theorem leafSection_of_closing_ptsUnitsSK35 (I7 : Sec7Inputs I.G) (n : ℕ)
    (Ex : Measure (unitAreaLocus A) → Prop)
    (ν : Measure (unitAreaLocus A)) (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (hlab : ∀ᵐ z ∂ν, BackwardMoments.IsLabel (lab z) z)
    (hgood : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), x ∈ I.G.good)
    (hcompl : ∀ᵐ z ∂ν, Ex (lab z) →
      ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [MeasurableSpace Q] [BorelSpace Q]
    (Wpos : ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hW0 : ∀ η b, Wpos 0 η b = I.G.W0 (I.relStab η) b)
    (epos : ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hWpos : ∀ ℓ < n, ∀ η b, Wpos (ℓ + 1) η b = Wpos ℓ η b ⊔ Submodule.span ℝ {epos ℓ η b})
    (ζ : ℕ → Measure (unitAreaLocus A) → I.G.Mt → Measure (ℝ × Q))
    (hζm : ∀ ℓ η, Measurable (ζ ℓ η)) (hζfin : ∀ ℓ η p, IsFiniteMeasureOnCompacts (ζ ℓ η p))
    (hζu : ∀ ℓ η (s : ℝ) p, ζ ℓ η (SL2.uSL s • p) = ζ ℓ η p)
    (hζdeckU : ∀ ℓ < n, ∀ᵐ z ∂ν, Ex (lab z) → ∀ γ : I.G.Γ,
      ∀ᵐ p ∂(I.G.lift (lab z)), SameUnits (ζ ℓ (lab z) p) (ζ ℓ (lab z) (γ • p)))
    (hJQ : ∀ ℓ < n, ∀ᵐ z ∂ν, Ex (lab z) → I.HasJQData (lab z) (ζ ℓ (lab z)))
    (hcoset : ∀ ℓ < n, ∀ᵐ z ∂ν, Ex (lab z) → I.SecAt (Wpos ℓ (lab z)) (lab z) →
      I.CaseAt (I.ScalC (ζ ℓ (lab z))) (lab z) →
      I.CosetData (lab z) (epos ℓ (lab z)) {p | I.ScalC (ζ ℓ (lab z)) p})
    (Wneg : ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hWneg0 : ∀ η b, Wneg 0 η b = ⊤)
    (eneg : ℕ → Measure (unitAreaLocus A) → I.G.Cmp → Fin (I.G.V.dV - 1) → ℝ)
    (hWneg : ∀ k, 1 ≤ k → ∀ η b, Wneg (k - 1) η b = Wneg k η b ⊔ Submodule.span ℝ {eneg k η b})
    (ζn : ℕ → Measure (unitAreaLocus A) → I.G.Mt → Measure (ℝ × (Fin 0 → ℝ)))
    (hζnm : ∀ k η, Measurable (ζn k η)) (hζnfin : ∀ k η p, IsFiniteMeasureOnCompacts (ζn k η p))
    (hζnu : ∀ k η (s : ℝ) p, ζn k η (SL2.uSL s • p) = ζn k η p)
    (hζndeckU : ∀ k, 1 ≤ k → k ≤ n → ∀ᵐ z ∂ν, Ex (lab z) → ∀ γ : I.G.Γ,
      ∀ᵐ p ∂(I.G.lift (lab z)), SameUnits (ζn k (lab z) p) (ζn k (lab z) (γ • p)))
    (SK : Measure (unitAreaLocus A) → Prop)
    (hcosetn : ∀ k, 1 ≤ k → k ≤ n → ∀ᵐ z ∂ν, Ex (lab z) → SK (lab z) →
      I.SecAt (Wneg k (lab z)) (lab z) → I.CaseAt (I.ScalC (ζn k (lab z))) (lab z) →
      I.CosetData (lab z) (eneg k (lab z)) {p | I.ScalC (ζn k (lab z)) p})
    (hdisc : ∀ ℓ < n, ∀ᵐ z ∂ν, Ex (lab z) →
      I.SecAt (Wpos ℓ (lab z)) (lab z) → ¬ I.CaseAt (I.DiscC (ζ ℓ (lab z))) (lab z))
    (hmix : ∀ ℓ < n, ∀ᵐ z ∂ν, Ex (lab z) →
      I.SecAt (Wpos ℓ (lab z)) (lab z) → ¬ I.CaseAt (I.MixC (ζ ℓ (lab z))) (lab z))
    (hrel : ∀ᵐ z ∂ν, Ex (lab z) → I.SecAt (Wpos n (lab z)) (lab z) → SK (lab z))
    (hneg0 : ∀ᵐ z ∂ν, Ex (lab z) →
      I.SecAt (Wpos n (lab z)) (lab z) → SK (lab z) → I.SecAt (Wneg n (lab z)) (lab z))
    (hdisc' : ∀ k, 1 ≤ k → k ≤ n → ∀ᵐ z ∂ν, Ex (lab z) → SK (lab z) →
      I.SecAt (Wneg k (lab z)) (lab z) → ¬ I.CaseAt (I.DiscC (ζn k (lab z))) (lab z)) :
    ∀ᵐ z ∂ν, Ex (lab z) → LeafSectionConclusion I.G.toSectionData (lab z) := by
  let Ex' : unitAreaLocus A → Prop := fun z => Ex (lab z)
  have hScalm : ∀ ℓ η, MeasurableSet {p | I.ScalC (ζ ℓ η) p} := fun ℓ η =>
    (measurable_rayStab_translations (hζm ℓ η) (hζfin ℓ η)).2.2.1
  have hScalnm : ∀ k η, MeasurableSet {p | I.ScalC (ζn k η) p} := fun k η =>
    (measurable_rayStab_translations (hζnm k η) (hζnfin k η)).2.2.1
  have hmain := closing_induction ν n
    (fun ℓ z => Ex' z → I.SecAt (Wpos ℓ (lab z)) (lab z))
    (fun ℓ z => Ex' z ∧ I.CaseAt (I.DiscC (ζ ℓ (lab z))) (lab z))
    (fun ℓ z => Ex' z → I.CaseAt (I.ScalC (ζ ℓ (lab z))) (lab z))
    (fun ℓ z => Ex' z ∧ I.CaseAt (I.MixC (ζ ℓ (lab z))) (lab z))
    (fun k z => Ex' z → SK (lab z) ∧ I.SecAt (Wneg k (lab z)) (lab z))
    (fun k z => Ex' z ∧ SK (lab z) ∧ I.CaseAt (I.DiscC (ζn k (lab z))) (lab z))
    (fun k z => Ex' z → I.CaseAt (I.ScalC (ζn k (lab z))) (lab z))
    (fun z => Ex' z → SK (lab z))
    (by
      filter_upwards [hlab] with z hz _
      obtain ⟨hprob, herg, -⟩ := hz
      intro β κ' hβ hdis
      filter_upwards [I.ae_flatAlong_W0 I7 (lab z) (map_uSL_of_ergodic (lab z)) hdis]
        with b hb hbc
      rw [hW0]
      exact (hb hbc).2)
    (fun ℓ hℓ => by
      filter_upwards [hlab, hgood, hJQ ℓ hℓ, hcompl, hζdeckU ℓ hℓ] with z hz hzg hzJ hzc hzD hsec
      obtain ⟨hprob, herg, -⟩ := hz
      by_cases hex : Ex' z
      · rcases I.trichotomy_label_units (ζ ℓ (lab z)) (hζm ℓ _) (hζfin ℓ _) (hζu ℓ _)
          (lab z) (hzD hex) hzg (I.hJQ_of_hasJQData I7 (lab z) _ (hzc hex) (hzJ hex))
          with h | h | h
        · exact Or.inl ⟨hex, h⟩
        · exact Or.inr (Or.inl fun _ => h)
        · exact Or.inr (Or.inr ⟨hex, h⟩)
      · exact Or.inr (Or.inl fun h => absurd h hex))
    (fun ℓ hℓ => by
      filter_upwards [hdisc ℓ hℓ] with z hz hsec hD
      exact hz hD.1 (hsec hD.1) hD.2)
    (fun ℓ hℓ => by
      filter_upwards [hmix ℓ hℓ] with z hz hsec hM
      exact hz hM.1 (hsec hM.1) hM.2)
    (fun ℓ hℓ => by
      filter_upwards [hlab, hcoset ℓ hℓ] with z hz hc hsec hscal hex
      obtain ⟨hprob, -, -⟩ := hz
      exact I.hstep_label I7 (lab z) (Wpos ℓ (lab z)) (Wpos (ℓ + 1) (lab z)) (epos ℓ (lab z))
        (hWpos ℓ hℓ (lab z)) {p | I.ScalC (ζ ℓ (lab z)) p} (hScalm ℓ _)
        (hc hex (hsec hex) (hscal hex)) (hsec hex)
        (hscal hex))
    (by
      filter_upwards [hrel] with z hz hsec hex
      exact hz hex (hsec hex))
    (by
      filter_upwards [hneg0] with z hz hsec hsk hex
      exact ⟨hsk hex, hz hex (hsec hex) (hsk hex)⟩)
    (fun k hk hkn => by
      filter_upwards [hlab, hgood, hζndeckU k hk hkn] with z hz hzg hzD hneg
      obtain ⟨hprob, herg, -⟩ := hz
      by_cases hex : Ex' z
      · rcases I.dichotomy_label_units (ζn k (lab z)) (hζnm k _) (hζnfin k _) (hζnu k _)
          (lab z) (hzD hex) hzg with h | h
        · exact Or.inl ⟨hex, (hneg hex).1, h⟩
        · exact Or.inr fun _ => h
      · exact Or.inr fun h => absurd h hex)
    (fun k hk hkn => by
      filter_upwards [hdisc' k hk hkn] with z hz hneg hD
      exact hz hD.1 hD.2.1 (hneg hD.1).2 hD.2.2)
    (fun k hk hkn => by
      filter_upwards [hlab, hcosetn k hk hkn] with z hz hc hneg hscal hex
      obtain ⟨hprob, -, -⟩ := hz
      obtain ⟨hsk, hsec⟩ := hneg hex
      exact ⟨hsk, I.hstep_label I7 (lab z) (Wneg k (lab z)) (Wneg (k - 1) (lab z))
        (eneg k (lab z)) (hWneg k hk (lab z)) {p | I.ScalC (ζn k (lab z)) p} (hScalnm k _)
        (hc hex hsk hsec (hscal hex)) hsec (hscal hex)⟩)
  filter_upwards [hmain, hlab, hcompl] with z hz hzl hzc hex
  obtain ⟨hprob, -, -⟩ := hzl
  have hW : Wneg 0 (lab z) = fun _ => ⊤ := funext (hWneg0 (lab z))
  have h := (hz hex).2
  rw [hW] at h
  exact I.leafSectionConclusion_of_secAt_top I7 (lab z) (hzc hex) h

end StratumInputs

end Thm18
end RationalBilliards

namespace RationalBilliards
namespace Thm18

open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts PlaqueLabel StratumInputs

section ClosingSK35

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

open StratumInputs in
/-- **The closing argument, with the deck relation of the leaves at the labels only**
(`hdeckθ, hdeckθn`: for every labelling, `ν`-almost every label `η = lab z` of the stage). The
closing argument uses them only through the deck equivariance up to the unit of the centered
measures at the labels (`leafSection_of_closing_ptsUnitsSK35`).

**Theorem 1.10 from the conclusions of Propositions 9.8 (positive and negative stages), 10.3, 11.1
and Lemma 7.16, with one flag for all earlier laws**. Conclusion `ν = μ`. In the proof:
* the flag is `EarlierLaws.exists_flag_rdGood_earlier` (canonical for `ν` and every earlier law
  `(a_{-j})_* ν`, reading predicate a.s. under each), so every flag-indexed hypothesis is asked
  only at flags with `FlagE`; the new hypothesis `hL57e` (E, `EarlierLaws.L57Est`: Lemma 5.5
  "uniformly in `p ≥ 0`", tex 1806–1807; Proposition 5.3 (ii) "uniformly over the earlier measures
  `ρ_s`", tex 1708–1710; proof of Proposition 5.3 (iii), tex 1740–1751) is what that theorem needs;
* `hcosetH, hcosetnH` are the conclusion of Lemma 7.16, second half (tex 2629–2657), proved per
  unit of the stage line. The other hypotheses are the exclusions of the stages (Propositions 9.8,
  10.3, 11.1). The four stage conclusions `hmix, hrel, hdisc, hdiscNeg` are here. -/
theorem backward_moment_criterion_closingSK35 (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (𝔐 : SurfaceModel g κ A) [𝔐.CoverFacts] (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    -- (G)/(X) inputs
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (B : Theorem18Top.ProductBox (unitAreaLocus A)) (hB : B.IsRegular μ)
    (I : StratumInputs 𝔐 μ) (Wt : Set I.G.Mt) (hW : IsBoxLift I.G.toSectionData B Wt)
    (I7 : Sec7Inputs I.G) (hmb : MultBranchInLoci 𝔐 x₀ I.G)
    (hdeck : I.G.DeckPermutesComponents) (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (FI : FlatInputs I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    -- (D)/(E) the almost sure inputs of Lemma 5.7
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hL57 : ∀ Fl, I.IsCanonFlag FI ν Fl → I.L57Inputs FI Fl Kc Γm Γp ν)
    -- (E) the estimates of Lemma 5.7 under the earlier laws (`EarlierLaws.L57Est`)
    (hL57e : ∀ j : ℕ, ∀ Fl, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl →
      EarlierLaws.L57Est I FI Fl Kc Γm Γp (ν.map fun y => SL2.aSL (-(j : ℝ)) • y))
    -- (D/G) deck equivariance of the coordinates (7.3) and of the disintegrations, up to the unit
    (hdeckθ : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc Γm Γp Fl → ∀ s,
      ∀ ℓ < (I.G.V.N - 2) / 2, ∀ᵐ z ∂ν, I.ExS s (lab z) →
      (∃ D, I.PosData FI Kc Γm Γp Fl s ℓ (lab z) D) → ∀ γ : I.G.Γ,
      ∀ᵐ p ∂(I.G.lift (lab z)), p ∈ (I.Dpos FI Kc Γm Γp Fl s ℓ (lab z)).GsetU (lab z) →
      ∃ (r : ℝ≥0∞) (N₁ : Ew (s + ℓ) ≃ₗ[ℝ] Ew (s + ℓ))
        (N₂ : Tq (I.G.V.r - s) →ₗ[ℝ] Ew (s + ℓ)) (c : ℝ),
        r ≠ 0 ∧ r ≠ ∞ ∧ c ≠ 0 ∧ (I.Dpos FI Kc Γm Γp Fl s ℓ (lab z)).θc (lab z) (γ • p) =
          r • ((I.Dpos FI Kc Γm Γp Fl s ℓ (lab z)).θc (lab z) p).map
            (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2)))
    (hdeckθn : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc Γm Γp Fl → ∀ k, 1 ≤ k →
      k ≤ (I.G.V.N - 2) / 2 → ∀ᵐ z ∂ν,
      (∃ D, I.NegData FI Kc Γm Γp Fl k (lab z) D) → ∀ γ : I.G.Γ,
      ∀ᵐ p ∂(I.G.lift (lab z)), p ∈ (I.Dneg FI Kc Γm Γp Fl k (lab z)).GsetU (lab z) →
      ∃ (r : ℝ≥0∞) (N₁ : Ew (I.dwn k) ≃ₗ[ℝ] Ew (I.dwn k)) (N₂ : Tq 0 →ₗ[ℝ] Ew (I.dwn k))
        (c : ℝ), r ≠ 0 ∧ r ≠ ∞ ∧ c ≠ 0 ∧ (I.Dneg FI Kc Γm Γp Fl k (lab z)).θc (lab z) (γ • p) =
          r • ((I.Dneg FI Kc Γm Γp Fl k (lab z)).θc (lab z) p).map
            (fun z => (N₁ z.1 + N₂ z.2, dilS c z.2)))
    -- (E) Lemma 7.16, second half (tex 2629–2657), at the scalar-case labels of the stages
    (hcosetH : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc Γm Γp Fl →
      ∀ s, ∀ ℓ < (I.G.V.N - 2) / 2, ∀ᵐ z ∂ν, I.ExS s (lab z) →
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z)) (lab z) →
        I.CaseAt (I.ScalC ((I.Dpos FI Kc Γm Γp Fl s ℓ (lab z)).zetaU (lab z))) (lab z) →
        I.CosetData (lab z) (I.gEpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z))
          {p | I.ScalC ((I.Dpos FI Kc Γm Γp Fl s ℓ (lab z)).zetaU (lab z)) p})
    (hcosetnH : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc Γm Γp Fl →
      ∀ k, 1 ≤ k → k ≤ (I.G.V.N - 2) / 2 → ∀ᵐ z ∂ν,
        BackwardMoments.IsExceptional id μ (lab z) → I.relStab (lab z) = I.G.V.K →
        I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (lab z)) (lab z) →
        I.CaseAt (I.ScalC ((I.Dneg FI Kc Γm Γp Fl k (lab z)).zetaU (lab z))) (lab z) →
        I.CosetData (lab z) (I.gEneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (lab z))
          {p | I.ScalC ((I.Dneg FI Kc Γm Γp Fl k (lab z)).zetaU (lab z)) p})
    -- (E) Propositions 9.8, 10.3, 11.1 at the stages (the conclusions of Sections 8–11)
    (hmix : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc Γm Γp Fl →
      ∀ s, ∀ ℓ < (I.G.V.N - 2) / 2, ∀ᵐ z ∂ν, I.ExS s (lab z) →
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z)) (lab z) →
          ¬ I.CaseAt (I.MixC ((I.Dpos FI Kc Γm Γp Fl s ℓ (lab z)).zetaU (lab z))) (lab z))
    (hrel : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc Γm Γp Fl →
      ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) →
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ((I.G.V.N - 2) / 2) (lab z))
          (lab z) → I.relStab (lab z) = I.G.V.K)
    (hdisc : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc Γm Γp Fl →
      ∀ s, ∀ ℓ < (I.G.V.N - 2) / 2, ∀ᵐ z ∂ν, I.ExS s (lab z) →
        I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z)) (lab z) →
          ¬ I.CaseAt (I.DiscC ((I.Dpos FI Kc Γm Γp Fl s ℓ (lab z)).zetaU (lab z))) (lab z))
    (hdiscNeg : ∀ lab, IsLabelling ν lab → ∀ Fl, FlagE I FI ν Kc Γm Γp Fl →
      ∀ k, 1 ≤ k → k ≤ (I.G.V.N - 2) / 2 → ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) →
        I.relStab (lab z) = I.G.V.K → I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (lab z))
          (lab z) → ¬ I.CaseAt (I.DiscC ((I.Dneg FI Kc Γm Γp Fl k (lab z)).zetaU (lab z)))
            (lab z)) :
    ν = μ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hyν := I.ae_yperp_of_inputs hg hκ x₀ hμ herg hsupp hdich huniq hlen hmb FI O hrow ν hνM
    hU hsys hheight
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  -- the labels
  obtain ⟨lab, hlabm, hlab, hbind⟩ := Labels.exists_label_unitAreaLocus ν hU
  have hL : IsLabelling ν lab := ⟨hlabm, hlab⟩
  -- the good locus
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  -- the canonical flag of Proposition 5.3, canonical for every earlier law, with the reading
  -- predicate almost surely under each of them (`EarlierLaws.exists_flag_rdGood_earlier`)
  obtain ⟨Fl, hCF, hFlj, hRj⟩ := EarlierLaws.exists_flag_rdGood_earlier I FI hg hκ x₀ hμ herg
    hsupp hdich huniq hlen hmb O hrow ν hνM hU hsys hheight Kc Γm Γp hL57 hL57e
  have hFE : FlagE I FI ν Kc Γm Γp Fl := ⟨hCF, hFlj, hRj⟩
  set Gd := I.Gd57 FI Kc Γm Γp
  -- the reading predicate of Lemma 5.7 holds almost surely (`ae_gd57`)
  have hBG := I.ae_baseGood hg hκ x₀ FI ν hgoodν Fl hCF
  have hGd : ∀ᵐ x ∂ν, Gd Fl x := I.ae_gd57 FI Fl Kc Γm Γp hrow ν hBG hyν (hL57 Fl hCF)
  have hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (Gd Fl) x := by
    filter_upwards [hBG, hGd] with x h1 h2
    exact ⟨h1, h2⟩
  have hRlab := ae_ae_of_bind ν lab hlabm hbind hRν
  -- Lemma 7.2 almost surely
  have hcomplν := I.ae_complete_of_inputs hg hκ x₀ hμ herg hsupp hdec hdich huniq hlen FI O hrow
    ν hU hsys hheight hgoodν
  have hgood := ae_ae_of_bind ν lab hlabm hbind hgoodν
  have hcompl := ae_ae_of_bind ν lab hlabm hbind hcomplν
  have hsuppν : ∀ᵐ x ∂ν, x ∈ μ.support := hgoodν.mono fun x hx => hx.2
  -- the stages, read at the generic points
  obtain ⟨h0, hpos, hneg0', hneg⟩ := I.gStage_spec FI Fl (Gd Fl)
  set ζ : ∀ s : ℕ, ℕ → Measure (unitAreaLocus A) → I.G.Mt →
      Measure (ℝ × (Fin (I.G.V.r - s) → ℝ)) :=
    fun s ℓ η => (I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η with hζ
  set ζn : ℕ → Measure (unitAreaLocus A) → I.G.Mt → Measure (ℝ × (Fin 0 → ℝ)) :=
    fun k η => (I.Dneg FI Kc Γm Γp Fl k η).zetaU η with hζn
  -- Lemma 7.16 (its conclusion at the scalar-case labels, positive and negative stages)
  have hcoset : ∀ s, ∀ ℓ < (I.G.V.N - 2) / 2, ∀ᵐ z ∂ν, I.ExS s (lab z) →
      I.SecAt (I.gWpos FI Fl (Gd Fl) ℓ (lab z)) (lab z) →
      I.CaseAt (I.ScalC (ζ s ℓ (lab z))) (lab z) →
      I.CosetData (lab z) (I.gEpos FI Fl (Gd Fl) ℓ (lab z)) {p | I.ScalC (ζ s ℓ (lab z)) p} :=
    hcosetH lab hL Fl hFE
  have hcosetn : ∀ k, 1 ≤ k → k ≤ (I.G.V.N - 2) / 2 → ∀ᵐ z ∂ν,
      BackwardMoments.IsExceptional id μ (lab z) → I.relStab (lab z) = I.G.V.K →
      I.SecAt (I.gWneg FI Fl (Gd Fl) k (lab z)) (lab z) →
      I.CaseAt (I.ScalC (ζn k (lab z))) (lab z) →
      I.CosetData (lab z) (I.gEneg FI Fl (Gd Fl) k (lab z)) {p | I.ScalC (ζn k (lab z)) p} :=
    hcosetnH lab hL Fl hFE
  have key : ∀ s : ℕ, ∀ᵐ z ∂ν, I.ExS s (lab z) →
      SectionToBox.LeafSectionConclusion I.G.toSectionData (lab z) := by
    intro s
    refine I.leafSection_of_closing_ptsUnitsSK35 I7 ((I.G.V.N - 2) / 2) (I.ExS s) ν lab hlab hgood
      (hcompl.mono fun _ h _ => h) (I.gWpos FI Fl (Gd Fl)) h0
      (I.gEpos FI Fl (Gd Fl)) (fun ℓ _ η b => hpos ℓ η b) (ζ s)
      (fun ℓ η => (I.Dpos FI Kc Γm Γp Fl s ℓ η).measurable_zetaU η)
      (fun ℓ η p => (I.Dpos FI Kc Γm Γp Fl s ℓ η).isFiniteMeasureOnCompacts_zetaU η p)
      (fun ℓ η t p => (I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU_uSL η t p)
      (fun ℓ hℓ => (hdeckθ lab hL Fl hFE s ℓ hℓ).mono fun z hz hex γ =>
        I.ae_sameUnits_Dpos Fl s ℓ (lab z) (hz hex) γ)
      (fun ℓ hℓ => ?_) (hcoset s)
      (I.gWneg FI Fl (Gd Fl)) hneg0' (I.gEneg FI Fl (Gd Fl)) hneg ζn
      (fun k η => (I.Dneg FI Kc Γm Γp Fl k η).measurable_zetaU η)
      (fun k η p => (I.Dneg FI Kc Γm Γp Fl k η).isFiniteMeasureOnCompacts_zetaU η p)
      (fun k η t p => (I.Dneg FI Kc Γm Γp Fl k η).zetaU_uSL η t p)
      (fun k hk hkn => (hdeckθn lab hL Fl hFE k hk hkn).mono fun z hz _ γ =>
        I.ae_sameUnits_Dneg Fl k (lab z) hz γ)
      (fun η => I.relStab η = I.G.V.K)
      (fun k hk hkn => (hcosetn k hk hkn).mono fun _ h hex => h hex.1)
      (hdisc lab hL Fl hFE s) (hmix lab hL Fl hFE s)
      ((hrel lab hL Fl hFE).mono fun _ h hex => h hex.1) ?_
      (fun k hk hkn => (hdiscNeg lab hL Fl hFE k hk hkn).mono fun _ h hex => h hex.1)
    · -- Lemma 7.13: `JQData` (frame `ι_Q` of the constructed data) ⇒ `HasJQData`
      filter_upwards [hlab, hgood, hcompl] with z hz hzg hzc hex
      obtain ⟨hprob, herg', -⟩ := hz
      obtain ⟨hinj, hK, hS⟩ := I.ιQr_spec (lab z) hex.2
      rw [← I.Dpos_ιQ FI Kc Γm Γp Fl s ℓ (lab z)] at hinj hK hS
      exact I.hasJQData_of_ergodicLabel hdeck hR (lab z) hzg hzc _
        ((I.Dpos FI Kc Γm Γp Fl s ℓ (lab z)).jqDataU (lab z) I7 hinj hK hS)
    · -- `hneg0` (F3), with no hypothesis on base points
      filter_upwards [hlab, hRlab] with z hz hzR hex hsec hSK
      obtain ⟨hprob, herg', -⟩ := hz
      exact I.secAt_neg_of_pos_gen I7 FI Fl (I.RdGood FI Fl (Gd Fl)) (fun x hx => hx.1) (lab z)
        (map_uSL_of_ergodic (lab z)) hSK hzR hsec
  have hleaf : ∀ᵐ z ∂ν, BackwardMoments.IsExceptional id μ (lab z) →
      SectionToBox.LeafSectionConclusion I.G.toSectionData (lab z) := by
    filter_upwards [ae_all_iff.2 key] with z hz hex
    exact hz _ ⟨hex, rfl⟩
  exact backward_moment_criterion_of_inputs hg hκ 𝔐 x₀ μ hμ herg hsupp ν hνM hU hsys hheight
    hdec hdich huniq lab hlabm hlab B hB I Wt hW hleaf

end ClosingSK35

end Thm18
end RationalBilliards

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction
