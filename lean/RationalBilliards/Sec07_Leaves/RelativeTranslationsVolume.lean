/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec12_Closing.MeasureOnSheet
import RationalBilliards.Sec07_Leaves.ComponentConsequences

/-!
# The relative translations preserve the affine volume

`lift_R`: for every marked cover and every affine measure `μ`, the translation `R_w`, `w ∈ K`,
preserves the counting lift of `μ` on the complete locus. Proof: cut the path `t ↦ R_{t w}` into
steps that stay in one sheet; on a sheet `μ` is a multiple of the cone volume
(`Sat9Box.exists_sheet`), and in the cone coordinates `R_w` is the shear
`(Y, X) ↦ (Y, X + √Ω(X, Y) w)`, which preserves Lebesgue measure. The constants of different sheets
are never compared. No hypothesis on the support of `μ`.
-/

open Set Filter Topology MeasureTheory
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Top
open Dynamics Moduli Thm18 Sat9Box

/-- a shear along `w` by a function that is invariant along `w` preserves Lebesgue measure -/
theorem shear_volume {N : ℕ} {φ : (Fin N → ℝ) → ℝ} (hφ : Measurable φ) (w : Fin N → ℝ)
    (hw : ∀ x (t : ℝ), φ (x + t • w) = φ x) :
    MeasurePreserving (fun x => x + φ x • w) volume volume := by
  by_cases h0 : w = 0
  · subst h0
    have : (fun x : Fin N → ℝ => x + φ x • (0 : Fin N → ℝ)) = id := by funext x; simp
    rw [this]; exact MeasurePreserving.id _
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  -- coordinates `(u, s) ↦ u + s w`, `u i = 0`
  let ℓ : (Fin N → ℝ) →ₗ[ℝ] ℝ := (w i)⁻¹ • LinearMap.proj i
  have hℓw : ℓ w = 1 := by simp [ℓ, hi]
  let E : Submodule ℝ (Fin N → ℝ) := LinearMap.ker ℓ
  let L : (E × ℝ) ≃ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun z => (z.1 : Fin N → ℝ) + z.2 • w
      map_add' := fun a b => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]; abel
      map_smul' := fun c a => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add]
      invFun := fun x => (⟨x - ℓ x • w, by
        show ℓ _ = 0
        rw [map_sub, map_smul, hℓw, smul_eq_mul, mul_one, sub_self]⟩, ℓ x)
      left_inv := fun z => by
        have hz : ℓ (z.1 : Fin N → ℝ) = 0 := z.1.2
        have h1 : ℓ ((z.1 : Fin N → ℝ) + z.2 • w) = z.2 := by
          rw [map_add, map_smul, hℓw, hz]; simp
        refine Prod.ext (Subtype.ext ?_) h1
        show (z.1 : Fin N → ℝ) + z.2 • w - ℓ ((z.1 : Fin N → ℝ) + z.2 • w) • w = z.1
        rw [h1, add_sub_cancel_right]
      right_inv := fun x => by simp }
  let Lc : (E × ℝ) ≃L[ℝ] (Fin N → ℝ) := L.toContinuousLinearEquiv
  let ν : Measure (E × ℝ) := (Measure.addHaar : Measure E).prod volume
  have hν : ν.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h1 : (ν.map Lc).IsAddHaarMeasure := Lc.isAddHaarMeasure_map ν
  obtain ⟨a, -, hat, ha⟩ := haar_eq_smul (volume : Measure (Fin N → ℝ)) (ν.map Lc)
  -- the shear in these coordinates
  let ψ : E × ℝ → E × ℝ := fun z => (z.1, z.2 + φ (z.1 : Fin N → ℝ))
  have hψ : MeasurePreserving ψ ν ν := by
    refine MeasurePreserving.skew_product (f := id)
      (g := fun (u : E) (s : ℝ) => s + φ (u : Fin N → ℝ))
      (MeasurePreserving.id _) ?_ ?_
    · exact measurable_snd.add (hφ.comp (measurable_subtypeVal.comp measurable_fst))
    · exact Filter.Eventually.of_forall fun u => (measurePreserving_add_right volume _).map_eq
  have hcomm : ∀ z, (fun x => x + φ x • w) (Lc z) = Lc (ψ z) := fun z => by
    show (z.1 : Fin N → ℝ) + z.2 • w + φ ((z.1 : Fin N → ℝ) + z.2 • w) • w =
      (z.1 : Fin N → ℝ) + (z.2 + φ (z.1 : Fin N → ℝ)) • w
    rw [hw, add_smul, add_assoc]
  have hm : Measurable fun x => x + φ x • w := measurable_id.add (hφ.smul_const w)
  have hLm : Measurable Lc := Lc.continuous.measurable
  refine ⟨hm, ?_⟩
  have h2 : (ν.map Lc).map (fun x => x + φ x • w) = ν.map Lc := by
    rw [Measure.map_map hm hLm]
    have : (fun x => x + φ x • w) ∘ Lc = Lc ∘ ψ := funext hcomm
    rw [this, ← Measure.map_map hLm hψ.measurable, hψ.map_eq]
  rw [ha, Measure.map_smul _ hm.aemeasurable, h2]

/-- the shear of the cone coordinates `(Y, X) ↦ (Y, X + √Ω(X, Y) v)` -/
noncomputable def shr (V : VModel) (v : Fin V.dV → ℝ)
    (z : (Fin V.dV → ℝ) × (Fin V.dV → ℝ)) : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) :=
  (z.1, z.2 + Real.sqrt (V.Ωf z.2 z.1) • v)

lemma Ω_add_K (V : VModel) {v : Fin V.dV → ℝ} (hv : v ∈ V.K) (x y : Fin V.dV → ℝ) (t : ℝ) :
    V.Ωf (x + t • v) y = V.Ωf x y := by
  rw [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, (V.mem_K_iff v).1 hv y,
    smul_zero, add_zero]

lemma measurePreserving_shr (V : VModel) {v : Fin V.dV → ℝ} (hv : v ∈ V.K) :
    MeasurePreserving (shr V v) volume volume := by
  have hΩ : Measurable fun z : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) => Real.sqrt (V.Ωf z.2 z.1) :=
    ((Thm18.Sat8.cont_Ω V).comp (continuous_snd.prodMk continuous_fst)).measurable.sqrt
  have h := MeasurePreserving.skew_product (μa := (volume : Measure (Fin V.dV → ℝ)))
    (μb := (volume : Measure (Fin V.dV → ℝ))) (μc := (volume : Measure (Fin V.dV → ℝ)))
    (μd := (volume : Measure (Fin V.dV → ℝ))) (f := id)
    (g := fun (Y X : Fin V.dV → ℝ) => X + Real.sqrt (V.Ωf X Y) • v)
    (MeasurePreserving.id _) (measurable_snd.add (hΩ.smul_const v))
    (Filter.Eventually.of_forall fun Y => (shear_volume
      (φ := fun X => Real.sqrt (V.Ωf X Y))
      (((Thm18.Sat8.cont_Ω V).comp (continuous_id.prodMk continuous_const)).measurable.sqrt) v
      fun x t => by simp only [Ω_add_K V hv]).map_eq)
  exact h

/-- the shear as a measurable equivalence; its inverse is the shear along `-v` -/
noncomputable def shrE (V : VModel) {v : Fin V.dV → ℝ} (hv : v ∈ V.K) :
    ((Fin V.dV → ℝ) × (Fin V.dV → ℝ)) ≃ᵐ ((Fin V.dV → ℝ) × (Fin V.dV → ℝ)) where
  toFun := shr V v
  invFun := shr V (-v)
  left_inv := fun z => by
    simp only [shr, Ω_add_K V hv, smul_neg]
    exact Prod.ext rfl (add_neg_cancel_right _ _)
  right_inv := fun z => by
    simp only [shr, smul_neg, ← neg_smul, Ω_add_K V hv]
    exact Prod.ext rfl (by simp)
  measurable_toFun := (measurePreserving_shr V hv).measurable
  measurable_invFun := (measurePreserving_shr V (V.K.neg_mem hv)).measurable

lemma volume_shr_image (V : VModel) {v : Fin V.dV → ℝ} (hv : v ∈ V.K)
    (A : Set ((Fin V.dV → ℝ) × (Fin V.dV → ℝ))) : volume (shr V v '' A) = volume A := by
  have h : MeasurePreserving (shrE V hv) volume volume := measurePreserving_shr V hv
  have h1 := h.measure_preimage_equiv (shrE V hv '' A)
  rw [preimage_image_eq _ (shrE V hv).injective] at h1
  exact h1.symm

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ)

/-- the counting lift on a sheet -/
lemma lift_sheet {O T : Set G.Mt} (hinj : InjOn G.pr O) (hTO : T ⊆ O) (hT : MeasurableSet T)
    (hT' : MeasurableSet (G.pr '' T)) : G.lift μ T = μ (G.pr '' T) := by
  rw [G.lift_apply _ _ hT, ← lintegral_indicator_one hT']
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ G.pr '' T
  · obtain ⟨p, hp, rfl⟩ := hx
    have h : G.pr ⁻¹' {G.pr p} ∩ T = {p} := by
      ext q
      constructor
      · rintro ⟨hq, hqT⟩; exact hinj (hTO hqT) (hTO hp) hq
      · rintro rfl; exact ⟨rfl, hp⟩
    rw [h, indicator_of_mem (show G.pr p ∈ G.pr '' T from ⟨p, hp, rfl⟩), Set.encard_singleton]; rfl
  · have h : G.pr ⁻¹' {x} ∩ T = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro q ⟨hq, hqT⟩
      exact hx ⟨q, hqT, hq⟩
    rw [h, indicator_of_notMem hx, Set.encard_empty]; rfl

lemma cone_Rw {v : Fin G.V.dV → ℝ} (hv : v ∈ G.V.K) {ε : ℝ} (hε : ε < 1) {T : Set G.Mt}
    (hT : T ⊆ G.comp ⁻¹' G.completeC) :
    Sat9Box.coneSet G (Ioo (1 - ε) (1 + ε)) (G.Rw v '' T) =
      shr G.V v '' Sat9Box.coneSet G (Ioo (1 - ε) (1 + ε)) T := by
  have key : ∀ r ∈ Ioo (1 - ε) (1 + ε), ∀ q ∈ T,
      (r • (G.dev (G.Rw v q)).2, r • (G.dev (G.Rw v q)).1) =
        shr G.V v (r • (G.dev q).2, r • (G.dev q).1) := by
    intro r hr q hq
    have hr0 : 0 ≤ r := by linarith [hr.1]
    rw [(G.Rw_spec (hT hq) hv).2]
    simp only [shr, map_smul, LinearMap.smul_apply, G.dev_area, smul_eq_mul, mul_one,
      Real.sqrt_mul_self hr0, smul_add]
  ext z
  constructor
  · rintro ⟨r, hr, _, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨_, ⟨r, hr, q, hq, rfl⟩, (key r hr q hq).symm⟩
  · rintro ⟨_, ⟨r, hr, q, hq, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨q, hq, rfl⟩, (key r hr q hq).symm⟩

lemma injOn_Rw {v : Fin G.V.dV → ℝ} (hv : v ∈ G.V.K) :
    InjOn (G.Rw v) (G.comp ⁻¹' G.completeC) := by
  intro p hp q hq h
  obtain ⟨h1, h2⟩ := G.Rw_spec hp hv
  obtain ⟨h3, h4⟩ := G.Rw_spec hq hv
  rw [h, h4] at h2
  rw [h, h3] at h1
  exact (G.eq_of_dev_fst_eq hp h1 (add_right_cancel (congrArg Prod.fst h2))).symm

lemma measurable_image_Rw {v : Fin G.V.dV → ℝ} (hv : v ∈ G.V.K) {T : Set G.Mt}
    (hT : MeasurableSet T) (hTC : T ⊆ G.comp ⁻¹' G.completeC) : MeasurableSet (G.Rw v '' T) := by
  have := G.locallyCompactSpace_Mt
  have := Labels.polishSpace_of_locallyCompact G.Mt
  refine hT.image_of_continuousOn_injOn ?_ ((injOn_Rw G hv).mono hTC)
  exact (Sat8.R_cont G).comp (f := fun p => (v, p)) (by fun_prop) fun p hp => ⟨hv, hTC hp⟩

/-- **one short step** -/
theorem step {O : ℕ → Set G.Mt} (hOo : ∀ i, IsOpen (O i))
    (hO : ∀ i, InjOn G.pr (O i) ∧ ∃ (ε : ℝ) (C : ℝ≥0∞), ε < 1 ∧ ∀ T ⊆ O i, MeasurableSet T →
        μ (G.pr '' T) = C * volume (Sat9Box.coneSet G (Ioo (1 - ε) (1 + ε)) T))
    {v : Fin G.V.dV → ℝ} (hv : v ∈ G.V.K) {T : Set G.Mt} (hT : MeasurableSet T)
    (hTC : T ⊆ G.comp ⁻¹' G.completeC) (h : ∀ p ∈ T, ∃ i, p ∈ O i ∧ G.Rw v p ∈ O i) :
    G.lift μ (G.Rw v '' T) = G.lift μ T := by
  have := G.locallyCompactSpace_Mt
  have := Labels.polishSpace_of_locallyCompact G.Mt
  let B : ℕ → Set G.Mt := fun i => {p ∈ T | p ∈ O i ∧ G.Rw v p ∈ O i}
  have hBm : ∀ i, MeasurableSet (B i) := fun i => by
    have h1 : ContinuousOn (G.Rw v) T :=
      (Sat8.R_cont G).comp (f := fun p => (v, p)) (by fun_prop) fun p hp => ⟨hv, hTC hp⟩
    have h2 : B i = T ∩ O i ∩ (T ∩ G.Rw v ⁻¹' O i) := by
      ext p; simp only [B, mem_ofPred_eq, mem_inter_iff, mem_preimage]; tauto
    rw [h2]
    obtain ⟨W, hW, hWT⟩ := (continuousOn_iff'.1 h1) (O i) (hOo i)
    rw [inter_comm T (G.Rw v ⁻¹' O i), hWT]
    exact (hT.inter (hOo i).measurableSet).inter (hW.measurableSet.inter hT)
  have hTU : T = ⋃ i, disjointed B i := by
    rw [iUnion_disjointed]
    ext p
    exact ⟨fun hp => mem_iUnion.2 ((h p hp).imp fun i hi => ⟨hp, hi⟩), fun hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hp; exact hi.1⟩
  have hD : ∀ i, disjointed B i ⊆ B i := disjointed_subset B
  have hDm := MeasurableSet.disjointed hBm
  have hDC : ∀ i, disjointed B i ⊆ G.comp ⁻¹' G.completeC := fun i p hp => hTC (hD i hp).1
  have hpiece : ∀ i, G.lift μ (G.Rw v '' disjointed B i) = G.lift μ (disjointed B i) := by
    intro i
    obtain ⟨hinj, ε, C, hε, hC⟩ := hO i
    have h1 : disjointed B i ⊆ O i := fun p hp => (hD i hp).2.1
    have h2 : G.Rw v '' disjointed B i ⊆ O i := by
      rintro _ ⟨p, hp, rfl⟩; exact (hD i hp).2.2
    have h3 := measurable_image_Rw G hv (hDm i) (hDC i)
    have hpr : ∀ S ⊆ O i, MeasurableSet S → MeasurableSet (G.pr '' S) := fun S hS hSm =>
      hSm.image_of_measurable_injOn G.pr_cont.measurable (hinj.mono hS)
    rw [lift_sheet G hinj h1 (hDm i) (hpr _ h1 (hDm i)), lift_sheet G hinj h2 h3 (hpr _ h2 h3),
      hC _ h1 (hDm i), hC _ h2 h3, cone_Rw G hv hε (hDC i), volume_shr_image G.V hv]
  have hdis := disjoint_disjointed B
  conv_lhs => rw [hTU, image_iUnion]
  conv_rhs => rw [hTU]
  rw [measure_iUnion hdis hDm, measure_iUnion ?_ fun i => measurable_image_Rw G hv (hDm i) (hDC i)]
  · exact tsum_congr hpiece
  · intro i j hij
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have := injOn_Rw G hv (hDC j hq) (hDC i hp) hqp
    subst this
    exact disjoint_left.1 (hdis hij) hp hq

lemma Rw_add {v v' : Fin G.V.dV → ℝ} (hv : v ∈ G.V.K) (hv' : v' ∈ G.V.K) {p : G.Mt}
    (hp : G.comp p ∈ G.completeC) : G.Rw (v + v') p = G.Rw v' (G.Rw v p) := by
  obtain ⟨h1, h2⟩ := G.Rw_spec hp hv
  obtain ⟨h3, h4⟩ := G.Rw_spec (show G.comp (G.Rw v p) ∈ _ by rw [h1]; exact hp) hv'
  obtain ⟨h5, h6⟩ := G.Rw_spec hp (G.V.K.add_mem hv hv')
  have h7 : G.comp (G.Rw v' (G.Rw v p)) = G.comp p := h3.trans h1
  refine (G.eq_of_dev_fst_eq (by rw [h7]; exact hp) (h5.trans h7.symm) ?_)
  rw [h6, h4, h2, add_assoc]

/-- **The field `lift_R` of `StratumGeom` is a theorem** (tex 2269–2271): the relative translations
preserve the counting lift of an affine measure on the complete locus. -/
theorem lift_R (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    {w : Fin G.V.dV → ℝ} (hw : w ∈ G.V.K) :
    ((G.lift μ).restrict (G.comp ⁻¹' G.completeC)).map (G.Rw w) =
      (G.lift μ).restrict (G.comp ⁻¹' G.completeC) := by
  classical
  have hCm : MeasurableSet (G.comp ⁻¹' G.completeC) := G.measurable_comp G.measurableSet_completeC
  -- countably many sheets
  choose Os hOo hpO hprI _ ε C _ hε1 _ hC using fun p => exists_sheet G hμ p
  rcases isEmpty_or_nonempty G.Mt with hemp | ⟨⟨p₀⟩⟩
  · exact Measure.ext fun E _ => by rw [Subsingleton.elim E ∅]; simp
  obtain ⟨S, hSc, hScv⟩ := TopologicalSpace.countable_cover_nhds fun p => (hOo p).mem_nhds (hpO p)
  have hSne : S.Nonempty := by
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hScv.symm.subset (mem_univ p₀)); exact ⟨p, hp⟩
  obtain ⟨u, rfl⟩ := hSc.exists_eq_range hSne
  let O : ℕ → Set G.Mt := fun i => Os (u i)
  have hcov : ∀ p, ∃ i, p ∈ O i := fun p => by
    obtain ⟨q, ⟨i, rfl⟩, hq⟩ := mem_iUnion₂.1 (hScv.symm.subset (mem_univ p)); exact ⟨i, hq⟩
  have hstep := @step g m κ X _ _ _ _ _ _ _ _ _ A hS μ G O (fun i => hOo _)
    (fun i => ⟨hprI _, ε _, C _, hε1 _, hC _⟩)
  have hvK : ∀ n : ℕ, ((n : ℝ) + 1)⁻¹ • w ∈ G.V.K := fun n => G.V.K.smul_mem _ hw
  have htK : ∀ t : ℝ, t • w ∈ G.V.K := fun t => G.V.K.smul_mem _ hw
  have hRm : ∀ t : ℝ, Measurable fun p : (G.comp ⁻¹' G.completeC : Set G.Mt) =>
      G.Rw (t • w) p := fun t =>
    (continuousOn_iff_continuous_domRestrict.1 ((Sat8.R_cont G).comp (f := fun p => (t • w, p))
      (by fun_prop) fun p hp => ⟨htK t, hp⟩)).measurable
  -- the points moved in `n + 1` short steps
  let Q : ℕ → Set G.Mt := fun n => {p ∈ G.comp ⁻¹' G.completeC | ∀ k ≤ n,
    ∃ i, G.Rw (((k : ℝ) * ((n : ℝ) + 1)⁻¹) • w) p ∈ O i ∧
      G.Rw ((((k : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) • w) p ∈ O i}
  have hQm : ∀ n, MeasurableSet (Q n) := fun n => by
    have h1 : Q n = Subtype.val '' {p : (G.comp ⁻¹' G.completeC : Set G.Mt) | ∀ k ≤ n,
        ∃ i, G.Rw (((k : ℝ) * ((n : ℝ) + 1)⁻¹) • w) p ∈ O i ∧
          G.Rw ((((k : ℝ) + 1) * ((n : ℝ) + 1)⁻¹) • w) p ∈ O i} := by
      ext p
      constructor
      · rintro ⟨hp, h⟩; exact ⟨⟨p, hp⟩, h, rfl⟩
      · rintro ⟨q, h, rfl⟩; exact ⟨q.2, h⟩
    rw [h1]
    refine hCm.subtype_image ?_
    simp only [ofPred_forall, ofPred_exists]
    exact MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun i =>
      (hRm _ (hOo _).measurableSet).inter (hRm _ (hOo _).measurableSet)
  have hQcov : ∀ p ∈ G.comp ⁻¹' G.completeC, ∃ n, p ∈ Q n := by
    intro p hp
    have hc : ContinuousOn (fun t : ℝ => G.Rw (t • w) p) (Icc 0 1) :=
      (Sat8.R_cont G).comp (f := fun t : ℝ => (t • w, p)) (by fun_prop) fun t _ => ⟨htK t, hp⟩
    have hop : ∀ i, ∃ W : Set ℝ, IsOpen W ∧
        (fun t : ℝ => G.Rw (t • w) p) ⁻¹' O i ∩ Icc 0 1 = W ∩ Icc 0 1 := fun i =>
      continuousOn_iff'.1 hc (O i) (hOo _)
    choose W hWo hW using hop
    obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      hWo (fun t ht => by
        obtain ⟨i, hi⟩ := hcov (G.Rw (t • w) p)
        exact mem_iUnion.2 ⟨i, ((hW i).subset ⟨hi, ht⟩).1⟩)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine ⟨n, hp, fun k hk => ?_⟩
    have hk' : (k : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have t1 : (k : ℝ) * ((n : ℝ) + 1)⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [← div_eq_mul_inv, div_le_one hn0]; linarith⟩
    have t2 : ((k : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ ∈ Icc (0 : ℝ) 1 := ⟨by positivity, by
      rw [← div_eq_mul_inv, div_le_one hn0]; exact hk'⟩
    obtain ⟨i, hi⟩ := hball _ t1
    refine ⟨i, ((hW i).symm.subset ⟨hi (Metric.mem_ball_self hδ), t1⟩).1,
      ((hW i).symm.subset ⟨hi ?_, t2⟩).1⟩
    rw [Metric.mem_ball, Real.dist_eq, add_one_mul, add_sub_cancel_left, abs_of_pos (by positivity),
      ← one_div]
    exact hn
  -- on `Q n`
  have hQ : ∀ n, ∀ T ⊆ Q n, MeasurableSet T → G.lift μ (G.Rw w '' T) = G.lift μ T := by
    intro n T hTQ hT
    have hTC : T ⊆ G.comp ⁻¹' G.completeC := fun p hp => (hTQ hp).1
    have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
    have hind : ∀ k ≤ n + 1, G.lift μ (G.Rw (((k : ℝ) * ((n : ℝ) + 1)⁻¹) • w) '' T) =
        G.lift μ T := by
      intro k
      induction k with
      | zero =>
        intro _
        congr 1
        have h0 : ∀ p ∈ T, G.Rw ((((0 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹) • w) p = p := fun p hp => by
          obtain ⟨h2, h3⟩ := G.Rw_spec (hTC hp) (w := 0) G.V.K.zero_mem
          rw [show ((((0 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹) • w) = 0 by simp]
          exact G.eq_of_dev_fst_eq (hTC hp) h2 (by rw [h3, add_zero])
        ext p
        exact ⟨fun ⟨q, hq, h⟩ => by rw [h0 q hq] at h; exact h ▸ hq, fun hp => ⟨p, hp, h0 p hp⟩⟩
      | succ k ih =>
        intro hk
        have hk' : k ≤ n := by omega
        rw [← ih (by omega)]
        set v := ((n : ℝ) + 1)⁻¹ • w with hvdef
        have hadd : ∀ p ∈ T, G.Rw ((((k + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹) • w) p =
            G.Rw v (G.Rw (((k : ℝ) * ((n : ℝ) + 1)⁻¹) • w) p) := fun p hp => by
          rw [← Rw_add G (htK _) (hvK n) (hTC hp)]
          congr 1
          rw [← add_smul]; push_cast; ring_nf
        have himg : G.Rw ((((k + 1 : ℕ) : ℝ) * ((n : ℝ) + 1)⁻¹) • w) '' T =
            G.Rw v '' (G.Rw (((k : ℝ) * ((n : ℝ) + 1)⁻¹) • w) '' T) := by
          rw [image_image]; exact image_congr hadd
        rw [himg]
        refine hstep (hvK n) (measurable_image_Rw G (htK _) hT hTC) ?_ ?_
        · rintro _ ⟨p, hp, rfl⟩
          rw [mem_preimage]
          rw [(G.Rw_spec (hTC hp) (htK _)).1]; exact hTC hp
        · rintro _ ⟨p, hp, rfl⟩
          obtain ⟨i, h1, h2⟩ := (hTQ hp).2 k hk'
          refine ⟨i, h1, ?_⟩
          rw [← hadd p hp]; push_cast; exact h2
    have h1 := hind (n + 1) le_rfl
    push_cast at h1
    rwa [mul_inv_cancel₀ hn0, one_smul] at h1
  -- all Borel subsets of the complete locus
  have hall : ∀ T ⊆ G.comp ⁻¹' G.completeC, MeasurableSet T →
      G.lift μ (G.Rw w '' T) = G.lift μ T := by
    intro T hTC hT
    have hTU : T = ⋃ n, T ∩ disjointed Q n := by
      rw [← inter_iUnion, iUnion_disjointed]
      exact (inter_eq_left.2 fun p hp => mem_iUnion.2 (hQcov p (hTC hp))).symm
    have hDm : ∀ n, MeasurableSet (T ∩ disjointed Q n) := fun n =>
      hT.inter (MeasurableSet.disjointed hQm n)
    have hdis : Pairwise (Function.onFun Disjoint fun n => T ∩ disjointed Q n) := fun i j hij =>
      (disjoint_disjointed Q hij).mono inter_subset_right inter_subset_right
    conv_lhs => rw [hTU, image_iUnion]
    conv_rhs => rw [hTU]
    rw [measure_iUnion hdis hDm, measure_iUnion ?_ fun i => measurable_image_Rw G hw (hDm i)
      (inter_subset_left.trans hTC)]
    · exact tsum_congr fun n => hQ n _ (inter_subset_right.trans (disjointed_subset Q n)) (hDm n)
    · intro i j hij
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      have := injOn_Rw G hw (hTC hq.1) (hTC hp.1) hqp
      subst this
      exact disjoint_left.1 (hdis hij) hp hq
  have hRcont : ContinuousOn (G.Rw w) (G.comp ⁻¹' G.completeC) :=
    (Sat8.R_cont G).comp (f := fun p => (w, p)) (by fun_prop) fun p hp => ⟨hw, hp⟩
  refine Measure.ext fun E hE => ?_
  rw [Measure.map_apply_of_aemeasurable (hRcont.aemeasurable hCm) hE, Measure.restrict_apply hE,
    Measure.restrict_apply' hCm]
  have hpm : MeasurableSet (G.Rw w ⁻¹' E ∩ G.comp ⁻¹' G.completeC) := by
    have h1 : G.Rw w ⁻¹' E ∩ G.comp ⁻¹' G.completeC = Subtype.val ''
        ((fun p : (G.comp ⁻¹' G.completeC : Set G.Mt) => G.Rw ((1 : ℝ) • w) p) ⁻¹' E) := by
      ext p
      constructor
      · rintro ⟨h, hp⟩; exact ⟨⟨p, hp⟩, by rw [mem_preimage, one_smul]; exact h, rfl⟩
      · rintro ⟨q, h, rfl⟩
        rw [mem_preimage, one_smul] at h; exact ⟨h, q.2⟩
    rw [h1]; exact hCm.subtype_image (hRm 1 hE)
  rw [← hall _ inter_subset_right hpm]
  congr 1
  ext q
  constructor
  · rintro ⟨p, ⟨hpE, hp⟩, rfl⟩
    exact ⟨hpE, by rw [mem_preimage, (G.Rw_spec hp hw).1]; exact hp⟩
  · rintro ⟨hqE, hq⟩
    have hnw := G.V.K.neg_mem hw
    have hc : G.comp (G.Rw (-w) q) ∈ G.completeC := by rw [(G.Rw_spec hq hnw).1]; exact hq
    have h0 : G.Rw w (G.Rw (-w) q) = q := by
      rw [← Rw_add G hnw hw hq, neg_add_cancel]
      obtain ⟨h2, h3⟩ := G.Rw_spec hq (w := 0) G.V.K.zero_mem
      exact G.eq_of_dev_fst_eq hq h2 (by rw [h3, add_zero])
    exact ⟨_, ⟨by rw [mem_preimage, h0]; exact hqE, hc⟩, h0⟩

end Sat10Top
end RationalBilliards
