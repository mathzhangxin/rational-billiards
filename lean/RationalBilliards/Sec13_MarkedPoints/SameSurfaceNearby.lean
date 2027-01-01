/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.QuotientInCharts
import RationalBilliards.Sec13_MarkedPoints.TripleCoverStratum

/-!
# Two descriptions of a stratum agree near a common surface

A stratum is described by a level cover with surfaces on a fixed smooth surface (`SurfaceModel`).
If a point `x₁` of one level cover and a point `x₂` of another are the same translation surface,
then a homeomorphism between neighbourhoods of `x₁` and `x₂` carries each surface to an isomorphic
one: the periods are local coordinates on both sides (tex 756–772).

* (D) `IsoTS a b Φ`: `Φ` is an isomorphism of the translation structures `a` and `b`, on two smooth
  surfaces;
* (D) `push Φ η`, `push_mem`: the closed forms that vanish near the marked points are carried over
  by an isomorphism, which need not be smooth at the marked points;
* **`exists_local_homeo`**: the homeomorphism.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13 Moduli

set_option linter.unusedSectionVars false

section Iso

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S]
  {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T]
  {R : Type} [TopologicalSpace R] [T2Space R] [CompactSpace R] [ConnectedSpace R]
  [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) R]
  {m : ℕ} {κ : Fin m → ℕ} {p : Fin m → S} {q : Fin m → T} {s : Fin m → R}
  {a : TranslationStructure S p κ} {b : TranslationStructure T q κ}
  {c : TranslationStructure R s κ}

/-- (D) **isomorphism of translation structures on two smooth surfaces**: a homeomorphism that
matches the marked points in their order, is a `C¹` diffeomorphism off them and carries one form to
the other -/
structure IsoTS (a : TranslationStructure S p κ) (b : TranslationStructure T q κ) (Φ : S ≃ₜ T) :
    Prop where
  marks : ∀ i, Φ (p i) = q i
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ (range p)ᶜ
  smooth_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm (range q)ᶜ
  form : ∀ x, x ∉ range p → ∀ v : ℂ, cv b (Φ x) (dm Φ x v) = cv a x v

namespace IsoTS

variable {Φ : S ≃ₜ T} {Ψ : T ≃ₜ R}

lemma notMem (h : IsoTS a b Φ) {x : S} (hx : x ∉ range p) : Φ x ∉ range q := by
  rintro ⟨i, hi⟩; exact hx ⟨i, Φ.injective ((h.marks i).trans hi)⟩

lemma notMem_symm (h : IsoTS a b Φ) {y : T} (hy : y ∉ range q) : Φ.symm y ∉ range p := by
  rintro ⟨i, hi⟩; exact hy ⟨i, by rw [← h.marks, hi, Φ.apply_symm_apply]⟩

lemma hd (h : IsoTS a b Φ) {x : S} (hx : x ∉ range p) : HD Φ (dm Φ x) x :=
  HD.of_contMDiffAt (h.smooth.contMDiffAt ((isOpen_unmarked p).mem_nhds hx))

lemma hd_symm (h : IsoTS a b Φ) {y : T} (hy : y ∉ range q) : HD Φ.symm (dm Φ.symm y) y :=
  HD.of_contMDiffAt (h.smooth_symm.contMDiffAt ((isOpen_unmarked q).mem_nhds hy))

lemma dm_dm (h : IsoTS a b Φ) {x : S} (hx : x ∉ range p) (v : ℂ) :
    dm Φ.symm (Φ x) (dm Φ x v) = v := by
  have h1 := (h.hd_symm (h.notMem hx)).comp (h.hd hx)
  have h2 : HD (fun x => Φ.symm (Φ x)) (ContinuousLinearMap.id ℝ ℂ) x :=
    (HD.id x).congr (Eventually.of_forall fun y => Φ.symm_apply_apply y)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1.unique h2)

lemma dm_dm' (h : IsoTS a b Φ) {y : T} (hy : y ∉ range q) (v : ℂ) :
    dm Φ (Φ.symm y) (dm Φ.symm y v) = v := by
  have h1 := (h.hd (h.notMem_symm hy)).comp (h.hd_symm hy)
  have h2 : HD (fun y => Φ (Φ.symm y)) (ContinuousLinearMap.id ℝ ℂ) y :=
    (HD.id y).congr (Eventually.of_forall fun y => Φ.apply_symm_apply y)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h1.unique h2)

lemma symm (h : IsoTS a b Φ) : IsoTS b a Φ.symm where
  marks i := by rw [Homeomorph.symm_apply_eq, h.marks]
  smooth := h.smooth_symm
  smooth_symm := h.smooth
  form y hy v := by
    have h1 := h.form _ (h.notMem_symm hy) (dm Φ.symm y v)
    rw [h.dm_dm' hy, Φ.apply_symm_apply] at h1
    exact h1.symm

lemma trans (h : IsoTS a b Φ) (h' : IsoTS b c Ψ) : IsoTS a c (Φ.trans Ψ) where
  marks i := (congrArg Ψ (h.marks i)).trans (h'.marks i)
  smooth := h'.smooth.comp h.smooth fun _ hx => h.notMem hx
  smooth_symm := h.smooth_symm.comp h'.smooth_symm fun _ hx => h'.notMem_symm hx
  form x hx v := by
    have h1 : dm (Φ.trans Ψ) x = (dm Ψ (Φ x)).comp (dm Φ x) :=
      ((h'.hd (h.notMem hx)).comp (h.hd hx)).dm_eq
    rw [h1]
    exact (h'.form _ (h.notMem hx) _).trans (h.form x hx v)

/-- isomorphisms on one smooth surface -/
lemma of_equiv {a' : TranslationStructure S p κ} (h : a.IsMarkedDiffeoEquiv a') :
    ∃ Φ : S ≃ₜ S, IsoTS a a' Φ := by
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  exact ⟨f, hf.map_marked, hf.smooth, hf.smooth_symm, fun x _ v =>
    congrArg (fun η : FF S => η x v) (aff_c1 hf).2⟩

lemma isMarkedDiffeoEquiv {a' : TranslationStructure S p κ} {Φ : S ≃ₜ S} (h : IsoTS a a' Φ) :
    a.IsMarkedDiffeoEquiv a' := by
  have h1 : IsAffineHomeo a a' 1 Φ := ⟨h.marks, h.smooth, h.smooth_symm, fun x hx v => by
    rw [Matrix.one_mulVec]
    have e : a'.complexCovector (Φ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v) = a.complexCovector x v :=
      h.form x hx v
    rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, e]⟩
  exact h1.isMarkedDiffeoEquiv

end IsoTS

open Classical in
/-- (D) a form carried over by a homeomorphism that is smooth off the marked points; zero at the
marked points -/
noncomputable def push (q : Fin m → T) (Φ : S ≃ₜ T) (η : FF S) : FF T := fun y =>
  if y ∈ range q then 0 else (η (Φ.symm y)).comp (dm Φ.symm y)

lemma push_apply {Φ : S ≃ₜ T} (h : IsoTS a b Φ) (η : FF S) {x : S} (hx : x ∉ range p) (v : ℂ) :
    push q Φ η (Φ x) (dm Φ x v) = η x v := by
  rw [push, ite_eq_right (h.notMem hx), ContinuousLinearMap.comp_apply, h.dm_dm hx,
    Φ.symm_apply_apply]

/-- a closed form that vanishes near the marked points is carried to such a form -/
lemma push_mem {Φ : S ≃ₜ T} (h : IsoTS a b Φ) {η : FF S} (hη : η ∈ VF p) : push q Φ η ∈ VF q := by
  have hz : ∀ i, ∀ᶠ y in 𝓝 (q i), push q Φ η y = 0 := fun i => by
    have h1 : Tendsto Φ.symm (𝓝 (q i)) (𝓝 (p i)) := by
      have := Φ.symm.continuous.tendsto (q i)
      rwa [h.symm.marks] at this
    filter_upwards [h1.eventually (hη.2 i)] with y hy
    rw [push, hy, ContinuousLinearMap.zero_comp, ite_self]
  refine ⟨fun y => ?_, hz⟩
  by_cases hy : y ∈ range q
  · obtain ⟨i, rfl⟩ := hy
    exact ⟨fun _ => 0, contMDiffAt_const, (hz i).mono fun y hy => by rw [hy]; exact HD.const 0 y⟩
  · obtain ⟨g, hg, hgd⟩ := hη.1 (Φ.symm y)
    have ho := (isOpen_unmarked q).mem_nhds hy
    refine ⟨fun y => g (Φ.symm y), hg.comp y (h.smooth_symm.contMDiffAt ho), ?_⟩
    filter_upwards [(Φ.symm.continuous.tendsto y).eventually hgd, ho] with z hz hzq
    rw [push, ite_eq_right hzq]
    exact hz.comp (h.hd_symm hzq)

lemma push_lin (Φ : S ≃ₜ T) {d : ℕ} (φ : Fin d → FF S) (v : Fin d → ℂ) :
    push q Φ (lin φ v) = lin (fun k => push q Φ (φ k)) v := by
  funext y; ext u
  rw [lin_apply]
  by_cases hy : y ∈ range q
  · simp only [push, ite_eq_left hy]
    exact (Finset.sum_eq_zero fun k _ => mul_zero (v k)).symm
  · simp only [push, ite_eq_right hy, ContinuousLinearMap.comp_apply]
    exact lin_apply φ v _ _

/-- an isomorphism stays one after a change of the forms that correspond -/
lemma IsoTS.add {Φ : S ≃ₜ T} (h : IsoTS a b Φ) {η : FF S} {a' : TranslationStructure S p κ}
    {b' : TranslationStructure T q κ} (ha : cv a' = cv a + η) (hb : cv b' = cv b + push q Φ η) :
    IsoTS a' b' Φ where
  marks := h.marks
  smooth := h.smooth
  smooth_symm := h.smooth_symm
  form x hx v := by
    rw [ha, hb]
    exact congrArg₂ (· + ·) (h.form x hx v) (push_apply h η hx v)

end Iso

section Local

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X₁ : Type} [TopologicalSpace X₁] [T2Space X₁] [LocallyCompactSpace X₁]
  [SecondCountableTopology X₁] [MeasurableSpace X₁] [BorelSpace X₁]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X₁]
  [MulAction SL(2, ℝ) X₁] [MulAction {r : ℝ // 0 < r} X₁] {A₁ : X₁ → ℝ}
  [h₁ : IsAbelianStratum g κ A₁]
  {X₂ : Type} [TopologicalSpace X₂] [T2Space X₂] [LocallyCompactSpace X₂]
  [SecondCountableTopology X₂] [MeasurableSpace X₂] [BorelSpace X₂]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X₂]
  [MulAction SL(2, ℝ) X₂] [MulAction {r : ℝ // 0 < r} X₂] {A₂ : X₂ → ℝ}
  [h₂ : IsAbelianStratum g κ A₂]
  {𝔐₁ : SurfaceModel g κ A₁} {𝔐₂ : SurfaceModel g κ A₂}

/-- **two level covers with a common surface are homeomorphic near it, by a homeomorphism that keeps
the surface** -/
theorem exists_local_homeo {x₁ : X₁} {x₂ : X₂} {Φ : 𝔐₁.S₀ ≃ₜ 𝔐₂.S₀}
    (h : IsoTS (𝔐₁.α x₁) (𝔐₂.α x₂) Φ) : ∃ φ : OpenPartialHomeomorph X₁ X₂, x₁ ∈ φ.source ∧
      ∀ᶠ u in 𝓝 x₁, ∃ Ψ, IsoTS (𝔐₁.α u) (𝔐₂.α (φ u)) Ψ := by
  classical
  obtain ⟨C₁, -⟩ := exists_pCh 𝔐₁ (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) x₁)
    (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) x₁)
  obtain ⟨C₂, -⟩ := exists_pCh 𝔐₂ (chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) x₂)
    (mem_chart_source (PeriodSpace (abelianPeriodDim g m)) x₂)
  obtain ⟨Φ₁, hΦ₁⟩ := IsoTS.of_equiv (C₁.eqv _ C₁.mem)
  obtain ⟨Φ₂, hΦ₂⟩ := IsoTS.of_equiv (C₂.eqv _ C₂.mem).symm
  have hβ := (hΦ₁.trans h).trans hΦ₂
  set Φ' := (Φ₁.trans Φ).trans Φ₂
  obtain ⟨φ, hφ, hdφ, -⟩ := exists_dual C₁
  let ψ : Fin (abelianPeriodDim g m) → FF 𝔐₂.S₀ := fun k => push 𝔐₂.p₀ Φ' (φ k)
  have hψ : ∀ k, ψ k ∈ VF 𝔐₂.p₀ := fun k => push_mem hβ (hφ k)
  obtain ⟨ε, B, hB⟩ := exists_linFam 𝔐₁.spec.1 (C₁.β x₁) hφ
  obtain ⟨ε', B', hB'⟩ := exists_linFam 𝔐₂.spec.1 (C₂.β x₂) hψ
  obtain ⟨ε₁, hε₁, hrep₁⟩ := rep C₁
  obtain ⟨ε₂, hε₂, hrep₂⟩ := rep C₂
  let L : (Fin (abelianPeriodDim g m) → ℂ) →ₗ[ℂ] (Fin (abelianPeriodDim g m) → ℂ) :=
    Matrix.mulVecLin (Matrix.of fun j k => fP (ψ k) (C₂.γ j))
  have hL : ∀ v, C₂.pr (lin ψ v) = L v := fun v => by
    funext j
    rw [PCh.pr, fP_lin (fun i => (hψ i).1) _ (C₂.adm j).1]
    simp only [L, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  -- the surfaces with the forms that correspond
  have hsame : ∀ v : Fin (abelianPeriodDim g m) → ℂ, ‖v‖ < ε → ‖v‖ < ε' → ‖v‖ < ε₁ → ‖L v‖ < ε₂ →
      ∃ Ψ, IsoTS (𝔐₁.α (C₁.Z v)) (𝔐₂.α (C₂.Z (L v))) Ψ := by
    intro v a1 a2 a3 a4
    have e1 : C₁.pr (lin φ v) = v := pr_lin C₁ hφ hdφ v
    have f1 := hrep₁ _ (lin_mem hφ v) (hB.small v a1) (by rw [e1]; exact a3) _ (hB.cv_eq v a1)
    have f2 := hrep₂ _ (lin_mem hψ v) (hB'.small v a2) (by rw [hL]; exact a4) _ (hB'.cv_eq v a2)
    rw [e1] at f1
    rw [hL] at f2
    obtain ⟨Ψ₁, hΨ₁⟩ := IsoTS.of_equiv f1
    obtain ⟨Ψ₂, hΨ₂⟩ := IsoTS.of_equiv f2.symm
    have f3 : IsoTS (B v) (B' v) Φ' := hβ.add (hB.cv_eq v a1) (by
      rw [push_lin]; exact hB'.cv_eq v a2)
    exact ⟨_, (hΨ₁.trans f3).trans hΨ₂⟩
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hev : ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖v‖ < ε ∧ ‖v‖ < ε' ∧ ‖v‖ < ε₁ ∧
      ‖L v‖ < ε₂ := by
    have h0 : ∀ r > 0, ∀ᶠ v in 𝓝 (0 : Fin (abelianPeriodDim g m) → ℂ), ‖v‖ < r := fun r hr => by
      filter_upwards [ball_mem_nhds (0 : Fin _ → ℂ) hr] with v hv using mem_ball_zero_iff.1 hv
    have h1 : Tendsto (fun v => ‖L v‖) (𝓝 0) (𝓝 0) := by
      have := hLc.norm.tendsto 0
      rwa [map_zero, norm_zero] at this
    exact (h0 _ hB.pos).and ((h0 _ hB'.pos).and ((h0 _ hε₁).and (h1.eventually_lt_const hε₂)))
  -- the change of the periods is injective, because a surface has finitely many level structures
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    by_contra hu0
    have hl : Tendsto (fun r : ℝ => (r : ℂ) • u) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Continuous fun r : ℝ => (r : ℂ) • u := by fun_prop
      have h2 := h1.tendsto 0
      rw [Complex.ofReal_zero, zero_smul] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hL0 : ∀ r : ℝ, L ((r : ℂ) • u) = 0 := fun r => by rw [map_smul, hu, smul_zero]
    obtain ⟨r, hr, hrn⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      ((hl.eventually (hev.and C₁.Z_near)).and self_mem_nhdsWithin)
    have hr0 : (0 : ℝ) < r := hr
    have h4 : ∀ t ∈ Ioo (0 : ℝ) r, C₁.Z ((t : ℂ) • u) ∈
        {x | (𝔐₁.α x).IsMarkedDiffeoEquiv (𝔐₁.α x₁)} := fun t ht => by
      obtain ⟨⟨⟨a1, a2, a3, a4⟩, -⟩, -⟩ := hrn ht
      obtain ⟨Ψ, h5⟩ := hsame _ a1 a2 a3 a4
      rw [hL0, C₂.Z_zero] at h5
      exact (h5.trans h.symm).isMarkedDiffeoEquiv
    have hfin := (𝔐₁.spec.2.1 (𝔐₁.α x₁)).subset (image_subset_iff.2 h4)
    refine (Set.Ioo_infinite hr0) (hfin.of_finite_image ?_)
    intro t ht t' ht' e
    have e1 := (hrn ht).1.2.2.2
    have e2 := (hrn ht').1.2.2.2
    have e3 : C₁.Z ((t : ℂ) • u) = C₁.Z ((t' : ℂ) • u) := e
    rw [e3, e2] at e1
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hu0
    have e4 : (t' : ℂ) * u k = t * u k := congrFun (add_left_cancel e1) k
    exact_mod_cast (mul_right_cancel₀ hk e4).symm
  let Le : (Fin (abelianPeriodDim g m) → ℂ) ≃ₜ (Fin (abelianPeriodDim g m) → ℂ) :=
    (LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv.toHomeomorph
  have hLe : ∀ v, Le v = L v := fun v => rfl
  let H : PeriodSpace (abelianPeriodDim g m) ≃ₜ PeriodSpace (abelianPeriodDim g m) :=
    (pcH _).trans ((Homeomorph.subRight (C₁.E x₁)).trans (Le.trans
      ((Homeomorph.addLeft (C₂.E x₂)).trans (pcH _).symm)))
  have hH : ∀ u, C₂.e.symm (H (C₁.e u)) = C₂.Z (L (C₁.E u - C₁.E x₁)) := fun u => rfl
  have hHx : H (C₁.e x₁) = C₂.e x₂ := by
    change (pcH _).symm (C₂.E x₂ + L (C₁.E x₁ - C₁.E x₁)) = _
    rw [sub_self, map_zero, add_zero, PCh.E, Homeomorph.symm_apply_apply]
  refine ⟨C₁.e.trans (H.toOpenPartialHomeomorph.trans C₂.e.symm), ?_, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨C₁.sub C₁.mem, ?_⟩
    rw [mem_preimage, OpenPartialHomeomorph.trans_source]
    refine ⟨trivial, ?_⟩
    show H (C₁.e x₁) ∈ C₂.e.symm.source
    rw [hHx]; exact C₂.e.map_source (C₂.sub C₂.mem)
  · have hv : Tendsto (fun u => C₁.E u - C₁.E x₁) (𝓝 x₁) (𝓝 0) := by
      have := (C₁.E_cont C₁.mem).tendsto.sub_const (C₁.E x₁)
      rwa [sub_self] at this
    filter_upwards [hv.eventually hev, C₁.Z_E] with u ⟨a1, a2, a3, a4⟩ a5
    obtain ⟨Ψ, hΨ⟩ := hsame _ a1 a2 a3 a4
    rw [a5] at hΨ
    exact ⟨Ψ, hΨ⟩

end Local

end Sec13
end RationalBilliards
