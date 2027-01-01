/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.RiemannBilinear
import RationalBilliards.MarkedCover.ConstructionGeometry
import RationalBilliards.MarkedCover.MarkingData

/-!
# `Ω` is the intersection form of the surfaces of the marked cover

`CovDat.hodge_inner`: `Ω` is the intersection form (tex 774–775, 799–807): for two classes of `𝒱_a`
with harmonic representatives, `Ω` is the integral of their wedge product. The periods along
relative paths are computed in the basis of a chart (`formPeriod_chart`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19Com

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13 Cx TauCeti.RiemannSurface

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A}

/-- **the integrals of a closed form along the image of a relative path in the basis of a chart** -/
theorem fP_chart {x : X} {C : PCh 𝔐 x} {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀}
    (hθ : Dual C θ) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {f : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (hf : IsAffineHomeo (C.β x) a' 1 f) {η : FF 𝔐.S₀} (hη : IsCl η)
    {i j : Fin m} {δ : ℝ → 𝔐.S₀} (hδ : IsRelPath 𝔐.p₀ κ i j δ)
    (h1 : IntervalIntegrable (fv η (f ∘ δ)) volume 0 1) :
    fP η (f ∘ δ) = ∑ k, (coV θ δ k : ℂ) * fP η fun t => f (C.γ k t) := by
  have hc := (aff_c1 hf).1
  have hcl : IsCl (pul f η) := hη.pul hc
  have hpt : ∀ t ∈ Ioo (0 : ℝ) 1, fv (pul f η) δ t = fv η (f ∘ δ) t := fun t ht => by
    have hg := (hδ.contMDiffAt t ht).mdifferentiableAt one_ne_zero
    have h1 := (HasMFDerivAt.comp t ((hc (δ t)).mdifferentiableAt one_ne_zero).hasMFDerivAt
      hg.hasMFDerivAt).mfderiv
    exact (congrArg (fun L : ℝ →L[ℝ] ℂ => η (f (δ t)) (L 1)) h1).symm
  have hi : IntervalIntegrable (fv (pul f η) δ) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at h1 ⊢
    exact h1.congr_fun (fun t ht => (hpt t ht).symm) measurableSet_Ioo
  have h2 : fP (pul f η) δ = fP η (f ∘ δ) := (fP_map hf (fun x _ v => rfl) hδ).symm
  rw [← h2, coef hθ hcl hδ hi]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fP_pul hc (C.adm k).1, mul_comm, hθ.im k δ]
  rfl

/-- **the periods of a holomorphic form along a relative path in the basis of a chart** -/
theorem formPeriod_chart {x : X} {C : PCh 𝔐 x} {θ : Fin (abelianPeriodDim g m) → FF 𝔐.S₀}
    (hθ : Dual C θ) {a' : TranslationStructure 𝔐.S₀ 𝔐.p₀ κ} {f : 𝔐.S₀ ≃ₜ 𝔐.S₀}
    (hf : IsAffineHomeo (C.β x) a' 1 f) {ϑ : OneForm (Cx a')} (hϑ : ∀ x, ϑ.HolomorphicAt x)
    {i j : Fin m} {δ : ℝ → 𝔐.S₀} (hδ : IsRelPath 𝔐.p₀ κ i j δ) :
    formPeriod a' ϑ (f ∘ δ) = ∑ k, (coV θ δ k : ℂ) * formPeriod a' ϑ fun t => f (C.γ k t) :=
  fP_chart hθ hf (isCl_foF hϑ) hδ
    (Sat18Com.intervalIntegrable_formVel a' hϑ (MkData.isRelPath_one hf hδ))

/-- the same for the chosen charts -/
theorem formPeriod_coef (x : X) {ϑ : OneForm (Cx (𝔐.α x))} (hϑ : ∀ x, ϑ.HolomorphicAt x)
    {i j : Fin m} {δ : ℝ → 𝔐.S₀} (hδ : IsRelPath 𝔐.p₀ κ i j δ) :
    formPeriod (𝔐.α x) ϑ ((mkData 𝔐).gm x ∘ δ) = ∑ k, ((mkData 𝔐).co x δ k : ℂ) *
      formPeriod (𝔐.α x) ϑ fun t => (mkData 𝔐).gm x ((cht 𝔐 x).γ k t) :=
  formPeriod_chart (tht_spec 𝔐 x) ((mkData 𝔐).gm_spec x) hϑ hδ

/-- the vector of a class that has the values `Re F` (or `Im F`) on the relative paths -/
theorem class_vec (p : Fr (abelianPeriodDim g m) X) {F : (ℝ → 𝔐.S₀) → ℝ}
    {w u : Fin (abelianPeriodDim g m) → ℝ}
    (hF : ∀ i j δ, IsRelPath 𝔐.p₀ κ i j δ →
      F ((mkData 𝔐).gm p.base ∘ δ) = (mkData 𝔐).co p.base δ ⬝ᵥ w)
    (hu : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → F γ = (mkData 𝔐).ev p γ u) :
    gl _ ((mkData 𝔐).T p) w = u := by
  have h1 : gl _ ((mkData 𝔐).T p)⁻¹ u - w = 0 := (mkData 𝔐).inj p.base _ fun i j δ hδ => by
    have h2 := hu i j _ ((mkData 𝔐).relPath_gm' (x := p.base) hδ)
    rw [hF i j δ hδ, (mkData 𝔐).ev_apply] at h2
    have h3 : ((mkData 𝔐).gm p.base).symm ∘ (mkData 𝔐).gm p.base ∘ δ = δ :=
      funext fun t => ((mkData 𝔐).gm p.base).symm_apply_apply _
    rw [h3] at h2
    rw [dotProduct_sub, h2, sub_self]
  rw [← sub_eq_zero.1 h1, MkData.gl_apply_inv]

lemma dot_re (c : Fin (abelianPeriodDim g m) → ℝ) (z : Fin (abelianPeriodDim g m) → ℂ) :
    (∑ k, (c k : ℂ) * z k).re = c ⬝ᵥ fun k => (z k).re := by
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun k _ => by simp

lemma dot_im (c : Fin (abelianPeriodDim g m) → ℝ) (z : Fin (abelianPeriodDim g m) → ℂ) :
    (∑ k, (c k : ℂ) * z k).im = c ⬝ᵥ fun k => (z k).im := by
  rw [Complex.im_sum]
  exact Finset.sum_congr rfl fun k _ => by simp

/-- the area in the marking of a marked point -/
theorem area_frame_mt {μ : Measure (unitAreaLocus A)}
    {W : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)}
    {k₀ : KD g m} {p : Fr (abelianPeriodDim g m) X} (K : MkData 𝔐)
    (hp : p ∈ MtSet μ.support W (stdOm (g := g) hS.admissible.2.1) (kD K) k₀) :
    ∀ᶠ y in 𝓝 p.base, A y = stdOm (g := g) hS.admissible.2.1 (gl _ (K.T p) ((K.D p.base).e y).1)
      (gl _ (K.T p) ((K.D p.base).e y).2) := by
  induction p using Fr.ind with
  | h φ x hf =>
  obtain ⟨hs, -⟩ := mem_MtSet.1 hp
  have h2 := (Fr.mk_eq.1 (K.T_spec (Fr.mk φ x hf))).2
  filter_upwards [h2, hs.2.2.1] with y h4 h5
  have h6 : pm (gl _ (K.T (Fr.mk φ x hf))) ((K.D x).e y) = φ y := h4
  rw [h5, ← h6]; rfl

namespace CovDat

variable {μ : Measure (unitAreaLocus A)} (C : CovDat (mkData 𝔐) μ)

lemma rad_kap (f : Fin m → ℝ) (u : Fin (abelianPeriodDim g m) → ℝ) :
    stdOm (g := g) hS.admissible.2.1 (C.kap f) u = 0 ∧
      stdOm (g := g) hS.admissible.2.1 u (C.kap f) = 0 := by
  have h1 : ∀ u, stdOm (g := g) hS.admissible.2.1 (C.kap f) u = 0 :=
    C.L.rad _ (LinearMap.mem_range_self _ f)
  refine ⟨h1 u, ?_⟩
  have h2 := stdOm_self (g := g) hS.admissible.2.1 (u + C.kap f)
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, stdOm_self, h1, h1] at h2
  linarith

/-- **`Ω` is the intersection form** (tex 774–775, 799–807): the field `HodgeAsk.hodge_inner`, a
theorem -/
theorem hodge_inner (p : C.mc.Mt) (a b c : Fin C.mc.V₀.N → ℝ)
    (ϑ ϑ' : @OneForm 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts)
    (hϑ : ∀ x, @OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts ϑ x)
    (hϑ' : ∀ x, @OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts ϑ' x)
    (_ha : C.Cls p a (fun γ => (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).re))
    (hb : C.Cls p b (fun γ => (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).im))
    (hc : C.Cls p c (fun γ => (formPeriod (𝔐.α (C.mc.pr p)) ϑ' γ).re)) :
    c ⬝ᵥ (C.mc.V₀.J *ᵥ b) = Sat18Com.eInner (𝔐.α (C.mc.pr p)) ϑ ϑ' := by
  obtain ⟨f, hf⟩ := hb
  obtain ⟨f', hf'⟩ := hc
  let P : Fr (abelianPeriodDim g m) X := p.1
  let ϑ₁ : OneForm (Cx (𝔐.α P.base)) := ϑ
  let ϑ₂ : OneForm (Cx (𝔐.α P.base)) := ϑ'
  have h1 : ∀ x, ϑ₁.HolomorphicAt x := hϑ
  have h2 : ∀ x, ϑ₂.HolomorphicAt x := hϑ'
  have hA := area_frame_mt (mkData 𝔐) p.2
  have key := eInner_eq (cht 𝔐 P.base) ((mkData 𝔐).gm_spec P.base)
    (Ω := (stdOm (g := g) hS.admissible.2.1).compl₁₂ (gl _ ((mkData 𝔐).T P)).toLinearMap
      (gl _ ((mkData 𝔐).T P)).toLinearMap) hA h1 h2
  have e1 := class_vec P (F := fun γ => (formPeriod (𝔐.α P.base) ϑ₂ γ).re)
    (w := fun k => (formPeriod (𝔐.α P.base) ϑ₂ fun t =>
      (mkData 𝔐).gm P.base ((cht 𝔐 P.base).γ k t)).re)
    (fun i j δ hδ => by
      rw [formPeriod_coef P.base h2 hδ, dot_re]) hf'
  have e2 := class_vec P (F := fun γ => (formPeriod (𝔐.α P.base) ϑ₁ γ).im)
    (w := fun k => (formPeriod (𝔐.α P.base) ϑ₁ fun t =>
      (mkData 𝔐).gm P.base ((cht 𝔐 P.base).γ k t)).im)
    (fun i j δ hδ => by
      rw [formPeriod_coef P.base h1 hδ, dot_im]) hf
  refine Eq.trans ?_ key.symm
  show _ = stdOm (g := g) hS.admissible.2.1 (gl _ ((mkData 𝔐).T P) _) (gl _ ((mkData 𝔐).T P) _)
  rw [e1, e2, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, (C.rad_kap f' _).1,
    (C.rad_kap f' _).1, (C.rad_kap f _).2, add_zero, add_zero, add_zero]
  have h3 := C.L.om (C.mc.V₀.vec c 0) (C.mc.V₀.vec b 0)
  have h4 : ∀ a, (C.L.adapt (C.mc.V₀.vec a 0)).1 = a := fun a =>
    congrArg Prod.fst (C.L.adapt.apply_symm_apply (a, 0))
  rw [h4, h4] at h3
  exact h3.symm

end CovDat

end Sat19Com
end RationalBilliards
