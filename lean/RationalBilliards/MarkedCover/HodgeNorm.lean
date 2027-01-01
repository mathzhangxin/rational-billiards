/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.StarPreservesTangent
import RationalBilliards.Hodge.HolomorphicEnergy

/-!
# The Hodge norm from the harmonic representatives

For a marking of the relative homology with harmonic representatives that depend continuously on
the surface (`HarmAsk`; constructed in the files `MarkedCover/*.lean`): the Hodge inner product
`⟨Re ϑ, Re ϑ'⟩ = ∫ Re ϑ' ∧ ∗Re ϑ` (`eInner`), the star as a complex structure compatible with `Ω`,
and the Hodge norm (`HarmAsk.toIn`). Tex 799–812.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat18Com

open Dynamics Moduli Thm18 Sat11Top

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) **the Hodge inner product** `⟨Re ϑ, Re ϑ'⟩ = ∫ Re ϑ' ∧ ∗Re ϑ` of two harmonic forms (tex
799–800), as the polar form of the energy `(i/2) ∫ ϑ ∧ ϑ̄` -/
noncomputable def eInner (α : TranslationStructure S₀ p₀ κ)
    (ϑ ϑ' : @TauCeti.RiemannSurface.OneForm S₀ _ α.complexCharts) : ℝ :=
  ((Sat13.energy α (ϑ + ϑ')).toReal - (Sat13.energy α ϑ).toReal - (Sat13.energy α ϑ').toReal) / 2

lemma eInner_comm (α : TranslationStructure S₀ p₀ κ)
    (ϑ ϑ' : @TauCeti.RiemannSurface.OneForm S₀ _ α.complexCharts) :
    eInner α ϑ ϑ' = eInner α ϑ' ϑ := by
  unfold eInner; rw [add_comm ϑ ϑ']; ring

lemma eInner_self (α : TranslationStructure S₀ p₀ κ)
    (ϑ : @TauCeti.RiemannSurface.OneForm S₀ _ α.complexCharts) :
    eInner α ϑ ϑ = (Sat13.energy α ϑ).toReal := by
  have h : ϑ + ϑ = (2 : ℂ) • ϑ := (two_smul ℂ ϑ).symm
  unfold eInner
  rw [h, Sat13.energy_smul, ENNReal.toReal_mul]
  have : (‖(2 : ℂ)‖ₑ ^ 2).toReal = 4 := by
    rw [ENNReal.toReal_pow, toReal_enorm]; norm_num
  rw [this]; ring

lemma energy_unit (α : TranslationStructure S₀ p₀ κ) {c : ℂ} (hc : ‖c‖ = 1)
    (ϑ : @TauCeti.RiemannSurface.OneForm S₀ _ α.complexCharts) :
    Sat13.energy α (c • ϑ) = Sat13.energy α ϑ := by
  have h : ‖c‖ₑ = 1 := by rw [← ofReal_norm, hc, ENNReal.ofReal_one]
  rw [Sat13.energy_smul, h, one_pow, one_mul]

/-- the star is an isometry: `⟨∗α, α'⟩ = -⟨α, ∗α'⟩`, in forms -/
lemma eInner_star (α : TranslationStructure S₀ p₀ κ)
    (ϑ ϑ' : @TauCeti.RiemannSurface.OneForm S₀ _ α.complexCharts) :
    eInner α (Complex.I • ϑ) ϑ' = eInner α ((-Complex.I) • ϑ') ϑ := by
  have h1 : (-Complex.I) • (Complex.I • ϑ + ϑ') = (-Complex.I) • ϑ' + ϑ := by
    rw [smul_add, smul_smul, add_comm]
    simp
  have h2 := energy_unit α (c := -Complex.I) (by simp) (Complex.I • ϑ + ϑ')
  rw [h1] at h2
  unfold eInner
  rw [h2, energy_unit α (c := Complex.I) (by simp), energy_unit α (c := -Complex.I) (by simp)]
  ring

end Surface

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **What is asked of the harmonic forms of the marked cover** (tex 753–812, 1645–1649), beside the
marking: the Hodge theorem, and `Ω` as the intersection form of the surfaces -/
structure HarmAsk (𝔐 : SurfaceModel g κ A) (V : VModel₁) {Mt : Type} [TopologicalSpace Mt]
    [MulAction SL(2, ℝ) Mt] (pr : Mt → unitAreaLocus A)
    (dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)) extends Marking 𝔐 V pr dev where
  /-- (G) **the Hodge theorem, existence** (tex 1645–1646): every absolute class `a` of `𝒱_a` is at
  every point the class of `Re ϑ` for a holomorphic form `ϑ` of the surface; `ϑ` depends
  continuously on the point, that is, the relative classes `h p` of `Re ϑ` and `h' p` of `Im ϑ`
  ("obtained by integrating the harmonic representative over relative paths") do (continuity of the
  harmonic splitting and of the Hodge norm; tex 812, 1647–1649). Its uniqueness and linearity are
  proved. -/
  hodge_thm : ∀ a, ∃ h h' : Mt → (Fin (abelianPeriodDim g m) → ℝ), Continuous h ∧ Continuous h' ∧
    ∀ p, (∃ f, h p = inc (V.vec a 0) + kap f) ∧
      ∃ ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts,
        (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts
          ϑ x) ∧
        ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → ev p γ (h p) = (formPeriod (𝔐.α (pr p)) ϑ γ).re ∧
          ev p γ (h' p) = (formPeriod (𝔐.α (pr p)) ϑ γ).im
  /-- (G) **`Ω` is the intersection form of the surfaces** (tex 774–775; Riemann's bilinear relation
  on one surface): if `ϑ` is a holomorphic form whose imaginary part `∗ Re ϑ` has the class `b` of
  `𝒱_a`, whose real part has a class of `𝒱_a` too, and `c` is the class of `Re ϑ'`, then `Ω(c, b) =
  ∫ Re ϑ' ∧ ∗ Re ϑ = ⟨Re ϑ', Re ϑ⟩` (tex 799–807; normalized so that `Re ω` has norm one in area
  one, tex 806–807).  This is what ties the matrix `J` of `Ω` to the surfaces -/
  hodge_inner : ∀ p a b c (ϑ ϑ' : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _
      (𝔐.α (pr p)).complexCharts),
    (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x) →
    (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ' x) →
    HasClass 𝔐 V inc kap (ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re) →
    HasClass 𝔐 V inc kap (ev p) b (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).im) →
    HasClass 𝔐 V inc kap (ev p) c (fun γ => (formPeriod (𝔐.α (pr p)) ϑ' γ).re) →
    c ⬝ᵥ (V.J *ᵥ b) = eInner (𝔐.α (pr p)) ϑ ϑ'

/-! ### Classes -/

section Classes

variable {𝔐 : SurfaceModel g κ A} {V : VModel₁} {Mt : Type} [TopologicalSpace Mt]
  [MulAction SL(2, ℝ) Mt] {pr : Mt → unitAreaLocus A}
  {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}

lemma vec_add₁ (a b : Fin V.N → ℝ) : V.vec (a + b) 0 = V.vec a 0 + V.vec b 0 := by
  rw [VModel₁.vec, VModel₁.vec, VModel₁.vec, ← map_add, Prod.mk_add_mk, add_zero]

lemma vec_smul₁ (r : ℝ) (a : Fin V.N → ℝ) : V.vec (r • a) 0 = r • V.vec a 0 := by
  rw [VModel₁.vec, VModel₁.vec, ← map_smul, Prod.smul_mk, smul_zero]

section

variable {inc : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
  {kap : (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)}
  {e : (ℝ → 𝔐.S₀) → (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ} {a b : Fin V.N → ℝ}
  {F F' : (ℝ → 𝔐.S₀) → ℝ}

lemma HasClass.add (h : HasClass 𝔐 V inc kap e a F) (h' : HasClass 𝔐 V inc kap e b F') :
    HasClass 𝔐 V inc kap e (a + b) (fun γ => F γ + F' γ) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  refine ⟨f + f', fun i j γ hγ => ?_⟩
  beta_reduce
  rw [hf i j γ hγ, hf' i j γ hγ, vec_add₁, map_add inc, map_add kap, ← map_add]
  congr 1; abel

lemma HasClass.smul (h : HasClass 𝔐 V inc kap e a F) (r : ℝ) :
    HasClass 𝔐 V inc kap e (r • a) (fun γ => r * F γ) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨r • f, fun i j γ hγ => ?_⟩
  beta_reduce
  rw [hf i j γ hγ, vec_smul₁, map_smul inc, map_smul kap, ← smul_add, map_smul, smul_eq_mul]

lemma HasClass.congr (h : HasClass 𝔐 V inc kap e a F)
    (h' : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → F γ = F' γ) : HasClass 𝔐 V inc kap e a F' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, fun i j γ hγ => by rw [← h' i j γ hγ, hf i j γ hγ]⟩

end

namespace Marking

variable (P : Marking 𝔐 V pr dev)

include P

/-- a function on the paths has one absolute class -/
theorem class_uniq {p : Mt} {a b : Fin V.N → ℝ} {F : (ℝ → 𝔐.S₀) → ℝ}
    (h : HasClass 𝔐 V P.inc P.kap (P.ev p) a F) (h' : HasClass 𝔐 V P.inc P.kap (P.ev p) b F) :
    a = b := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  have h1 : (P.inc (V.vec a 0) + P.kap f) - (P.inc (V.vec b 0) + P.kap f') = 0 :=
    P.ev_inj p _ fun i j γ hγ => by rw [map_sub, ← hf i j γ hγ, ← hf' i j γ hγ, sub_self]
  have h2 : V.vec (a - b) 0 = V.vec a 0 - V.vec b 0 := by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b, vec_add₁, vec_smul₁, neg_one_smul, sub_eq_add_neg]
  refine sub_eq_zero.1 ((P.inc_K_iff (a - b) 0).1 ⟨f' - f, ?_⟩)
  rw [h2, map_sub, map_sub]
  rw [add_sub_add_comm] at h1
  rw [eq_neg_of_add_eq_zero_left h1, neg_sub]

/-- **a holomorphic form whose real part has the absolute class zero has no periods** -/
theorem periods_zero {p : Mt}
    {ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts}
    (hϑ : ∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x)
    (h : HasClass 𝔐 V P.inc P.kap (P.ev p) 0 (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re))
    {i j : Fin m} {γ : ℝ → 𝔐.S₀} (hγ : IsRelPath 𝔐.p₀ κ i j γ) :
    formPeriod (𝔐.α (pr p)) ϑ γ = 0 := by
  obtain ⟨f, hf⟩ := h
  refine formPeriod_eq_zero_of_periods _ hϑ i (fun γ hγ => ?_) hγ
  have h0 : V.vec 0 0 = 0 := map_zero V.adapt.symm
  have h1 := hf i i γ hγ
  beta_reduce at h1
  rw [h1, h0, map_zero, zero_add, P.ev_kap p i i γ hγ, sub_self]

/-- **the Hodge theorem, uniqueness**: two holomorphic forms whose real parts have one absolute
class have the same periods -/
theorem periods_eq {p : Mt} {a : Fin V.N → ℝ}
    {ϑ ϑ' : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts}
    (hϑ : ∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x)
    (hϑ' : ∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _
      (𝔐.α (pr p)).complexCharts ϑ' x)
    (h : HasClass 𝔐 V P.inc P.kap (P.ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re))
    (h' : HasClass 𝔐 V P.inc P.kap (P.ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ' γ).re))
    {i j : Fin m} {γ : ℝ → 𝔐.S₀} (hγ : IsRelPath 𝔐.p₀ κ i j γ) :
    formPeriod (𝔐.α (pr p)) ϑ γ = formPeriod (𝔐.α (pr p)) ϑ' γ := by
  have hn := fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _
    (𝔐.α (pr p)).complexCharts _ _ (hϑ' x) (-1 : ℂ)
  have ha := fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.add 𝔐.S₀ _
    (𝔐.α (pr p)).complexCharts _ _ _ (hϑ x) (hn x)
  have h1 := h.add (h'.smul (-1))
  rw [neg_one_smul, add_neg_cancel] at h1
  have h2 := P.periods_zero ha (h1.congr fun i j γ hγ => by
    beta_reduce
    rw [formPeriod_add _ hϑ hn hγ, formPeriod_const_smul, Complex.add_re]; simp) hγ
  rw [formPeriod_add _ hϑ hn hγ, formPeriod_const_smul, neg_one_mul] at h2
  exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg]; exact h2)

/-- the absolute part of a relative class, as a linear map of `H¹(S, Σ; ℝ)` -/
theorem exists_abs : ∃ L : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin V.N → ℝ),
    ∀ a f, L (P.inc (V.vec a 0) + P.kap f) = a := by
  let T : ((Fin V.N → ℝ) × (Fin m → ℝ)) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) :=
    (P.inc ∘ₗ V.adapt.symm.toLinearMap ∘ₗ LinearMap.inl ℝ _ _).coprod P.kap
  have hT : ∀ a f, T (a, f) = P.inc (V.vec a 0) + P.kap f := fun a f => rfl
  have hk : LinearMap.ker T ≤ LinearMap.ker (LinearMap.fst ℝ (Fin V.N → ℝ) (Fin m → ℝ)) := by
    rintro ⟨a, f⟩ h
    rw [LinearMap.mem_ker, hT] at h
    exact (P.inc_K_iff a 0).1 ⟨-f, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h⟩
  obtain ⟨L, hL⟩ := (((LinearMap.ker T).liftQ _ hk) ∘ₗ
    T.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨L, fun a f => ?_⟩
  have h1 := LinearMap.congr_fun hL ⟨T (a, f), LinearMap.mem_range_self T _⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply] at h1
  rw [← hT, h1, LinearMap.comp_apply]
  have h2 : T.quotKerEquivRange.symm ⟨T (a, f), LinearMap.mem_range_self T _⟩ =
      (LinearMap.ker T).mkQ (a, f) := by
    rw [LinearEquiv.symm_apply_eq]; rfl
  erw [h2]
  rfl

end Marking

end Classes

/-! ### The star and the Hodge norm -/

namespace HarmAsk

variable {𝔐 : SurfaceModel g κ A} {V : VModel₁} {Mt : Type} [TopologicalSpace Mt]
  [MulAction SL(2, ℝ) Mt] {pr : Mt → unitAreaLocus A}
  {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)} (P : HarmAsk 𝔐 V pr dev)

/-- the class of `Im ϑ_a` in `H¹(S, Σ; ℝ)`, where `Re ϑ_a` is the harmonic form of `a` -/
noncomputable def him (a : Fin V.N → ℝ) : Mt → (Fin (abelianPeriodDim g m) → ℝ) :=
  (P.hodge_thm a).choose_spec.choose

/-- the harmonic form of a class -/
theorem exists_form (p : Mt) (a : Fin V.N → ℝ) :
    ∃ ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts,
      (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x) ∧
      HasClass 𝔐 V P.inc P.kap (P.ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re) ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
        P.ev p γ (P.him a p) = (formPeriod (𝔐.α (pr p)) ϑ γ).im := by
  obtain ⟨⟨f, hf⟩, ϑ, h1, h2⟩ := (P.hodge_thm a).choose_spec.choose_spec.2.2 p
  exact ⟨ϑ, h1, ⟨f, fun i j γ hγ => by rw [← hf]; exact (h2 i j γ hγ).1.symm⟩,
    fun i j γ hγ => (h2 i j γ hγ).2⟩

/-- **the class of `∗α` in `𝒱_a`** (tex 799–806) -/
noncomputable def σ (p : Mt) (a : Fin V.N → ℝ) : Fin V.N → ℝ :=
  P.exists_abs.choose (P.him a p)

variable (hdev : ∀ p, Filter.map dev (𝓝 p) = 𝓝[{q | V.Ωf q.1 q.2 = 1}] (dev p))

include hdev

/-- **if `Re ϑ` has the class `a` then `Im ϑ = ∗ Re ϑ` has the class `σ a`** of `𝒱_a` -/
theorem im_class {p : Mt} {a : Fin V.N → ℝ}
    {ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts}
    (hϑ : ∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x)
    (h : HasClass 𝔐 V P.inc P.kap (P.ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re)) :
    HasClass 𝔐 V P.inc P.kap (P.ev p) (P.σ p a) (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).im) := by
  obtain ⟨a₀, ϑ₀, h0, h1, h2⟩ := P.exists_star hdev p a
  have h3 := fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _
    (𝔐.α (pr p)).complexCharts _ _ (h0 x) (-Complex.I)
  have h4 : HasClass 𝔐 V P.inc P.kap (P.ev p) a
      (fun γ => (formPeriod (𝔐.α (pr p)) ((-Complex.I) • ϑ₀) γ).re) :=
    h2.congr fun i j γ hγ => by rw [formPeriod_const_smul]; simp
  have h5 : HasClass 𝔐 V P.inc P.kap (P.ev p) (-a₀)
      (fun γ => (formPeriod (𝔐.α (pr p)) ((-Complex.I) • ϑ₀) γ).im) :=
    h1.neg.congr fun i j γ hγ => by rw [formPeriod_const_smul]; simp
  obtain ⟨ϑ₁, h6, h7, h8⟩ := P.exists_form p a
  obtain ⟨f, hf⟩ := h5
  have h9 : P.him a p = P.inc (V.vec (-a₀) 0) + P.kap f :=
    sub_eq_zero.1 (P.ev_inj p _ fun i j γ hγ => by
      rw [map_sub, ← hf i j γ hγ, h8 i j γ hγ, P.periods_eq h6 h3 h7 h4 hγ, sub_self])
  have h10 : P.σ p a = -a₀ := by
    unfold σ
    rw [h9, P.exists_abs.choose_spec]
  rw [h10]
  exact ⟨f, fun i j γ hγ => by
    beta_reduce
    rw [← hf i j γ hγ, P.periods_eq hϑ h3 h h4 hγ]⟩

/-- `Ω(c, ∗a) = ⟨a, c⟩` -/
theorem inner {p : Mt} {a c : Fin V.N → ℝ}
    {ϑ ϑ' : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts}
    (hϑ : ∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x)
    (hϑ' : ∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _
      (𝔐.α (pr p)).complexCharts ϑ' x)
    (h : HasClass 𝔐 V P.inc P.kap (P.ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re))
    (h' : HasClass 𝔐 V P.inc P.kap (P.ev p) c (fun γ => (formPeriod (𝔐.α (pr p)) ϑ' γ).re)) :
    c ⬝ᵥ (V.J *ᵥ P.σ p a) = eInner (𝔐.α (pr p)) ϑ ϑ' :=
  P.hodge_inner p a _ c ϑ ϑ' hϑ hϑ' h (P.im_class hdev hϑ h) h'

/-- the star is linear on `𝒱_a` -/
noncomputable def σL (p : Mt) : (Fin V.N → ℝ) →ₗ[ℝ] (Fin V.N → ℝ) where
  toFun := P.σ p
  map_add' a b := by
    obtain ⟨ϑ, h1, h2, -⟩ := P.exists_form p a
    obtain ⟨ϑ', h1', h2', -⟩ := P.exists_form p b
    have h3 := fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.add 𝔐.S₀ _
      (𝔐.α (pr p)).complexCharts _ _ _ (h1 x) (h1' x)
    refine P.class_uniq (P.im_class hdev h3 ((h2.add h2').congr fun i j γ hγ => ?_))
      (((P.im_class hdev h1 h2).add (P.im_class hdev h1' h2')).congr fun i j γ hγ => ?_)
    · beta_reduce; rw [formPeriod_add _ h1 h1' hγ, Complex.add_re]
    · beta_reduce; rw [formPeriod_add _ h1 h1' hγ, Complex.add_im]
  map_smul' r a := by
    obtain ⟨ϑ, h1, h2, -⟩ := P.exists_form p a
    have h3 := fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _
      (𝔐.α (pr p)).complexCharts _ _ (h1 x) (r : ℂ)
    refine P.class_uniq (P.im_class hdev h3 ((h2.smul r).congr fun i j γ hγ => ?_))
      (((P.im_class hdev h1 h2).smul r).congr fun i j γ hγ => ?_)
    · beta_reduce; rw [formPeriod_const_smul, Complex.re_ofReal_mul]
    · beta_reduce; rw [formPeriod_const_smul, Complex.im_ofReal_mul]

/-- **the Gram matrix of the Hodge inner product** on `𝒱_a`, `⟨γ, α⟩ = Ω(γ, ∗α)` (tex 799–800) -/
noncomputable def G (p : Mt) : Matrix (Fin V.N) (Fin V.N) ℝ :=
  V.J * LinearMap.toMatrix' (P.σL hdev p)

lemma G_mulVec (p : Mt) (a : Fin V.N → ℝ) : P.G hdev p *ᵥ a = V.J *ᵥ P.σ p a := by
  rw [G, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; rfl

/-- **the Hodge norm is continuous** (tex 812) -/
theorem G_cont : Continuous (P.G hdev) := by
  refine continuous_const.matrix_mul (continuous_matrix fun i j => ?_)
  have h1 : Continuous fun p => P.σ p (Pi.single j 1) :=
    P.exists_abs.choose.continuous_of_finiteDimensional.comp
      (P.hodge_thm (Pi.single j 1)).choose_spec.choose_spec.2.1
  have h2 : (fun p => LinearMap.toMatrix' (P.σL hdev p) i j) =
      fun p => P.σ p (Pi.single j 1) i := by
    funext p
    rw [LinearMap.toMatrix'_apply]
    congr 2
  rw [h2]
  exact (continuous_apply i).comp h1

/-- **the energy of a harmonic form is the Hodge norm of its class** (tex 799–807, 1673, 1679) -/
theorem energy (p : Mt) (a : Fin V.N → ℝ)
    (ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts)
    (h1 : ∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _
      (𝔐.α (pr p)).complexCharts ϑ x)
    (h2 : HasClass 𝔐 V P.inc P.kap (P.ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re)) :
    Sat13.energy (𝔐.α (pr p)) ϑ = ENNReal.ofReal (a ⬝ᵥ (P.G hdev p *ᵥ a)) := by
  rw [G_mulVec, P.inner hdev h1 h1 h2 h2, eInner_self,
    ENNReal.ofReal_toReal (energy_ne_top _ h1)]

/-- **the Hodge inner product is symmetric** -/
theorem G_symm (p : Mt) : (P.G hdev p)ᵀ = P.G hdev p := by
  have h : ∀ a c, c ⬝ᵥ (P.G hdev p *ᵥ a) = a ⬝ᵥ (P.G hdev p *ᵥ c) := fun a c => by
    obtain ⟨ϑ, h1, h2, -⟩ := P.exists_form p a
    obtain ⟨ϑ', h1', h2', -⟩ := P.exists_form p c
    rw [G_mulVec, G_mulVec, P.inner hdev h1 h1' h2 h2', P.inner hdev h1' h1 h2' h2, eInner_comm]
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_single_one, mulVec_single_one, single_one_dotProduct, single_one_dotProduct] at this
  exact this

include P in
/-- **`Ω` is alternating**: the star is an isometry of the energy -/
theorem J_anti [Nonempty Mt] : V.Jᵀ = -V.J := by
  obtain ⟨p⟩ := ‹Nonempty Mt›
  have h : ∀ a c, c ⬝ᵥ (V.J *ᵥ a) = -(a ⬝ᵥ (V.J *ᵥ c)) := fun a c => by
    obtain ⟨ϑ, h1, h2, -⟩ := P.exists_form p a
    obtain ⟨ϑ', h1', h2', -⟩ := P.exists_form p c
    have k1 := fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _
      (𝔐.α (pr p)).complexCharts _ _ (h1 x) Complex.I
    have k2 := fun x => @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _
      (𝔐.α (pr p)).complexCharts _ _ (h1' x) (-Complex.I)
    have e1 := P.hodge_inner p (-P.σ p a) a c _ ϑ' k1 h1'
      ((P.im_class hdev h1 h2).neg.congr fun i j γ hγ => by rw [formPeriod_const_smul]; simp)
      (h2.congr fun i j γ hγ => by rw [formPeriod_const_smul]; simp) h2'
    have e2 := P.hodge_inner p (P.σ p c) (-c) a _ ϑ k2 h1
      ((P.im_class hdev h1' h2').congr fun i j γ hγ => by rw [formPeriod_const_smul]; simp)
      (h2'.neg.congr fun i j γ hγ => by rw [formPeriod_const_smul]; simp) h2
    rw [mulVec_neg, dotProduct_neg] at e2
    rw [e1, eInner_star, e2]
  ext i j
  have := h (Pi.single i 1) (Pi.single j 1)
  rw [mulVec_single_one, mulVec_single_one, single_one_dotProduct, single_one_dotProduct] at this
  exact this

/-- the model with an alternating form -/
def model [Nonempty Mt] : VModel₀ := { V with J_anti := P.J_anti hdev }

/-- **The marking, the Hodge theorem and the Hodge norm** (`HarmIn`), constructed -/
noncomputable def toIn [Nonempty Mt] : HarmIn 𝔐 (P.model hdev) pr dev (P.G hdev) where
  toMarking := P.toMarking
  hodge_thm := fun a => by
    obtain ⟨h, h', hc, -, h1⟩ := P.hodge_thm a
    refine ⟨h, hc, fun p => ⟨(h1 p).1, ?_⟩⟩
    obtain ⟨ϑ, h2, h3⟩ := (h1 p).2
    exact ⟨ϑ, h2, fun i j γ hγ => (h3 i j γ hγ).1⟩
  energy := P.energy hdev
  hodge_inner := fun p a b ϑ h1 h2 h3 => by
    have h4 : b = P.σ p a := P.class_uniq h3 (P.im_class hdev h1 h2)
    rw [h4]
    exact (P.G_mulVec hdev p a).symm

end HarmAsk

end Sat18Com
end RationalBilliards
