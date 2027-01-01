/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.ShearBound
import RationalBilliards.MarkedCover.RowTangentModel
import RationalBilliards.Hodge.IntegrableOnPaths

/-!
# The harmonic splitting from the Hodge theorem

`Marking`: the marking of the surfaces of the marked cover by relative classes, with what the
periods, the kernel and the changes of the marking are (tex 753–812). `HarmIn`: a marking with the
harmonic representative of every class, its relative class depending continuously on the point, and
`Ω`. From them: the harmonic representative is unique (`HarmIn.uniq`) and linear in the class, and
the matrix of the harmonic splitting is continuous (`HarmIn.hs_cont`); `HarmIn.toHarm` puts them
together (tex 1645–1649).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat18Com

open Dynamics Moduli Thm18 Sat11Top

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- (D) a function `F` on the relative paths of a surface has the **absolute class** `a` in the
marking `e`: up to a coboundary its values are the pairings with the class `(a, 0)` of `V` -/
def HasClass (𝔐 : SurfaceModel g κ A) (V : VModel₁)
    (inc : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))
    (kap : (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ))
    (e : (ℝ → 𝔐.S₀) → (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ) (a : Fin V.N → ℝ)
    (F : (ℝ → 𝔐.S₀) → ℝ) : Prop :=
  ∃ f : Fin m → ℝ, ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → F γ = e γ (inc (V.vec a 0) + kap f)

/-- **The marking of the surfaces of the marked cover** (tex 753–812, 985–990, 1645–1650), with the
citation [Fi16a, Theorem 1.3].  `D = 2g + m - 1` is the dimension of `H¹(S, Σ; ℝ)`. -/
structure Marking (𝔐 : SurfaceModel g κ A) (V : VModel₁) {Mt : Type} [TopologicalSpace Mt]
    [MulAction SL(2, ℝ) Mt] (pr : Mt → unitAreaLocus A)
    (dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)) where
  /-- (D) the inclusion of the row tangent space `V` into `H¹(S, Σ; ℝ)`, in the marking (tex
  766–772, 2202–2203) -/
  inc : (Fin V.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)
  /-- (D) the coboundary: functions on the labelled zeros to relative classes; its image is the
  full relative kernel `K_all` (tex 782, 986, 1649–1650) -/
  kap : (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)
  /-- (D) the pairing of a relative class with a relative path of the surface `α(pr p)`, in the
  marking `p` -/
  ev : Mt → (ℝ → 𝔐.S₀) → (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ
  /-- (D) `V` is a subspace of `H¹(S, Σ; ℝ)` (tex 766–768) -/
  inc_inj : Function.Injective inc
  /-- (D) the periods of the surface are the developed rows (tex 753–769) -/
  ev_dev : ∀ p i j γ, IsRelPath 𝔐.p₀ κ i j γ →
    (⟨ev p γ (inc (dev p).1), ev p γ (inc (dev p).2)⟩ : ℂ) = (𝔐.α (pr p)).pathPeriod γ
  /-- (D) `K = ker π`: a vector of `V` lies in the full kernel exactly when its absolute coordinate
  is zero (tex 770–772, 1649–1650) -/
  inc_K_iff : ∀ a z, (∃ f, inc (V.vec a z) = kap f) ↔ a = 0
  /-- (D) a relative class is its values on relative paths: `H¹(S, Σ; ℝ) = Hom(H₁(S, Σ), ℝ)` (tex
  753–757, 1645–1649), and the arcs between zeros generate `H₁(S, Σ)` -/
  ev_inj : ∀ p c, (∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → ev p γ c = 0) → c = 0
  /-- (G) a class of the kernel takes on a path from the zero `i` to the zero `j` the value
  `f j - f i`, whatever the path and the marking: "The kernel `K` is fixed in the labelled frames"
  (tex 782, 986) -/
  ev_kap : ∀ p i j γ, IsRelPath 𝔐.p₀ κ i j γ → ∀ f, ev p γ (kap f) = f j - f i
  /-- (G) in the marked cover the transport is the identity (tex 989–990, 1647–1649): the marking of
  `h • p` is that of `p` carried by a marked equivalence `(S₀, α(h x)) → (S₀, h α(x))`, a
  homeomorphism that is affine in the flat structures and `C¹` off the zeros -/
  ev_smul : ∀ (h : SL(2, ℝ)) (p : Mt), ∃ φ,
    IsMarkedLinear (𝔐.α (pr p)) (𝔐.α (pr (h • p))) h φ ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → ev (h • p) γ = ev p (φ ∘ γ)
  /-- **[Fi16a, Theorem 1.3]** (derived for the constructed cover from the axiom
  `Fi17.no_zero_exponents`: `Sat19St.star_flat`), as quoted in tex 801–804: "the Hodge star maps the flat
  subbundle `𝒱_a`, which has full symplectic monodromy [Fi17, Corollary 1.7] and is
  therefore irreducible, to a flat subbundle".  `W` is that flat subbundle in the marking, as a
  space of relative classes that contains the full kernel: at every `p` it consists of the classes `c` whose absolute part is
  that of `Im ϑ = ∗ Re ϑ`, for the harmonic forms `Re ϑ` of the classes `a` of `𝒱_a` at `p` -/
  star_flat : ∃ W : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ), ∀ p c, c ∈ W ↔
    ∃ (a : Fin V.N → ℝ) (f : Fin m → ℝ)
      (ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts),
      (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x) ∧
      HasClass 𝔐 V inc kap (ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re) ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
        ev p γ (c + kap f) = (formPeriod (𝔐.α (pr p)) ϑ γ).im

/-- **The marking, the Hodge theorem and a matrix of the Hodge norm**: an intermediate object, not
asked; it is constructed from `HarmAsk` (`HarmAsk.toIn`, `MarkedCover/HodgeNorm.lean`) -/
structure HarmIn (𝔐 : SurfaceModel g κ A) (V : VModel₀) {Mt : Type} [TopologicalSpace Mt]
    [MulAction SL(2, ℝ) Mt] (pr : Mt → unitAreaLocus A)
    (dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ))
    (hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ) extends Marking 𝔐 V.toVModel₁ pr dev where
  /-- (G) **the Hodge theorem, existence** (tex 1645–1646): every absolute class `a` of `𝒱_a` is at
  every point the class of `Re ϑ` for a holomorphic form `ϑ` of the surface; the relative class
  `h p` of `Re ϑ` ("obtained by integrating the harmonic representative over relative paths")
  depends continuously on the point (continuity of the harmonic splitting; tex 812, 1647–1649). Its
  uniqueness and linearity are proved. -/
  hodge_thm : ∀ a, ∃ h : Mt → (Fin (abelianPeriodDim g m) → ℝ), Continuous h ∧
    ∀ p, (∃ f, h p = inc (V.vec a 0) + kap f) ∧
      ∃ ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts,
        (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts
          ϑ x) ∧
        ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → ev p γ (h p) = (formPeriod (𝔐.α (pr p)) ϑ γ).re
  /-- (D) **the Hodge norm** of an absolute class is the `L²` norm of its harmonic representative
  (tex 799–807, 1673, 1679; normalized so that `Re ω` has norm one in area one, tex 806–807): a
  holomorphic form `ϑ` whose real part has the class `a` has energy `(i/2) ∫ ϑ ∧ ϑ̄ = a · G a`.
  -/
  energy : ∀ p a (ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts),
    (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x) →
    HasClass 𝔐 V.toVModel₁ inc kap (ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re) →
    Sat13.energy (𝔐.α (pr p)) ϑ = ENNReal.ofReal (a ⬝ᵥ (hodgeG p *ᵥ a))
  /-- (D) **`Ω` is the intersection form**, and the Hodge inner product is `⟨γ, α⟩ = ∫ γ ∧ ∗α =
  Ω(γ, ∗α)` (tex 774–775, 799–807): if `ϑ` is a holomorphic form whose real part `α` has the class
  `a` and whose imaginary part `∗α` has a class `b` of `𝒱_a` too, then `Ω(c, b) = ⟨c, a⟩` for all
  `c`. This ties the matrix `J` of `Ω` to the surfaces -/
  hodge_inner : ∀ p a b (ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts),
    (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x) →
    HasClass 𝔐 V.toVModel₁ inc kap (ev p) a (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).re) →
    HasClass 𝔐 V.toVModel₁ inc kap (ev p) b (fun γ => (formPeriod (𝔐.α (pr p)) ϑ γ).im) →
    V.J *ᵥ b = hodgeG p *ᵥ a

/-- (D) **a deck transformation is a change of the marking** (`Sat11Top.HarmData.DeckMarking`, the
same text: it speaks of `inc`, `kap`, `ev` only) -/
def Marking.DeckMarking {𝔐 : SurfaceModel g κ A} {V : VModel₁} {Mt : Type} [TopologicalSpace Mt]
    [MulAction SL(2, ℝ) Mt] {pr : Mt → unitAreaLocus A}
    {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)} (P : Marking 𝔐 V pr dev)
    {Γ : Type} [Group Γ] [MulAction Γ Mt]
    (ρ : Γ →* ((Fin V.dV → ℝ) ≃ₗ[ℝ] (Fin V.dV → ℝ))) : Prop :=
  ∀ (γ : Γ) (p : Mt), ∃ T : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
    (∀ v, T (P.inc v) = P.inc (ρ γ v)) ∧ (∀ f, T (P.kap f) = P.kap f) ∧
      ∀ i j c, IsRelPath 𝔐.p₀ κ i j c → ∀ u, P.ev (γ • p) c (T u) = P.ev p c u

namespace HarmIn

variable {𝔐 : SurfaceModel g κ A} {V : VModel₀} {Mt : Type} [TopologicalSpace Mt]
  [MulAction SL(2, ℝ) Mt] {pr : Mt → unitAreaLocus A}
  {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}
  {hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ} (P : HarmIn 𝔐 V pr dev hodgeG)

/-- `c` is the relative class of the real part of a holomorphic form, with absolute part `a` -/
def IsHarm (p : Mt) (a : Fin V.N → ℝ) (c : Fin (abelianPeriodDim g m) → ℝ) : Prop :=
  (∃ f, c = P.inc (V.vec a 0) + P.kap f) ∧
    ∃ ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts,
      (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts ϑ x) ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → P.ev p γ c = (formPeriod (𝔐.α (pr p)) ϑ γ).re

lemma vec_add (a b : Fin V.N → ℝ) : V.vec (a + b) 0 = V.vec a 0 + V.vec b 0 := by
  rw [VModel₁.vec, VModel₁.vec, VModel₁.vec, ← map_add, Prod.mk_add_mk, add_zero]

lemma vec_smul (r : ℝ) (a : Fin V.N → ℝ) : V.vec (r • a) 0 = r • V.vec a 0 := by
  rw [VModel₁.vec, VModel₁.vec, ← map_smul, Prod.smul_mk, smul_zero]

variable {P}

theorem IsHarm.add {p : Mt} {a b : Fin V.N → ℝ} {c c' : Fin (abelianPeriodDim g m) → ℝ}
    (h : P.IsHarm p a c) (h' : P.IsHarm p b c') : P.IsHarm p (a + b) (c + c') := by
  obtain ⟨⟨f, hf⟩, ϑ, h1, h2⟩ := h
  obtain ⟨⟨f', hf'⟩, ϑ', h1', h2'⟩ := h'
  refine ⟨⟨f + f', by rw [hf, hf', vec_add, map_add, map_add]; abel⟩, ϑ + ϑ', fun x =>
    @TauCeti.RiemannSurface.OneForm.HolomorphicAt.add 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts _ _ _
      (h1 x) (h1' x), fun i j γ hγ => ?_⟩
  rw [formPeriod_add _ h1 h1' hγ, map_add, h2 i j γ hγ, h2' i j γ hγ, Complex.add_re]

theorem IsHarm.smul {p : Mt} {a : Fin V.N → ℝ} {c : Fin (abelianPeriodDim g m) → ℝ}
    (h : P.IsHarm p a c) (r : ℝ) : P.IsHarm p (r • a) (r • c) := by
  obtain ⟨⟨f, hf⟩, ϑ, h1, h2⟩ := h
  refine ⟨⟨r • f, by rw [hf, vec_smul, map_smul, map_smul, smul_add]⟩, (r : ℂ) • ϑ, fun x =>
    @TauCeti.RiemannSurface.OneForm.HolomorphicAt.const_smul 𝔐.S₀ _ (𝔐.α (pr p)).complexCharts _ _
      (h1 x) _, fun i j γ hγ => ?_⟩
  have h3 : formPeriod (𝔐.α (pr p)) ((r : ℂ) • ϑ) γ = (r : ℂ) * formPeriod (𝔐.α (pr p)) ϑ γ := by
    unfold formPeriod
    rw [← intervalIntegral.integral_const_mul]
    rfl
  rw [h3, map_smul, h2 i j γ hγ, Complex.re_ofReal_mul, smul_eq_mul]

/-- **The harmonic representative is unique** (the Hodge theorem, uniqueness): the difference of two
has the absolute class zero, hence energy zero, hence no periods -/
theorem uniq {p : Mt} {a : Fin V.N → ℝ} {c c' : Fin (abelianPeriodDim g m) → ℝ}
    (h : P.IsHarm p a c) (h' : P.IsHarm p a c') : c = c' := by
  obtain ⟨⟨f, hf⟩, ϑ, h1, h2⟩ := h.add (h'.smul (-1))
  have h0 : V.vec (a + (-1 : ℝ) • a) 0 = 0 := by
    rw [neg_one_smul, add_neg_cancel]; exact map_zero V.adapt.symm
  have h3 := P.energy p 0 ϑ h1 ⟨f, fun i j γ hγ => by
    have h5 : V.vec 0 0 = 0 := map_zero V.adapt.symm
    beta_reduce
    rw [← h2 i j γ hγ, hf, h0, h5]⟩
  rw [zero_dotProduct, ENNReal.ofReal_zero] at h3
  have h4 : c + (-1 : ℝ) • c' = 0 := P.ev_inj p _ fun i j γ hγ => by
    rw [h2 i j γ hγ, Sat15.formPeriod_eq_zero_of_energy h1 h3 hγ, Complex.zero_re]
  rw [neg_one_smul] at h4
  exact add_neg_eq_zero.1 h4

variable (P)

/-- the relative class of the harmonic representative (tex 1645–1646) -/
noncomputable def harm (p : Mt) (a : Fin V.N → ℝ) : Fin (abelianPeriodDim g m) → ℝ :=
  (P.hodge_thm a).choose p

theorem harm_isHarm (p : Mt) (a : Fin V.N → ℝ) : P.IsHarm p a (P.harm p a) :=
  (P.hodge_thm a).choose_spec.2 p

theorem harm_cont (a : Fin V.N → ℝ) : Continuous fun p => P.harm p a :=
  (P.hodge_thm a).choose_spec.1

/-- **the harmonic representative depends linearly on the class** -/
noncomputable def harmL (p : Mt) : (Fin V.N → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) where
  toFun := P.harm p
  map_add' a b := uniq (P.harm_isHarm p _) ((P.harm_isHarm p a).add (P.harm_isHarm p b))
  map_smul' r a := uniq (P.harm_isHarm p _) ((P.harm_isHarm p a).smul r)

/-- a flat projection to the kernel coordinate (tex 1782–1784) -/
noncomputable def prK : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin V.r → ℝ) :=
  LinearMap.snd ℝ _ _ ∘ₗ V.adapt.toLinearMap ∘ₗ
    (P.inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.inc_inj)).choose

lemma prK_inc (a : Fin V.N → ℝ) (z : Fin V.r → ℝ) : P.prK (P.inc (V.vec a z)) = z := by
  have h := (P.inc.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 P.inc_inj)).choose_spec
  have h1 := LinearMap.congr_fun h (V.vec a z)
  simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
  simp only [prK, LinearMap.comp_apply, h1]
  simp [VModel₁.vec]

/-- **the matrix of the harmonic splitting** (tex 1645–1649) -/
noncomputable def hs (p : Mt) : Matrix (Fin V.r) (Fin V.N) ℝ :=
  LinearMap.toMatrix' (P.prK ∘ₗ P.harmL p)

lemma hs_mulVec (p : Mt) (a : Fin V.N → ℝ) : P.hs p *ᵥ a = P.prK (P.harm p a) := by
  rw [hs, LinearMap.toMatrix'_mulVec]; rfl

/-- **the harmonic splitting is continuous** -/
theorem hs_cont : Continuous P.hs := by
  refine continuous_matrix fun i j => ?_
  have h1 : Continuous fun p => P.prK (P.harm p (Pi.single j 1)) :=
    P.prK.continuous_of_finiteDimensional.comp (P.harm_cont _)
  have h2 : (fun p => P.hs p i j) = fun p => P.prK (P.harm p (Pi.single j 1)) i := by
    funext p
    rw [← hs_mulVec, mulVec_single_one]; rfl
  rw [h2]
  exact (continuous_apply i).comp h1

lemma isHarm_iff (p : Mt) (a : Fin V.N → ℝ) (c : Fin (abelianPeriodDim g m) → ℝ) :
    c = P.harm p a ↔ P.IsHarm p a c :=
  ⟨fun h => h ▸ P.harm_isHarm p a, fun h => uniq h (P.harm_isHarm p a)⟩

/-- the class of the values of a form at the harmonic representative -/
lemma hasClass_harm {p : Mt} {a : Fin V.N → ℝ} {F : (ℝ → 𝔐.S₀) → ℝ}
    (h : ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → P.ev p γ (P.harm p a) = F γ) :
    HasClass 𝔐 V.toVModel₁ P.inc P.kap (P.ev p) a F := by
  obtain ⟨f, hf⟩ := (P.harm_isHarm p a).1
  exact ⟨f, fun i j γ hγ => by rw [← hf, h i j γ hγ]⟩

/-- **The harmonic data of the marked cover**, constructed -/
noncomputable def toHarm {V : VModel} {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}
    {hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ} (P : HarmIn 𝔐 V.raw pr dev hodgeG) :
    HarmData 𝔐 V pr dev P.hs hodgeG where
  inc := P.inc
  kap := P.kap
  ev := P.ev
  harm := P.harm
  prK := P.prK
  ev_dev := P.ev_dev
  inc_K_iff := P.inc_K_iff
  ev_inj := P.ev_inj
  ev_kap := P.ev_kap
  ev_smul := P.ev_smul
  harm_spec := fun p a c => (P.isHarm_iff p a c).trans
    (and_congr_left fun _ => exists_congr fun f => sub_eq_iff_eq_add'.symm)
  prK_inc := P.prK_inc
  hs_eq := P.hs_mulVec
  energy := fun p a ϑ h1 h2 => P.energy p a ϑ h1 (P.hasClass_harm h2)

end HarmIn

end Sat18Com
end RationalBilliards
