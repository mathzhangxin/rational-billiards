/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.MarkedCover.SurfaceMarking
import RationalBilliards.MarkedCover.CoverData

/-!
# The geometry of the constructed cover: marking, deck group, properness

Paper, tex 747–812, 985–1012, 1640–1659, 2184–2204.  For `supp μ` the closure of one orbit and
`K : MkData 𝔐` (`MarkedCover/SurfaceMarking.lean`):

* `CovDat K μ`: a type `(W, Ω, k₀)` over the base point, with linear coordinates; `exists_covDat`;
* `CovDat.mc`: the marked cover (`Sat13.MarkedCover`), constructed;
* `HodgeAsk`: the Hodge data of this cover: the Hodge theorem with continuous dependence
  (`hodge_thm`), `Ω` as the intersection form (`hodge_inner`) and [Fi16a, Theorem 1.3]
  (`star_flat`); the three fields of `Sat18Com.HarmAsk` that are not the marking.  All three are
  theorems for ergodic `μ` and `g ≥ 2`: `CovDat.hodge_thm`, `CovDat.hodge_inner`,
  `Sat19St.star_flat`;
* `CovDat.harm`, `CovDat.deck`, **`CovDat.geom`** (`Sat9Top.StratumGeom`), `CovDat.properMod`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat19Com

open Dynamics Moduli Thm18 Sat11Top Sec13 Sat13

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- the coboundary maps, with the change of the marking -/
def KD (g m : ℕ) : Type := (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ)

noncomputable instance : MulAction (GZ (abelianPeriodDim g m)) (KD g m) where
  smul S c := (gl _ S).toLinearMap ∘ₗ (show (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) →
      ℝ) from c)
  one_smul _ := LinearMap.ext fun _ => gl_one_apply _
  mul_smul S T _ := LinearMap.ext fun _ => gl_mul_apply S T _

variable {𝔐 : SurfaceModel g κ A} (K : MkData 𝔐)

/-- the labelled kernel as a flat datum of the marked points -/
noncomputable def kD (p : Fr (abelianPeriodDim g m) X) : KD g m := K.kap p

lemma isLocallyConstant_kD : IsLocallyConstant (kD K) := K.isLocallyConstant_kap

lemma kD_smul (S : GZ (abelianPeriodDim g m)) (p : Fr (abelianPeriodDim g m) X) :
    kD K (S • p) = S • kD K p := by
  induction p using Fr.ind with
  | h f x hf =>
  refine LinearMap.ext fun v => ?_
  show gl _ (K.T (S • Fr.mk f x hf)) (K.kp x v) = gl _ S (gl _ (K.T (Fr.mk f x hf)) (K.kp x v))
  rw [K.T_smul, gl_mul_apply]

/-- the coboundaries lie in the radical of `Ω` (tex 774–775: "the same letter for its pullback") -/
lemma kD_rad {μ : Measure (unitAreaLocus A)} {W : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)}
    {k₀ : KD g m} {p : Fr (abelianPeriodDim g m) X}
    (hp : p ∈ MtSet μ.support W (stdOm (g := g) hS.admissible.2.1) (kD K) k₀) (f : Fin m → ℝ)
    (u : Fin (abelianPeriodDim g m) → ℝ) : stdOm (g := g) hS.admissible.2.1
      ((show (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) from k₀) f) u = 0 := by
  induction p using Fr.ind with
  | h φ x hf =>
  obtain ⟨hs, hk⟩ := mem_MtSet.1 hp
  have h2 := (Fr.mk_eq.1 (K.T_spec (Fr.mk φ x hf))).2
  subst hk
  exact K.rad x (K.T (Fr.mk φ x hf)) (by
    filter_upwards [h2, hs.2.2.1] with y h4 h5
    have h6 : pm (gl _ (K.T (Fr.mk φ x hf))) ((K.D x).e y) = φ y := h4
    rw [h5, ← h6]; rfl) f u

/-- **a sheet of the marked cover over the base point**, with linear coordinates of its row tangent
space -/
structure CovDat (μ : Measure (unitAreaLocus A)) where
  n : ℕ
  W : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)
  k₀ : KD g m
  H : Setting (abelianPeriodDim g m) μ.support n (stdOm (g := g) hS.admissible.2.1)
  hW : Module.finrank ℝ W = n
  L : LinModel W (stdOm (g := g) hS.admissible.2.1)
    (LinearMap.range (show (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) from k₀))
  p₀ : MtSet μ.support W (stdOm (g := g) hS.admissible.2.1) (kD K) k₀
  hsupp : μ.support ⊆ closure (MulAction.orbit SL(2, ℝ) (prM p₀))

/-- **for an affine measure whose support is the closure of one orbit there is one** -/
theorem exists_covDat {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (x₀ : unitAreaLocus A)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) : Nonempty (CovDat K μ) := by
  obtain ⟨n, H⟩ := setting 𝔐 hμ
  have hx : x₀ ∈ μ.support := by
    rw [hsupp]; exact subset_closure (MulAction.mem_orbit_self x₀)
  obtain ⟨W, k₀, hW, p, hp, hpx⟩ := exists_type H (kD K) hx
  obtain ⟨L⟩ := exists_linModel W (stdOm (g := g) hS.admissible.2.1) (stdOm_self _)
    (LinearMap.range (show (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) from k₀)) (by
      rintro _ ⟨f, rfl⟩ u
      exact kD_rad K hp f u)
  refine ⟨⟨n, W, k₀, H, hW, L, ⟨p, hp⟩, ?_⟩⟩
  have h1 : prM ⟨p, hp⟩ = x₀ := Subtype.ext hpx
  rw [h1, hsupp]

namespace CovDat

variable {K} {μ : Measure (unitAreaLocus A)} (C : CovDat K μ)

/-- **the marked cover of the orbit closure** (tex 753–812, 985–1012, 2184–2204), constructed -/
noncomputable def mc : MarkedCover (g := g) (κ := κ) μ :=
  markedCover (E := KD g m) C.H C.hW C.L (isLocallyConstant_kD K) (kD_smul K) C.p₀ C.hsupp

/-- the inclusion of the row tangent space in `H¹(S, Σ; ℝ)` -/
def inc : (Fin C.mc.V₀.dV → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) := C.L.inc

/-- the coboundary in the marking of the cover -/
def kap : (Fin m → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) := C.k₀

/-- the pairing of relative classes with relative paths on the cover -/
noncomputable def ev (p : C.mc.Mt) (γ : ℝ → 𝔐.S₀) :
    (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ := K.ev p.1 γ

/-- the class of a function on the paths (`Sat18Com.HasClass` for the constructed marking) -/
def Cls (p : C.mc.Mt) (a : Fin C.mc.V₀.N → ℝ) (F : (ℝ → 𝔐.S₀) → ℝ) : Prop :=
  Sat18Com.HasClass 𝔐 C.mc.V₀ C.inc C.kap (C.ev p) a F

/-- **The Hodge data of the constructed cover** (tex 774–775, 799–812, 1645–1649): the Hodge
theorem with continuous dependence on the point, `Ω` as the intersection form of the surfaces, and
[Fi16a, Theorem 1.3]; proved later (`Sat19St.star_flat`, `StarFlat.ask`).  The texts are those of
`Sat18Com.HarmAsk.hodge_thm`,
`Sat18Com.HarmAsk.hodge_inner` and `Sat18Com.Marking.star_flat` -/
structure HodgeAsk : Prop where
  /-- (G) **the Hodge theorem, existence** (tex 1645–1646), with continuous relative classes `h` of
  `Re ϑ` and `h'` of `Im ϑ` (tex 812, 1647–1649) -/
  hodge_thm : ∀ a, ∃ h h' : C.mc.Mt → (Fin (abelianPeriodDim g m) → ℝ), Continuous h ∧
    Continuous h' ∧ ∀ p, (∃ f, h p = C.inc (C.mc.V₀.vec a 0) + C.kap f) ∧
      ∃ ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts,
        (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _
          (𝔐.α (C.mc.pr p)).complexCharts ϑ x) ∧
        ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
          C.ev p γ (h p) = (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).re ∧
          C.ev p γ (h' p) = (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).im
  /-- (G) **`Ω` is the intersection form of the surfaces** (tex 774–775; Riemann's bilinear relation
  on one surface), normalized as in tex 806–807 -/
  hodge_inner : ∀ p a b c (ϑ ϑ' : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _
      (𝔐.α (C.mc.pr p)).complexCharts),
    (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α
        (C.mc.pr p)).complexCharts ϑ x) →
    (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _ (𝔐.α
        (C.mc.pr p)).complexCharts ϑ' x) →
    C.Cls p a (fun γ => (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).re) →
    C.Cls p b (fun γ => (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).im) →
    C.Cls p c (fun γ => (formPeriod (𝔐.α (C.mc.pr p)) ϑ' γ).re) →
    c ⬝ᵥ (C.mc.V₀.J *ᵥ b) = Sat18Com.eInner (𝔐.α (C.mc.pr p)) ϑ ϑ'
  /-- **[Fi16a, Theorem 1.3]**, as quoted in tex 801–804: the image of the flat subbundle `𝒱_a`
  under the Hodge star is flat -/
  star_flat : ∃ W : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ), ∀ p c, c ∈ W ↔
    ∃ (a : Fin C.mc.V₀.N → ℝ) (f : Fin m → ℝ)
      (ϑ : @TauCeti.RiemannSurface.OneForm 𝔐.S₀ _ (𝔐.α (C.mc.pr p)).complexCharts),
      (∀ x, @TauCeti.RiemannSurface.OneForm.HolomorphicAt 𝔐.S₀ _
        (𝔐.α (C.mc.pr p)).complexCharts ϑ x) ∧
      C.Cls p a (fun γ => (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).re) ∧
      ∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ →
        C.ev p γ (c + C.kap f) = (formPeriod (𝔐.α (C.mc.pr p)) ϑ γ).im

/-- **`K = ker π`** (tex 770–772): in the row tangent space the classes with zero absolute part are
the coboundaries -/
theorem inc_K_iff (a : Fin C.mc.V₀.N → ℝ) (z : Fin C.mc.V₀.r → ℝ) :
    (∃ f, C.inc (C.mc.V₀.vec a z) = C.kap f) ↔ a = 0 := by
  have h1 : (C.L.adapt (C.mc.V₀.vec a z)).1 = a :=
    congrArg Prod.fst (C.L.adapt.apply_symm_apply (a, z))
  have h4 := C.L.ker (C.mc.V₀.vec a z)
  rw [h1] at h4
  refine Iff.trans ?_ h4.symm
  exact exists_congr fun f => eq_comm

/-- **the marking of the surfaces of the constructed cover** -/
noncomputable def harm (hH : C.HodgeAsk) : Sat18Com.HarmAsk 𝔐 C.mc.V₀ C.mc.pr C.mc.dev where
  inc := C.inc
  kap := C.kap
  ev := C.ev
  inc_inj := C.L.inc_injective
  ev_dev := fun p i j γ hγ => by
    have h1 := K.ev_dv p.1 hγ
    have h2 := ic_devM C.L p
    rw [← h2] at h1
    exact h1
  inc_K_iff := C.inc_K_iff
  ev_inj := fun p c h => K.ev_inj p.1 c h
  ev_kap := fun p i j γ hγ f => by
    have h1 := K.ev_kap p.1 hγ f
    have h2 : C.kap = K.kap p.1 := p.2.2.symm
    show K.ev p.1 γ (C.kap f) = _
    rw [h2]; exact h1
  ev_smul := fun h p => by
    obtain ⟨φ, hφ, hδ⟩ := K.tr h p.1
    have h2 : IsAffineHomeo (𝔐.α (h • p.1.base)) (𝔐.α p.1.base) (h⁻¹).val φ.symm := by
      have h3 := hφ.symm (by rw [h.2]; exact isUnit_one)
      have h4 : (h⁻¹).val = (h.val)⁻¹ := by
        rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.inv_def, h.2]; simp
      rw [h4]; exact h3
    have h5 := h2
    rw [← Fr.base_act hS.periodManifold h p.1] at h5
    refine ⟨φ.symm, h5, fun i j γ hγ => ?_⟩
    have h3 := hδ i j _ (IsRelPath.affine h2 hγ)
    have h4 : φ ∘ φ.symm ∘ γ = γ := by funext t; exact φ.apply_symm_apply _
    rw [h4] at h3
    exact h3
  star_flat := hH.star_flat
  hodge_thm := hH.hodge_thm
  hodge_inner := hH.hodge_inner

/-- **a deck transformation is a change of the marking** (tex 782, 986, 2187) -/
theorem deck (hH : C.HodgeAsk) : (C.harm hH).DeckMarking C.mc.ρ := fun γ p => by
  refine ⟨(gl _ γ.1).toLinearMap, fun v => (inc_rho C.L γ v).symm, fun f => ?_,
    fun i j c _ u => K.ev_smul γ.1 p.1 c u⟩
  exact LinearMap.congr_fun γ.2.2.2 f

/-- **the geometry of the marked cover**, constructed up to the Hodge theory `HodgeAsk` -/
noncomputable def geom (hH : C.HodgeAsk)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) : Sat9Top.StratumGeom 𝔐 hμ where
  mc := C.mc
  harm := C.harm hH
  deck := C.deck hH

/-- **the marked cover is proper over `M` modulo its deck group** (tex 1006–1007), a theorem.8 -/
theorem properMod (hH : C.HodgeAsk)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    Sat7.ProperMod (C.geom hH hμ).G.toCover := by
  intro K₀ hK₀
  exact markedCover_proper (E :=
      KD g m) C.H C.hW C.L (isLocallyConstant_kD K) (kD_smul K) C.p₀ C.hsupp K₀ hK₀

end CovDat

end Sat19Com
end RationalBilliards
