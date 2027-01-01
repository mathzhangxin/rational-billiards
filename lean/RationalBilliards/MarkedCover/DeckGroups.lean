/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.MarkedCover.CoverLifts
import RationalBilliards.Strata.SystoleCartan
import RationalBilliards.MarkedCover.DeckMapsAffine

/-!
# Properties of the deck groups that follow from lifting and connectedness

* `Sat15.eq_univ_of_isClopen`: `SL(2, ℝ)` is connected (from the Cartan decomposition);
* `Sat15.deck_comm_of_lift` (tex 985–990): deck transformations of the marked cover commute with the
  lifted action, because `h ↦ γ h p` and `h ↦ h γ p` are two lifts of one path;
* `Sat15.countable_deck` (tex 2187, "Deck matrices form a countable system"): the deck group acts
  freely on a fibre, which is discrete in a second countable space;
* `Sat15.CoverGeom₀`: the finite level cover (tex 752–756, 985–990) without the commutation of the
  deck group with `SL(2, ℝ)`, which follows (`CoverGeom₀.smul_comm`): for a finite group
  `h ↦ h γ x` picks one element for each `h`, on finitely many disjoint closed sets.
* `Sat15.affineUnique`: the affine measure with a given support is unique ([EMM15, p. 2]).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat15

/-- **`SL(2, ℝ)` is connected**: a clopen set that contains `1` is everything -/
theorem eq_univ_of_isClopen {S : Set SL(2, ℝ)} (hS : IsClopen S) (h1 : (1 : SL(2, ℝ)) ∈ S) :
    S = univ := by
  let f : ℝ × ℝ × ℝ → SL(2, ℝ) := fun y => SL2.rSL y.1 * SL2.aSL y.2.1 * SL2.rSL y.2.2
  have hf : Continuous f :=
    ((SL2.continuous_rSL.comp continuous_fst).mul
      (SL2.continuous_aSL.comp (continuous_fst.comp continuous_snd))).mul
      (SL2.continuous_rSL.comp (continuous_snd.comp continuous_snd))
  have h0 : f 0 = 1 := by
    have hr : SL2.rSL 0 = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [SL2.rSL, SL2.r]
    show SL2.rSL 0 * SL2.aSL 0 * SL2.rSL 0 = 1
    rw [hr, SL2.aSL_zero, one_mul, one_mul]
  have h2 : f ⁻¹' S = univ := (hS.preimage hf).eq_univ ⟨0, by rw [mem_preimage, h0]; exact h1⟩
  refine eq_univ_of_forall fun h => ?_
  obtain ⟨α, t, β, -, hh, -⟩ := Sat10Top.exists_kak h
  have : (α, t, β) ∈ f ⁻¹' S := by rw [h2]; trivial
  rw [hh]
  exact this

section Lift

variable {M Y Γ : Type*} [TopologicalSpace M] [T2Space M]
  [MulAction SL(2, ℝ) M] [MulAction SL(2, ℝ) Y] [Group Γ] [MulAction Γ M] {pr : M → Y}

/-- **Deck transformations commute with the lifted action** (tex 985–990): both sides lift the path
`h ↦ h · pr p` and agree at `h = 1`; the projection is locally injective. -/
theorem deck_comm_of_lift (hact : ∀ p : M, Continuous fun h : SL(2, ℝ) => h • p)
    (hpr : ∀ (h : SL(2, ℝ)) (p : M), pr (h • p) = h • pr p)
    (hdeck : ∀ γ : Γ, Continuous fun p : M => γ • p) (hfib : ∀ (γ : Γ) (p : M), pr (γ • p) = pr p)
    (hinj : ∀ p : M, ∃ U ∈ 𝓝 p, InjOn pr U) (γ : Γ) (h : SL(2, ℝ)) (p : M) :
    γ • h • p = h • γ • p := by
  have h1 : Continuous fun h : SL(2, ℝ) => γ • h • p := (hdeck γ).comp (hact p)
  have h2 : Continuous fun h : SL(2, ℝ) => h • γ • p := hact (γ • p)
  have hS : IsClopen {h : SL(2, ℝ) | γ • h • p = h • γ • p} := by
    refine ⟨isClosed_eq h1 h2, isOpen_iff_mem_nhds.2 fun h₀ hh₀ => ?_⟩
    obtain ⟨U, hU, hUi⟩ := hinj (γ • h₀ • p)
    filter_upwards [h1.continuousAt.preimage_mem_nhds hU,
      h2.continuousAt.preimage_mem_nhds (by rw [← show γ • h₀ • p = h₀ • γ • p from hh₀]; exact hU)]
      with h' a b
    exact hUi a b (by simp only [hfib, hpr])
  have := eq_univ_of_isClopen hS (by simp only [mem_ofPred_eq, one_smul])
  exact (this ▸ mem_univ h : h ∈ {h : SL(2, ℝ) | γ • h • p = h • γ • p})

omit [T2Space M] [MulAction SL(2, ℝ) M] [MulAction SL(2, ℝ) Y] in
/-- **The deck group is countable** (tex 2187) -/
theorem countable_deck [SecondCountableTopology M] [Nonempty M]
    (hfree : ∀ (γ : Γ) (p : M), γ • p = p → γ = 1) (hfib : ∀ (γ : Γ) (p : M), pr (γ • p) = pr p)
    (hinj : ∀ p : M, ∃ U ∈ 𝓝 p, InjOn pr U) : Countable Γ := by
  obtain ⟨p⟩ := ‹Nonempty M›
  let s : Set M := range fun γ : Γ => γ • p
  have hd : DiscreteTopology s := by
    refine discreteTopology_subtype_iff.2 fun q hq => ?_
    obtain ⟨U, hU, hUi⟩ := hinj q
    rw [← disjoint_iff, disjoint_principal_right]
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨U, hU, ?_⟩
    rintro q' ⟨hq'U, hne⟩ hq's
    obtain ⟨γ, rfl⟩ := hq
    obtain ⟨γ', rfl⟩ := hq's
    exact hne (hUi hq'U (mem_of_mem_nhds hU) (by simp only [hfib]))
  have hs : Countable s := countable_of_Lindelof_of_discrete
  refine (Function.Injective.countable (f := fun γ : Γ => (⟨γ • p, γ, rfl⟩ : s)) ?_)
  intro γ γ' h
  have h1 : γ • p = γ' • p := congrArg Subtype.val h
  have h2 : (γ'⁻¹ * γ) • p = p := by rw [mul_smul, h1, inv_smul_smul]
  have := hfree _ _ h2
  rwa [inv_mul_eq_one, eq_comm] at this

/-- **A finite deck group commutes with `SL(2, ℝ)`** -/
theorem smul_comm_of_finite [Finite Γ] [ContinuousSMul SL(2, ℝ) M]
    (hdeck : ∀ γ : Γ, Continuous fun p : M => γ • p)
    (hfib : ∀ (γ : Γ) (h : SL(2, ℝ)) (p : M), ∃ γ' : Γ, γ • h • p = h • γ' • p) (γ : Γ)
    (h : SL(2, ℝ)) (p : M) : γ • h • p = h • γ • p := by
  let S : Γ → Set SL(2, ℝ) := fun γ' => {h | γ • h • p = h • γ' • p}
  have hc : ∀ γ', IsClosed (S γ') := fun γ' =>
    isClosed_eq ((hdeck γ).comp (continuous_id.smul continuous_const))
      (continuous_id.smul continuous_const)
  have heq : (S γ)ᶜ = ⋃ γ' : {γ' : Γ // γ' • p ≠ γ • p}, S γ' := by
    ext h
    simp only [mem_compl_iff, mem_iUnion]
    constructor
    · intro hh
      obtain ⟨γ', hγ'⟩ := hfib γ h p
      exact ⟨⟨γ', fun he => hh (by show _ = _; rw [hγ', he])⟩, hγ'⟩
    · rintro ⟨⟨γ', hne⟩, hγ'⟩ hh
      exact hne (smul_left_cancel h ((show γ • h • p = h • γ' • p from hγ').symm.trans hh))
  have hS : IsClopen (S γ) := by
    refine ⟨hc γ, isClosed_compl_iff.1 ?_⟩
    rw [heq]
    exact isClosed_iUnion_of_finite fun γ' => hc γ'
  have := eq_univ_of_isClopen hS (show γ • (1 : SL(2, ℝ)) • p = (1 : SL(2, ℝ)) • γ • p by
    rw [one_smul, one_smul])
  exact (this ▸ mem_univ h : h ∈ S γ)

end Lift

open Dynamics Moduli CoverLifts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **(G) The level cover is a finite normal cover with labelled zeros** (tex 752–756, 985–990):
`SurfaceModel.CoverGeom` without the fields `smul_comm` and `affine_ac`, which are proved.  The
caveats in the docstring of `CoverGeom` apply. -/
structure CoverGeom₀ (𝔐 : SurfaceModel g κ A) where
  /-- (D) the deck group, finite ("a finite manifold cover of `M`", tex 752–753) -/
  Γ : Type
  [instGroup : Group Γ]
  [instFintype : Fintype Γ]
  [instAction : MulAction Γ (unitAreaLocus A)]
  /-- (D) deck transformations are homeomorphisms -/
  continuous_deck : ∀ γ : Γ, Continuous fun x : unitAreaLocus A => γ • x
  /-- (G) the cover is normal (tex 753, 985): two points are the same surface if and only if they
  differ by a deck transformation -/
  equiv_iff : ∀ x y : unitAreaLocus A, 𝔐.Equiv (x : X) (y : X) ↔ ∃ γ : Γ, γ • x = y
  /-- (G) **a deck transformation is a change of the marking** (tex 752–756, 985–988): extended to
  the cone by scaling it is linear in the period charts (an integral matrix on `H¹(S, Σ; ℤ)`; only
  a real linear bijection is asked). -/
  deck_linear : ∀ (γ : Γ) (r : {r : ℝ // 0 < r}) (x : unitAreaLocus A),
    ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X,
    ∀ e' ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X,
      r • (x : X) ∈ e.source → r • ((γ • x : unitAreaLocus A) : X) ∈ e'.source →
      ∃ T : (Fin (abelianPeriodDim g m) → ℝ) ≃ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
        ∀ᶠ q : {r : ℝ // 0 < r} × unitAreaLocus A in 𝓝 (r, x),
          e' (q.1 • ((γ • q.2 : unitAreaLocus A) : X)) =
            (T (e (q.1 • (q.2 : X))).1, T (e (q.1 • (q.2 : X))).2)

attribute [instance] CoverGeom₀.instGroup CoverGeom₀.instFintype CoverGeom₀.instAction

variable {𝔐 : SurfaceModel g κ A}

/-- deck transformations commute with `SL(2, ℝ)` -/
theorem CoverGeom₀.smul_comm (G : CoverGeom₀ 𝔐) (γ : G.Γ) (h : SL(2, ℝ)) (x : unitAreaLocus A) :
    γ • h • x = h • γ • x := by
  have hc : ContinuousSMul SL(2, ℝ) X := hS.periodManifold.continuousSMul_sl2
  refine smul_comm_of_finite G.continuous_deck (fun γ h x => ?_) γ h x
  -- `h⁻¹ γ h x` and `x` are the same surface
  have h1 : 𝔐.proj (γ • h • x) = 𝔐.proj (h • x) :=
    (𝔐.proj_eq_proj_iff.2 ((G.equiv_iff _ _).2 ⟨γ, rfl⟩)).symm
  have h2 : 𝔐.proj x = 𝔐.proj (h⁻¹ • γ • h • x) := by
    rw [𝔐.proj_smul, h1, 𝔐.proj_smul, inv_smul_smul]
  obtain ⟨γ', hγ'⟩ := (G.equiv_iff _ _).1 (𝔐.proj_eq_proj_iff.1 h2)
  exact ⟨γ', by rw [hγ', smul_inv_smul]⟩

/-- **Deck transformations carry affine measures to affine measures** (tex 985–988) -/
theorem CoverGeom₀.deck_affine (G : CoverGeom₀ 𝔐) (γ : G.Γ) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) :
    IsAffineInvariantMeasure (abelianPeriodDim g m) A (μ.map fun x => γ • x) := by
  have := hS.periodManifold
  let φ : unitAreaLocus A ≃ₜ unitAreaLocus A :=
    { toFun := fun x => γ • x
      invFun := fun x => γ⁻¹ • x
      left_inv := fun x => inv_smul_smul γ x
      right_inv := fun x => smul_inv_smul γ x
      continuous_toFun := G.continuous_deck γ
      continuous_invFun := G.continuous_deck γ⁻¹ }
  refine Sat18Com.affine_map φ (fun h x y hy => ?_) (fun r x => G.deck_linear γ r x) hμ
  have h1 : y = h • x := Subtype.ext hy
  rw [h1]
  exact congrArg Subtype.val (G.smul_comm γ h x)

/-- **Uniqueness of the affine measure of an orbit closure** ([EMM15, p. 2]: "This measure is
unique since it is ergodic for the `SL(2, ℝ)`-action on `N`"), proved from the definition of affine
measures (`Sat15.affine_ac`) and ergodicity, for every stratum. -/
theorem affineUnique (x₀ : unitAreaLocus A) (μ : Measure (unitAreaLocus A))
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀)) :
    BackwardMoments.AffineUnique g κ A x₀ μ := fun η hη hηe hηs => by
  have := hS.periodManifold
  have := hμ.2.1
  have := hη.2.1
  exact eq_of_absolutelyContinuous_of_ergodicSMul (G := SL(2, ℝ))
    (fun c => (measurePreserving_smul c η).map_eq)
    (affine_ac (d := abelianPeriodDim g m) hη hμ (hηs.trans hsupp.symm))

/-- the level cover -/
def CoverGeom₀.toCoverGeom (G : CoverGeom₀ 𝔐) : 𝔐.CoverGeom where
  Γ := G.Γ
  continuous_deck := G.continuous_deck
  smul_comm := G.smul_comm
  equiv_iff := G.equiv_iff
  deck_affine := G.deck_affine
  affine_ac _ _ h₁ h₂ _ _ hs :=
    have := hS.periodManifold
    affine_ac (d := abelianPeriodDim g m) h₁ h₂ hs

end Sat15
end RationalBilliards
