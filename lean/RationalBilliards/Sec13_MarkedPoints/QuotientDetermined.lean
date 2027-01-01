/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec13_MarkedPoints.QuotientMap
import RationalBilliards.Strata.FormNearPoint
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Section 13.2: the quotient surface is determined, and the quotient map is equivariant

Lemma 13.1 (tex 5117–5128) asserts of the quotient map `q` that it is defined on `M̃`, continuous
and equivariant.  "Subsequence independence follows from uniqueness of the subgroup, and
equivariance is clear" (tex 5156–5158).  Proved here:

* `IsTripleCover.equiv`: two surfaces that have the same surface as cyclic triple cover are equal as
  points of the stratum ("The quotient of `Ỹ` by this group … is a marked surface `q(Ỹ)`"): the two
  deck groups agree by uniqueness, and the induced homeomorphism of the quotients is an affine
  homeomorphism with linear part `1` (`Covers.proj_eq`);
* `IsTripleCover.map`: `SL(2, ℝ)` carries triple covers to triple covers (`Covers.smul`);
* `isQuotMap_of`: so the equivariance of `q` and `q(X̃) = X` follow from the definition of `q`; and
  `lemma131_iff`: Lemma 13.1 holds if and only if **every surface of `M̃` is a triple cover of a
  surface of the stratum, and the resulting map is continuous** ("Persistence" and "The quotient",
  tex 5138–5158).
-/

open Set Filter Topology Dynamics
open scoped Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

section Cover

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {α' β' : TranslationStructure T₀ q₀ (upOrder κ)} {α β : TranslationStructure S₀ p₀ κ}
  {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀}

lemma IsTripleCover.contMDiffAt (h : IsTripleCover α' α π τ) {x : T₀} (hx : x ∉ range q₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 π x :=
  h.smooth.contMDiffAt ((isOpen_unmarked q₀).mem_nhds hx)

/-- the derivative of the cover at a regular point is injective: it multiplies lengths by `√3` -/
lemma IsTripleCover.mfderiv_inj (h : IsTripleCover α' α π τ) {x : T₀} (hx : x ∉ range q₀) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π x) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 := h.form x hx v
  rw [hv] at h1
  have h2 : α'.realCovector x v = 0 := by
    have h3 : (√3 : ℝ) • α'.realCovector x v = 0 := by
      have h4 : α.complexCovector (π x) (0 : ℂ) = 0 := by
        rw [Cx.cov_def, map_zero]; exact map_zero _
      rw [← h1]
      refine funext fun i => ?_
      fin_cases i
      · exact congrArg Complex.re h4
      · exact congrArg Complex.im h4
    exact (smul_eq_zero.1 h3).resolve_left (by positivity)
  refine Sat10Top.covector_inj α' hx ?_
  exact Complex.ext (congrFun h2 0) (congrFun h2 1)

/-- off the zeros the cover is a local diffeomorphism -/
lemma IsTripleCover.isLocalDiffeomorphAt (h : IsTripleCover α' α π τ) {x : T₀}
    (hx : x ∉ range q₀) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 π x := by
  let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) x) := inferInstanceAs (FiniteDimensional ℝ ℂ)
  let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) (π x)) :=
    inferInstanceAs (FiniteDimensional ℝ ℂ)
  let e := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π x).toLinearMap.linearEquivOfInjective (h.mfderiv_inj hx) rfl
  have : IsManifold 𝓘(ℝ, ℂ) 1 T₀ := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, ℂ) 1 S₀ := .of_le (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (by exact_mod_cast le_top)
  exact TauCeti.isLocalDiffeomorphAt_of_mfderiv_eq h.smooth (isOpen_unmarked q₀) hx
    BoundarylessManifold.isInteriorPoint le_rfl (e := e.toContinuousLinearEquiv) (by ext; rfl)

/-- **A triple cover is carried by affine homeomorphisms upstairs and downstairs with the same
linear part to a triple cover** (tex 5147–5150: "the action of `SL(2, ℝ)` preserves translation
automorphisms") -/
theorem IsTripleCover.map {B : Matrix (Fin 2) (Fin 2) ℝ} (hB : IsUnit B.det)
    (h : IsTripleCover α' α π τ) {f : T₀ ≃ₜ T₀} (hf : IsAffineHomeo α' β' B f) {k : S₀ ≃ₜ S₀}
    (hk : IsAffineHomeo α β B k) :
    IsTripleCover β' β (fun x => k (π (f.symm x))) ((f.symm.trans τ).trans f) where
  continuous := k.continuous.comp (h.continuous.comp f.symm.continuous)
  surjective := k.surjective.comp (h.surjective.comp f.symm.surjective)
  map_marked i := by rw [hf.symm_marked, h.map_marked, hk.map_marked]
  deck :=
    { aut := by
        have := ((hf.symm hB).trans h.deck.aut).trans hf
        rwa [Matrix.one_mul, Matrix.mul_nonsing_inv _ hB] at this
      cube := fun x => by simp [h.deck.cube]
      ne := by
        obtain ⟨x, hx⟩ := h.deck.ne
        exact ⟨f x, by simpa using hx⟩ }
  fibre x y := by
    show k (π (f.symm x)) = k (π (f.symm y)) ↔ _
    rw [k.injective.eq_iff, h.fibre]
    simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_eq,
      Homeomorph.apply_symm_apply]
  free x hx e := h.free (f.symm x) (hf.symm_notMem hx) (by
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply] at e
    rw [Homeomorph.eq_symm_apply, e])
  smooth := hk.smooth.comp (h.smooth.comp hf.smooth_symm fun _ hx => hf.symm_notMem hx)
    fun _ hx => h.notMem (hf.symm_notMem hx)
  form x hx v := by
    have hy := hf.symm_notMem hx
    have hf' := hf.symm hB
    have d1 := hf.symm_mdifferentiableAt hx
    have d2 := (h.contMDiffAt hy).mdifferentiableAt one_ne_zero
    have d3 := hk.mdifferentiableAt (h.notMem hy)
    have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun x => k (π (f.symm x))) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (π (f.symm x))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π (f.symm x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x)) := by
      have h1 := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) x d2 d1
      have h2 := mfderiv_comp (I' := 𝓘(ℝ, ℂ)) (g := k) (f := π ∘ f.symm) x d3 (d2.comp x d1)
      rw [h1] at h2
      exact h2
    rw [e]
    refine (hk.form _ (h.notMem hy) _).trans ?_
    have e1 := h.form _ hy (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x v)
    have e2 := hf'.form x hx v
    refine (congrArg B.mulVec (e1.trans (congrArg (fun w => √3 • w) e2))).trans ?_
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]

variable {π₁ π₂ : T₀ → S₀} {τ₁ τ₂ : T₀ ≃ₜ T₀} {α₁ α₂ : TranslationStructure S₀ p₀ κ}

/-- one half of `IsTripleCover.equiv`: the map of the quotients, off the zeros -/
private lemma quot_smooth (h₁ : IsTripleCover α' α₁ π₁ τ₁) (h₂ : IsTripleCover α' α₂ π₂ τ₂)
    {φ : S₀ → S₀} (hφ : ∀ x, φ (π₁ x) = π₂ x) {x : T₀} (hx : x ∉ range q₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ (π₁ x) := by
  have hloc := h₁.isLocalDiffeomorphAt hx
  have hinv : hloc.localInverse (π₁ x) = x :=
    hloc.localInverse_left_inv hloc.localInverse_mem_target
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 hloc.localInverse (π₁ x) :=
    hloc.contMDiffOn_localInverse.contMDiffAt
      (hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source)
  have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (π₂ ∘ hloc.localInverse) (π₁ x) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (π₁ x) (by rw [hinv]; exact h₂.contMDiffAt hx) h1
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [hloc.localInverse_open_source.mem_nhds hloc.localInverse_mem_source] with y hy
  rw [Function.comp_apply, ← hφ, hloc.localInverse_right_inv hy]

/-- **The quotient is determined by the surface upstairs** (tex 5120–5123, 5156–5158): if one
surface is a triple cover of `α₁` and of `α₂`, these are the same marked surface -/
theorem IsTripleCover.equiv [Nonempty (Fin m)] (h₁ : IsTripleCover α' α₁ π₁ τ₁)
    (h₂ : IsTripleCover α' α₂ π₂ τ₂) : α₁.IsMarkedDiffeoEquiv α₂ := by
  -- the deck groups agree, so the fibres do
  wlog hτ : τ₂ = τ₁ generalizing τ₂
  · refine this h₂.symm ?_
    rcases h₁.deck.eq_or_eq h₂.deck with e | e
    · exact absurd e hτ
    · rw [e]; rfl
  subst hτ
  have hfib : ∀ x y, π₁ x = π₁ y ↔ π₂ x = π₂ y := fun x y =>
    (h₁.fibre x y).trans (h₂.fibre x y).symm
  let φ : S₀ → S₀ := fun z => π₂ (Function.surjInv h₁.surjective z)
  let ψ : S₀ → S₀ := fun z => π₁ (Function.surjInv h₂.surjective z)
  have hφ : ∀ x, φ (π₁ x) = π₂ x := fun x =>
    (hfib _ _).1 (Function.surjInv_eq h₁.surjective (π₁ x))
  have hψ : ∀ x, ψ (π₂ x) = π₁ x := fun x =>
    (hfib _ _).2 (Function.surjInv_eq h₂.surjective (π₂ x))
  have hφc : Continuous φ := h₁.isQuotientMap.continuous_iff.2 (by
    rw [show φ ∘ π₁ = π₂ from funext hφ]; exact h₂.continuous)
  have hψc : Continuous ψ := h₂.isQuotientMap.continuous_iff.2 (by
    rw [show ψ ∘ π₂ = π₁ from funext hψ]; exact h₁.continuous)
  let Φ : S₀ ≃ₜ S₀ :=
    { toFun := φ
      invFun := ψ
      left_inv := fun z => by obtain ⟨x, rfl⟩ := h₁.surjective z; rw [hφ, hψ]
      right_inv := fun z => by obtain ⟨x, rfl⟩ := h₂.surjective z; rw [hψ, hφ]
      continuous_toFun := hφc
      continuous_invFun := hψc }
  have hreg₁ : ∀ x, π₁ x ∉ range p₀ → x ∉ range q₀ := by
    rintro _ hx ⟨i, rfl⟩; exact hx ⟨i, (h₁.map_marked i).symm⟩
  have hreg₂ : ∀ x, π₂ x ∉ range p₀ → x ∉ range q₀ := by
    rintro _ hx ⟨i, rfl⟩; exact hx ⟨i, (h₂.map_marked i).symm⟩
  refine IsAffineHomeo.isMarkedDiffeoEquiv (f := Φ) ⟨fun i => ?_, ?_, ?_, ?_⟩
  · show φ (p₀ i) = p₀ i
    rw [← h₁.map_marked i, hφ, h₂.map_marked, h₁.map_marked]
  · intro z hz
    obtain ⟨x, rfl⟩ := h₁.surjective z
    exact (quot_smooth h₁ h₂ hφ (hreg₁ x hz)).contMDiffWithinAt
  · intro z hz
    obtain ⟨x, rfl⟩ := h₂.surjective z
    exact (quot_smooth h₂ h₁ hψ (hreg₂ x hz)).contMDiffWithinAt
  · intro z hz v
    obtain ⟨x, rfl⟩ := h₁.surjective z
    have hx := hreg₁ x hz
    -- write `v = Dπ₁ w`
    have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₁ x) := by
      let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) x) :=
        inferInstanceAs (FiniteDimensional ℝ ℂ)
      let _ : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℂ) (π₁ x)) :=
        inferInstanceAs (FiniteDimensional ℝ ℂ)
      exact ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₁ x).toLinearMap.linearEquivOfInjective
        (h₁.mfderiv_inj hx) rfl).surjective
    obtain ⟨w, rfl⟩ := hsurj v
    have d1 := (h₁.contMDiffAt hx).mdifferentiableAt one_ne_zero
    have d2 := (quot_smooth h₁ h₂ hφ hx).mdifferentiableAt one_ne_zero
    have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ π₁) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (π₁ x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₁ x) :=
      mfderiv_comp x d2 d1
    rw [Matrix.one_mulVec, h₁.form x hx, ← h₂.form x hx]
    have key : ∀ (g : T₀ → S₀), g = φ ∘ π₁ → ∀ w : ℂ,
        α₂.realCovector (g x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x w) = α₂.realCovector (φ (π₁ x))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (π₁ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) π₁ x w)) := by
      rintro g rfl w; rw [e]; rfl
    exact (key π₂ (funext fun x => (hφ x).symm) w).symm

end Cover

/-! ## The quotient map -/

section Setting

open Moduli

variable {g m : ℕ} {κ : Fin m → ℕ}
  {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {X' : Type} [TopologicalSpace X'] [T2Space X'] [LocallyCompactSpace X']
  [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X']
  [ChartedSpace (PeriodSpace (abelianPeriodDim (upGenus g m) m)) X']
  [MulAction SL(2, ℝ) X'] [MulAction {r : ℝ // 0 < r} X'] {A' : X' → ℝ}
  [hS' : IsAbelianStratum (upGenus g m) (upOrder κ) A']
  {𝔐 : SurfaceModel g κ A} {𝔐' : SurfaceModel (upGenus g m) (upOrder κ) A'}
  {x' : unitAreaLocus A'} {x : unitAreaLocus A}

/-- the point of the stratum below a surface is determined -/
theorem Covers.proj_eq {y' : unitAreaLocus A'} {y z : unitAreaLocus A} (h : Covers 𝔐 𝔐' y' y)
    (h' : Covers 𝔐 𝔐' y' z) : 𝔐.proj y = 𝔐.proj z := by
  have : Nonempty (Fin m) := ⟨⟨0, hS.admissible.2.1⟩⟩
  obtain ⟨π, τ, hc⟩ := h
  obtain ⟨π', τ', hc'⟩ := h'
  exact 𝔐.proj_eq_proj_iff.2 (hc.equiv hc')

/-- `SL(2, ℝ)` carries covers to covers -/
theorem Covers.smul {y' : unitAreaLocus A'} {y : unitAreaLocus A} (h : Covers 𝔐 𝔐' y' y)
    (B : SL(2, ℝ)) : Covers 𝔐 𝔐' (B • y') (B • y) := by
  obtain ⟨π, τ, hc⟩ := h
  obtain ⟨f, hf⟩ := 𝔐'.spec.2.2.1 B (y' : X')
  obtain ⟨k, hk⟩ := 𝔐.spec.2.2.1 B (y : X)
  exact ⟨_, _, hc.map (by rw [B.2]; exact isUnit_one) hf hk⟩

/-- **Equivariance and `q(X̃) = X` are automatic** (tex 5125–5127, 5157–5158) -/
theorem isQuotMap_of (h0 : Covers 𝔐 𝔐' x' x) {q : OrbCl x' → 𝔐.Stratum}
    (hq : ∀ y' : OrbCl x', ∃ y : unitAreaLocus A, Covers 𝔐 𝔐' y'.1 y ∧ q y' = 𝔐.proj y)
    (hc : Continuous q) : IsQuotMap 𝔐 𝔐' x' x q where
  quot := hq
  continuous := hc
  equivariant B y' := by
    obtain ⟨y, hy, hqy⟩ := hq y'
    obtain ⟨z, hz, hqz⟩ := hq (B • y')
    rw [hqz, hqy, ← 𝔐.proj_smul]
    exact hz.proj_eq (hy.smul B)
  base := by
    obtain ⟨y, hy, hqy⟩ := hq (base x')
    rw [hqy]
    exact hy.proj_eq h0

/-- **Data for Lemma 13.1**: every surface of the orbit closure of `X̃` is a cyclic triple cover of
a surface of the stratum `H₁(κ)` ("Persistence", "The quotient"), and a map that names the surface
below is continuous -/
theorem lemma131_iff (h0 : Covers 𝔐 𝔐' x' x) : Lemma131 𝔐 𝔐' x' x ↔
    (∀ y' : OrbCl x', ∃ y : unitAreaLocus A, Covers 𝔐 𝔐' y'.1 y) ∧
      ∀ q : OrbCl x' → 𝔐.Stratum,
        (∀ y' : OrbCl x', ∃ y : unitAreaLocus A, Covers 𝔐 𝔐' y'.1 y ∧ q y' = 𝔐.proj y) →
          Continuous q := by
  constructor
  · rintro ⟨-, q, hq⟩
    refine ⟨fun y' => (hq.quot y').imp fun _ h => h.1, fun q' hq' => ?_⟩
    have : q' = q := funext fun y' => by
      obtain ⟨y, hy, e⟩ := hq' y'
      obtain ⟨z, hz, e'⟩ := hq.quot y'
      rw [e, e', hy.proj_eq hz]
    rw [this]
    exact hq.continuous
  · rintro ⟨h1, h2⟩
    choose f hf using h1
    exact lemma131_of_quotMap 𝔐 𝔐' ⟨fun y' => 𝔐.proj (f y'), isQuotMap_of h0
      (fun y' => ⟨f y', hf y', rfl⟩) (h2 _ fun y' => ⟨f y', hf y', rfl⟩)⟩

/-- the surfaces of the orbit of `X̃` itself are triple covers (tex 5147–5150: "a closed invariant
set containing `X̃`"; the closedness, "Persistence", is `covers_of_tendsto` in
`Sec13_MarkedPoints/ClosedRelation.lean`) -/
theorem covers_orbit (h0 : Covers 𝔐 𝔐' x' x) {y' : unitAreaLocus A'}
    (hy : y' ∈ MulAction.orbit SL(2, ℝ) x') : ∃ y, Covers 𝔐 𝔐' y' y := by
  obtain ⟨B, rfl⟩ := hy
  exact ⟨B • x, h0.smul B⟩

end Setting

end Sec13
end RationalBilliards
