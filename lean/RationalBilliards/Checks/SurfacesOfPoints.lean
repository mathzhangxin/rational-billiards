/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.SurfacesInStrata

/-!
# Check: marked translation surfaces, and the surface of a point of a stratum

Paper v14, tex 219–222, 253–260, 266–268.  No theorem of the project depends on this file.

* **`all_surfaces`**: every compact connected Riemann surface with a holomorphic form and a nonempty
  finite list of distinct points that contains the zeros is a surface of the project, and a
  `MarkedSurface` if it has area one;
* `Iso`: isomorphism of marked translation surfaces, an equivalence relation (`Iso.refl`,
  `Iso.symm`, `Iso.trans`);
* **`one_surface`**: "`P` is `X` as a point of the stratum" (`StratumPt.IsPt`) determines `X`: the
  surfaces of a point `P` are exactly the members of one isomorphism class;
* `exists_unique_surface`: every marked translation surface is the surface of a point, and any other
  surface of this point is isomorphic to it.

No `sorry`, no axiom.
-/

open Set Filter Topology MeasureTheory Function Dynamics
open scoped ENNReal MatrixGroups Real Manifold BoundedContinuousFunction ContDiff

namespace RationalBilliards
namespace Chk

open Sat19 Sec13 Sat13 Moduli

/-- (D) **isomorphism of marked translation surfaces**, with the same orders: a homeomorphism that
matches the marked points with their numbers, is a `C¹` diffeomorphism off them and carries one form
to the other -/
def Iso {m : ℕ} {κ : Fin m → ℕ}
  {T T' : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T]
  [TopologicalSpace T'] [T2Space T'] [CompactSpace T'] [ConnectedSpace T']
  [ChartedSpace ℂ T'] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T']
  {q : Fin m → T} {q' : Fin m → T'}
  (β : TranslationStructure T q κ) (β' : TranslationStructure T' q' κ) : Prop :=
  ∃ Φ : T ≃ₜ T', (∀ i, Φ (q i) = q' i) ∧
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ (range q)ᶜ ∧ ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm (range q')ᶜ ∧
    ∀ x, x ∉ range q → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
      β'.realCovector (Φ x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ x v) = β.realCovector x v

section
variable {m : ℕ} {κ : Fin m → ℕ}
  {T T' T'' : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T]
  [TopologicalSpace T'] [T2Space T'] [CompactSpace T'] [ConnectedSpace T']
  [ChartedSpace ℂ T'] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T']
  [TopologicalSpace T''] [T2Space T''] [CompactSpace T''] [ConnectedSpace T'']
  [ChartedSpace ℂ T''] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T'']
  {q : Fin m → T} {q' : Fin m → T'} {q'' : Fin m → T''}
  {β : TranslationStructure T q κ} {β' : TranslationStructure T' q' κ}
  {β'' : TranslationStructure T'' q'' κ}

theorem Iso.trans (h : Iso β β') (h' : Iso β' β'') : Iso β β'' := by
  obtain ⟨f, a1, a2, a3, a4⟩ := h
  obtain ⟨g, b1, b2, b3, b4⟩ := h'
  have hn : ∀ x, x ∉ range q → f x ∉ range q' := fun x hx ⟨i, hi⟩ =>
    hx ⟨i, f.injective ((a1 i).trans hi)⟩
  have hn' : ∀ x, x ∉ range q'' → g.symm x ∉ range q' := fun x hx ⟨i, hi⟩ =>
    hx ⟨i, by rw [← b1, hi, g.apply_symm_apply]⟩
  refine ⟨f.trans g, fun i => by rw [Homeomorph.trans_apply, a1, b1],
    b2.comp a2 fun x hx => hn x hx, a3.comp b3 fun x hx => hn' x hx, fun x hx v => ?_⟩
  have d1 := (a2.contMDiffAt ((isOpen_unmarked q).mem_nhds hx)).mdifferentiableAt one_ne_zero
  have d2 := (b2.contMDiffAt
    ((isOpen_unmarked q').mem_nhds (hn x hx))).mdifferentiableAt one_ne_zero
  have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.trans g) x =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) := mfderiv_comp x d2 d1
  rw [e, ← a4 x hx v]
  exact b4 (f x) (hn x hx) _

theorem Iso.refl : Iso β β := by
  refine ⟨Homeomorph.refl T, fun i => rfl, contMDiffOn_id, contMDiffOn_id, fun x _ v => ?_⟩
  have h := mfderiv_id (I := 𝓘(ℝ, ℂ)) (x := x)
  exact congrArg (β.realCovector x) (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h)

theorem Iso.symm (h : Iso β β') : Iso β' β := by
  obtain ⟨f, a1, a2, a3, a4⟩ := h
  have hn' : ∀ x, x ∉ range q' → f.symm x ∉ range q := fun x hx ⟨i, hi⟩ =>
    hx ⟨i, by rw [← a1, hi, f.apply_symm_apply]⟩
  refine ⟨f.symm, fun i => by rw [f.symm_apply_eq, a1], a3, a2, fun x hx v => ?_⟩
  have hy := hn' x hx
  have d1 := (a2.contMDiffAt ((isOpen_unmarked q).mem_nhds hy)).mdifferentiableAt one_ne_zero
  have d2 := (a3.contMDiffAt ((isOpen_unmarked q').mem_nhds hx)).mdifferentiableAt one_ne_zero
  have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm x)).comp
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : T' → T') x := by
    rw [← mfderiv_comp x d1 d2]; congr 1; exact funext f.apply_symm_apply
  have e1 := a4 _ hy (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x v)
  have e3 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm x)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x v) : ℂ) = v := by
    have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e
    rw [mfderiv_id] at this; exact this
  have e2 : ∀ y, y = x → ∀ w w' : ℂ, w = w' → β'.realCovector y w = β'.realCovector x w' := by
    rintro y rfl w _ rfl; rfl
  exact e1.symm.trans (e2 _ (f.apply_symm_apply x) _ _ e3)
end

/-- **the surfaces of a point are one isomorphism class**: if `β` is the surface of the point `P`,
then `β'` is so exactly when it is isomorphic to `β` -/
theorem one_surface {g m : ℕ} {κ : Fin m → ℕ} (P : StratumPt g κ)
  {T T' : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
  [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T]
  [TopologicalSpace T'] [T2Space T'] [CompactSpace T'] [ConnectedSpace T']
  [ChartedSpace ℂ T'] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T']
  {q : Fin m → T} {q' : Fin m → T'}
  {β : TranslationStructure T q κ} {β' : TranslationStructure T' q' κ}
  (h : Realizes P.𝔐 (P.x : P.X) β) : Realizes P.𝔐 (P.x : P.X) β' ↔ Iso β β' :=
  ⟨fun h' => Iso.trans (Iso.symm h) h', fun h' => Iso.trans (β := P.𝔐.α (P.x : P.X)) h h'⟩

/-- **every marked translation surface of area one is the surface of a point, and is determined by
it up to isomorphism** (tex 219–222) -/
theorem exists_unique_surface (Z : MarkedSurface) : ∃ (g : ℕ) (P : StratumPt g Z.κ), P.IsPt Z ∧
    ∀ (T : Type) [TopologicalSpace T] [T2Space T] [CompactSpace T] [ConnectedSpace T]
      [ChartedSpace ℂ T] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T] (q : Fin Z.m → T)
      (β : TranslationStructure T q Z.κ), Realizes P.𝔐 (P.x : P.X) β ↔ Iso Z.β β := by
  obtain ⟨g, P, hP⟩ := strataFacts Z
  exact ⟨g, P, hP, fun T _ _ _ _ _ _ q β => one_surface P hP⟩

/-- **every surface of the paper is a `MarkedSurface`** (tex 253–260).  Let `T` be a compact
connected Riemann surface, `η` a holomorphic form that is not zero, `q` a nonempty list of distinct
points and `κ` such that the divisor of `η` is `∑ κ i • q i` (so all zeros are in the list, with
their orders; the points with `κ i = 0` are regular).  Then `(T, η, q, κ)` is a
`TranslationStructure`, and if its area is one it is a `MarkedSurface`.  The smooth structure that
`MarkedSurface` contains is that of the Riemann surface, so it is no restriction. -/
theorem all_surfaces {T : Type} [TopologicalSpace T] [T2Space T] [CompactSpace T]
    [ConnectedSpace T]
    [c : ChartedSpace ℂ T] [IsManifold 𝓘(ℂ) ω T] [h1 : IsManifold 𝓘(ℂ) 1 T]
    (η : TauCeti.RiemannSurface.OneForm T) (hη : ∀ x, η.HolomorphicAt x) (h0 : ∃ x, η x ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {q : Fin m → T} (hq : Injective q) (κ : Fin m → ℕ)
    (hd : η.divisor =
      ∑ i : Fin m, (κ i : ℤ) • TauCeti.AlgebraicGeometry.WeilDivisor.ofPoint (q i)) :
    ∃ (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T) (β : TranslationStructure T q κ),
      β.complexCharts = c ∧ HEq β.ω η ∧
      (flatArea β = 1 → ∃ Z : MarkedSurface, Z.T₀ = T ∧ Z.m = m ∧ HEq Z.κ κ ∧ HEq Z.β β) := by
  have hs : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T := by
    have h2 : IsManifold 𝓘(ℂ) ∞ T := IsManifold.of_le (n := ω) le_top
    exact IsManifold.restrictScalars_of_ne_zero ∞ (by simp) h2
  refine ⟨hs, ⟨c, h1, contMDiff_id, contMDiff_id, η, hη, h0, hd⟩, rfl, HEq.rfl, fun hA => ?_⟩
  exact ⟨⟨T, m, κ, q, _, hq, hm, hA⟩, rfl, rfl, HEq.rfl, HEq.rfl⟩

end Chk
end RationalBilliards
