/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.BackwardCriterionUnlabelled

/-!
# Functions on the stratum of the paper: the systole and the heights

Paper v14, tex 219–228, 461–469.  The stratum `UStr 𝔐` is defined in
`Strata/StratumWithoutNames.lean`; that the level cover is proper over it and that it is a Hausdorff
space is proved in `Sec13_MarkedPoints/SurfacesWithoutNames.lean`.  Here

* `usys`: the length of the shortest saddle connection, a function on `UStr 𝔐` (tex 468–469);
* `Loci 𝔐`: `∅` and the affine invariant manifolds of `UStr 𝔐`, which are the closures of the orbits
  ([EMM15, Theorem 2.1]); `Sat20U.uLocus_eq` describes them on the cover;
* `exists_heights`: every one of them has a regularized height, a function on `UStr 𝔐` with the
  properties of Lemma 2.1 (`IsRegularHeight`): "proper on the complement of `N`, infinite exactly on
  `N`, and contracted by circle averages" (tex 464–466), and bounded on the compact subsets of the
  complement of `N`.  It is the regularization of the function of [EMM15, Proposition 2.13].

No `sorry`, no axiom of its own.
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal MatrixGroups Manifold ContDiff Dynamics

namespace RationalBilliards

/-! ### Heights under maps -/

namespace Sat21

section Maps

variable {Y U : Type*} [TopologicalSpace Y] [TopologicalSpace U] [MulAction SL(2, ℝ) Y]
  [MulAction SL(2, ℝ) U] {q : Y → U}

omit [TopologicalSpace Y] [TopologicalSpace U] in
lemma circleAvg_comp (hqe : ∀ (h : SL(2, ℝ)) (y : Y), q (h • y) = h • q y) (F : U → ℝ≥0∞) (t : ℝ)
    (y : Y) : Moduli.circleAvg t (F ∘ q) y = Moduli.circleAvg t F (q y) := by
  simp only [Moduli.circleAvg, Function.comp_apply, hqe]

/-- a height pulls back along a proper equivariant map -/
theorem isRegularHeight_comp (hq : IsProperMap q)
    (hqe : ∀ (h : SL(2, ℝ)) (y : Y), q (h • y) = h • q y) {N : Set U} {F : U → ℝ≥0∞}
    (h : IsRegularHeight N F) : IsRegularHeight (q ⁻¹' N) (F ∘ q) where
  lsc := h.lsc.comp hq.continuous
  one_le y := h.one_le _
  rot θ y := by rw [Function.comp_apply, hqe, h.rot]; rfl
  eq_top_iff y := h.eq_top_iff _
  compact_sublevel ℓ hℓ := by
    obtain ⟨h1, h2⟩ := h.compact_sublevel ℓ hℓ
    exact ⟨hq.isCompact_preimage h1, h2.preimage q⟩
  contraction := by
    obtain ⟨b, hb, hc⟩ := h.contraction
    refine ⟨b, hb, fun c h0 h1 => ?_⟩
    obtain ⟨t₀, ht₀, k⟩ := hc c h0 h1
    exact ⟨t₀, ht₀, fun y hy t ht => by rw [circleAvg_comp hqe]; exact k _ hy t ht⟩
  distortion := by
    obtain ⟨σ, h1, h2, h3⟩ := h.distortion
    refine ⟨σ, h1, h2, h3.mono fun k hk y => ?_⟩
    simp only [Function.comp_apply, hqe]
    exact hk _

end Maps

/-! ### Saddle connections do not see the names of the zeros -/

section Surface

open Moduli

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

lemma saddleLengths_perm {σ : Equiv.Perm (Fin m)} {α β : TranslationStructure S₀ p₀ κ}
    (h : Sat20U.PIso σ α β) : saddleLengths α ⊆ saddleLengths β := by
  obtain ⟨f, h⟩ := h
  rintro _ ⟨γ, c, hγ, rfl⟩
  refine ⟨f ∘ γ, c, ⟨f.continuous.comp_continuousOn hγ.continuousOn, ?_, ?_,
    fun t ht => h.notMem (hγ.interior t ht), hγ.ne_zero,
    fun t ht => (h.mdifferentiableAt (hγ.interior t ht)).comp t (hγ.mdifferentiableAt t ht),
    fun t ht => ?_⟩, rfl⟩
  · obtain ⟨i, hi⟩ := hγ.left
    exact ⟨σ i, by rw [Function.comp_apply, ← hi, h.map_marked]⟩
  · obtain ⟨i, hi⟩ := hγ.right
    exact ⟨σ i, by rw [Function.comp_apply, ← hi, h.map_marked]⟩
  · have hv := hγ.velocity t ht
    have h1 := h.form (γ t) (hγ.interior t ht)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))
    rw [Matrix.one_mulVec] at h1
    have hβ : pathVelocity β (f ∘ γ) t = β.complexCovector (f (γ t))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t)
          (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))) := by
      simp only [pathVelocity]
      rw [mfderiv_comp t (h.mdifferentiableAt (hγ.interior t ht)) (hγ.mdifferentiableAt t ht)]
      rfl
    rw [← hv, hβ]
    exact Complex.ext (congrFun h1 0) (congrFun h1 1)

end Surface

/-! ### The stratum -/

open Moduli Sat20U

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  (𝔐 : SurfaceModel g κ A)

/-- (D) **`sys`**, "the length of the shortest saddle connection" (tex 468–469), on the stratum -/
noncomputable def usys : UStr 𝔐 → ℝ :=
  Quotient.lift (fun x : unitAreaLocus A => 𝔐.sys (x : X)) fun _ _ ⟨_, h⟩ =>
    congrArg sInf (subset_antisymm (saddleLengths_perm h) (saddleLengths_perm h.symm))

@[simp] lemma usys_uproj (x : unitAreaLocus A) : usys 𝔐 (uproj 𝔐 x) = 𝔐.sys (x : X) := rfl

/-- (D) **`∅` and the affine invariant manifolds of the stratum** (tex 462–467), which are the
closures of the `SL(2, ℝ)`-orbits ([EMM15, Theorem 2.1]) -/
def Loci : Set (Set (UStr 𝔐)) := {N | N = ∅ ∨ ∃ z, N = closure (MulAction.orbit SL(2, ℝ) z)}

variable {𝔐}

/-! ### The heights -/

/-- the affine invariant manifolds of the stratum, or `∅` -/
theorem loci_affine (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) {N : Set (UStr 𝔐)} (hN : N ∈ Loci 𝔐) :
    N = ∅ ∨ 𝔐.IsAffineSubmanifoldU N := by
  rcases hN with rfl | ⟨z, rfl⟩
  · exact .inl rfl
  · exact .inr (EMM15.orbit_closure_affineU hg hκ 𝔐 z)

/-- **the heights exist** (Lemma 2.1 with [EMM15, Proposition 2.13]; tex 463–466, 847–870): there is
a family that has a regularized height on the stratum for `∅` and for every affine invariant
manifold; each function is bounded on the compact subsets of the complement of its manifold.  They
are the regularizations (2.1) of the functions of [EMM15, Proposition 2.13] -/
theorem exists_heights (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : 𝔐.CoverGeom) :
    ∃ f : Set (UStr 𝔐) → UStr 𝔐 → ℝ≥0∞, ∀ N ∈ Loci 𝔐, IsRegularHeight N (f N) ∧
      ∀ K : Set (UStr 𝔐), IsCompact K → Disjoint K N →
        ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ z ∈ K, f N z ≤ C := by
  have := continuousSMul_uStr G
  have := (isOpenQuotientMap_uproj G).secondCountableTopology
  have h : ∀ N : Set (UStr 𝔐), ∃ F : UStr 𝔐 → ℝ≥0∞, N ∈ Loci 𝔐 → 𝔐.IsStratumHeight N F := by
    intro N
    by_cases hN : N ∈ Loci 𝔐
    · obtain ⟨F, hF⟩ := EMM15.Stratum.exists_height hg hκ 𝔐 N (loci_affine hg hκ hN)
      exact ⟨F, fun _ => hF⟩
    · exact ⟨0, fun h => (hN h).elim⟩
  choose f hf using h
  exact ⟨fun N => lscReg (f N), fun N hN => ⟨(hf N hN).regularize,
    lscReg_bounded (hf N hN).bounded_on_compact⟩⟩

end Sat21
end RationalBilliards
