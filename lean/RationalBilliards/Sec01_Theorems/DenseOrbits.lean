/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.CylinderCounting
import RationalBilliards.Strata.C27_MasurVeech

/-!
# Dense orbits in a stratum

For a stratum of surfaces of genus at least two whose marked points are zeros, on a level cover:

* `eq_univ_of_interior`: an affine invariant submanifold with an interior point is everything;
* **`exists_family`**: the points whose orbit is not dense lie in countably many affine invariant
  submanifolds different from the whole space ([EMM15, Theorem 2.1, Proposition 2.16]);
* **`exists_dense`**: there is a dense orbit.

No `sorry`; the cited theorems are the axioms of `Axioms/External.lean` for [EMM15].
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Generic

open Moduli Sat19

section L

variable {d : ℕ}

lemma compl_top {V : Submodule ℝ (Fin d → ℝ)} (h : complexifiedSubspace V = ⊤) : V = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have : ((v, 0) : PeriodSpace d) ∈ complexifiedSubspace V := by rw [h]; trivial
  simpa using this.1

/-- an open set in finitely many complexified subspaces: one of them is everything -/
lemma top_of_open {k : ℕ} {V : Fin k → Submodule ℝ (Fin d → ℝ)} {O : Set (PeriodSpace d)}
    (hO : IsOpen O) (hne : O.Nonempty)
    (h : O ⊆ ⋃ j, (complexifiedSubspace (V j) : Set (PeriodSpace d))) : ∃ j, V j = ⊤ := by
  by_contra hcon
  push Not at hcon
  have h1 : (volume : Measure (PeriodSpace d)) O = 0 :=
    measure_mono_null h (measure_iUnion_null fun j =>
      Measure.addHaar_submodule _ _ fun h => hcon j (compl_top h))
  exact (hO.measure_pos volume hne).ne' h1

end L

section C

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : RationalBilliards.IsAbelianStratum g κ A]

include hS in
lemma cone_open {O : Set (unitAreaLocus A)} (hO : IsOpen O) :
    IsOpen (radialConeMap A '' (univ ×ˢ O)) := by
  have := hS.periodManifold.isQuadraticConeScaling
  exact (radialConeHomeomorph A).isOpenMap _ (isOpen_univ.prod hO)

include hS in
/-- a point `r y` of the cone over `O`, with `y` of area one -/
lemma smul_mem_cone (r : {r : ℝ // 0 < r}) (y : unitAreaLocus A) (O : Set (unitAreaLocus A)) :
    r • (y : X) ∈ radialConeMap A '' (univ ×ˢ O) ↔ y ∈ O := by
  have := hS.periodManifold.isQuadraticConeScaling
  constructor
  · rintro ⟨⟨s, z⟩, ⟨-, hz⟩, h⟩
    have h3 : radialConeHomeomorph A (s, z) = radialConeHomeomorph A (r, y) := h
    rw [← (Prod.mk.inj ((radialConeHomeomorph A).injective h3)).2]; exact hz
  · exact fun h => ⟨(r, y), ⟨trivial, h⟩, rfl⟩

include hS in
lemma mem_cone (y : unitAreaLocus A) (O : Set (unitAreaLocus A)) :
    (y : X) ∈ radialConeMap A '' (univ ×ˢ O) ↔ y ∈ O := by
  have h := smul_mem_cone (g := g) (κ := κ) 1 y O
  rwa [one_smul] at h

include hS in
/-- an affine invariant submanifold in which one of the local subspaces is everything is the whole
space -/
theorem eq_univ_of_dim {M : Set (unitAreaLocus A)} {n : ℕ}
    (hcl : IsClosed M) (hne : M.Nonempty) (hn : n = abelianPeriodDim g m)
    (hloc : ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ M),
      ∃ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, x ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) (U : Set X),
          0 < k ∧ (∀ j, Module.finrank ℝ (V j) = n) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) = e '' U ∩ ⋃ j : Fin k,
            (complexifiedSubspace (V j) : Set (PeriodSpace (abelianPeriodDim g m)))) :
    M = univ := by
  have hop : IsOpen M := isOpen_iff_mem_nhds.2 fun y hy => by
    obtain ⟨e, -, hpe, k, V, U, hk, hV, hU, hpU, hUe, heq⟩ :=
      hloc (y : X) ((mem_cone (g := g) (κ := κ) y M).2 hy)
    have hV' : V ⟨0, hk⟩ = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [hV, hn, Module.finrank_fin_fun])
    filter_upwards [(hU.preimage continuous_subtypeVal).mem_nhds hpU] with z hz
    have h1 : e (z : X) ∈ e '' U ∩ ⋃ j, (complexifiedSubspace (V j) : Set (PeriodSpace _)) :=
      ⟨⟨_, hz, rfl⟩, mem_iUnion.2 ⟨⟨0, hk⟩, by rw [hV']; simp⟩⟩
    rw [← heq] at h1
    obtain ⟨w, ⟨hw, hwM⟩, hwe⟩ := h1
    have h2 : w = (z : X) := e.injOn (hUe hw) (hUe hz) hwe
    rw [h2] at hwM
    exact (mem_cone (g := g) (κ := κ) z M).1 hwM
  have := hS.connected_unitArea
  exact IsClopen.eq_univ ⟨hcl, hop⟩ hne

include hS in
/-- **the local subspaces of an affine invariant submanifold that is not the whole space are proper
subspaces** -/
theorem exists_proper {M : Set (unitAreaLocus A)}
    (hM : IsAffineInvariantSubmanifold (abelianPeriodDim g m) A M) (h : M ≠ univ) :
    ∀ x ∈ radialConeMap A '' (Set.univ ×ˢ M),
      ∃ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, x ∈ e.source ∧
        ∃ (k : ℕ) (V : Fin k → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)) (U : Set X),
          (∀ j, V j ≠ ⊤) ∧ IsOpen U ∧ x ∈ U ∧ U ⊆ e.source ∧
          e '' (U ∩ radialConeMap A '' (Set.univ ×ˢ M)) = e '' U ∩ ⋃ j : Fin k,
            (complexifiedSubspace (V j) : Set (PeriodSpace (abelianPeriodDim g m))) := by
  obtain ⟨hne, hcl, -, n, -, -, hloc⟩ := hM
  intro x hx
  obtain ⟨e, he, hxe, k, V, U, -, hV, hU, hxU, hUe, heq⟩ := hloc x hx
  refine ⟨e, he, hxe, k, V, U, fun j hj => h ?_, hU, hxU, hUe, heq⟩
  refine eq_univ_of_dim (κ := κ) hcl hne ?_ hloc
  rw [← hV j, hj, finrank_top, Module.finrank_fin_fun]

include hS in
/-- **an affine invariant submanifold with an interior point is everything** -/
theorem eq_univ_of_interior {M : Set (unitAreaLocus A)}
    (hM : IsAffineInvariantSubmanifold (abelianPeriodDim g m) A M) (h : (interior M).Nonempty) :
    M = univ := by
  by_contra hne
  obtain ⟨p, hp⟩ := h
  obtain ⟨e, -, hpe, k, V, U, hV, hU, hpU, hUe, heq⟩ := exists_proper (κ := κ) hM hne (p : X)
    ((mem_cone (g := g) (κ := κ) p M).2 (interior_subset hp))
  have hO := (cone_open (g := g) (κ := κ) (A := A) (isOpen_interior (s := M))).inter hU
  have h1 : IsOpen (e '' (radialConeMap A '' (univ ×ˢ interior M) ∩ U)) :=
    e.isOpen_image_of_subset_source hO fun z hz => hUe hz.2
  obtain ⟨j, hj⟩ := top_of_open (V := V) h1
    ⟨_, _, ⟨(mem_cone (g := g) (κ := κ) p _).2 hp, hpU⟩, rfl⟩ (by
      rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
      have h2 : e z ∈ e '' (U ∩ radialConeMap A '' (univ ×ˢ M)) :=
        ⟨z, ⟨hzU, image_mono (prod_mono_right interior_subset) hz⟩, rfl⟩
      rw [heq] at h2
      exact h2.2)
  exact hV j hj

variable (𝔐 : SurfaceModel g κ A)

/-- the saturation of a set in terms of the deck group -/
lemma saturate_eq (G : Sat15.CoverGeom₀ 𝔐) (K : Set (unitAreaLocus A)) :
    𝔐.saturate K = ⋃ γ : G.Γ, (fun x => γ • x) ⁻¹' K := by
  ext y
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨γ, hγ⟩ := (G.equiv_iff y x).1 h.symm
    exact mem_iUnion.2 ⟨γ, by rw [mem_preimage, hγ]; exact hx⟩
  · intro h
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 h
    exact ⟨_, hγ, ((G.equiv_iff y _).2 ⟨γ, rfl⟩).symm⟩

lemma isClosed_saturate (G : Sat15.CoverGeom₀ 𝔐) {K : Set (unitAreaLocus A)} (hK : IsClosed K) :
    IsClosed (𝔐.saturate K) := by
  rw [saturate_eq 𝔐 G]
  exact isClosed_iUnion_of_finite fun γ => hK.preimage (G.continuous_deck γ)

/-- a deck transformation carries orbit closures to orbit closures -/
lemma smul_mem_closure (G : Sat15.CoverGeom₀ 𝔐) (γ : G.Γ) {x y : unitAreaLocus A}
    (h : x ∈ closure (MulAction.orbit SL(2, ℝ) y)) :
    γ • x ∈ closure (MulAction.orbit SL(2, ℝ) (γ • y)) := by
  refine map_mem_closure (G.continuous_deck γ) h ?_
  rintro _ ⟨h, rfl⟩
  exact ⟨h, (G.smul_comm γ h y).symm⟩

/-- **the orbit closures of the stratum with labelled zeros are countably many**: from [EMM15,
Proposition 2.16] for the stratum whose zeros have no names, as each locus there consists of
finitely many loci with labelled zeros -/
theorem countable_saturate (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : Sat15.CoverGeom₀ 𝔐) :
    {N | ∃ z : unitAreaLocus A, N = 𝔐.saturate (closure (MulAction.orbit SL(2, ℝ) z))}.Countable :=
    by
  have G' := G.toCoverGeom
  have : Countable {N | 𝔐.IsStratumLocus N} :=
    (EMM15.countable_affine_submanifolds hg hκ 𝔐).to_subtype
  choose y hy using fun N : {N | 𝔐.IsStratumLocus N} => N.2.exists_orbit
  choose S w hS hw using fun N => Sat20U.uLocus_eq_iUnion G' (y N)
  refine (countable_range fun i : {N | 𝔐.IsStratumLocus N} × Equiv.Perm (Fin m) =>
    𝔐.saturate (closure (MulAction.orbit SL(2, ℝ) (w i.1 i.2)))).mono ?_
  rintro _ ⟨z, rfl⟩
  let N : {N | 𝔐.IsStratumLocus N} := ⟨Sat20U.uLocus 𝔐 z, Sat20U.isClosed_uLocus G' z, z, rfl⟩
  have h1 : z ∈ N.1 := Sat20U.mem_uLocus z
  rw [hy N, hw N] at h1
  obtain ⟨σ, hσ, h1⟩ := mem_iUnion₂.1 h1
  have h2 : w N σ ∈ N.1 := by
    rw [hy N, hw N]
    exact mem_iUnion₂.2 ⟨σ, hσ, 𝔐.subset_saturate _ (subset_closure (MulAction.mem_orbit_self _))⟩
  rw [saturate_eq 𝔐 G] at h1
  obtain ⟨γ, h⟩ := mem_iUnion.1 h1
  -- the closure of the orbit of `γ • z` is that of `w N σ`
  have h3 : w N σ ∈ Sat20U.uLocus 𝔐 (γ • z) := by
    obtain ⟨x, hx, k⟩ := h2
    exact ⟨γ • x, smul_mem_closure 𝔐 G γ hx,
      (Sat20U.UEquiv.of_equiv ((G.equiv_iff _ _).2 ⟨γ⁻¹, inv_smul_smul γ x⟩)).trans k⟩
  have h4 := Sat20U.closure_eq_of_mem_uLocus G' h h3
  refine ⟨(N, σ), ?_⟩
  change 𝔐.saturate (closure (MulAction.orbit SL(2, ℝ) (w N σ))) = _
  rw [← h4]
  ext u
  constructor
  · rintro ⟨x, hx, k⟩
    have h5 := smul_mem_closure 𝔐 G γ⁻¹ hx
    rw [inv_smul_smul] at h5
    exact ⟨_, h5, ((G.equiv_iff _ _).2 ⟨γ, smul_inv_smul γ x⟩).trans k⟩
  · rintro ⟨x, hx, k⟩
    exact ⟨_, smul_mem_closure 𝔐 G γ hx, ((G.equiv_iff _ _).2 ⟨γ⁻¹, inv_smul_smul γ x⟩).trans k⟩

/-- **the points whose orbit is not dense lie in countably many affine invariant submanifolds
different from the whole space** -/
theorem exists_family (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : Sat15.CoverGeom₀ 𝔐) :
    ∃ 𝒞 : Set (Set (unitAreaLocus A)), 𝒞.Countable ∧
      (∀ M ∈ 𝒞, IsAffineInvariantSubmanifold (abelianPeriodDim g m) A M ∧ M ≠ univ) ∧
      ∀ x, closure (MulAction.orbit SL(2, ℝ) x) ≠ univ → ∃ M ∈ 𝒞, x ∈ M := by
  have hcov : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom G.toCoverGeom
  have G' := G.toCoverGeom
  have : Countable {N | 𝔐.IsStratumLocus N} :=
    (EMM15.countable_affine_submanifolds hg hκ 𝔐).to_subtype
  choose y hy using fun N : {N | 𝔐.IsStratumLocus N} => N.2.exists_orbit
  -- the locus of `y N` consists of finitely many loci with labelled zeros
  choose S w hS hw using fun N => Sat20U.uLocus_eq_iUnion G' (y N)
  refine ⟨range (fun i : {N | 𝔐.IsStratumLocus N} × Equiv.Perm (Fin m) × G.Γ =>
    closure (MulAction.orbit SL(2, ℝ) (i.2.2 • w i.1 i.2.1))) \ {univ},
    (countable_range _).mono sdiff_subset, ?_, fun x hx => ?_⟩
  · rintro _ ⟨⟨i, rfl⟩, h⟩
    refine ⟨?_, h⟩
    obtain ⟨μ, hμ, -, hsupp⟩ := EMM15.orbit_closure_affine hg hκ 𝔐 (i.2.2 • w i.1 i.2.1)
    have h1 := hμ.isAffineInvariantSubmanifold_support
    rwa [hsupp] at h1
  · let N : {N | 𝔐.IsStratumLocus N} := ⟨Sat20U.uLocus 𝔐 x, Sat20U.isClosed_uLocus G' x, x, rfl⟩
    have h1 : x ∈ N.1 := Sat20U.mem_uLocus x
    rw [hy N, hw N] at h1
    obtain ⟨σ, hσ, h1⟩ := mem_iUnion₂.1 h1
    rw [saturate_eq 𝔐 G] at h1
    obtain ⟨γ, h⟩ := mem_iUnion.1 h1
    have h2 := smul_mem_closure 𝔐 G γ⁻¹ h
    rw [inv_smul_smul] at h2
    refine ⟨_, ⟨⟨(N, σ, γ⁻¹), rfl⟩, fun h3 => hx ?_⟩, h2⟩
    have h3 : closure (MulAction.orbit SL(2, ℝ) (γ⁻¹ • w N σ)) = univ := h3
    -- if the orbit of `d = γ⁻¹ • w N σ` is dense, so is the orbit of `x`, as `d` is in its locus
    refine (Sat20U.closure_eq_of_mem_uLocus G' h2 ?_).trans h3
    change γ⁻¹ • w N σ ∈ N.1
    rw [hy N, hw N]
    exact mem_iUnion₂.2 ⟨σ, hσ, w N σ, subset_closure (MulAction.mem_orbit_self _),
      (G.equiv_iff _ _).2 ⟨γ⁻¹, rfl⟩⟩

/-- **a dense orbit** -/
theorem exists_dense (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (G : Sat15.CoverGeom₀ 𝔐) :
    ∃ x : unitAreaLocus A, closure (MulAction.orbit SL(2, ℝ) x) = univ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨𝒞, hc, h1, h2⟩ := exists_family 𝔐 hg hκ G
  have hQ := hS.periodManifold.isQuadraticConeScaling
  have hUcl : IsClosed (unitAreaLocus A) := isClosed_eq hQ.continuous_area continuous_const
  have : LocallyCompactSpace (unitAreaLocus A) :=
    hUcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := hS.connected_unitArea
  have := hc.to_subtype
  obtain ⟨M, hM⟩ := nonempty_interior_of_iUnion_of_closed (f := fun M : 𝒞 => M.1)
    (fun M => (h1 _ M.2).1.2.1) (eq_univ_of_forall fun z => by
      obtain ⟨M, hM, hz⟩ := h2 z (hcon z)
      exact mem_iUnion.2 ⟨⟨M, hM⟩, hz⟩)
  exact (h1 _ M.2).2 (eq_univ_of_interior (κ := κ) (h1 _ M.2).1 hM)

end C

end Generic
end RationalBilliards
