/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Main
import RationalBilliards.Statements.Sec05_LastQuotient_Growth
import RationalBilliards.Statements.Sec02_AffineMeasure_Initial
import RationalBilliards.Statements.Sec11_Lemmas112_114

/-!
# Check: there is a setting with a balanced space `B` of positive dimension

The statements of Sections 4 to 12 that ask for `n ≥ 1` (`2 n = dim B`), such as Corollary 5.9,
Proposition 6.1 (`2 ≤ k ≤ 2 n`), Lemmas 10.1 and 11.5, are not empty: some orbit closure has
`dim 𝒱_a ≥ 4`.

* `exists_dense`: every stratum of genus `g ≥ 2` without regular marked points has a surface whose
  `SL(2, ℝ)` orbit is dense, by the two cited theorems of [EMM15];
* `exists_setting`: for its orbit closure `dim B ≥ 2 g - 2`;
* **`exists_setting_genus_two`**: a `Setting` in `H(2)` with `dim B ≥ 2`, `n ≥ 1`.

No theorem of the project depends on this file.
-/

open MeasureTheory Set Filter Topology Dynamics Function Matrix
open scoped ENNReal NNReal MatrixGroups Real Manifold

namespace RationalBilliards
namespace BalancedCheck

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
lemma mem_cone (y : unitAreaLocus A) (O : Set (unitAreaLocus A)) :
    (y : X) ∈ radialConeMap A '' (univ ×ˢ O) ↔ y ∈ O := by
  have := hS.periodManifold.isQuadraticConeScaling
  constructor
  · rintro ⟨⟨r, z⟩, ⟨-, hz⟩, h⟩
    have h3 : radialConeHomeomorph A (r, z) = radialConeHomeomorph A (1, y) := by
      refine h.trans ?_
      change (y : X) = (1 : {r : ℝ // 0 < r}) • (y : X)
      rw [one_smul]
    rw [← (Prod.mk.inj ((radialConeHomeomorph A).injective h3)).2]; exact hz
  · exact fun h => ⟨(1, y), ⟨trivial, h⟩, one_smul _ (y : X)⟩

/-- an affine invariant submanifold with an interior point is everything -/
theorem eq_univ_of_interior (_𝔐 : SurfaceModel g κ A) {M : Set (unitAreaLocus A)}
    (hM : IsAffineInvariantSubmanifold (abelianPeriodDim g m) A M) (h : (interior M).Nonempty) :
    M = univ := by
  obtain ⟨hne, hcl, -, n, -, -, hloc⟩ := hM
  obtain ⟨p, hp⟩ := h
  have hn : n = abelianPeriodDim g m := by
    obtain ⟨e, -, hpe, k, V, U, -, hV, hU, hpU, hUe, heq⟩ :=
      hloc (p : X) ((mem_cone (g := g) (κ := κ) p M).2 (interior_subset hp))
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
    rw [← hV j, hj, finrank_top, Module.finrank_fin_fun]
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

/-- **a dense orbit** -/
theorem exists_dense (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (𝔐 : SurfaceModel g κ A)
    (G : Sat19Com.CoverGeom₁ 𝔐) :
    ∃ x : unitAreaLocus A, closure (MulAction.orbit SL(2, ℝ) x) = univ := by
  have G' := G.toCoverGeom₀.toCoverGeom
  have hcov : 𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom G'
  have hsat : ∀ K : Set (unitAreaLocus A), 𝔐.saturate K = ⋃ γ : G.Γ, (fun x => γ • x) ⁻¹' K :=
    fun K => by
      ext y
      constructor
      · rintro ⟨x, hx, h⟩
        obtain ⟨γ, hγ⟩ := (G.equiv_iff y x).1 h.symm
        exact mem_iUnion.2 ⟨γ, by rw [mem_preimage, hγ]; exact hx⟩
      · intro h
        obtain ⟨γ, hγ⟩ := mem_iUnion.1 h
        exact ⟨_, hγ, ((G.equiv_iff y _).2 ⟨γ, rfl⟩).symm⟩
  have hQ := hS.periodManifold.isQuadraticConeScaling
  have hUcl : IsClosed (unitAreaLocus A) := isClosed_eq hQ.continuous_area continuous_const
  have : LocallyCompactSpace (unitAreaLocus A) :=
    hUcl.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have := hS.connected_unitArea
  have : Countable {N | 𝔐.IsStratumLocus N} :=
    (EMM15.countable_affine_submanifolds hg hκ 𝔐).to_subtype
  choose y hy using fun N : {N | 𝔐.IsStratumLocus N} => N.2.exists_orbit
  choose S w hS hw using fun N => Sat20U.uLocus_eq_iUnion G' (y N)
  obtain ⟨⟨N, σ, γ⟩, p, hp⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun i : {N | 𝔐.IsStratumLocus N} × Equiv.Perm (Fin m) × G.Γ =>
      (fun x : unitAreaLocus A => i.2.2 • x) ⁻¹'
        closure (MulAction.orbit SL(2, ℝ) (w i.1 i.2.1)))
    (fun i => isClosed_closure.preimage (G.continuous_deck i.2.2))
    (eq_univ_of_forall fun z => by
      let N : {N | 𝔐.IsStratumLocus N} := ⟨Sat20U.uLocus 𝔐 z, Sat20U.isClosed_uLocus G' z, z, rfl⟩
      have h1 : z ∈ N.1 := Sat20U.mem_uLocus z
      rw [hy N, hw N] at h1
      obtain ⟨σ, -, h1⟩ := mem_iUnion₂.1 h1
      rw [hsat] at h1
      obtain ⟨γ, h⟩ := mem_iUnion.1 h1
      exact mem_iUnion.2 ⟨(N, σ, γ), h⟩)
  refine ⟨w N σ, ?_⟩
  obtain ⟨μ, hμ, -, hsupp⟩ := EMM15.orbit_closure_affine hg hκ 𝔐 (w N σ)
  have h1 := hμ.isAffineInvariantSubmanifold_support
  rw [hsupp] at h1
  refine eq_univ_of_interior 𝔐 h1 ⟨γ • p, ?_⟩
  refine mem_interior.2 ⟨(fun x : unitAreaLocus A => γ⁻¹ • x) ⁻¹' interior _, fun z hz => ?_,
    isOpen_interior.preimage (G.continuous_deck γ⁻¹), by
      rw [mem_preimage, inv_smul_smul]; exact hp⟩
  have h2 := interior_subset (show γ⁻¹ • z ∈ interior _ from hz)
  rwa [mem_preimage, smul_inv_smul] at h2

/-- the relative directions, the kernel of `H¹(S, Σ) → H¹(S)`, have dimension at most
`dim H¹(S, Σ) - 2 g` -/
theorem finrank_relDirections (𝔐 : SurfaceModel g κ A) (hd : 2 * g ≤ abelianPeriodDim g m)
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) {x₀ : X} (hx : x₀ ∈ e.source) :
    Module.finrank ℝ (KZ.relDirections A e x₀) + 2 * g ≤ abelianPeriodDim g m := by
  obtain ⟨-, -, -, -, h5, -⟩ := 𝔐.spec
  obtain ⟨U, _, _, P, hU, hxU, -, -, -, -, h⟩ := h5 e he x₀ hx
  set M := (P.map (Int.castRingHom ℝ)).val with hMdef
  have hk1 : ∀ k : Fin g, k.val < abelianPeriodDim g m := fun k => by omega
  have hk2 : ∀ k : Fin g, g + k.val < abelianPeriodDim g m := fun k => by omega
  let β : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ (fun x y => ∑ k : Fin g,
      ((M *ᵥ x) ⟨k.val, hk1 k⟩ * (M *ᵥ y) ⟨g + k.val, hk2 k⟩ -
      (M *ᵥ y) ⟨k.val, hk1 k⟩ * (M *ᵥ x) ⟨g + k.val, hk2 k⟩))
      (fun x x' y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp only [mulVec_add, Pi.add_apply]; ring)
      (fun c x y => by
        rw [smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring)
      (fun x y y' => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by simp only [mulVec_add, Pi.add_apply]; ring)
      (fun c x y => by
        rw [smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul]; ring)
  have hβ : ∀ᶠ y in 𝓝 x₀, A y = β (e y).1 (e y).2 := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    have h1 := (h ⟨y, hy⟩).2
    simp only at h1
    rw [h1, riemannBilinearArea_def]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [periodSpaceToComplex_apply]
    simp
    ring
  have hinv : M * (P⁻¹.map (Int.castRingHom ℝ)).val = 1 := by
    rw [hMdef, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; rfl
  have hinv' : (P⁻¹.map (Int.castRingHom ℝ)).val * M = 1 := by
    rw [hMdef, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one]; rfl
  have key : ∀ v ∈ KZ.relDirections A e x₀, ∀ i, i.val < 2 * g → (M *ᵥ v) i = 0 := by
    intro v hv
    have h1 := LinearMap.mem_ker.1 (Sat18Com.relDirections_le hx hβ hv)
    have h2 : ∀ w : Fin (abelianPeriodDim g m) → ℝ, ∑ k : Fin g,
        ((M *ᵥ v) ⟨k.val, hk1 k⟩ * w ⟨g + k.val, hk2 k⟩ -
          w ⟨k.val, hk1 k⟩ * (M *ᵥ v) ⟨g + k.val, hk2 k⟩) = 0 := fun w => by
      have h3 : β v ((P⁻¹.map (Int.castRingHom ℝ)).val *ᵥ w) = 0 := by rw [h1]; rfl
      have h4 : M *ᵥ ((P⁻¹.map (Int.castRingHom ℝ)).val *ᵥ w) = w := by
        rw [mulVec_mulVec, hinv, one_mulVec]
      change ∑ k : Fin g, _ = 0 at h3
      simpa only [h4] using h3
    intro i hi'
    by_cases hi : i.val < g
    · have h7 := h2 (Pi.single ⟨g + i.val, hk2 ⟨i.val, hi⟩⟩ 1)
      rw [Finset.sum_eq_single ⟨i.val, hi⟩ (fun k _ hk => by
        have a1 : (⟨g + k.val, hk2 k⟩ : Fin (abelianPeriodDim g m)) ≠
          ⟨g + i.val, hk2 ⟨i.val, hi⟩⟩ := fun h => hk (Fin.ext (by
            have := congrArg Fin.val h; simp at this; exact this))
        have a2 : (⟨k.val, hk1 k⟩ : Fin (abelianPeriodDim g m)) ≠
          ⟨g + i.val, hk2 ⟨i.val, hi⟩⟩ := fun h => by
            have := congrArg Fin.val h; simp at this; omega
        rw [Pi.single_eq_of_ne a1, Pi.single_eq_of_ne a2]; ring) (by simp)] at h7
      have a2 : (⟨i.val, hk1 ⟨i.val, hi⟩⟩ : Fin (abelianPeriodDim g m)) ≠
          ⟨g + i.val, hk2 ⟨i.val, hi⟩⟩ := fun h => by
            have := congrArg Fin.val h; simp at this; omega
      dsimp only at h7
      rw [Pi.single_eq_same, Pi.single_eq_of_ne a2] at h7
      simpa using h7
    · have hi2 : i.val - g < g := by omega
      have h7 := h2 (Pi.single ⟨i.val - g, hk1 ⟨i.val - g, hi2⟩⟩ 1)
      rw [Finset.sum_eq_single ⟨i.val - g, hi2⟩ (fun k _ hk => by
        have a1 : (⟨g + k.val, hk2 k⟩ : Fin (abelianPeriodDim g m)) ≠
          ⟨i.val - g, hk1 ⟨i.val - g, hi2⟩⟩ := fun h => by
            have := congrArg Fin.val h; simp at this; omega
        have a2 : (⟨k.val, hk1 k⟩ : Fin (abelianPeriodDim g m)) ≠
          ⟨i.val - g, hk1 ⟨i.val - g, hi2⟩⟩ := fun h => hk (Fin.ext (by
            have := congrArg Fin.val h; simpa using this))
        rw [Pi.single_eq_of_ne a1, Pi.single_eq_of_ne a2]; ring) (by simp)] at h7
      have a1 : (⟨g + (i.val - g), hk2 ⟨i.val - g, hi2⟩⟩ : Fin (abelianPeriodDim g m)) ≠
          ⟨i.val - g, hk1 ⟨i.val - g, hi2⟩⟩ := fun h => by
            have := congrArg Fin.val h; simp at this; omega
      have a3 : (⟨g + (i.val - g), hk2 ⟨i.val - g, hi2⟩⟩ : Fin (abelianPeriodDim g m)) = i :=
        Fin.ext (by simp; omega)
      dsimp only at h7
      rw [Pi.single_eq_same, Pi.single_eq_of_ne a1, a3] at h7
      simpa using h7
  -- the other coordinates determine a relative direction
  let φ : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m - 2 * g) → ℝ) :=
    { toFun := fun v i => (M *ᵥ v) ⟨2 * g + i.val, by omega⟩
      map_add' := fun v w => by funext i; simp only [mulVec_add, Pi.add_apply]
      map_smul' := fun c v => by
        funext i; simp only [mulVec_smul, Pi.smul_apply, RingHom.id_apply] }
  have hinj : Function.Injective (φ.domRestrict (KZ.relDirections A e x₀)) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_
    have h6 : M *ᵥ v.1 = 0 := by
      funext i
      by_cases hi : i.val < 2 * g
      · exact key v.1 v.2 i hi
      · have h7 := congrFun hv ⟨i.val - 2 * g, by omega⟩
        have h8 : (⟨2 * g + (i.val - 2 * g), by omega⟩ : Fin (abelianPeriodDim g m)) = i :=
          Fin.ext (by simp; omega)
        change (M *ᵥ v.1) ⟨2 * g + (i.val - 2 * g), _⟩ = 0 at h7
        rwa [h8] at h7
    have h8 : v.1 = (P⁻¹.map (Int.castRingHom ℝ)).val *ᵥ (M *ᵥ v.1) := by
      rw [mulVec_mulVec, hinv', one_mulVec]
    rw [h8, h6, mulVec_zero]; rfl
  have h9 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at h9
  omega
end C

/-- the absolute part of the tangent space of a dense orbit has dimension at least `2 g` -/
theorem le_dim_absolute {g m : ℕ} {κ : Fin m → ℕ} (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (P : StratumPt g κ) {μ : Measure (unitAreaLocus P.A)}
    (h1 : IsAffineInvariantMeasure (abelianPeriodDim g m) P.A μ)
    (h2 : ErgodicSMul SL(2, ℝ) (unitAreaLocus P.A) μ) (h3 : μ.support = univ)
    (C : Sat19Com.CovDat (Sat19Com.mkData P.𝔐) μ) : 2 * g ≤ C.mc.V₀.N := by
  have hprob := h1.isProbabilityMeasure
  have hH := Sat19St.star_flat C hg hκ h1 h2
  obtain ⟨n, S, e, hk, -, -⟩ :=
    Sat20.exists_spectrum_one (Sat19Com.theorem_1_11_of_class hg hκ P.𝔐 h1 h2)
  have hsum := Sat20.sum_mult C h1 hH S
  have hN : 2 ≤ C.mc.V₀.N :=
    Thm18.Cover.two_le_N (C.geom hH.ask h1).G.toCover (C.mc.neMt.some)
  have hsum' : ∑ i, S.k i = 2 + (C.mc.V₀.N - 2) := hsum
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨y, hy⟩ := S.filtration.exists
  obtain ⟨⟨-, U, hU, hyU, hUe, heq⟩, b1, b2, -, b4, -⟩ :=
    hy _ (chart_mem_atlas _ (y : P.X)) (mem_chart_source _ _)
  have hcu : radialConeMap P.A '' (univ ×ˢ μ.support) = univ := by
    have := P.str.periodManifold.isQuadraticConeScaling
    rw [h3, univ_prod_univ, image_univ, ← radialConeHomeomorph_def]
    exact (radialConeHomeomorph P.A).surjective.range_eq
  rw [hcu, inter_univ] at heq
  obtain ⟨j, hj⟩ := top_of_open (k := 1) (V := fun _ => S.V y _)
    ((chartAt (PeriodSpace (abelianPeriodDim g m)) (y : P.X)).isOpen_image_of_subset_source hU hUe)
    ⟨_, _, hyU, rfl⟩ (by rw [heq]; exact fun z hz => mem_iUnion.2 ⟨0, hz.2⟩)
  have hd : 2 * g ≤ abelianPeriodDim g m := by
    have := P.admissible.2.1
    simp only [abelianPeriodDim]; omega
  have hr := finrank_relDirections P.𝔐 hd (chart_mem_atlas _ (y : P.X)) (mem_chart_source _ _)
  set ρ := Module.finrank ℝ (KZ.relDirections P.A
    (chartAt (PeriodSpace (abelianPeriodDim g m)) (y : P.X)) (y : P.X)) with hρ
  rw [hj, top_inf_eq] at b1
  rw [hj] at b2
  have key : ∀ j : ℕ, ∀ h : j < S.p + 1,
      Module.finrank ℝ (S.E y (chartAt _ (y : P.X)) ⟨j, h⟩) = j + ρ := fun j => by
    induction j with
    | zero => intro h; rw [show (⟨0, h⟩ : Fin (S.p + 1)) = 0 from rfl, b1, zero_add]
    | succ j ih =>
      intro h
      have h5 := b4 ⟨j, by omega⟩
      rw [hk] at h5
      have h6 := ih (by omega)
      change Module.finrank ℝ (S.E y (chartAt _ (y : P.X)) ⟨j + 1, h⟩) =
        Module.finrank ℝ (S.E y (chartAt _ (y : P.X)) ⟨j, _⟩) + 1 at h5
      omega
  have h6 := key S.p (by omega)
  rw [show (⟨S.p, _⟩ : Fin (S.p + 1)) = Fin.last S.p from rfl, b2, finrank_top,
    Module.finrank_fin_fun] at h6
  simp only [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one] at hsum'
  omega

/-- **in every stratum of genus `g ≥ 2` without regular marked points there is an orbit closure with
`dim B ≥ 2 g - 2`**: the closure of a dense orbit -/
theorem exists_setting {g m : ℕ} {κ : Fin m → ℕ} (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (P : StratumPt g κ) : ∃ S : Sat21.Setting g κ, S.P = P ∧ 2 * g - 2 ≤ S.dimB := by
  have hcov : P.𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom P.cover.toCoverGeom
  obtain ⟨x, hx⟩ := exists_dense hg hκ P.𝔐 P.cover₁
  obtain ⟨μ, h1, h2, h3⟩ := EMM15.orbit_closure_affine hg hκ P.𝔐 x
  have hμ : Sec13.IsOrbitMeasure g κ x μ := ⟨h1, h2, h3⟩
  obtain ⟨C⟩ := Sat19Com.exists_covDat (K := Sat19Com.mkData P.𝔐) h1 x h3
  have hH := Sat19St.star_flat C hg hκ h1 h2
  refine ⟨⟨P, hg, hκ, x, μ, hμ, ⟨P.cover, C.geom hH.ask h1, C.properMod hH.ask h1⟩⟩, rfl, ?_⟩
  have h4 := le_dim_absolute hg hκ P h1 h2 (h3.trans hx) C
  change 2 * g - 2 ≤ C.mc.V₀.N - 2
  omega

/-- **a setting with `n ≥ 1`, in `H(2)`**: `dim 𝒱_a ≥ 4`, that is `dim B ≥ 2` -/
theorem exists_setting_genus_two :
    ∃ (κ : Fin 1 → ℕ) (S : Sat21.Setting 2 κ), 2 ≤ S.dimB := by
  let D : PolySystem.Dims := ⟨1, 1, 1, 1, one_pos, one_pos, one_pos, one_pos⟩
  obtain ⟨P, -⟩ := LSurf.exists_point_lSurf D
  obtain ⟨S, -, hS⟩ := exists_setting le_rfl (LSurf.ordinary D).2 P
  exact ⟨(LSurf.lSurf D).κ, S, hS⟩

/-- the premises of Corollary 5.9 (`k = 1`) and of the statements on canonical flags with `n ≥ 1`
are satisfied: a setting, a measure `ν = μ` with the hypotheses of Theorem 1.10, its canonical flag,
and a terminal right inverse of norm one of `F_1 → F_1 / F_0` -/
theorem exists_flag_genus_two :
    ∃ (κ : Fin 1 → ℕ) (S : Sat21.Setting 2 κ) (h1 : 0 + 1 ≤ S.dimB) (_ : 0 < S.nB)
      (_ : S.Initial S.μ) (Fl : ∀ k, k ≤ S.dimB → S.Base → S.Planes k)
      (u : S.Base → Fin S.dimB → ℝ), S.I.IsCanonFlag S.FI S.μ Fl ∧
        S.IsTerminal Fl h1 (S.μ.map (Thm18.Cover.FlatBundle.τB S.FI)) 1 u := by
  obtain ⟨κ, S, hS⟩ := exists_setting_genus_two
  have hI := S.initial_μ
  obtain ⟨Fl, hFl⟩ := hI.exists_flag
  have h0 : S.I.IsCanonFlag S.FI S.μ Fl := by
    have h := hFl 0
    have e : (fun y : unitAreaLocus S.P.A => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = id := by
      funext y; simp [SL2.aSL_zero]
    rwa [e, Measure.map_id] at h
  have h1 : 0 + 1 ≤ S.dimB := by omega
  exact ⟨κ, S, h1, Nat.div_pos hS two_pos, hI, Fl, _, h0, S.isTerminal_wCan hI Fl h0 h1⟩


end BalancedCheck
end RationalBilliards
