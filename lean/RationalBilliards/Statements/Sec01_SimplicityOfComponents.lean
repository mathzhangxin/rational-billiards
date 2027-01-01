/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.Exponents
import RationalBilliards.Checks.SettingWithBalancedPart

/-!
# Theorem 1.11 when `M` is a component of a stratum

Paper v14, tex 507–509: "When `M` is a connected component of a stratum, `𝒱_a` is the whole Hodge
bundle and Theorem 1.11 is the theorem of Avila and Viana [AV07]."

`𝒱_a` is the image of the tangent bundle `T M` in absolute cohomology (tex 495–497).  In a period
chart at a surface `x` the tangent space of `M` is a subspace `V` of `H¹(S, Σ; ℝ) = ℝ^D`, and `𝒱_a`
at `x` is `V` modulo the kernel `relDirections` of `H¹(S, Σ; ℝ) → H¹(S; ℝ)`.

* `finrank_relDirections_eq`: this kernel has dimension `D - 2 g`, as `dim H¹(S; ℝ) = 2 g`;
* `closure_level_of_component`: a dense orbit in the stratum is dense in the level cover;
* **`hodge_bundle_of_component`**: if `M` is a component, the tangent space is all of `ℝ^D`, so
  `𝒱_a` is `H¹(S; ℝ)`, of dimension `2 g`;
* **`theorem_1_11_of_component`**: the spectrum of the component is
  `1 = λ_0 > λ_1 > … > λ_{g-1} > 0 > … > -1`, `2 g` different numbers;
* `exists_dense_surface`: every component contains surfaces `X_0` with `M` the component.

No `sorry`, no axiom besides those of Theorem 1.11 and, for the last item, [EMM15, Theorem 2.1 and
Proposition 2.16].
-/

open MeasureTheory Set Filter Topology Dynamics Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat19 Sat19Com Sat20U Sat21 Sat22M

set_option linter.unusedSectionVars false

section Charts

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]

/-- directions in the kernel of the area form are relative directions -/
lemma ker_le_relDirections {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    {x₀ : X} (hx : x₀ ∈ e.source)
    {β : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] ℝ}
    (hβ : ∀ᶠ y in 𝓝 x₀, A y = β (e y).1 (e y).2) {v : Fin (abelianPeriodDim g m) → ℝ}
    (h1 : ∀ w, β v w = 0) (h2 : ∀ w, β w v = 0) : v ∈ KZ.relDirections A e x₀ := by
  refine Submodule.subset_span ?_
  have h3 : ∀ᶠ p in 𝓝 (e x₀), A (e.symm p) = β p.1 p.2 := by
    have h4 := (e.symm.continuousAt (x := e x₀) (e.map_source hx)).tendsto
    rw [e.left_inv hx] at h4
    filter_upwards [h4.eventually hβ, e.open_target.mem_nhds (e.map_source hx)] with p a1 a2
    rwa [e.right_inv a2] at a1
  filter_upwards [h3.eventually_nhds] with p hp
  have h5 : Tendsto (fun s : ℝ × ℝ => p + (s.1 • v, s.2 • v)) (𝓝 0) (𝓝 p) := by
    have h6 : Continuous fun s : ℝ × ℝ => p + (s.1 • v, s.2 • v) := by fun_prop
    have h7 := h6.tendsto 0
    simp only [Prod.fst_zero, Prod.snd_zero, zero_smul] at h7
    rwa [show p + ((0 : Fin (abelianPeriodDim g m) → ℝ), (0 : Fin (abelianPeriodDim g m) → ℝ)) = p
      from add_zero p] at h7
  filter_upwards [h5.eventually hp] with s hs
  rw [hs, hp.self_of_nhds]
  simp [h1, h2]

/-- **the kernel of `H¹(S, Σ; ℝ) → H¹(S; ℝ)` has codimension `2 g`** -/
theorem finrank_relDirections_eq (𝔐 : SurfaceModel g κ A)
    {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X) {x₀ : X} (hx : x₀ ∈ e.source) :
    Module.finrank ℝ (KZ.relDirections A e x₀) + 2 * g = abelianPeriodDim g m := by
  have hd : 2 * g ≤ abelianPeriodDim g m := by
    have := hS.admissible.2.1
    simp only [abelianPeriodDim]; omega
  refine le_antisymm (BalancedCheck.finrank_relDirections 𝔐 hd he hx) ?_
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
  let ψ : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin (2 * g) → ℝ) :=
    { toFun := fun v i => (M *ᵥ v) ⟨i.val, by omega⟩
      map_add' := fun v w => by funext i; simp only [mulVec_add, Pi.add_apply]
      map_smul' := fun c v => by
        funext i; simp only [mulVec_smul, Pi.smul_apply, RingHom.id_apply] }
  have hker : LinearMap.ker ψ ≤ KZ.relDirections A e x₀ := fun v hv => by
    have h0 : ∀ i (hi : i < 2 * g), (M *ᵥ v) ⟨i, by omega⟩ = 0 := fun i hi =>
      congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩
    refine ker_le_relDirections hx hβ (fun w => ?_) fun w => ?_
    · simp only [β, LinearMap.mk₂_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h0 k.val (by omega), h0 (g + k.val) (by omega)]; ring
    · simp only [β, LinearMap.mk₂_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [h0 k.val (by omega), h0 (g + k.val) (by omega)]; ring
  have h6 := LinearMap.finrank_range_add_finrank_ker ψ
  have h7 := Submodule.finrank_mono hker
  have h8 := Submodule.finrank_le (LinearMap.range ψ)
  rw [Module.finrank_fin_fun] at h6 h8
  omega

include hS in
/-- a tangent space of the whole unit area locus is everything -/
lemma eq_top_of_isTangentSpace {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))}
    {x : X} {V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)}
    (h : KZ.IsTangentSpace A (univ : Set (unitAreaLocus A)) e x V) : V = ⊤ := by
  obtain ⟨-, U, hU, hxU, hUe, heq⟩ := h
  have hcu : radialConeMap A '' (univ ×ˢ (univ : Set (unitAreaLocus A))) = univ := by
    have := hS.periodManifold.isQuadraticConeScaling
    rw [univ_prod_univ, image_univ, ← radialConeHomeomorph_def]
    exact (radialConeHomeomorph A).surjective.range_eq
  rw [hcu, inter_univ] at heq
  obtain ⟨-, hj⟩ := BalancedCheck.top_of_open (k := 1) (V := fun _ => V)
    (e.isOpen_image_of_subset_source hU hUe) ⟨_, _, hxU, rfl⟩
    (by rw [heq]; exact fun z hz => mem_iUnion.2 ⟨0, hz.2⟩)
  exact hj

include hS in
/-- the whole unit area locus has the whole space as tangent space -/
lemma isTangentSpace_top {e : OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m))} {x : X}
    (hx : x ∈ e.source) :
    KZ.IsTangentSpace A (univ : Set (unitAreaLocus A)) e x ⊤ := by
  have hcu : radialConeMap A '' (univ ×ˢ (univ : Set (unitAreaLocus A))) = univ := by
    have := hS.periodManifold.isQuadraticConeScaling
    rw [univ_prod_univ, image_univ, ← radialConeHomeomorph_def]
    exact (radialConeHomeomorph A).surjective.range_eq
  refine ⟨hx, e.source, e.open_source, hx, subset_rfl, ?_⟩
  rw [hcu, inter_univ]
  exact (inter_eq_left.2 fun z _ => (⟨trivial, trivial⟩ :
    z ∈ complexifiedSubspace (⊤ : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)))).symm

end Charts

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- **an orbit that is dense in the component of the stratum is dense in the level cover** -/
theorem closure_level_of_component (P : StratumPt g κ) (ho : IsOrdinary g κ)
    (hM : closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) = univ) :
    closure (MulAction.orbit SL(2, ℝ) P.x) = univ := by
  obtain ⟨x, hx⟩ := BalancedCheck.exists_dense ho.1 ho.2 P.𝔐 P.cover₁
  rw [← hx]
  refine closure_eq_of_mem_uLocus P.cover.toCoverGeom (by rw [hx]; trivial) ?_
  rw [← uproj_preimage_closure P.cover.toCoverGeom, hM]; trivial

/-- **`𝒱_a` is the whole Hodge bundle when `M` is a component of a stratum** (tex 507–508).  `P` is
a surface `X_0` with zeros of positive order and genus at least two in its stratum, and `hM` says
that `M`, the closure of the orbit of `X_0`, is the component of `X_0` in the stratum (`UStr P.𝔐`,
the zeros have no names).  `μ` is the affine measure of `M` on the level cover.  Then in every
period chart at every surface the tangent space of `M` is all of `H¹(S, Σ; ℝ) = ℝ^D`, and `𝒱_a`, its
image in absolute cohomology `ℝ^D / relDirections = H¹(S; ℝ)`, has dimension `2 g`. -/
theorem hodge_bundle_of_component (P : StratumPt g κ) (ho : IsOrdinary g κ)
    (hM : closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) = univ)
    {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ P.x μ) (x : P.X) :
    ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, x ∈ e.source →
      (∀ V, KZ.IsTangentSpace P.A μ.support e x V ↔ V = ⊤) ∧
      Module.finrank ℝ ((Fin (abelianPeriodDim g m) → ℝ) ⧸ KZ.relDirections P.A e x) = 2 * g := by
  intro e he hx
  rw [hμ.support, closure_level_of_component P ho hM]
  refine ⟨fun V => ⟨eq_top_of_isTangentSpace (κ := κ), fun h =>
    h ▸ isTangentSpace_top (κ := κ) hx⟩, ?_⟩
  have h1 := Submodule.finrank_quotient_add_finrank (KZ.relDirections P.A e x)
  have h2 := finrank_relDirections_eq P.𝔐 he hx
  rw [Module.finrank_fin_fun] at h1
  omega

/-- **Theorem 1.11 for a component of a stratum** (tex 498–509), the theorem of Avila and Viana: the
Lyapunov spectrum of the Kontsevich–Zorich cocycle on `𝒱_a = H¹(S; ℝ)` over a component of a stratum
of genus `g ≥ 2` consists of `2 g` different numbers, `1 > λ_1 > … > λ_{g-1} > 0 > … > -1`.

The list is `χ`, strictly decreasing, symmetric, with `χ 0 = 1`, of length `2 n + 2` with
`n + 1 = g`, so all exponents have multiplicity one.  They are the exponents in period charts, with
a full flag of all of `ℝ^D` over the kernel `relDirections` of `H¹(S, Σ; ℝ) → H¹(S; ℝ)`, and the
rates of the Hodge norm on the marked cover `C.mc`, where `C.mc.V₀.N = dim 𝒱_a = 2 g`.  See
`Main.theorem_1_11` for the objects. -/
theorem theorem_1_11_of_component (P : StratumPt g κ) (ho : IsOrdinary g κ)
    (hM : closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x)) = univ)
    {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ P.x μ) :
    ∃ (n : ℕ) (χ : Fin (2 * n + 2) → ℝ), n + 1 = g ∧ StrictAnti χ ∧ χ 0 = 1 ∧
      (∀ i, χ (Fin.rev i) = -χ i) ∧
      (∀ᵐ (x : unitAreaLocus P.A) ∂μ,
        ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, (x : P.X) ∈ e.source →
        ∃ F : Fin (2 * n + 3) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ),
          F 0 = KZ.relDirections P.A e (x : P.X) ∧ F (Fin.last _) = ⊤ ∧ Monotone F ∧
          (∀ j, Module.finrank ℝ (F j) = Module.finrank ℝ (F 0) + (j : ℕ)) ∧
          ∀ (j : Fin (2 * n + 2)) (v : Fin (abelianPeriodDim g m) → ℝ),
            v ∈ F j.succ → v ∉ F j.castSucc →
              KZ.HasForwardExponent P.A e (x : P.X) v (χ (Fin.rev j))) ∧
      ∃ (C : CovDat (mkData P.𝔐) μ) (σ : unitAreaLocus P.A → C.mc.Mt),
        C.mc.V₀.N = 2 * g ∧ Measurable σ ∧ (∀ x ∈ μ.support, C.mc.pr (σ x) = x) ∧
        ∀ᵐ x ∂μ,
          (∀ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 → ∃ i, Tendsto (fun k : ℕ =>
            Real.log (Sat19St.nq C (SL2.aSL k • σ x) a) / k) atTop (𝓝 (χ i))) ∧
          ∀ i, ∃ a : Fin C.mc.V₀.N → ℝ, a ≠ 0 ∧ Tendsto (fun k : ℕ =>
            Real.log (Sat19St.nq C (SL2.aSL k • σ x) a) / k) atTop (𝓝 (χ i)) := by
  have hprob := hμ.affine.isProbabilityMeasure
  obtain ⟨n, χ, h1, h2, h3, h4, C, σ, h5, hσm, hσ, h6⟩ :=
    Sat21.theorem_1_11 ho.1 ho.2 P.𝔐 hμ.affine hμ.ergodic
  have hsupp : μ.support = univ := hμ.support.trans (closure_level_of_component P ho hM)
  have h7 : ∀ᵐ (x : unitAreaLocus P.A) ∂μ,
      ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, (x : P.X) ∈ e.source →
        ∃ F : Fin (2 * n + 3) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ),
          F 0 = KZ.relDirections P.A e (x : P.X) ∧ F (Fin.last _) = ⊤ ∧ Monotone F ∧
          (∀ j, Module.finrank ℝ (F j) = Module.finrank ℝ (F 0) + (j : ℕ)) ∧
          ∀ (j : Fin (2 * n + 2)) (v : Fin (abelianPeriodDim g m) → ℝ),
            v ∈ F j.succ → v ∉ F j.castSucc →
              KZ.HasForwardExponent P.A e (x : P.X) v (χ (Fin.rev j)) := by
    filter_upwards [h4] with x hx e he hxe
    obtain ⟨V, F, a1, a2, a3, a4⟩ := hx e he hxe
    rw [hsupp] at a1
    obtain rfl := eq_top_of_isTangentSpace (κ := κ) a1
    exact ⟨F, by rw [a2, top_inf_eq], a3, a4⟩
  have hng : n + 1 = g := by
    have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
    obtain ⟨x, hx⟩ := h7.exists
    have he := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (x : P.X)
    have hxe := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (x : P.X)
    obtain ⟨F, a2, a3, -, a5, -⟩ := hx _ he hxe
    have a6 := a5 (Fin.last _)
    have a7 := finrank_relDirections_eq P.𝔐 he hxe
    rw [a3, a2, finrank_top, Module.finrank_fin_fun, Fin.val_last] at a6
    omega
  exact ⟨n, χ, hng, h1, h2, h3, h7, C, σ, by omega, hσm, hσ, h6⟩

/-- **every component of a stratum of genus at least two contains a surface `X_0` with a dense
orbit**, so the last two theorems are about all components: every level cover `P` of a component has
a point `x` whose orbit closure in the stratum is the component -/
theorem exists_dense_surface (P : StratumPt g κ) (ho : IsOrdinary g κ) :
    ∃ x : unitAreaLocus P.A, closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 x)) = univ := by
  obtain ⟨x, hx⟩ := BalancedCheck.exists_dense ho.1 ho.2 P.𝔐 P.cover₁
  refine ⟨x, eq_univ_of_forall fun z => ?_⟩
  obtain ⟨y, rfl⟩ := (isQuotientMap_uproj P.𝔐).surjective z
  refine map_mem_closure (continuous_uproj P.𝔐) (by rw [hx]; exact mem_univ y) ?_
  rintro _ ⟨h, rfl⟩
  exact ⟨h, rfl⟩

end Paper
end RationalBilliards
