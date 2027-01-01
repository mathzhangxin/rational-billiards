/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.OrbitClosure.Theorems

/-!
# `M` is connected and has one dimension

Paper v14, tex 225–228, 749–777: "the closure `M` of the orbit of `X_0` is an affine invariant
manifold"; "`M` is locally the set of pairs of rows in `V`", with one space `V` of one dimension `d`
for all of `M`.  For the space `M = MSp P` of `OrbitClosure/Branches.lean`:

* `dense_orbit_M`: the orbit of every point of `M` over `X_0` is dense in `M` (not only its image in
  the stratum);
* **`connectedSpace_M`**: `M` is connected;
* **`one_dimension`**: all branches of the orbit closure, at all points, are germs of linear
  subspaces of one dimension `d`.

No `sorry`.  The one cited theorem is [EMM15, Theorem 2.1].
-/

open Set Filter Topology MeasureTheory Dynamics
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat22M

open RationalBilliards.Main Moduli Sat19 Sat21 Sat20U Sec13 Thm18 CoverProper

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- there is a point of `M` over `X_0` -/
lemma exists_point_over (P : StratumPt g κ) (ho : IsOrdinary g κ) :
    ∃ X₀ : MSp P, X₀.imm = uproj P.𝔐 P.x := by
  have h1 : uproj P.𝔐 P.x ∈ range (OrbitSrc.imm : MSp P → UStr P.𝔐) := by
    rw [(space P ho).2.2.2.2.2.2.1]; exact subset_closure (MulAction.mem_orbit_self _)
  exact h1

/-- **the orbit of `X_0` is dense in `M`** (tex 225–228) -/
theorem dense_orbit_M (P : StratumPt g κ) (ho : IsOrdinary g κ) {X₀ : MSp P}
    (h0 : X₀.imm = uproj P.𝔐 P.x) : closure (MulAction.orbit SL(2, ℝ) X₀) = univ := by
  obtain ⟨μ, hμ⟩ := exists_affine P ho
  obtain ⟨G, hG⟩ := exists_dev P hμ
  have H := P.cover.toCoverGeom
  refine eq_univ_of_image H hG isClosed_closure ?_
  refine closure_minimal ?_ ((isProperMap_imm H hG).isClosedMap _ isClosed_closure)
  rintro _ ⟨h, rfl⟩
  exact ⟨h • X₀, subset_closure ⟨h, rfl⟩, by rw [OrbitSrc.imm_smul, h0]⟩

/-- **`M` is connected** (tex 225–228: "an affine invariant manifold", the closure of one orbit of a
connected group) -/
theorem connectedSpace_M (P : StratumPt g κ) (ho : IsOrdinary g κ) : ConnectedSpace (MSp P) := by
  obtain ⟨X₀, h0⟩ := exists_point_over P ho
  have := (space P ho).2.2.2.1
  have := Sat19Com.connectedSpace_sl2
  have h1 : IsPreconnected (MulAction.orbit SL(2, ℝ) X₀) :=
    isPreconnected_range (continuous_id.smul continuous_const)
  have h2 := h1.closure
  rw [dense_orbit_M P ho h0] at h2
  exact { isPreconnected_univ := h2, toNonempty := ⟨X₀⟩ }

/-- every branch of the orbit closure has the dimension of the row space of the marked cover -/
theorem dim_of_branch (P : StratumPt g κ) {μ : Measure (unitAreaLocus P.A)}
    {G : DevCover (g := g) (κ := κ) μ} (hG : Setup P.𝔐 G (uproj P.𝔐 P.x)) {z : UStr P.𝔐}
    {𝓕 : Filter (UStr P.𝔐)}
    (hb : IsBranch P.𝔐 (closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x))) z 𝓕)
    (x : unitAreaLocus P.A) (hx : uproj P.𝔐 x = z)
    (e : OpenPartialHomeomorph P.X (PeriodSpace (abelianPeriodDim g m)))
    (he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X) (hxe : (x : P.X) ∈ e.source) :
    ∃ V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ), Module.finrank ℝ V = G.V.dV ∧
      e (x : P.X) ∈ complexifiedSubspace V ∧ 𝓕 = sheetF P.𝔐 e V x := by
  have H := P.cover.toCoverGeom
  rw [← hG.range_eq] at hb
  obtain ⟨q, hq, rfl⟩ := exists_germ H hG.prop hb
  have he' := chart_mem_atlas (PeriodSpace (abelianPeriodDim g m)) (G.pr q : P.X)
  have hy := mem_chart_source (PeriodSpace (abelianPeriodDim g m)) (G.pr q : P.X)
  obtain ⟨ι, hιi, hι⟩ := G.chart q _ he' hy
  obtain ⟨𝒯, -, hgood, hlist⟩ := near_iso H he hxe he' hy
  obtain ⟨T, hT, -⟩ := hlist.self_of_nhds ((uproj_eq_iff P.𝔐).1 (hx.trans hq.symm))
  obtain ⟨h1, h2, -⟩ := germ_eq_sheet he' hxe hy (hgood T hT) hιi hι
  refine ⟨_, ?_, h2, h1⟩
  refine (LinearEquiv.finrank_eq (T.ofSubmodule' (LinearMap.range ι))).trans ?_
  rw [LinearMap.finrank_range_of_inj hιi, Module.finrank_fin_fun]

/-- **one dimension `d` for all points of `M`** (tex 768–777): every branch of the orbit closure at
every point `z` is, at every surface `x` of the level cover over `z` and in every period chart `e`
at `x`, the germ of a linear subspace of dimension `d` -/
theorem one_dimension (P : StratumPt g κ) (ho : IsOrdinary g κ) : ∃ d : ℕ,
    ∀ z 𝓕, IsBranch P.𝔐 (closure (MulAction.orbit SL(2, ℝ) (uproj P.𝔐 P.x))) z 𝓕 →
      ∀ (x : unitAreaLocus P.A), uproj P.𝔐 x = z →
      ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) P.X, (x : P.X) ∈ e.source →
        ∃ V : Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ), Module.finrank ℝ V = d ∧
          e (x : P.X) ∈ complexifiedSubspace V ∧ 𝓕 = sheetF P.𝔐 e V x := by
  obtain ⟨μ, hμ⟩ := exists_affine P ho
  obtain ⟨G, hG⟩ := exists_dev P hμ
  exact ⟨G.V.dV, fun z 𝓕 hb x hx e he hxe => dim_of_branch P hG hb x hx e he hxe⟩

end Sat22M
end RationalBilliards
