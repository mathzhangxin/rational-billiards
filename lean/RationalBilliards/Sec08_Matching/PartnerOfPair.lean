/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.SectionMapExpands
import RationalBilliards.Sec08_Matching.ProjectionBounded

/-!
# The corrected partner of a matched pair at the discrete stages

The graph operator of a pair of labels (`GraphOp`, tex 3055–3071), the plane at the terminal end
(`plane_term`, tex 3084), and with Lemma 8.3 the correction `v₀` and its bounds at one pair of
labels (tex 3084–3150).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- the graph operator of a pair of labels (D; tex 3055–3071): `h = h₀ π_D`, values in the
complement `N` of `D`, `D'` the graph of `h₀` over `D` -/
structure GraphOp {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {q : ℕ} (P : PlaqueAtlas G Wf q) (a a' : P.𝒜) (N : Submodule ℝ (Fin G.V.dV → ℝ))
    (h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)) : Prop where
  compl : IsCompl (planeX P a) N
  hN : ∀ v, h v ∈ N
  h0 : ∀ v ∈ N, h v = 0
  graph : ∀ v ∈ planeX P a, v + h v ∈ planeX P a'

/-- the plane at the terminal end (tex 3084): if `D = span(x) + S + Ê_ℓ + span(y)` at the earlier
point, then `T D` is the plane with the same `S` at the terminal point -/
lemma plane_term {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {ℓ : ℕ} {p : I.G.Mt}
    (hpg : I.G.pr p ∈ I.G.good) (j : ℕ) {Y : unitAreaLocus A} (hYp : Y = SL2.aSL (j : ℝ) • I.G.pr p)
    (hrel : LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin =
      (LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin).map
        (I.G.ρ (Sat13Rel.trMat I.G j p)).toLinearMap)
    {S : Submodule ℝ (Fin I.G.V.dV → ℝ)} (hSK : S ≤ I.G.V.K) {u : Fin I.G.V.dV → ℝ}
    (hu : I.G.ρ (Sat13Rel.trMat I.G j p) u ∈ Submodule.span ℝ {(I.G.dev p).1} ⊔
      (S ⊔ LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin)) :
    u ∈ Submodule.span ℝ {(I.G.dev (I.G.sec Y)).1} ⊔
      (S ⊔ LinearMap.range (I.relPl FI Fl ℓ (I.G.sec Y)).mulVecLin) := by
  obtain ⟨u₁, hu₁, u₂, hu₂, h1⟩ := Submodule.mem_sup.1 hu
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu₁
  obtain ⟨s, hs, u₃, hu₃, rfl⟩ := Submodule.mem_sup.1 hu₂
  rw [hrel] at hu₃
  obtain ⟨v, hv, rfl⟩ := hu₃
  have h2 : u = I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ (t • (I.G.dev p).1) + (s + v) := by
    rw [← rho_cancel' (Sat13Rel.trMat I.G j p) u, ← h1, map_add, map_add, I.G.ρ_K _ _ (hSK hs)]
    congr 2
    exact rho_cancel' _ v
  rw [h2]
  refine Submodule.add_mem_sup ?_ (Submodule.add_mem_sup hs hv)
  rw [map_smul, (rows_term hpg j).1, ← hYp]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

end Sat15Com
end RationalBilliards
