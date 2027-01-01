/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.ChartObjects

/-!
# Plaque atlases whose plane is the stage plane of the plaque label

The plaque label of the paper contains the label `η` and the plane `D` (Definition 8.1, tex
2518–2520), and matching uses "the same exact `η`" (tex 2869–2870). `PlaqueLabel.LabelAtlas` is a
plaque atlas with this property for the planes of a stage.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace PlaqueLabel

open Dynamics Moduli Thm18 StratumCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-! ## 1. The stage planes as functions of the label -/

section W0

variable (G : Cover (g := g) (κ := κ) μ)

/-- the second row of a complete component is not in `K` (`Ω(x, y) = 1`) -/
theorem absP_secY_ne {b : G.Cmp} (hb : b ∈ G.completeC) : G.V.absP (G.secY b) ≠ 0 := by
  intro h0
  have h1 := (G.sec_spec hb).2.1
  rw [VModel.Ωf_apply, h0, Matrix.mulVec_zero, dotProduct_zero] at h1
  exact zero_ne_one h1

end W0
/-! ## 2. The plaque atlas with the plane of the plaque label -/

/-- **A plaque atlas of one stage whose plane is the stage plane of the plaque label** (Definition
8.1: "The plaque label `a` of a point consists of its projected flag data, its second row `y`, its
label `η`, its marked component, and the plane `D`", tex 2518–2520; (8.section)
"`x ∈ D, Ω(x, y) = 1`", tex 2510–2512; "`x = x_*(a) + L 𝖴(a) z` … `𝖴(a)` an isometric frame of
`D ∩ y^⊥`. All frame choices and `x_*(a)` are functions of the plaque label `a`", tex 2963–2967).
`Wst η b` is the stage subspace `W = D ∩ y^⊥` of the label `η` in the section coordinates of the
component `b` (`gWpos … ℓ` / `gWneg … k`).
* `hrd_lab` (D): the label carried by the plaque of a point is the label of the point ("its label
  `η`", Def. 8.1). The label of a plaque datum is read at section coordinate `0` (`label`);
* `hLrange` (D): **the plaque is a coset of the stage plane of its own label in its own component**
  ("`W = D ∩ y^⊥`", tex 2497; "`W = span(y, Ê_ℓ, S)`", tex 2466–2469; "`𝖴(a)` an isometric frame of
  `D ∩ y^⊥`", tex 2964), whenever that plane has the dimension `p` of the atlas ("`p = dim D - 1`",
  tex 2964). Measurability of the frame in the plaque datum is the field `hev` (joint measurability
  of the evaluation). -/
structure LabelAtlas (G : Cover (g := g) (κ := κ) μ)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ))
    (p : ℕ) where
  𝒜 : Type
  [m𝒜 : MeasurableSpace 𝒜]
  [t𝒜 : TopologicalSpace 𝒜]
  [p𝒜 : PolishSpace 𝒜]
  [b𝒜 : BorelSpace 𝒜]
  [n𝒜 : Nonempty 𝒜]
  cmp : 𝒜 → G.Cmp
  hcmp : Measurable cmp
  w₀ : 𝒜 → Fin (G.V.dV - 1) → ℝ
  Lsec : 𝒜 → (Fin p → ℝ) →ₗ[ℝ] (Fin (G.V.dV - 1) → ℝ)
  hLinj : ∀ a, Function.Injective (Lsec a)
  hev : Measurable fun y : 𝒜 × (Fin p → ℝ) => G.Φ (cmp y.1) (w₀ y.1 + Lsec y.1 y.2)
  rd : G.Mt → 𝒜 × (Fin p → ℝ)
  hrd : Measurable rd
  hrd_ev : ∀ q, G.comp q ∈ G.completeC →
    cmp (rd q).1 = G.comp q ∧ G.Φ (cmp (rd q).1) (w₀ (rd q).1 + Lsec (rd q).1 (rd q).2) = q
  out : 𝒜 × (Fin p → ℝ)
  hout : cmp out.1 ∉ G.completeC
  hrd_lab : ∀ q, G.comp q ∈ G.completeC →
    lab (G.pr (G.Φ (cmp (rd q).1) (w₀ (rd q).1 + Lsec (rd q).1 0))) = lab (G.pr q)
  hLrange : ∀ a,
    Module.finrank ℝ (Wst (lab (G.pr (G.Φ (cmp a) (w₀ a + Lsec a 0)))) (cmp a)) = p →
      LinearMap.range (Lsec a) = Wst (lab (G.pr (G.Φ (cmp a) (w₀ a + Lsec a 0)))) (cmp a)

attribute [instance] LabelAtlas.m𝒜 LabelAtlas.t𝒜 LabelAtlas.p𝒜 LabelAtlas.b𝒜 LabelAtlas.n𝒜

namespace LabelAtlas

variable {G : Cover (g := g) (κ := κ) μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (LA : LabelAtlas G lab Wst p)

/-- almost every source is good at time `-j` (as `StratumCharts.PlaqueAtlas.earlyPt_mem_ae`) -/
theorem ae_goodAt (ν : Measure (unitAreaLocus A)) (hνM : ν (μ.support)ᶜ = 0)
    (hC : ∀ᵐ x ∂ν, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (j : ℕ) :
    ∀ᵐ ω ∂ν, ω ∈ goodAt G j := by
  have hM : ∀ᵐ x ∂ν, x ∈ μ.support := measure_eq_zero_iff_ae_notMem.1 hνM |>.mono
    fun x hx => by simpa using hx
  filter_upwards [hM, hC] with ω hω hCω
  refine ⟨hω, ?_⟩
  set q := G.sec (SL2.aSL (-(j : ℝ)) • ω)
  have hq : G.pr (SL2.aSL (j : ℝ) • q) = ω := by
    rw [G.pr_smul, G.pr_sec _ ((G.smul_mem_support_iff _ _).2 hω), smul_smul, SL2.aSL_mul,
      add_neg_cancel, SL2.aSL_zero, one_smul]
  have h1 := G.complete_τa (-(j : ℝ)) _ (hCω _ hq)
  rwa [← G.comp_a, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul] at h1

end LabelAtlas

end PlaqueLabel

end RationalBilliards
