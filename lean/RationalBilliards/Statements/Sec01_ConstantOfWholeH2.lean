/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec01_ConstantOfOneComponent
import RationalBilliards.Sec01_Theorems.H2OneComponent

/-!
# Remark 1.5 (4): `10/π²` is the constant of the stratum `H(2)`

Paper v14, tex 368–371.  `Statements/Sec01_ConstantOfH2.lean` and
`Statements/Sec01_ConstantOfOneComponent.lean` prove that `10/π²` is the cylinder Siegel–Veech
constant of the component of `H(2)` that contains the L-shaped surfaces.  Here it is proved that
`H(2)` has no other component.

* `lX_mem`: every finite level cover of a component of `H(2)` contains all L-shaped surfaces;
* **`h2_connected`**: it contains every translation surface of area one with one double zero.  This
  is the content; that the cover itself is connected is part of its definition;
* `h2_path`: any two such surfaces are the ends of a path of such surfaces;
* **`remark_1_5_4_H2`**: the constant of `H(2)` is `10/π²`, for every such level cover.

That `H(2)` is connected is part of the theorem of Kontsevich and Zorich on the components of the
strata; it is proved here, not cited (`OneH2.exists_lX`, `Sec01_Theorems/H2OneComponent.lean`):
every component contains a square-tiled surface whose period lattice is `ℤ²`, and the
`SL(2, ℤ)`-orbit of such a surface contains an L-shaped one.

No `sorry`; `lX_mem`, `h2_connected` and `h2_path` use no axiom of the project; the axioms of
`remark_1_5_4_H2` are those of `remark_1_5_4_stratum`.
-/

open MeasureTheory Set Filter Topology Dynamics Function
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Paper

open Moduli Sec13 Sat13 Sat18Cnt Sat19 Generic

/-- Every finite level cover `P` of a component of `H(2)` contains the L-shaped surface `lX a b` of
area one, for all `0 < a, b < 1`. -/
theorem lX_mem (P : StratumPt 2 (![2] : Fin 1 → ℕ)) {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb : 0 < b) (hb1 : b < 1) :
    ∃ y : unitAreaLocus P.A, StratumPt.IsPt (lX ha ha1 hb hb1) (P.at y) := by
  obtain ⟨a₀, b₀, h1, h2, h3, h4, y₀, hy₀⟩ := OneH2.exists_lX P
  exact lX_one_component h1 h2 h3 h4 (P := P.at y₀) hy₀ ha ha1 hb hb1

/-- **The stratum `H(2)` is connected** (used in the paper in "the stratum `H(2)`", tex 370–371).

Let `P` be any finite level cover of a component of the stratum of the surfaces of genus two with
one double zero.  Then its locus of area one is connected, and every translation structure `β` of
area one with one double zero, on any compact connected smooth surface `T₀`, is one of its points:
there is a homeomorphism of the surfaces that is `C¹` off the zero and carries one form to the other
(`Sec13.Realizes`).

The first clause is part of the definition of a level cover (`IsAbelianStratum`) and holds for every
stratum; the content is the second clause: one component has all the surfaces.

So the surfaces of `H(2)` of area one are the image of one connected space, whatever component is
taken.  Two level covers of `H(2)` have the same surfaces; it is not said that they are isomorphic
as covers.  The genus of `T₀` is not a hypothesis; it
is two by Euler's formula `2 g - 2 = 2`.  A level cover `P` exists
(`remark_1_5_4_one_component`). -/
theorem h2_connected (P : StratumPt 2 (![2] : Fin 1 → ℕ)) :
    ConnectedSpace (unitAreaLocus P.A) ∧
    ∀ (T₀ : Type) [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
      [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] (q₀ : Fin 1 → T₀)
      (β : TranslationStructure T₀ q₀ (![2] : Fin 1 → ℕ)), flatArea β = 1 →
      ∃ y : unitAreaLocus P.A, Realizes P.𝔐 (y : P.X) β := by
  refine ⟨P.str.connected_unitArea, fun T₀ _ _ _ _ _ _ q₀ β hβ => ?_⟩
  let Z : MarkedSurface :=
    { T₀ := T₀, m := 1, κ := ![2], q₀ := q₀, β := β
      inj := fun i j _ => Subsingleton.elim i j, pos := le_rfl, area := hβ }
  obtain ⟨g, P', hP'⟩ := strataFacts Z
  obtain rfl : g = 2 := by
    have h1 : IsAdmissibleAbelianStratum g (![2] : Fin 1 → ℕ) := P'.admissible
    have h2 := h1.2.2
    simp at h2
    omega
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨y₁, hy₁⟩ := lX_mem P' h0 h1 h0 h1
  obtain ⟨y₂, hy₂⟩ := lX_mem P h0 h1 h0 h1
  exact realizes_transfer (P₁ := P') (P₂ := P) hy₁ hy₂ hP'

/-- The area-one locus of a level cover of `H(2)` is path connected. -/
theorem h2_pathConnected (P : StratumPt 2 (![2] : Fin 1 → ℕ)) :
    PathConnectedSpace (unitAreaLocus P.A) := by
  have hc : ConnectedSpace P.X := connected_cone (g := 2) (κ := (![2] : Fin 1 → ℕ)) (A := P.A)
  have hl : LocallyPathConnectedSpace P.X :=
    ChartedSpace.locallyPathConnectedSpace (PeriodSpace (abelianPeriodDim 2 1)) P.X
  have hX : PathConnectedSpace P.X := pathConnectedSpace_iff_connectedSpace.2 hc
  have := P.str.periodManifold.isQuadraticConeScaling
  have hf : Continuous fun x : P.X => ((radialConeHomeomorph P.A).symm x).2 :=
    continuous_snd.comp (radialConeHomeomorph P.A).symm.continuous
  refine Function.Surjective.pathConnectedSpace (f := fun x : P.X =>
    ((radialConeHomeomorph P.A).symm x).2) (fun y => ?_) hf
  exact ⟨radialConeHomeomorph P.A (⟨1, one_pos⟩, y),
    congrArg Prod.snd ((radialConeHomeomorph P.A).symm_apply_apply _)⟩

/-- **Any two translation surfaces of area one with one double zero are the ends of a path** in the
area-one locus of any level cover `P` of `H(2)`: "`H(2)` is connected", without mention of
components. -/
theorem h2_path (P : StratumPt 2 (![2] : Fin 1 → ℕ))
    {T₀ T₁ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
    [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
    [TopologicalSpace T₁] [T2Space T₁] [CompactSpace T₁] [ConnectedSpace T₁]
    [ChartedSpace ℂ T₁] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₁]
    {q₀ : Fin 1 → T₀} {q₁ : Fin 1 → T₁} (β : TranslationStructure T₀ q₀ (![2] : Fin 1 → ℕ))
    (γ : TranslationStructure T₁ q₁ (![2] : Fin 1 → ℕ)) (h : flatArea β = 1)
    (h' : flatArea γ = 1) :
    ∃ (x y : unitAreaLocus P.A) (_ : Path x y),
      Realizes P.𝔐 (x : P.X) β ∧ Realizes P.𝔐 (y : P.X) γ := by
  have := h2_pathConnected P
  obtain ⟨x, hx⟩ := (h2_connected P).2 _ _ β h
  obtain ⟨y, hy⟩ := (h2_connected P).2 _ _ γ h'
  exact ⟨x, y, PathConnectedSpace.somePath _ _, hx, hy⟩

/-- **Remark 1.5 (4), last sentence** (tex 370–371): `10/π²` is "the cylinder Siegel–Veech constant
… of the stratum `H(2)` [EMZ03, Example 14.7]".

Let `P` be any finite level cover of a component of `H(2)`, the stratum of the surfaces of genus two
with one double zero.  There is exactly one Masur–Veech probability measure `ν` on its points of
area one (`Generic.IsMasurVeech`; Lebesgue measure in period coordinates by
`Generic.exists_cone_eq`), and `c_cyl = 10/π²` for its image on the stratum; `ccyl` is defined by
`π c_cyl(ν) = ∫ N_Y(1) dν(Y)` (tex 286–290).  Such a `P` exists.

*Differences from the paper.*  The paper quotes the constant; here it is proved, from the other
cited theorems (all 12 axioms of the project).  "The stratum" is a finite level cover of one of its
components; that `H(2)` has only one component is `h2_connected`. -/
theorem remark_1_5_4_H2 : Nonempty (StratumPt 2 (![2] : Fin 1 → ℕ)) ∧
    ∀ P : StratumPt 2 (![2] : Fin 1 → ℕ),
      (∃! ν : Measure (unitAreaLocus P.A), IsMasurVeech 2 (![2] : Fin 1 → ℕ) ν) ∧
      ∀ ν : Measure (unitAreaLocus P.A), IsMasurVeech 2 (![2] : Fin 1 → ℕ) ν →
        ccyl (ν.map P.𝔐.proj) (cylN P.𝔐) = ENNReal.ofReal (10 / π ^ 2) := by
  have h0 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  have h := remark_1_5_4_stratum h0 h1 h0 h1
  refine ⟨⟨h.1.choose⟩, fun P => ?_⟩
  obtain ⟨y, hy⟩ := lX_mem P h0 h1 h0 h1
  exact h.2 (P.at y) hy

end Paper
end RationalBilliards
