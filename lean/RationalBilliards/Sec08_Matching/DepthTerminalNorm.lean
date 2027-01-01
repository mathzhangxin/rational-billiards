/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.FlatLineData

/-!
# The terminal norm of the depth

"At the terminal end use the norm of the projected quotient `F̄/Ḡ` in `(πY₂)^⊥/ℝπY₂` in a fixed
flat chart. … Outside the working terminal chart use a measurable bounded comparison with Hodge
norms" (tex 1946–1952). The terminal norm is a choice made before the flag data of a stage
(`FlagLabelIn.exists_withTerm`); `πY₂ = e^{-j} T_j πy_j` (`rows_abs_transport`, tex 1633).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat8Depth

open Dynamics Moduli StratumDisc2 Thm18 Thm18.StratumInputs StratumCharts StageChartsV2
  StageTestsV4 StageCodingV3
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **a terminal norm** (its logarithm): measurable, at bounded distance from the Hodge norm of the
terminal representative (tex 1950–1952) -/
def TermNorm (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1))
    (tF : unitAreaLocus A → ℝ) : Prop :=
  Measurable tF ∧ ∃ C : ℝ, ∀ x, |tF x - Real.log (eucl (I.wCan FI Fg Fk (τB FI x)))| ≤ C

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}
  {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- the flag data of the labels exist with every terminal norm -/
theorem FlagLabelIn.exists_withTerm {tF : unitAreaLocus A → ℝ} (h : TermNorm I FI Fg Fk tF)
    (T : FlagLabelIn I FI Fg Fk P Kr) {Q : (ℕ → Set (unitAreaLocus A)) → Prop} (hQ : Q T.H) :
    ∃ T' : FlagLabelIn I FI Fg Fk P Kr, T'.tF = tF ∧ Q T'.H :=
  ⟨{ T with tF := tF, htF := h.1, Ct := h.2.choose, hCt := h.2.choose_spec }, rfl, hQ⟩

/-- the planes `G` of the labels at the visits have the dimension of the flag -/
theorem FlagLabelIn.finrank_Gp (T : FlagLabelIn I FI Fg Fk P Kr) (j : ℕ) {x : unitAreaLocus A}
    (hx : x ∈ T.H j) : Module.finrank ℝ (T.Gp (PlaqueAtlasT.earlyPt P j x).1) = r := by
  obtain ⟨Q, -, e⟩ := T.hGp j x hx
  rw [e]
  exact finrank_range_of_isOrthProj Q.2.1 Q.2.2

/-- **`πY₂ = e^{-j} T_j πy_j`** (tex 1633: "`X = Tx/d` and `Y₂ = dTy`"), in the flat coordinates of
`𝒱_a` -/
theorem rows_abs_transport (G : Cover (g := g) (κ := κ) μ) (j : ℕ) {ω : unitAreaLocus A}
    (hω : ω ∈ G.good) : G.V.absP (rows G 0 ω).2 =
      Real.exp (-(j : ℝ)) • (flatTr G j 0 ω *ᵥ G.V.absP (rows G j ω).2) := by
  rw [(rows_transport G 0 j hω).1, map_smul, G.absP_ρ, mulVec_smul, smul_smul, ← Real.exp_add,
    mulVec_mulVec, flatTr, γint, ← G.ρabs_mul, inv_mul_cancel, G.ρabs_one, one_mulVec]
  simp

/-- the Hodge norm of a vector of `𝒱_a`, in the flat coordinates at the marked lift of `a_{-j} ω` -/
noncomputable def nHod (G : Cover (g := g) (κ := κ) μ) (j : ℕ) (ω : unitAreaLocus A)
    (u : Fin G.V.N → ℝ) : ℝ :=
  Real.sqrt (u ⬝ᵥ (G.hodgeG (G.sec (SL2.aSL (-(j : ℝ)) • ω)) *ᵥ u))

lemma nHod_nonneg (G : Cover (g := g) (κ := κ) μ) (j : ℕ) (ω : unitAreaLocus A)
    (u : Fin G.V.N → ℝ) : 0 ≤ nHod G j ω u := Real.sqrt_nonneg _

/-- **eq:FYGY for `G_Y` at a source `ω` and a visit `j`** (tex 2073–2077: `b_j ‖T_a^{-1}|_{G_Y}‖` is
small), in Hodge norms: `b_j ‖u‖_j ≤ γ₀ ‖T_{j,0} u‖_0` for `u` in the plane `G_j` of the label,
`b_j`
the quotient of the Hodge norms of the class of the terminal representative at the two ends,
`T_{j,0}` the flat transport to the terminal point -/
def GYSmall {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
    (T : FlagLabelIn I FI Fg Fk P Kr) (γ₀ : ℝ) (j : ℕ) (ω : unitAreaLocus A) : Prop :=
  ω ∈ T.H j → ∀ u ∈ T.Gp (PlaqueAtlasT.earlyPt P j ω).1,
    Real.exp (Real.log (eucl (I.wCan FI Fg Fk (τB FI ω))) - hodLog I FI Fg Fk j ω) *
      nHod I.G j ω u ≤ γ₀ * nHod I.G 0 ω (flatTr I.G j 0 ω *ᵥ u)

end Sat8Depth
end RationalBilliards
