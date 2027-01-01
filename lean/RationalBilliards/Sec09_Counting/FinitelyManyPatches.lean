/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.EarlierLabelsNull
import RationalBilliards.Sec09_Counting.PlaqueCubesOverCompacts

/-!
# Finitely many patches suffice at every visit

"Thus any inner point is covered …  A finite family suffices on the retained compact sets" (tex
2954). Here this is made uniform over the earlier laws `(a_{-j})_* ν`, which are not
invariant under the geodesic flow:

* `exists_compact_ret`: **the retention over a compact set of the base**: for every `ε > 0` a
  compact set `C` contains the earlier point outside mass `ε`, at every visit.  This is the
  retention which the density constant of Lemma 9.2 needs (`Sat10IncLaw.exists_const`,
  `Sat10IncFit.OuterConst`);
* `secIotaBdd_of_isometric`: `SecIotaBdd` holds for isometric section coordinates.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts StratumDisc2
open PlaqueLabel StageIncV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- the stage measure is at most a multiple of `ν` -/
lemma stageMeas_le {Z : Type} [MeasurableSpace Z] {lab : Z → Measure Z} {ν : Measure Z}
    {S : Set (Measure Z)} (E : Set Z) : stageMeas ν lab S E ≤ (ν (lab ⁻¹' S))⁻¹ * ν E := by
  rw [stageMeas, smul_apply, smul_eq_mul]
  exact mul_le_mul_right (Measure.restrict_le_self E) _

/-- **the retention over a compact set of the base, at every visit** (tex 2926–2932, 2368–2378):
from the uniform moment bound of the earlier laws, a compact set contains the earlier point outside
mass `ε` -/
theorem exists_compact_ret {ν : Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    (hS0 : ν (lab ⁻¹' S) ≠ 0) (F : unitAreaLocus A → ℝ≥0∞) (hFm : Measurable F)
    (hFc : ∀ ℓ : ℝ≥0∞, ℓ ≠ ⊤ → IsCompact {x | F x ≤ ℓ})
    (hmom : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ j : ℕ, ∫⁻ y, F y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ C : Set (unitAreaLocus A), IsCompact C ∧
      ∀ j : ℕ, stageMeas ν lab S {ω | SL2.aSL (-(j : ℝ)) • ω ∉ C} ≤ ε := by
  obtain ⟨C, hC, hCj⟩ := hmom
  set c := (ν (lab ⁻¹' S))⁻¹ with hc
  have hc1 : c ≠ ⊤ := ENNReal.inv_ne_top.2 hS0
  obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hε (ENNReal.mul_ne_top hc1 hC)
  have hk0 : (k : ℝ≥0∞) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hk
    exact absurd hk (not_lt.2 bot_le)
  refine ⟨{x | F x ≤ k}, hFc _ (ENNReal.natCast_ne_top k), fun j => ?_⟩
  have h2 : (k : ℝ≥0∞) * ν {ω | (k : ℝ≥0∞) ≤ F (SL2.aSL (-(j : ℝ)) • ω)} ≤ C := by
    refine le_trans ?_ (hCj j)
    rw [lintegral_map hFm (measurable_aSL j)]
    exact mul_meas_ge_le_lintegral (hFm.comp (measurable_aSL j)) _
  have h1 : {ω : unitAreaLocus A | SL2.aSL (-(j : ℝ)) • ω ∉ {x | F x ≤ (k : ℝ≥0∞)}} ⊆
      {ω | (k : ℝ≥0∞) ≤ F (SL2.aSL (-(j : ℝ)) • ω)} := by
    intro ω hω
    have h4 : ¬ F (SL2.aSL (-(j : ℝ)) • ω) ≤ (k : ℝ≥0∞) := hω
    exact (not_le.1 h4).le
  refine ((measure_mono h1).trans (stageMeas_le _)).trans ?_
  have h3 : (k : ℝ≥0∞) * (c * ν {ω | (k : ℝ≥0∞) ≤ F (SL2.aSL (-(j : ℝ)) • ω)}) ≤ k * ε := by
    calc (k : ℝ≥0∞) * (c * ν {ω | (k : ℝ≥0∞) ≤ F (SL2.aSL (-(j : ℝ)) • ω)})
        = c * (k * ν {ω | (k : ℝ≥0∞) ≤ F (SL2.aSL (-(j : ℝ)) • ω)}) := by ring
      _ ≤ c * C := by gcongr
      _ ≤ k * ε := hk.le
  exact (ENNReal.mul_le_mul_iff_right hk0 (ENNReal.natCast_ne_top k)).1 h3

/-- `SecIotaBdd` holds, with an absolute constant, when the section coordinates are isometric (tex
2207–2215: `Φ` is defined on `y^⊥ ⊂ V` itself) -/
theorem secIotaBdd_of_isometric (G : Cover (g := g) (κ := κ) μ)
    (hiso : ∀ b ∈ G.completeC, ∀ v, G.secι b v ⬝ᵥ G.secι b v = v ⬝ᵥ v) : SecIotaBdd G := by
  intro K _
  refine ⟨((G.V.dV - 1 : ℕ) : ℝ), fun q _ hq v => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  have h1 : G.secι (G.comp q) v l * G.secι (G.comp q) v l ≤ v ⬝ᵥ v := by
    rw [← hiso _ hq]
    exact Finset.single_le_sum (f := fun l => G.secι (G.comp q) v l * G.secι (G.comp q) v l)
      (fun l _ => mul_self_nonneg _) (Finset.mem_univ l)
  have h2 : v ⬝ᵥ v ≤ ((G.V.dV - 1 : ℕ) : ℝ) * (‖v‖ * ‖v‖) := by
    calc v ⬝ᵥ v ≤ ∑ _k : Fin (G.V.dV - 1), ‖v‖ * ‖v‖ := Finset.sum_le_sum fun k _ => by
          have h3 := norm_le_pi_norm v k
          rw [Real.norm_eq_abs] at h3
          calc v k * v k = |v k| * |v k| := (abs_mul_abs_self _).symm
            _ ≤ ‖v‖ * ‖v‖ := mul_le_mul h3 h3 (abs_nonneg _) (norm_nonneg _)
      _ = _ := by simp
  have h4 : ((G.V.dV - 1 : ℕ) : ℝ) ≤ ((G.V.dV - 1 : ℕ) : ℝ) * ((G.V.dV - 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_self _
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have h5 : 0 ≤ ‖v‖ * ‖v‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right h4 h5]

end Sat10Inc
end RationalBilliards
