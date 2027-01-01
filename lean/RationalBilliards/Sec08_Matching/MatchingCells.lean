/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteExperiment

/-!
# The matching cells of the patch experiments

Section 8.1 (tex 2862–2905) and "form the hit processes and the integers (8.4) separately in a
finite family of cube patches" (tex 3683). The matching integers computed from two hit processes
differ by a bounded amount (`abs_mjOf_sub_le`); a drawn partner lies in the fibre of the matching
rule almost surely (`ae_expKernel_fiber`, tex 2903–2904).
-/

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat6Cell

open Dynamics Moduli StratumCharts StageChartsV2 StageCodingV3 StratumSkel StratumDisc
  StratumDisc2 ExperimentCore DiscreteAssembly StratumExp Thm18 Thm18.StratumInputs ChartRestStage
  PatchCharts
  DiscreteBuilder21 DiscreteBuilder24

/-! ## 1. Two matching integers of the same visit -/

/-- **The matching integers computed from two hit processes differ by at most one** (both satisfy
`0 ≤ W_j - m < 2`, tex 2866, 2977) -/
theorem abs_mjOf_sub_le {X : Type} (W : ℕ → X → ℝ) (Bst : ℝ) (Hs Hs' : ℕ → Set X) (N j : ℕ)
    (ω : X) : |mjOf W Bst Hs N j ω - mjOf W Bst Hs' N j ω| ≤ 1 := by
  obtain ⟨h1, h2⟩ := mjOf_spec W Bst Hs N j ω
  obtain ⟨h3, h4⟩ := mjOf_spec W Bst Hs' N j ω
  have h5 : ((mjOf W Bst Hs N j ω - mjOf W Bst Hs' N j ω : ℤ) : ℝ) < 2 := by
    push_cast; linarith
  have h6 : (-2 : ℝ) < ((mjOf W Bst Hs N j ω - mjOf W Bst Hs' N j ω : ℤ) : ℝ) := by
    push_cast; linarith
  have h7 : mjOf W Bst Hs N j ω - mjOf W Bst Hs' N j ω < 2 := by exact_mod_cast h5
  have h8 : -2 < mjOf W Bst Hs N j ω - mjOf W Bst Hs' N j ω := by exact_mod_cast h6
  rw [abs_le]
  constructor <;> omega

/-! ## 2. The fibre statement of the kernels of the experiment -/

/-- **"Conditional support on the exact fiber"** (tex 2903–2904) at almost every label, for all
integers at once: the kernel `K_m(a, ·)` is carried by the labels with the bin of `a` -/
theorem ae_expKernel_fiber {𝒜 𝒲 : Type} [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜] [Nonempty 𝒜]
    [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] (L : Measure 𝒜) [IsFiniteMeasure L]
    (ψ : ℤ → 𝒜 → 𝒲) (hψ : ∀ m, Measurable (ψ m)) :
    ∀ᵐ a ∂L, ∀ m, ∀ᵐ a' ∂(expKernel L ψ hψ (m, a)), ψ m a' = ψ m a :=
  ae_all_iff.2 fun m => Measure.ae_ae_of_ae_compProd (ae_matchKernel_fiber L (hψ m))

/-- the fibre statement of one patch at a hit off the exceptional set, for bins `ψ` that refine
the bins `ψg` of the stage at all integers within one of the prescribed one; the kernel of the
patch is `K_m(a, ·)` with the labels transported by `gl` (`PatchBranchIn.hκ`) -/
theorem fiber_of_refines {𝒜 𝒲 Pt Bin : Type} [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
    [Nonempty 𝒜] [MeasurableSpace 𝒲] [StandardBorelSpace 𝒲] [MeasurableSpace Pt]
    [MeasurableSpace Bin] [MeasurableEq Bin]
    (L : Measure 𝒜) [IsFiniteMeasure L] (ψ : ℤ → 𝒜 → 𝒲) (hψ : ∀ m, Measurable (ψ m))
    (gl : 𝒜 → Pt) (hgl : Measurable gl) (ψg : ℤ → Pt → Bin) (hψg : ∀ m, Measurable (ψg m))
    (href : ∀ m m' a a', |m' - m| ≤ 1 → ψ m a' = ψ m a → ψg m' (gl a') = ψg m' (gl a))
    {m : ℤ} {a : 𝒜} (hoff : ∀ᵐ a' ∂(expKernel L ψ hψ (m, a)), ψ m a' = ψ m a) :
    ∀ᵐ b ∂((expKernel L ψ hψ).map gl (m, a)), ∀ m', |m' - m| ≤ 1 → ψg m' b = ψg m' (gl a) := by
  rw [ae_all_iff]
  intro m'
  by_cases h : |m' - m| ≤ 1
  · rw [Kernel.map_apply _ hgl, ae_map_iff hgl.aemeasurable]
    · filter_upwards [hoff] with a' ha' _
      exact href m m' a a' h ha'
    · by_cases h' : |m' - m| ≤ 1
      · simp only [h', forall_const]
        exact measurableSet_eq_fun (hψg m') measurable_const
      · simp [h']
  · exact Eventually.of_forall fun b hb => absurd hb h

/-! ## 3. The field `hκcell` -/

section Stage

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **`StageRestGB24.hκcell` from the patch layer.**  Hypotheses:
* `hgl` (D): the global label of the patch label of a hit is the label of the source (the field
  `hglS` of the builder);
* `hfib`: the kernel of the patch at a hit is carried by the labels with the stage bins of the
  source at all integers within one of the patch integer (from `fiber_of_refines` and
  `PatchBranchIn.hκ`);
* `hfirst` (D, Definition 9.1(c)(1), tex 3600–3601, "including the choice among overlaps"): a
  realized message names a patch only when its source is hit by that patch and by no earlier one
  (the message carries the selected patch). -/
theorem hκcell_of_patches {I : StratumInputs 𝔐 μ}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν] (hνM : ν (μ.support)ᶜ = 0)
    (hνC : ∀ᵐ x ∂ν, ∀ q : I.G.Mt, I.G.pr q = x → I.G.comp q ∈ I.G.completeC)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    [Fact (ν (lab ⁻¹' S) ≠ 0)] {W : ℕ → unitAreaLocus A → ℝ} {Bst : ℝ} {C : CodeIn P}
    (CI : ChartRestIn P (stageMeas ν lab S) W Bst C)
    (sel : ℕ → ℕ → (ℕ × P.𝒜) × (Fin p → ℝ) → ℕ)
    (M : PatchMsg (Pt := ℕ × P.𝒜) W Bst
      (fun j => (stageCR P ν hνM hνC lab S CI.toV2).Hs j ∩ lblG0 ν P C lab)
      (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel)) lab p ((ℕ × P.𝒜) × (Fin p → ℝ)))
    (gl : Fin M.Kp → M.𝒜p → ℕ × P.𝒜)
    (hgl : ∀ i j ω, ω ∈ patchHs (M.ιp i) (M.Hcp i) j →
      gl i (M.ιp i j ω).1 = ((stageCR P ν hνM hνC lab S CI.toV2).ι j ω).1)
    (hfib : ∀ i N j ω, ω ∈ patchHs (M.ιp i) (M.Hcp i) j →
      ∀ᵐ b ∂(M.κp i N j (M.v i N j ω)), ∀ m', |m' - (M.v i N j ω).1| ≤ 1 →
        C.ψS N j m' b = C.ψS N j m' (gl i (M.v i N j ω).2))
    (hfirst : ∀ N j (ζ ω : unitAreaLocus A) i w, lab ω = lab ζ →
      ω ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j →
      M.binP N j ζ (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω) = some (i, w) →
      ω ∈ patchHs (M.ιp i) (M.Hcp i) j ∧ ∀ i' < i, ω ∉ patchHs (M.ιp i') (M.Hcp i') j) :
    ∀ N j (ζ ω : unitAreaLocus A), lab ω = lab ζ → ω ∈ lblG0 ν P C lab →
      ω ∈ (stageCR P ν hνM hνC lab S CI.toV2).Hs j →
      ∀ᵐ a ∂(M.κm N ζ j (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω)),
        a ∈ sameCell C lab N j ζ
          (msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω) := by
  intro N j ζ ω hl hG hH
  have hbin := hbin24 P ν hνM hνC lab S CI sel N j ζ ω ⟨⟨hl, hG⟩, hH⟩
  set mc := msgS (stageCR P ν hνM hνC lab S CI.toV2) (cellX C sel) N j ω with hmc
  rcases hB : M.binP N j ζ mc with _ | ⟨i, w⟩
  · have e : M.κm N ζ j mc = 0 := by simp [PatchMsg.κm, hB]
    rw [e]
    exact ae_zero.symm ▸ eventually_bot
  · obtain ⟨hi, hlt⟩ := hfirst N j ζ ω i w hl hH hB
    have h1 := M.hbinP N j ζ i ω hl ⟨hH, hG⟩ hi hlt
    have e : M.κm N ζ j mc = M.κp i N j (M.v i N j ω) := by
      rw [PatchMsg.κm, hmc, h1]
      rfl
    rw [e]
    filter_upwards [hfib i N j ω hi] with b hb
    have hb' := hb mc.1 (abs_mjOf_sub_le W Bst _ _ N j ω)
    have e2 : gl i (M.v i N j ω).2 = ((stageCR P ν hνM hνC lab S CI.toV2).ι j ω).1 := hgl i j ω hi
    rw [e2] at hb'
    show C.ψS N j mc.1 b = binOfX C lab N j ζ mc
    rw [hb', hbin]
    rfl

end Stage

end Sat6Cell
end RationalBilliards
