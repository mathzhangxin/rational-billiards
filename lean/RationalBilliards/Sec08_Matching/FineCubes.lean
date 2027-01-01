/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.ReplacementHistory

/-!
# The fine cubes over a compact restriction

Paper, tex 2943-2957: "The entire closed cube has a fixed margin inside the chart"; "A finite
family suffices on the retained compact sets, using frame patches of compact closure".

`exists_side_ret`: for an admissible compact restriction `Kr` (`RetReg`) there are a compact set
`Kb` of regular marked points and a side `L₀` such that, for the atlas with aligned cubes of any
side `L ≤ L₀`, every visit read in `Kr` lies in a whole cube over `Kb`.  `exists_patches_ret`: the
same for the sides `L/(n+1)` and every finite Borel partition of the labels.  With this the choices
of the patches of a discrete stage (side, compact set, whole cubes, cover of the compact
restriction) can be met together.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat14Com

open Sat10Inc Sat11Com
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 PatchCharts StageCodingV3 StageTestsV4 MixedCase

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **the cubes of small side that meet a compact set of regular points lie in one compact set of
regular points** (tex 2943-2955) -/
theorem exists_side_cube (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G) {K : Set I.G.Mt}
    (hK : IsCompact K) (hKf : K ⊆ interior (fdom I.G)) (D : AtlasData I.G lab Wst p) :
    ∃ Kb : Set I.G.Mt, IsCompact Kb ∧ Kb ⊆ interior (fdom I.G) ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ (L : ℝ) (hL : 0 < L), L ≤ L₀ → ∀ q ∈ K, I.G.comp q ∈ I.G.completeC →
        (withSide D L hL).codeOf q ∈ cubesIn (withSide D L hL) Kb := by
  obtain ⟨Kb, hKb, hKb1, hKb2⟩ := exists_compact_between hK isOpen_interior hKf
  obtain ⟨δ, hδ, hmar⟩ := exists_margin_sub I.G I7.continuous_Φ hK isOpen_interior hKb1
  obtain ⟨c, hcι⟩ := hι _ hK
  have hd : 0 < |c| * p + 1 := by positivity
  refine ⟨Kb, hKb, hKb2, δ / (|c| * p + 1), div_pos hδ hd, fun L hL hLL q hx hq => ?_⟩
  set D' := withSide D L hL with hD'
  have key : ∀ z ∈ Ib p, (cubeReadD D').ev (D'.codeOf q, z) ∈ Kb := fun z hz => by
    have h1 : D'.wq q + sh (D'.frq q) L (z - D'.zq q) =
        (D'.codeOf q).2.1 + D'.Lsec (D'.codeOf q) z := by
      have h2 : D'.w0q q + sh (D'.frq q) L (D'.zq q) = D'.wq q := D'.w0q_add
      have h3 : D'.Lsec (D'.codeOf q) z = sh (D'.frq q) L z := by
        rw [D'.Lsec_apply, D'.frm_codeOf hq]; rfl
      rw [h3, ← h2, sh_sub]
      show _ = D'.w0q q + _
      abel
    show I.G.Φ (D'.cmpOf (D'.codeOf q)) ((D'.codeOf q).2.1 + D'.Lsec (D'.codeOf q) z) ∈ _
    rw [← h1, D'.cmpOf_codeOf]
    refine interior_subset (hmar _ hq _ (by rw [EnlIn.Φ_wq D' hq]; exact hx) _ ?_)
    have h4 := hcι _ hx hq (sh (D'.frq q) L (z - D'.zq q))
    have h5 := EnlIn.norm_sh_le
      (norm_le_one_of_orth (D'.F.orth (lab (I.G.pr q)) (I.G.comp q))) hL.le
      (abs_sub_le_one' hz fun k _ => D'.zq_mem q k)
    have h6 : L * (|c| * p + 1) ≤ δ := (le_div_iff₀ hd).1 hLL
    calc _ ≤ c * ‖sh (D'.frq q) L (z - D'.zq q)‖ := h4
      _ ≤ |c| * (L * p) := mul_le_mul (le_abs_self c) h5 (norm_nonneg _) (abs_nonneg _)
      _ ≤ δ := by nlinarith
  have he : {z | z ∈ Ib p ∧ (cubeReadD D').ev (D'.codeOf q, z) ∉ fdom I.G} = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hz.2 (interior_subset (hKb2 (key z hz.1)))
  have he' : {z | z ∈ Ib p ∧ (cubeReadD D').ev (D'.codeOf q, z) ∉ Kb} = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hz.2 (key z hz.1)
  refine ⟨⟨by show D'.cmpOf (D'.codeOf q) ∈ _; rw [D'.cmpOf_codeOf]; exact hq, ?_⟩, ?_⟩
  · rw [he, measure_empty]
  · rw [he', measure_empty]

/-- a visit read in an admissible compact restriction has its marked lift in the compact set of the
restriction -/
lemma secAtJ_mem_of_retReg {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {P : PlaqueAtlas I.G Wf p} {K₀ : Set (P.𝒜 × (Fin p → ℝ))} {K : Set I.G.Mt}
    (hKf : K ⊆ interior (fdom I.G)) {j : ℕ} {ω : unitAreaLocus A} (hg : ω ∈ goodAt I.G j)
    (h : PlaqueAtlasT.earlyPt P j ω ∈
      PlaqueAtlasT.untime P ⁻¹' (K₀ ∩ {y | I.G.pr (P.plaqueEv y) ∈ I.G.pr '' K})) :
    secAtJ I.G j ω ∈ K := by
  obtain ⟨-, h2⟩ := h
  have h3 : I.G.pr (P.plaqueEv (P.earlyPt j ω)) ∈ I.G.pr '' K := h2
  rw [P.plaqueEv_earlyPt hg] at h3
  obtain ⟨q, hq, e⟩ := h3
  have hf : I.G.sec (I.G.pr q) = q := interior_subset (hKf hq)
  have e2 : I.G.pr (I.G.sec (SL2.aSL (-(j : ℝ)) • ω)) = SL2.aSL (-(j : ℝ)) • ω :=
    pr_secAtJ (I := I) hg
  rw [e2] at e
  show I.G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ K
  rw [← e, hf]
  exact hq

/-- **the fine cubes over a compact restriction** (tex 2943-2957) -/
theorem exists_side_ret (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} (hKr : RetReg (atl D Wf) Kr) :
    ∃ Kb : Set I.G.Mt, IsCompact Kb ∧ Kb ⊆ interior (fdom I.G) ∧ ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ (L : ℝ) (hL : 0 < L), L ≤ L₀ → ∀ (j : ℕ) (ω : unitAreaLocus A), ω ∈ goodAt I.G j →
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr →
        (PlaqueAtlasT.earlyPt (atl (withSide D L hL) Wf) j ω).1.2 ∈
          cubesIn (withSide D L hL) Kb := by
  obtain ⟨K₀, K, -, hK, hKf, rfl⟩ := hKr
  obtain ⟨Kb, hKb, hKb2, L₀, h0, h⟩ := exists_side_cube I7 hι hK hKf D
  refine ⟨Kb, hKb, hKb2, L₀, h0, fun L hL hLL j ω hg hω => ?_⟩
  have h1 := h L hL hLL _ (secAtJ_mem_of_retReg hKf hg hω) hg.2
  have h2 := congrArg (fun x : (ℕ × Code I.G) × (Fin p → ℝ) => x.1.2)
    (earlyPt_eq (D := withSide D L hL) (Wf := Wf) hg)
  exact Set.mem_of_eq_of_mem h2 h1

/-- **the choices of the patches of a discrete stage can be met together** (tex 2943-2957): for
every finite Borel partition `B` of the labels there are a
side `L/(n+1)`, for every larger `n` too, and a
compact set `Kb` of regular points such that the sets `B i ∩ cubesIn Kb` are Borel sets of labels of
whole cubes over `Kb` and cover the visits read in `Kr` -/
theorem exists_patches_ret (I7 : Sec7Inputs I.G) (hι : SecIotaBdd I.G)
    (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} (hKr : RetReg (atl D Wf) Kr) :
    ∃ Kb : Set I.G.Mt, IsCompact Kb ∧ Kb ⊆ interior (fdom I.G) ∧ ∃ n₀ : ℕ, ∀ n, n₀ ≤ n →
      ∀ D' : AtlasData I.G lab Wst p, D' = withSide D (D.L / ((n + 1 : ℕ) : ℝ))
          (div_pos D.hL (Nat.cast_pos.2 n.succ_pos)) →
      ∀ {Kp : ℕ} (B : Fin Kp → Set (Code I.G)), (∀ i, MeasurableSet (B i)) → ⋃ i, B i = univ →
        (∀ i, MeasurableSet (B i ∩ cubesIn D' Kb)) ∧ (∀ i, B i ∩ cubesIn D' Kb ⊆ cubesIn D' Kb) ∧
        ∀ (j : ℕ) (ω : unitAreaLocus A), ω ∈ goodAt I.G j →
          PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr →
          (PlaqueAtlasT.earlyPt (atl D' Wf) j ω).1.2 ∈ ⋃ i, B i ∩ cubesIn D' Kb := by
  obtain ⟨Kb, hKb, hKb2, L₀, h0, h⟩ := exists_side_ret I7 hι D Wf hKr
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (D.L / L₀)
  refine ⟨Kb, hKb, hKb2, n₀, ?_⟩
  rintro n hn D' rfl Kp B hB hBu
  refine ⟨fun i => (hB i).inter (measurableSet_cubesIn _ hKb.measurableSet),
    fun i => inter_subset_right, fun j ω hg hω => ?_⟩
  have hL : D.L / ((n + 1 : ℕ) : ℝ) ≤ L₀ := by
    rw [div_le_iff₀ (Nat.cast_pos.2 n.succ_pos), mul_comm, ← div_le_iff₀ h0]
    exact hn₀.trans (Nat.cast_le.2 (hn.trans n.le_succ))
  have h1 := h _ (div_pos D.hL (Nat.cast_pos.2 n.succ_pos)) hL j ω hg hω
  rw [← iUnion_inter, hBu, univ_inter]
  exact h1

end Sat14Com
end RationalBilliards
