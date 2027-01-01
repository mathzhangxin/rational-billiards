/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec05_Flags.SecondRowOnStratum
import RationalBilliards.Sec09_Counting.EarlierLawsDisintegration

/-!
# The canonical lifts are contracted at the compact backward hits

"every `v ∈ E_n` has a unique lift to `V` that decays in backward time" (Proposition 5.3 (iii), tex
1708–1710, 1735–1760): the harmonic norm of a vector of `Ê_k` decays along the backward orbit
(`ae_harmQ_ptLift`), and so does its flat length at the visits of a compact set (`ae_flat_ptLift`).
-/

open MeasureTheory Set Filter Matrix Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat13Com

open Dynamics Moduli StratumCharts StageChartsV2 StratumDisc2 Thm18 Thm18.StratumInputs
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle StageCodingV3 Sat10Inc

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the harmonic norm of a vector of `Ê_k` along the backward orbit** (tex 1738–1745) -/
theorem harmQ_ptLift (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {x : unitAreaLocus A}
    (hx : x ∈ I.G.good) (k L : ℕ) (u : Fin k → ℝ) :
    I.G.harmQ (SL2.aSL (-(L : ℝ)) • I.G.sec x) (I.ptLift FI Fl k (I.G.sec x) *ᵥ u) =
      (I.G.balCocycle (SL2.aSL (-(L : ℝ))) x *ᵥ (I.canonFrames FI Fl k x *ᵥ u)) ⬝ᵥ
        (I.G.balCocycle (SL2.aSL (-(L : ℝ))) x *ᵥ (I.canonFrames FI Fl k x *ᵥ u)) +
      kerCoord (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x) (I.canonFrames FI Fl k x) L u
          (I.G.relCocycle.lift x (I.canonFrames FI Fl k x) *ᵥ u) ⬝ᵥ
        kerCoord (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x) (I.canonFrames FI Fl k x) L u
          (I.G.relCocycle.lift x (I.canonFrames FI Fl k x) *ᵥ u) := by
  have hp : I.G.pr (I.G.sec x) = x := I.G.pr_sec x hx.2
  have h1 := L57R.hLr_EA I FI Fl hx hp k L u
  rw [StratumInputs.EA, ← Matrix.mulVec_mulVec, I.acM_mulVec] at h1
  rw [Cover.harmQ_eq_hLr, h1, RelPlanes.append_dot_append]
  congr 1
  have hrep : I.G.repElt (I.G.sec x) • I.G.sec x = I.G.sec x := by
    have := I.G.repElt_spec (p := I.G.sec x) (by rw [hp]; exact hx)
    rwa [hp] at this
  have hq' : (I.G.repElt (I.G.sec x) * I.G.deckElt (SL2.aSL (-(L : ℝ))) x) •
      I.G.sec (SL2.aSL (-(L : ℝ)) • x) = SL2.aSL (-(L : ℝ)) • I.G.sec x := by
    rw [mul_smul, I.G.deckElt_spec _ hx, I.G.deck_comm, hrep]
  rw [← hq', L57R.hodge_deck_dot, L57R.hL_bframe_dot]

/-- **every vector of `Ê_k` decays in backward time**, `1 ≤ k ≤ n` (Proposition 5.3 (iii), tex
1708–1710), in the harmonic norm, at almost every source.  Hypotheses: those of Theorem 1.10 and the
canonical flag -/
theorem ae_harmQ_ptLift [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgoodν : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ I.G.V.N - 2) :
    ∀ᵐ x ∂ν, ∀ u : Fin k → ℝ, Tendsto (fun L : ℕ =>
      I.G.harmQ (SL2.aSL (-(L : ℝ)) • I.G.sec x) (I.ptLift FI Fl k (I.G.sec x) *ᵥ u))
        atTop (𝓝 0) := by
  have hkN : k ≤ I.G.V.N - 2 := by omega
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨hm, hπ, hFU, -, -, hlift⟩ := hFl
  have hc := ae_relFrame_contraction I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF
    ⟨∅, Or.inl rfl⟩ O ν hU hgoodν Cb hCb (fun j a => hH a j) k hk hkN (hm k hkN) (hπ k hkN)
    (hFU k hkN)
  have hcf : ∀ x, I.canonFrames FI Fl k x = relFrame FI k (Fl k hkN) x := fun x => by
    simp only [StratumInputs.canonFrames, hkN, ↓reduceDIte]
  filter_upwards [hc, hlift] with x ⟨hxg, h1⟩ ⟨h2, _⟩ u
  obtain ⟨hlam, h3, -⟩ := h2 k hk h2k
  set lam := I.Λ k - I.Λ (k - 1) with hlamd
  have hl0 : 0 < lam := sub_pos.2 hlam
  have hexp : ∀ c B : ℝ, 0 < c → Tendsto (fun L : ℕ => Real.exp (-c * L) * B) atTop (𝓝 0) :=
    fun c B hc => by
      have h := ((Real.tendsto_exp_atBot.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc))).mul_const B)
      rw [zero_mul] at h
      exact h
  have hsum : Tendsto (fun L : ℕ => (I.G.balCocycle (SL2.aSL (-(L : ℝ))) x *ᵥ
        (I.canonFrames FI Fl k x *ᵥ u)) ⬝ᵥ
        (I.G.balCocycle (SL2.aSL (-(L : ℝ))) x *ᵥ (I.canonFrames FI Fl k x *ᵥ u)) +
      kerCoord (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x) (I.canonFrames FI Fl k x) L u
          (I.G.relCocycle.lift x (I.canonFrames FI Fl k x) *ᵥ u) ⬝ᵥ
        kerCoord (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x) (I.canonFrames FI Fl k x) L u
          (I.G.relCocycle.lift x (I.canonFrames FI Fl k x) *ᵥ u)) atTop (𝓝 0) := by
    rw [← add_zero (0 : ℝ)]
    refine Tendsto.add ?_ ?_
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (hexp lam ((I.canonFrames FI Fl k x *ᵥ u) ⬝ᵥ (I.canonFrames FI Fl k x *ᵥ u)) hl0)
        (Eventually.of_forall fun L => dotProduct_self_nonneg _) ?_
      filter_upwards [h1 (lam / 2) (by linarith)] with L hL
      have h4 := hL u
      rw [RelCocycle.segProd_stepA', Cover.relCocycle_A, ← hcf] at h4
      refine h4.trans (le_of_eq ?_)
      congr 2
      ring
    · have h5 : Tendsto (fun L : ℕ => kerCoord (I.G.relCocycle.stepA x) (I.G.relCocycle.stepC x)
          (I.canonFrames FI Fl k x) L u (I.G.relCocycle.lift x (I.canonFrames FI Fl k x) *ᵥ u))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (hexp (lam / 2) ‖u‖ (by linarith)) (Eventually.of_forall fun L => norm_nonneg _) ?_
        filter_upwards [h3 (lam / 2) (by linarith)] with L hL
        rw [hcf]
        refine (hL u).trans (le_of_eq ?_)
        congr 2
        ring
      have h6 := ((Continuous.dotProduct (continuous_id (X := Fin I.G.V.r → ℝ))
        continuous_id).tendsto 0).comp h5
      rw [id_eq, zero_dotProduct] at h6
      exact h6
  exact hsum.congr fun L => (harmQ_ptLift I FI Fl hxg k L u).symm

/-- the return element carries `a_{-j} s(ω)` to the marked earlier point -/
lemma γret_smul (G : Cover (g := g) (κ := κ) μ) {ω : unitAreaLocus A} (hω : ω ∈ G.good) (j : ℕ) :
    γret G j ω • SL2.aSL (-(j : ℝ)) • G.sec ω = secAtJ G j ω := by
  have hgj : SL2.aSL (-(j : ℝ)) • ω ∈ G.good := (G.smul_mem_good_iff _ _).2 hω
  have e1 := G.deckElt_spec (SL2.aSL (j : ℝ)) hgj
  have e2 : SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • ω = ω := by
    rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  rw [e2] at e1
  have e3 : γret G j ω • G.sec ω = SL2.aSL (j : ℝ) • secAtJ G j ω := e1
  rw [G.deck_comm, e3, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]

/-- **the flat length of a transported vector of `Ê_k` at the visits of a compact set** (tex 812,
1708–1710, 4140–4147): for every `δ > 0` it is at most `δ` from some visit on, at the visits whose
marked earlier point lies in `Lc` -/
theorem ae_flat_ptLift [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgoodν : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) (hFl : I.IsCanonFlag FI ν Fl)
    {k : ℕ} (hk : 0 < k) (h2k : 2 * k ≤ I.G.V.N - 2) {Lc : Set I.G.Mt} (hLc : IsCompact Lc) :
    ∀ᵐ x ∂ν, ∀ u : Fin k → ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j : ℕ in atTop, secAtJ I.G j x ∈ Lc →
      eucl (I.G.ρ (γret I.G j x) (I.ptLift FI Fl k (I.G.sec x) *ᵥ u)) ≤ δ := by
  obtain ⟨C, hC, hcmp⟩ := I.G.harmQ_comparable_on_compact Lc hLc
  filter_upwards [hgoodν, ae_harmQ_ptLift I FI hg hκ x₀ hμ herg hsupp hdich huniq O ν hgoodν hU
    hheight Fl hFl hk h2k] with x hx h u δ hδ
  set c : ℝ := δ ^ 2 / (C * (I.G.V.dV + 1)) with hc
  have hc0 : 0 < c := by positivity
  filter_upwards [(h u).eventually (gt_mem_nhds hc0)] with j hj hq
  set v := I.ptLift FI Fl k (I.G.sec x) *ᵥ u
  have h1 := (hcmp _ hq (I.G.ρ (γret I.G j x) v)).1
  rw [← γret_smul I.G hx j, I.G.harmQ_deck] at h1
  have h2 : ‖I.G.ρ (γret I.G j x) v‖ ^ 2 ≤ C * c := h1.trans (by gcongr)
  have h3 : I.G.ρ (γret I.G j x) v ⬝ᵥ I.G.ρ (γret I.G j x) v ≤
      I.G.V.dV * ‖I.G.ρ (γret I.G j x) v‖ ^ 2 := by
    rw [dotProduct]
    calc _ ≤ ∑ _i : Fin I.G.V.dV, ‖I.G.ρ (γret I.G j x) v‖ ^ 2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← abs_mul_abs_self, ← sq]
            exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm _ i) 2
      _ = _ := by simp
  refine Real.sqrt_le_iff.2 ⟨hδ.le, h3.trans ?_⟩
  calc (I.G.V.dV : ℝ) * ‖I.G.ρ (γret I.G j x) v‖ ^ 2 ≤ (I.G.V.dV + 1) * (C * c) :=
        mul_le_mul (by linarith) h2 (sq_nonneg _) (by positivity)
    _ = δ ^ 2 := by rw [hc]; field_simp

end Sat13Com
end RationalBilliards
