/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.DepthOnPatch

/-!
# The terminal ends of the depth comparison on a patch

`EndBd`: the bounds at the terminal points of a compact set that the depth comparison uses (tex
1948–1952, 3154–3165); `PatchDepthLow`: the depth comparison on a patch from them (tex 1940–1968,
3146–3211).
-/

open Metric Matrix MeasureTheory Set
open scoped Pointwise ENNReal NNReal

namespace RationalBilliards
namespace Sat11Depth

open StageChartsV2 Sat8Depth DiscreteBuilder24 StratumDisc StratumSkel DiscreteLoss PatchCharts
  ProbabilityTheory

variable {X Pt : Type} [MeasurableSpace X] [MeasurableSpace Pt] {n : ℕ}
variable {𝒜 Xs Y : Type} [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs]
  [MeasurableSpace Y] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}
  {ι : ℕ → X → 𝒜 × Xs} {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X}
  {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt} {Φ : ℕ → ℕ → X × Pt → Y} {τ : ℕ → X → Y} {Rs : ℕ → Set X}
  {qd : ℕ → X → ℝ} {Cq : ℝ} {j₀ : ℕ}

/-- **the bounds at the terminal points of `Ct`** (tex 1948–1952, 3154–3165), in the flat frame of
the
marked lift, for the line data `L`, the logarithm `tF` of the terminal norm, the second rows `yr`
    and
the Hodge norms `nH`: a conclusion on the stage (`Sat14Disc.exists_endC`) -/
def EndBd (L : FlatLineIn X Pt n) (tF : X → ℝ) (yr : ℕ → X → Fin n → ℝ)
    (nH : ℕ → X → (Fin n → ℝ) → ℝ) (Ct : Set X) (C : ℝ≥0) : Prop :=
  ∀ ω ∈ L.H 0, ω ∈ Ct → (∀ u, nH 0 ω u ≤ C * eucl u) ∧ eucl (L.v 0 ω) ≤ C * Real.exp (tF ω) ∧
    1 ≤ C * eucl (yr 0 ω) ∧ ∀ u ∈ L.Gp (L.lbl 0 ω), ∀ t : ℝ,
      eucl u + eucl (t • yr 0 ω) ≤ C * eucl (u + t • yr 0 ω)

/-- **Data for the depth comparison on a patch** (tex 1940–1968, 3146–3211), see the head of the
file.  `Ct`: the terminal set of the stage; `Cf`, `Ce`: the constants of the comparisons at the
hits of the patch and at the terminal ends, proved and given to the prover. -/
structure PatchDepthLow (B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀)
    (L : FlatLineIn X Pt n) (tF : X → ℝ) (yr : ℕ → X → Fin n → ℝ) {r₀ : ℕ}
    (pc : Pt → Fin r₀ → ℝ) (c₁ : ℝ) (γH : ℝ) (Cf Ce : ℝ≥0) (Ct : Set X) where
  /-- (D) the change from the flat frame of the marked lift to the "fixed flat chart" (tex 1949) -/
  Ch : X → Matrix (Fin n) (Fin n) ℝ
  Cc : ℝ≥0
  /-- (G) the changes of flat frames over the terminal set and their inverses are bounded (deck
  matrices of a compact set of lifts; "using frame patches of compact closure", tex 2955) -/
  hCh : ∀ ω ∈ L.H 0, ω ∈ Ct → ∀ u : EN n, ‖TE (Ch ω) u‖ ≤ Cc * ‖u‖ ∧ ‖u‖ ≤ Cc * ‖TE (Ch ω) u‖
  /-- (D) "At the terminal end use the norm of the projected quotient `F̄/Ḡ` in `(πY₂)^⊥/ℝπY₂` in a
  fixed flat chart" (tex 1948–1949): the norm of the class of the terminal representative is its
  distance to `G_Y + ℝπY₂`.  The prover of the stage has named `tF` (`TermNorm`) -/
  htF : ∀ ω ∈ L.H 0, ω ∈ Ct → Real.exp (tF ω) = infDist (WithLp.toLp 2 (Ch ω *ᵥ L.v 0 ω) : EN n)
    (((GE L 0 ω).map (TE (Ch ω) : EN n →ₗ[ℝ] EN n) ⊔ LE (Ch ω *ᵥ yr 0 ω) :
      Submodule ℝ (EN n)) : Set (EN n))
  γ : ℝ≥0
  LF : ℝ≥0
  δ : ℝ≥0
  δy : ℝ≥0
  /-- (tex 3101–3153) the partner ends in the terminal set ("the computed endpoints lie strictly
  inside the enlarged chart", tex 3146); that it is a complete visit with a genuine flag and the
  label `a'` is proved off the exceptional null set -/
  hKp : ∀ N j p, Pair B N j p → θ j (p.2, B.Φc N j p) ∈ Ct
  /-- (the continuation, tex 3101–3153) "the matrix at the actual partner is `T`" (tex 3147–3150) -/
  hT : ∀ N j p, 1 ≤ j → Pair B N j p →
    Ch (θ j (p.2, B.Φc N j p)) * L.Tm j 0 (θ j (p.2, B.Φc N j p)) =
      Ch (θ j p.1) * L.Tm j 0 (θ j p.1)
  /-- (C) the small number of eq:FYGY (tex 2073–2077, 3159, 3207–3210) is chosen against the
  constants of the comparisons -/
  hγc : Cf * (Ce * Cc) * γH ≤ γ
  /-- (G) the coordinates of the matching cells are Lipschitz coordinates of the plane `F` (tex
  2868–
  2870; "Use finite patches for the Grassmannians", tex 2848) -/
  hFL : ∀ N j p, 1 ≤ j → Pair B N j p → ∀ s : ℝ, 0 ≤ s →
    (∀ k, |pc (L.lbl j (θ j (p.2, B.Φc N j p))) k - pc (L.lbl j (θ j p.1)) k| ≤ s) →
    SubspaceNear (GE L j (θ j p.1) ⊔ Submodule.span ℝ {lE L j (θ j p.1)})
      (GE L j (θ j (p.2, B.Φc N j p)) ⊔ Submodule.span ℝ {lE L j (θ j (p.2, B.Φc N j p))}) (LF * s)
  /-- (C) "Take the initial `G` patches small relative to the fixed bound on `‖q_j‖`" (tex 3180);
  the matching bins contain the index of the patch (tex 2848–2850, 2868) -/
  hG : ∀ N j p, 1 ≤ j → Pair B N j p →
    SubspaceNear (GE L j (θ j p.1)) (GE L j (θ j (p.2, B.Φc N j p))) δ
  /-- (C) "a fixed small common row patch" (tex 3207–3209) -/
  hyn : ∀ N j p, 1 ≤ j → Pair B N j p →
    ‖(WithLp.toLp 2 (yr j (θ j p.1) - yr j (θ j (p.2, B.Φc N j p))) : EN n)‖ ≤ δy
  /-- the constant of the terminal ends -/
  C₁ : ℝ≥0
  /-- (C) it is taken large -/
  hC₁ : Cc * Ce ≤ C₁ ∧ Cc * Cc * Ce ≤ C₁
  /-- (C) the patches and the width of the cells are small relative to `C_q, C_T, C_p, κ`, and the
  visits are late (tex 3180, 3207–3211) -/
  hsm : 6 * (Cf * Cq) * (2 * δ + C₁ * (C₁ * δy) + LF * c₁ * Real.exp 2 * (C₁ * (Cf * Cq))) +
      2 * (C₁ * (LF * c₁ * Real.exp 2) * (Cf * Cq)) +
      8 * (C₁ + 1) * ((C₁ + C₁ * (LF * c₁ * Real.exp 2)) * (1 + Cf * Cq)) *
        (2 * (γ * ((C₁ + C₁ * (LF * c₁ * Real.exp 2)) * (5 + 4 * (Cf * Cq)))) +
        (2 * δ + C₁ * (C₁ * δy) + LF * c₁ * Real.exp 2 * (C₁ * (Cf * Cq)))) ≤ 1 / 2

variable {B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀} {L : FlatLineIn X Pt n} {tF : X → ℝ}
  {nH : ℕ → X → (Fin n → ℝ) → ℝ} {γH : ℝ} {Cf Ce : ℝ≥0} {Ct : Set X}
  {yr : ℕ → X → Fin n → ℝ} {r₀ : ℕ} {pc : Pt → Fin r₀ → ℝ} {c₁ : ℝ}

/-- **the record of the depth comparison, constructed** -/
def PatchDepthLow.toFull (D : PatchDepthLow B L tF yr pc c₁ γH Cf Ce Ct)
    (hE : EndBd L tF yr nH Ct Ce)
    (hNx : ∀ N j y, y ∉ B.Nexc N j → θ j y ∈ L.H j ∧ θ j y ∈ L.H 0 ∧
      L.lbl j (θ j y) = B.gl y.1)
    (hR : ∀ j, ∀ y ∈ Hc j, θ j y ∈ Rs j → θ j y ∈ L.H 0 ∩ Ct)
    (hTr : ∀ j, ∀ y ∈ Hc j, θ j y ∈ Rs j → ∀ u, eucl (L.Tm j 0 (θ j y) *ᵥ u) ≤
      Ce * Real.exp j * eucl u) :
    PatchDepthIn B L tF yr pc c₁ nH γH Cf where
  Kt := L.H 0 ∩ Ct
  hKt := inter_subset_left
  Ch := D.Ch
  htF := fun ω h => D.htF ω h.1 h.2
  CT := D.C₁
  Cp := D.C₁
  Cy := D.C₁
  κa := D.C₁
  γ := D.γ
  LF := D.LF
  δ := D.δ
  δy := D.δy
  hKs := fun _ j _ hp => hR j _ hp.hit hp.ret
  hKp := fun N j p hp =>
    have h := hNx N j _ hp.exc
    ⟨h.1, ⟨h.2.1, D.hKp N j p hp⟩, h.2.2⟩
  hT := D.hT
  hvt := fun ω h => by
    have h1 := (hE ω h.1 h.2).2.1
    rw [eucl_eq_norm] at h1
    have h2 := (D.hCh ω h.1 h.2 (WithLp.toLp 2 (L.v 0 ω))).1
    rw [TE_toLp] at h2
    calc _ ≤ (D.Cc : ℝ) * (Ce * Real.exp (tF ω)) :=
          h2.trans (mul_le_mul_of_nonneg_left h1 D.Cc.2)
      _ = (D.Cc * Ce) * Real.exp (tF ω) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast D.hC₁.1) (Real.exp_pos _).le
  hang := fun ω h => by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ w hw
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have h1 := (hE ω h.1 h.2).2.2.2 u hu t
    simp only [eucl_eq_norm, WithLp.toLp_add] at h1
    have h2 := (D.hCh ω h.1 h.2 (WithLp.toLp 2 u)).1
    have h3 := (D.hCh ω h.1 h.2 (WithLp.toLp 2 (t • yr 0 ω))).1
    have h4 := (D.hCh ω h.1 h.2 (WithLp.toLp 2 u + WithLp.toLp 2 (t • yr 0 ω))).2
    have e : TE (D.Ch ω) (WithLp.toLp 2 (t • yr 0 ω)) =
        t • (WithLp.toLp 2 (D.Ch ω *ᵥ yr 0 ω) : EN n) := by
      rw [TE_toLp, mulVec_smul, WithLp.toLp_smul]
    rw [map_add, e] at h4
    rw [e] at h3
    show ‖TE (D.Ch ω) (WithLp.toLp 2 u)‖ + ‖t • (WithLp.toLp 2 (D.Ch ω *ᵥ yr 0 ω) : EN n)‖ ≤
      D.C₁ * ‖TE (D.Ch ω) (WithLp.toLp 2 u) + t • (WithLp.toLp 2 (D.Ch ω *ᵥ yr 0 ω) : EN n)‖
    have hc := D.Cc.2
    have he := Ce.2
    set A := ‖TE (D.Ch ω) (WithLp.toLp 2 u) + t • (WithLp.toLp 2 (D.Ch ω *ᵥ yr 0 ω) : EN n)‖
    calc _ ≤ (D.Cc : ℝ) * (‖(WithLp.toLp 2 u : EN n)‖ + ‖(WithLp.toLp 2 (t • yr 0 ω) : EN n)‖) := by
          rw [mul_add]; exact add_le_add h2 h3
      _ ≤ (D.Cc : ℝ) * (Ce * (D.Cc * A)) := mul_le_mul_of_nonneg_left
          (h1.trans (mul_le_mul_of_nonneg_left h4 he)) hc
      _ = (D.Cc * D.Cc * Ce) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast D.hC₁.2) (norm_nonneg _)
  hy := fun ω h => by
    have h1 := (hE ω h.1 h.2).2.2.1
    rw [eucl_eq_norm] at h1
    have h2 := (D.hCh ω h.1 h.2 (WithLp.toLp 2 (yr 0 ω))).2
    rw [TE_toLp] at h2
    calc (1 : ℝ) ≤ Ce * (D.Cc * ‖(WithLp.toLp 2 (D.Ch ω *ᵥ yr 0 ω) : EN n)‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 Ce.2)
      _ = (D.Cc * Ce) * ‖(WithLp.toLp 2 (D.Ch ω *ᵥ yr 0 ω) : EN n)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast D.hC₁.1) (norm_nonneg _)
  hop := fun j _ _ y hy hRs => by
    have hK := hR j y hy hRs
    have h1 : ‖TE (D.Ch (θ j y) * L.Tm j 0 (θ j y))‖ ≤ D.Cc * (Ce * Real.exp j) := by
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg D.Cc.2 (mul_nonneg Ce.2 (Real.exp_pos _).le)) fun v => ?_
      obtain ⟨v, rfl⟩ : ∃ w, WithLp.toLp 2 w = v := ⟨WithLp.ofLp v, rfl⟩
      have h2 := hTr j y hy hRs v
      rw [eucl_eq_norm, eucl_eq_norm] at h2
      rw [TE_mul, TE_toLp (L.Tm j 0 (θ j y))]
      rw [mul_assoc]
      exact ((D.hCh _ hK.1 hK.2 _).1).trans (mul_le_mul_of_nonneg_left h2 D.Cc.2)
    have h0 : Real.exp (-(j : ℝ)) * Real.exp j = 1 := by rw [← Real.exp_add]; simp
    calc _ ≤ Real.exp (-(j : ℝ)) * (D.Cc * (Ce * Real.exp j)) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = D.Cc * Ce * (Real.exp (-(j : ℝ)) * Real.exp j) := by ring
      _ = D.Cc * Ce := by rw [h0, mul_one]
      _ ≤ _ := by exact_mod_cast D.hC₁.1
  CI := Ce * D.Cc
  hGt := fun ω h u => by
    have h1 := (hE ω h.1 h.2).1 u
    rw [eucl_eq_norm] at h1
    have h2 := (D.hCh ω h.1 h.2 (WithLp.toLp 2 u)).2
    rw [NNReal.coe_mul, mul_assoc]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 Ce.2)
  hγc := by rw [NNReal.coe_mul]; exact D.hγc
  hFL := D.hFL
  hG := D.hG
  hyn := D.hyn
  hsm := D.hsm

end Sat11Depth
end RationalBilliards
