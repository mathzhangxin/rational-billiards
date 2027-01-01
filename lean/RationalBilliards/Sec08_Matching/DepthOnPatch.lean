/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.DiscreteExperiment
import RationalBilliards.Sec08_Matching.DepthConfiguration

/-!
# Lemma 8.4 on a patch, from bounds at single visits

The depth of a stage in the form `D_j = e^{-j} b_j` (`PatchDepthIn.hbj`, tex 1940–1968) and the
correction `F' = (I + H_*) F` between two close planes (`exists_graph`, tex 3155) give the
configuration of Lemma 8.4, "Depth comparison", on a patch (`PatchDepthIn.hdepthC`, tex 2065–2087,
3152–3211).
-/

open Metric Matrix MeasureTheory Set
open scoped Pointwise ENNReal NNReal

namespace RationalBilliards
namespace Sat11Depth

open StageChartsV2

section Graph

variable {E₀ : Type} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [FiniteDimensional ℝ E₀]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- **`F' = (I + H_*) F`** (tex 3155): the graph map of two close planes of the same dimension, from
the orthogonal projections; it has the norm of the gap -/
theorem exists_graph {F F' : Submodule ℝ E₀} (hdim : Module.finrank ℝ F = Module.finrank ℝ F')
    {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1) (h : SubspaceNear F F' τ) :
    ∃ H : E₀ →L[ℝ] E₀, ‖H‖ ≤ τ ∧
      F' = F.map ((ContinuousLinearMap.id ℝ E₀ + H : E₀ →L[ℝ] E₀) : E₀ →ₗ[ℝ] E₀) := by
  set H : E₀ →L[ℝ] E₀ := (F'.starProjection - ContinuousLinearMap.id ℝ E₀).comp F.starProjection
    with hH
  have hHa : ∀ u, H u = F'.starProjection (F.starProjection u) - F.starProjection u := fun u => rfl
  have h1 : ∀ v ∈ F, ‖F'.starProjection v - v‖ ≤ τ * ‖v‖ := fun v hv => by
    obtain ⟨b, hb, hvb⟩ := h v hv
    rw [norm_sub_rev, F'.starProjection_minimal]
    refine (ciInf_le ⟨0, ?_⟩ (⟨b, hb⟩ : F')).trans hvb
    rintro _ ⟨w, rfl⟩
    exact norm_nonneg _
  have hHv : ∀ v ∈ F, v + H v = F'.starProjection v := fun v hv => by
    rw [hHa, Submodule.starProjection_eq_self_iff.2 hv]; abel
  have hHn : ‖H‖ ≤ τ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hτ0 fun u => ?_
    rw [hHa]
    refine (h1 _ (F.starProjection_apply_mem u)).trans (mul_le_mul_of_nonneg_left ?_ hτ0)
    exact F.norm_starProjection_apply_le u
  refine ⟨H, hHn, ?_⟩
  have hle : F.map ((ContinuousLinearMap.id ℝ E₀ + H : E₀ →L[ℝ] E₀) : E₀ →ₗ[ℝ] E₀) ≤ F' := by
    rintro _ ⟨v, hv, rfl⟩
    show v + H v ∈ F'
    rw [hHv v hv]
    exact F'.starProjection_apply_mem v
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [← hdim]
  have hinj : Function.Injective
      ((ContinuousLinearMap.id ℝ E₀ + H : E₀ →L[ℝ] E₀) : E₀ →ₗ[ℝ] E₀) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h2 : v + H v = 0 := hv
    have h3 : ‖v‖ ≤ τ * ‖v‖ := by
      calc ‖v‖ = ‖H v‖ := by rw [← norm_neg (H v), ← eq_neg_of_add_eq_zero_left h2]
        _ ≤ ‖H‖ * ‖v‖ := H.le_opNorm v
        _ ≤ _ := mul_le_mul_of_nonneg_right hHn (norm_nonneg _)
    by_contra h4
    have := norm_pos_iff.2 h4
    nlinarith
  exact (Submodule.equivMapOfInjective _ hinj F).finrank_eq.symm

/-- the gap of two planes of the same dimension is symmetric, up to a factor -/
theorem near_symm {G G' : Submodule ℝ E₀} (hdim : Module.finrank ℝ G = Module.finrank ℝ G')
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (h : SubspaceNear G G' δ) :
    SubspaceNear G' G (2 * δ) := by
  obtain ⟨H, hH, e⟩ := exists_graph hdim hδ0 (by linarith) h
  intro g' hg'
  rw [e] at hg'
  obtain ⟨g, hg, rfl⟩ := hg'
  have h1 : ((ContinuousLinearMap.id ℝ E₀ + H : E₀ →L[ℝ] E₀) : E₀ →ₗ[ℝ] E₀) g = g + H g := rfl
  have h2 : ‖H g‖ ≤ δ * ‖g‖ :=
    (H.le_opNorm g).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg _))
  have h3 : ‖g‖ ≤ ‖g + H g‖ + ‖H g‖ := by
    have : g = (g + H g) - H g := by abel
    calc ‖g‖ = ‖(g + H g) - H g‖ := by rw [← this]
      _ ≤ _ := norm_sub_le _ _
  refine ⟨g, hg, ?_⟩
  rw [h1, add_sub_cancel_left]
  have h4 := norm_nonneg g
  have h5 : ‖g‖ ≤ 2 * ‖g + H g‖ := by nlinarith
  have h6 := mul_le_mul_of_nonneg_left h5 hδ0
  linarith

/-- two lines with close generators are close -/
theorem near_span {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a a' : E} {ε C : ℝ}
    (hε : ‖a - a'‖ ≤ ε) (ha : 1 ≤ C * ‖a‖) :
    SubspaceNear (Submodule.span ℝ {a}) (Submodule.span ℝ {a'}) (C * ε) := by
  intro x hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
  refine ⟨c • a', Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
  rw [← smul_sub, norm_smul, norm_smul]
  have h0 : 0 ≤ ε := (norm_nonneg _).trans hε
  calc ‖c‖ * ‖a - a'‖ ≤ ‖c‖ * (ε * (C * ‖a‖)) := by
        refine mul_le_mul_of_nonneg_left (hε.trans ?_) (norm_nonneg _)
        exact le_mul_of_one_le_right h0 ha
    _ = _ := by ring

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The configuration of Lemma 8.4 from bounds at the two ends** (tex 3154–3211).  `d = e^{-j}`;
the planes `F = G ⊕ ℝ l`, `F' = G' ⊕ ℝ l'` lie in one cell of side `≪ d b` (`hF`), the planes `G,
G'`
and the lines `L = ℝ a`, `L' = ℝ a'` in one small patch (`hG`, `ha'`); `d ‖T‖ ≪ 1` (`hop`; tex 3156,
3188), `b ‖T⁻¹|_{G_Y}‖ ≤ γ` (`hγ`; eq:FYGY), the terminal representative is bounded (`hTq`) and
`G_Y`
has a bounded angle with `L` (`hang`).  The correction `H_*` and its bounds are constructed. -/
theorem exists_depthLow {T : E₀ →L[ℝ] E} {G G' : Submodule ℝ E₀} {l l' : E₀} {a a' : E} {q : E₀}
    {d Cq CT Cp Cy κ γ cF δ δy : ℝ} (hd : 0 < d) (hl : ‖l‖ = 1) (hlG : ∀ g ∈ G, ⟪l, g⟫ = 0)
    (hl' : ‖l'‖ = 1) (hlG' : ∀ g ∈ G', ⟪l', g⟫ = 0)
    (hdim : Module.finrank ℝ G = Module.finrank ℝ G') (hCq1 : 1 ≤ Cq) (hq : ‖q‖ ≤ Cq)
    (hCT : 0 ≤ CT) (hCp : 0 ≤ Cp) (hCy : 0 ≤ Cy) (hκ : 0 ≤ κ) (hγ0 : 0 ≤ γ) (hcF : 0 ≤ cF)
    (hδ : 0 ≤ δ) (hδy : 0 ≤ δy)
    (hop : d * ‖T‖ ≤ CT) (hγ : ∀ g ∈ G, bq T G (Submodule.span ℝ {a}) q * ‖g‖ ≤ γ * ‖T g‖)
    (hTq : ‖T q‖ ≤ Cp * bq T G (Submodule.span ℝ {a}) q)
    (hang : ∀ u ∈ G.map (T : E₀ →ₗ[ℝ] E), ∀ w ∈ Submodule.span ℝ {a}, ‖u‖ + ‖w‖ ≤ κ * ‖u + w‖)
    (hF : SubspaceNear (G ⊔ Submodule.span ℝ {l}) (G' ⊔ Submodule.span ℝ {l'})
      (cF * (d * bq T G (Submodule.span ℝ {a}) q)))
    (hG : SubspaceNear G G' δ) (haa : ‖a - a'‖ ≤ CT * δy) (ha : 1 ≤ Cy * ‖a‖)
    (ha' : 1 ≤ Cy * ‖a'‖)
    (hsm : 6 * Cq * (2 * δ + Cy * (CT * δy) + cF * (CT * Cq)) + 2 * (CT * cF * Cq) +
      8 * (κ + 1) * ((Cp + CT * cF) * (1 + Cq)) * (2 * (γ * ((Cp + CT * cF) * (5 + 4 * Cq))) +
        (2 * δ + Cy * (CT * δy) + cF * (CT * Cq))) ≤ 1 / 2) :
    Nonempty (DepthLow T G G' l l' (Submodule.span ℝ {a}) (Submodule.span ℝ {a'}) q Cq) := by
  set b := bq T G (Submodule.span ℝ {a}) q with hbdef
  set Δ := 2 * δ + Cy * (CT * δy) + cF * (CT * Cq) with hΔ
  have hb0 : 0 ≤ b := infDist_nonneg
  have hbT : b ≤ ‖T q‖ := by
    rw [hbdef, bq]
    refine (infDist_le_dist_of_mem (Submodule.zero_mem _)).trans_eq ?_
    rw [dist_zero_right]
  have hdb : d * b ≤ CT * Cq := by
    calc d * b ≤ d * (‖T‖ * Cq) := by
          refine mul_le_mul_of_nonneg_left (hbT.trans ((T.le_opNorm q).trans ?_)) hd.le
          exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
      _ = (d * ‖T‖) * Cq := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hop (by linarith)
  have hdb0 : 0 ≤ d * b := by positivity
  have h1 : 0 ≤ Cy * (CT * δy) := by positivity
  have h2 : 0 ≤ cF * (CT * Cq) := by positivity
  have hΔ0 : 0 ≤ Δ := by positivity
  have h3 : 0 ≤ 2 * (CT * cF * Cq) := by positivity
  have h4 : 0 ≤ 8 * (κ + 1) * ((Cp + CT * cF) * (1 + Cq)) *
      (2 * (γ * ((Cp + CT * cF) * (5 + 4 * Cq))) + Δ) := by positivity
  have hΔ1 : Δ ≤ 1 / 12 := by nlinarith
  have hτ : cF * (d * b) ≤ Δ := by
    have := mul_le_mul_of_nonneg_left hdb hcF
    linarith
  have hδΔ : 2 * δ ≤ Δ := by linarith
  have hyΔ : Cy * (CT * δy) ≤ Δ := by linarith
  -- the dimensions of `F`, `F'`
  have hfr : ∀ {A : Submodule ℝ E₀} {v : E₀}, ‖v‖ = 1 → (∀ g ∈ A, ⟪v, g⟫ = 0) →
      Module.finrank ℝ (A ⊔ Submodule.span ℝ {v} : Submodule ℝ E₀) = Module.finrank ℝ A + 1 := by
    intro A v hv hvA
    have hv0 : v ≠ 0 := by rintro rfl; simp at hv
    have hdis : A ⊓ Submodule.span ℝ {v} = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hx, hx'⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
      have := hvA _ hx
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hv] at this
      have hc : c = 0 := by simpa using this
      rw [hc, zero_smul]; exact Submodule.zero_mem _
    have := Submodule.finrank_sup_add_finrank_inf_eq A (Submodule.span ℝ {v})
    rw [hdis, finrank_bot, finrank_span_singleton hv0] at this
    omega
  obtain ⟨H, hHn, hFH⟩ := exists_graph (by rw [hfr hl hlG, hfr hl' hlG', hdim])
    (mul_nonneg hcF hdb0) (by linarith) hF
  have hHq : ‖H q‖ ≤ cF * (d * b) * Cq :=
    (H.le_opNorm q).trans (mul_le_mul hHn hq (norm_nonneg _) (mul_nonneg hcF hdb0))
  exact ⟨{
    H := H, δ := Δ, γ := γ, Cp := Cp + CT * cF, ε := CT * cF * Cq, κ := κ
    hFH := hFH
    hH := hHn.trans hτ
    hG₀ := hG.mono (by linarith)
    hG₀' := (near_symm hdim hδ (by linarith) hG).mono hδΔ
    hL := (near_span haa ha).mono hyΔ
    hL' := (near_span (by rwa [norm_sub_rev]) ha').mono hyΔ
    hγ0 := hγ0
    hγ := hγ
    hTq := hTq.trans (mul_le_mul_of_nonneg_right (by nlinarith) hb0)
    hTH := by
      calc ‖T‖ * ‖H‖ ≤ ‖T‖ * (cF * (d * b)) := mul_le_mul_of_nonneg_left hHn (norm_nonneg _)
        _ = (d * ‖T‖) * (cF * b) := by ring
        _ ≤ CT * (cF * b) := mul_le_mul_of_nonneg_right hop (by positivity)
        _ ≤ (Cp + CT * cF) * b := by nlinarith [mul_nonneg hCp hb0]
    hε := by
      refine (infDist_le_dist_of_mem (Submodule.zero_mem _)).trans ?_
      rw [dist_zero_right]
      calc ‖T (H q)‖ ≤ ‖T‖ * (cF * (d * b) * Cq) :=
            (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hHq (norm_nonneg _))
        _ = (d * ‖T‖) * (cF * b * Cq) := by ring
        _ ≤ CT * (cF * b * Cq) := mul_le_mul_of_nonneg_right hop (by positivity)
        _ = _ := by ring
    hκ0 := hκ
    hangle := hang
    hsm := by linarith }⟩

end Graph

/-! ## The depth comparison on a patch -/

section Patch

open Sat8Depth DiscreteBuilder24 StratumDisc StratumSkel DiscreteLoss PatchCharts ProbabilityTheory

variable {X Pt : Type} [MeasurableSpace X] [MeasurableSpace Pt] {n : ℕ}

lemma TE_toLp (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    TE M (WithLp.toLp 2 v) = WithLp.toLp 2 (M *ᵥ v) := Matrix.toLpLin_toLp 2 2 M v

lemma TE_mul (M M' : Matrix (Fin n) (Fin n) ℝ) (v : EN n) : TE (M * M') v = TE M (TE M' v) := by
  obtain ⟨v, rfl⟩ : ∃ w, WithLp.toLp 2 w = v := ⟨WithLp.ofLp v, rfl⟩
  rw [TE_toLp, TE_toLp, TE_toLp, mulVec_mulVec]

lemma finrank_SE (U : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (SE U) = Module.finrank ℝ U :=
  LinearEquiv.finrank_map_eq (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm U

variable {L : FlatLineIn X Pt n}

/-- **the terminal plane `G_Y` in the flat chart is the image of `G_j`** (tex 1948–1952): the
transport is invertible and maps `G_j` into `G_0` -/
lemma map_GE {r j : ℕ} {ω : X} (h : ω ∈ L.H j) (h0 : ω ∈ L.H 0)
    (hrk : ∀ j, ∀ ω ∈ L.H j, Module.finrank ℝ (L.Gp (L.lbl j ω)) = r) (hu : IsUnit (L.Tm j 0 ω))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (GE L j ω).map (TE (M * L.Tm j 0 ω) : EN n →ₗ[ℝ] EN n) =
      (GE L 0 ω).map (TE M : EN n →ₗ[ℝ] EN n) := by
  have hinj : Function.Injective (TE (L.Tm j 0 ω) : EN n →ₗ[ℝ] EN n) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨w, rfl⟩ : ∃ w, WithLp.toLp 2 w = v := ⟨WithLp.ofLp v, rfl⟩
    have h1 : (WithLp.toLp 2 (L.Tm j 0 ω *ᵥ w) : EN n) = 0 := (TE_toLp _ _).symm.trans hv
    have h2 : L.Tm j 0 ω *ᵥ w = 0 := congrArg WithLp.ofLp h1
    rw [show w = 0 from (Matrix.mulVec_injective_iff_isUnit.2 hu) (h2.trans (mulVec_zero _).symm)]
    rfl
  have h1 : (GE L j ω).map (TE (L.Tm j 0 ω) : EN n →ₗ[ℝ] EN n) = GE L 0 ω := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      have h2 : TE (L.Tm j 0 ω) (WithLp.toLp 2 u) = WithLp.toLp 2 (L.Tm j 0 ω *ᵥ u) := TE_toLp _ _
      have h3 := mem_SE (L.hTG j 0 (Nat.zero_le j) ω h0 h u hu)
      exact h2 ▸ h3
    · rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, GE, GE, finrank_SE, finrank_SE,
        hrk j ω h, hrk 0 ω h0]
  rw [← h1, ← Submodule.map_comp]
  congr 1
  exact LinearMap.ext fun v => TE_mul _ _ v

variable {𝒜 Xs Y : Type} [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs]
  [MeasurableSpace Y] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}
  {ι : ℕ → X → 𝒜 × Xs} {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X}
  {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt} {Φ : ℕ → ℕ → X × Pt → Y} {τ : ℕ → X → Y} {Rs : ℕ → Set X}
  {qd : ℕ → X → ℝ} {Cq : ℝ} {j₀ : ℕ}

/-- the pairs of Lemma 8.4: a retained hit `p.1 = (a, x)` of the patch and a label `p.2 = a'` with
the bins of `a` at the integer of the hit, the corrected partner being off the null set -/
structure Pair (B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀) (N j : ℕ)
    (p : (𝒜 × Xs) × 𝒜) : Prop where
  hj : j₀ ≤ j
  hit : p.1 ∈ Hc j
  ret : θ j p.1 ∈ Rs j
  bin : B.ψ N j (mjOf W Bst (patchHs ι Hc) N j (θ j p.1)) p.2 =
    B.ψ N j (mjOf W Bst (patchHs ι Hc) N j (θ j p.1)) p.1.1
  exc : (p.2, B.Φc N j p) ∉ B.Nexc N j

/-- **The inputs of the depth comparison on a patch** (tex 1940–1968, 3146–3211), for the flat
line data `L` of the stage (planes `G_j ⊂ F_j`, transports and representatives, pinned to the
canonical flag), the logarithm `tF` of the terminal norm of the depth, the absolute second rows
`yr j = πy_j` of the visits and the coordinates `pc` of the plane `P = F^⊥` in the matching cells,
of side `c₁ e^{-m}`. In all bounds the constants are nonnegative numbers. -/
structure PatchDepthIn (B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀)
    (L : FlatLineIn X Pt n) (tF : X → ℝ) (yr : ℕ → X → Fin n → ℝ) {r₀ : ℕ}
    (pc : Pt → Fin r₀ → ℝ) (c₁ : ℝ) (nH : ℕ → X → (Fin n → ℝ) → ℝ) (γH : ℝ) (Cf : ℝ≥0) where
  /-- (D) the working terminal chart (tex 1950–1952) -/
  Kt : Set X
  /-- (D) of terminal points with a genuine flag (conull) -/
  hKt : Kt ⊆ L.H 0
  /-- (D) the change from the flat frame of the marked lift to the "fixed flat chart" (tex 1949) -/
  Ch : X → Matrix (Fin n) (Fin n) ℝ
  /-- (D) "At the terminal end use the norm of the projected quotient `F̄/Ḡ` in `(πY₂)^⊥/ℝπY₂` in a
  fixed flat chart" (tex 1948–1949): the norm of the class of the terminal representative is its
  distance to `G_Y + ℝπY₂`.  The prover of the stage has named `tF` (`TermNorm`) -/
  htF : ∀ ω ∈ Kt, Real.exp (tF ω) = infDist (WithLp.toLp 2 (Ch ω *ᵥ L.v 0 ω) : EN n)
    (((GE L 0 ω).map (TE (Ch ω) : EN n →ₗ[ℝ] EN n) ⊔ LE (Ch ω *ᵥ yr 0 ω) :
      Submodule ℝ (EN n)) : Set (EN n))
  CT : ℝ≥0
  Cp : ℝ≥0
  Cy : ℝ≥0
  κa : ℝ≥0
  γ : ℝ≥0
  LF : ℝ≥0
  δ : ℝ≥0
  δy : ℝ≥0
  /-- (G) the retained sources end in the working terminal chart (tex 3678) -/
  hKs : ∀ N j p, Pair B N j p → θ j p.1 ∈ Kt
  /-- (G) the partner is a complete visit with the label `a'` and ends in the chart ("the computed
  endpoints lie strictly inside the enlarged chart", tex 3146) -/
  hKp : ∀ N j p, Pair B N j p → θ j (p.2, B.Φc N j p) ∈ L.H j ∧ θ j (p.2, B.Φc N j p) ∈ Kt ∧
    L.lbl j (θ j (p.2, B.Φc N j p)) = B.gl p.2
  /-- (G) "the matrix at the actual partner is `T`" (tex 3147–3150) -/
  hT : ∀ N j p, 1 ≤ j → Pair B N j p →
    Ch (θ j (p.2, B.Φc N j p)) * L.Tm j 0 (θ j (p.2, B.Φc N j p)) =
      Ch (θ j p.1) * L.Tm j 0 (θ j p.1)
  /-- (G) at the terminal points alone: the terminal representative is bounded in units of its norm
  ("uniformly comparable to the ordinary quotient norm on compact boxes", tex 1950–1951; this is the
  bound of `p = T q_j/b_j`, tex 3162–3163) -/
  hvt : ∀ ω ∈ Kt, ‖(WithLp.toLp 2 (Ch ω *ᵥ L.v 0 ω) : EN n)‖ ≤ Cp * Real.exp (tF ω)
  /-- (G) at the terminal points alone: "When `G_Y ≠ 0` its angle with `𝖫` is bounded away from
  zero, by the bounded terminal tautological frame" (tex 3163–3165) -/
  hang : ∀ ω ∈ Kt, ∀ u ∈ (GE L 0 ω).map (TE (Ch ω) : EN n →ₗ[ℝ] EN n),
    ∀ w ∈ LE (Ch ω *ᵥ yr 0 ω), ‖u‖ + ‖w‖ ≤ κa * ‖u + w‖
  /-- (G) the terminal second row is bounded below (the same frame) -/
  hy : ∀ ω ∈ Kt, 1 ≤ Cy * ‖(WithLp.toLp 2 (Ch ω *ᵥ yr 0 ω) : EN n)‖
  /-- (G) `‖T‖ ≪ d⁻¹` at the retained hits (tex 3188) -/
  hop : ∀ j, 1 ≤ j → j₀ ≤ j → ∀ y ∈ Hc j, θ j y ∈ Rs j →
    Real.exp (-(j : ℝ)) * ‖TE (Ch (θ j y) * L.Tm j 0 (θ j y))‖ ≤ CT
  CI : ℝ≥0
  /-- (G) flat and Hodge norms (`nH`) at the terminal points of the chart, in the fixed flat chart
  (tex 1948–1951) -/
  hGt : ∀ ω ∈ Kt, ∀ u : Fin n → ℝ, nH 0 ω u ≤ CI * ‖TE (Ch ω) (WithLp.toLp 2 u)‖
  /-- (C) the small number of eq:FYGY (tex 2073–2077, 3159, 3207–3210) is chosen against these
constants. `Cf` is the constant of the comparisons at the hits of the patches (`Sat14Disc.NormBd`:
flat and Hodge norm of a vector, flat norm of `q_j`; tex 1950–1951, 3162–3163), proved and given to
the prover; they were the fields `hGe`, `hqf` -/
  hγc : Cf * CI * γH ≤ γ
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
  /-- (C) the patches and the width of the cells are small relative to `C_q, C_T, C_p, κ`, and the
  visits are late (tex 3180, 3207–3211).  `C_f C_q` bounds `‖q_j‖`, `e² L_F c₁` is the constant of
  `‖H_*‖ ≤ c d b_j` -/
  hsm : 6 * (Cf * Cq) * (2 * δ + Cy * (CT * δy) + LF * c₁ * Real.exp 2 * (CT * (Cf * Cq))) +
      2 * (CT * (LF * c₁ * Real.exp 2) * (Cf * Cq)) +
      8 * (κa + 1) * ((Cp + CT * (LF * c₁ * Real.exp 2)) * (1 + Cf * Cq)) *
        (2 * (γ * ((Cp + CT * (LF * c₁ * Real.exp 2)) * (5 + 4 * (Cf * Cq)))) +
        (2 * δ + Cy * (CT * δy) + LF * c₁ * Real.exp 2 * (CT * (Cf * Cq)))) ≤ 1 / 2

variable {B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀} {tF : X → ℝ}
  {nH : ℕ → X → (Fin n → ℝ) → ℝ} {γH : ℝ} {Cf : ℝ≥0}
  {yr : ℕ → X → Fin n → ℝ} {r₀ : ℕ} {pc : Pt → Fin r₀ → ℝ} {c₁ : ℝ}

/-- the image of `q_j` is the terminal representative, divided by the earlier quotient (tex 1964) -/
lemma TE_qE {j : ℕ} {ω : X} (h : ω ∈ L.H j) (h0 : ω ∈ L.H 0) (M : Matrix (Fin n) (Fin n) ℝ) :
    TE (M * L.Tm j 0 ω) (qE L j ω) = (L.ln (L.lbl j ω) ⬝ᵥ L.v j ω)⁻¹ •
      (WithLp.toLp 2 (M *ᵥ L.v 0 ω) : EN n) := by
  rw [qE, TE_toLp, mulVec_smul, ← mulVec_mulVec, ← L.hTv j 0 (Nat.zero_le j) ω h0 h]
  rfl

/-- **(eq:bj), `D_j = e^{-j} b_j`, for the depth of the stage** (tex 1948–1957) -/
theorem PatchDepthIn.hbj (D : PatchDepthIn B L tF yr pc c₁ nH γH Cf) {r : ℕ}
    (hrk : ∀ j, ∀ ω ∈ L.H j, Module.finrank ℝ (L.Gp (L.lbl j ω)) = r)
    (hu : ∀ j, ∀ ω ∈ L.H 0, ω ∈ L.H j → IsUnit (L.Tm j 0 ω))
    (hWt : ∀ j, 1 ≤ j → ∀ ω ∈ L.H j, W j ω = (j : ℝ) - tF ω + L.flatLog j ω)
    {j : ℕ} (hj : 1 ≤ j) {ω : X} (h : ω ∈ L.H j) (hK : ω ∈ D.Kt) :
    Real.exp (-W j ω) = Real.exp (-(j : ℝ)) *
      bq (TE (D.Ch ω * L.Tm j 0 ω)) (GE L j ω) (LE (D.Ch ω *ᵥ yr 0 ω)) (qE L j ω) := by
  have h0 := D.hKt hK
  have hc := L.dot_ne_zero h
  rw [bq, TE_qE h h0, map_GE h h0 hrk (hu j ω h0 h)]
  have e1 := infDist_smul_add (Submodule.zero_mem ((GE L 0 ω).map (TE (D.Ch ω) : EN n →ₗ[ℝ] EN n) ⊔
    LE (D.Ch ω *ᵥ yr 0 ω))) (L.ln (L.lbl j ω) ⬝ᵥ L.v j ω)⁻¹
    (WithLp.toLp 2 (D.Ch ω *ᵥ L.v 0 ω) : EN n)
  rw [zero_add] at e1
  rw [e1, ← D.htF ω hK, hWt j hj ω h, FlatLineIn.flatLog]
  have e2 : -((j : ℝ) - tF ω + Real.log |L.ln (L.lbl j ω) ⬝ᵥ L.v j ω|) =
      -(j : ℝ) + (-Real.log |L.ln (L.lbl j ω) ⬝ᵥ L.v j ω| + tF ω) := by ring
  rw [e2, Real.exp_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log (abs_pos.2 hc),
    abs_inv]

/-- **The configuration of Lemma 8.4 on the patch is a theorem** -/
theorem PatchDepthIn.hdepthC (D : PatchDepthIn B L tF yr pc c₁ nH γH Cf) {r : ℕ} (hW0 : ∀ ω, W 0 ω =
    0)
    (hHL : ∀ j, ∀ y ∈ Hc j, θ j y ∈ L.H j)
    (hqE : ∀ j, ∀ y ∈ Hc j, θ j y ∈ Rs j → ‖qE L j (θ j y)‖ ≤ Cf * Cq)
    (hGe : ∀ j, ∀ y ∈ Hc j, ∀ u : Fin n → ℝ,
      ‖(WithLp.toLp 2 u : EN n)‖ ≤ Cf * nH j (θ j y) u)
    (hrk : ∀ j, ∀ ω ∈ L.H j, Module.finrank ℝ (L.Gp (L.lbl j ω)) = r)
    (hu : ∀ j, ∀ ω ∈ L.H 0, ω ∈ L.H j → IsUnit (L.Tm j 0 ω))
    (hWt : ∀ j, 1 ≤ j → ∀ ω ∈ L.H j, W j ω = (j : ℝ) - tF ω + L.flatLog j ω)
    (hyT : ∀ j, ∀ ω ∈ L.H j, yr 0 ω = Real.exp (-(j : ℝ)) • (L.Tm j 0 ω *ᵥ yr j ω))
    (hγH : 0 ≤ γH) (hGY : ∀ j, 1 ≤ j → j₀ ≤ j → ∀ y ∈ Hc j, θ j y ∈ Rs j →
      ∀ u ∈ L.Gp (L.lbl j (θ j y)), Real.exp ((j : ℝ) - W j (θ j y)) * nH j (θ j y) u ≤
        γH * nH 0 (θ j y) (L.Tm j 0 (θ j y) *ᵥ u))
    (hc₁ : 0 ≤ c₁) (hsl : ∀ j, ∀ y ∈ Hc j, L.lbl j (θ j y) = B.gl y.1)
    (hbin : ∀ N j m a a', B.ψ N j m a' = B.ψ N j m a → ∀ k,
      |pc (B.gl a') k - pc (B.gl a) k| ≤ c₁ * Real.exp (-(m : ℝ)))
    {N j : ℕ} {p : (𝒜 × Xs) × 𝒜} (hp : Pair B N j p) :
    ∃ c : DepthPre (EN n) (EN n), ‖c.q‖ ≤ c.Cq ∧
      Real.exp (-(j : ℝ)) * c.b = Real.exp (-W j (θ j p.1)) ∧
      Real.exp (-(j : ℝ)) * c.b' = Real.exp (-W j (θ j (p.2, B.Φc N j p))) := by
  have hH := hHL j _ hp.hit
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · obtain ⟨c, h1, h2, h3⟩ := exists_depthPre_zero (norm_lE hH) (lE_GE hH)
    exact ⟨c, h1, by rw [h2, hW0]; simp, by rw [h3, hW0]; simp⟩
  obtain ⟨hH', hK', hl'⟩ := D.hKp N j p hp
  have hK := D.hKs N j p hp
  have hb := D.hbj hrk hu hWt hj hH hK
  have hb' := D.hbj hrk hu hWt hj hH' hK'
  have hTT := D.hT N j p hj hp
  rw [hTT] at hb'
  set ω := θ j p.1 with hω
  set ω' := θ j (p.2, B.Φc N j p) with hω'
  set T := TE (D.Ch ω * L.Tm j 0 ω) with hTdef
  set b := bq T (GE L j ω) (LE (D.Ch ω *ᵥ yr 0 ω)) (qE L j ω) with hbdef
  have hd := Real.exp_pos (-(j : ℝ))
  have hpos : 0 < b := by
    have h1 := Real.exp_pos (-W j ω)
    rw [hb] at h1
    exact (mul_pos_iff_of_pos_left hd).1 h1
  have hq : ‖qE L j ω‖ ≤ Cf * Cq := hqE j _ hp.hit hp.ret
  have hCq1 : 1 ≤ Cf * Cq := by
    refine le_trans ?_ hq
    calc (1 : ℝ) = |inner ℝ (lE L j ω) (qE L j ω)| := by rw [lE_qE hH, abs_one]
      _ ≤ ‖lE L j ω‖ * ‖qE L j ω‖ := abs_real_inner_le_norm _ _
      _ = _ := by rw [norm_lE hH, one_mul]
  have hbe : b = Real.exp ((j : ℝ) - W j ω) := by
    have h1 : Real.exp (j : ℝ) * Real.exp (-(j : ℝ)) = 1 := by rw [← Real.exp_add]; simp
    calc b = (Real.exp (j : ℝ) * Real.exp (-(j : ℝ))) * b := by rw [h1, one_mul]
      _ = Real.exp (j : ℝ) * Real.exp (-W j ω) := by rw [mul_assoc, ← hb]
      _ = _ := by rw [← Real.exp_add, sub_eq_add_neg]
  have hc := L.dot_ne_zero hH
  -- the terminal lines
  have hy1 : ∀ {z : X} (_ : z ∈ L.H j), (WithLp.toLp 2 (D.Ch z *ᵥ yr 0 z) : EN n) =
      Real.exp (-(j : ℝ)) • TE (D.Ch z * L.Tm j 0 z) (WithLp.toLp 2 (yr j z)) := fun {z} hz => by
    rw [TE_toLp, hyT j z hz, mulVec_smul, mulVec_mulVec]; rfl
  have haa : ‖(WithLp.toLp 2 (D.Ch ω *ᵥ yr 0 ω) : EN n) - WithLp.toLp 2 (D.Ch ω' *ᵥ yr 0 ω')‖ ≤
      D.CT * D.δy := by
    rw [hy1 hH, hy1 hH', hTT, ← smul_sub, ← map_sub, norm_smul, Real.norm_of_nonneg hd.le]
    calc _ ≤ Real.exp (-(j : ℝ)) * (‖T‖ * D.δy) := by
          refine mul_le_mul_of_nonneg_left ((T.le_opNorm _).trans ?_) hd.le
          exact mul_le_mul_of_nonneg_left (D.hyn N j p hj hp) (norm_nonneg _)
      _ = (Real.exp (-(j : ℝ)) * ‖T‖) * D.δy := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (D.hop j hj hp.hj _ hp.hit hp.ret) D.δy.2
  -- the cell of the planes
  have hF := D.hFL N j p hj hp (Real.exp 2 * c₁ * Real.exp (-W j ω)) (by positivity) fun k => by
    rw [hl', hsl j _ hp.hit]
    refine (hbin N j _ _ _ hp.bin k).trans ?_
    have h1 := (StratumSkel.mjOf_spec W Bst (patchHs ι Hc) N j ω).2
    have h2 : Real.exp (-(mjOf W Bst (patchHs ι Hc) N j ω : ℝ)) ≤
        Real.exp 2 * Real.exp (-W j ω) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ c₁ * (Real.exp 2 * Real.exp (-W j ω)) := mul_le_mul_of_nonneg_left h2 hc₁
      _ = _ := by ring
  have hF' : SubspaceNear (GE L j ω ⊔ Submodule.span ℝ {lE L j ω})
      (GE L j ω' ⊔ Submodule.span ℝ {lE L j ω'})
      (D.LF * c₁ * Real.exp 2 * (Real.exp (-(j : ℝ)) * b)) := by
    refine hF.mono (le_of_eq ?_)
    rw [← hb]; ring
  have hTq : ‖T (qE L j ω)‖ ≤ D.Cp * b := by
    have h1 : ‖T (qE L j ω)‖ = |L.ln (L.lbl j ω) ⬝ᵥ L.v j ω|⁻¹ *
        ‖(WithLp.toLp 2 (D.Ch ω *ᵥ L.v 0 ω) : EN n)‖ := by
      rw [hTdef, TE_qE hH (D.hKt hK), norm_smul, norm_inv, Real.norm_eq_abs]
    have h2 : b = |L.ln (L.lbl j ω) ⬝ᵥ L.v j ω|⁻¹ * Real.exp (tF ω) := by
      rw [hbe, hWt j hj ω hH, FlatLineIn.flatLog,
        show (j : ℝ) - ((j : ℝ) - tF ω + Real.log |L.ln (L.lbl j ω) ⬝ᵥ L.v j ω|) =
          -Real.log |L.ln (L.lbl j ω) ⬝ᵥ L.v j ω| + tF ω by ring, Real.exp_add, Real.exp_neg,
        Real.exp_log (abs_pos.2 hc)]
    rw [h1, h2]
    calc _ ≤ |L.ln (L.lbl j ω) ⬝ᵥ L.v j ω|⁻¹ * (D.Cp * Real.exp (tF ω)) :=
          mul_le_mul_of_nonneg_left (D.hvt ω hK) (by positivity)
      _ = _ := by ring
  obtain ⟨Lo⟩ := exists_depthLow (T := T) (d := Real.exp (-(j : ℝ))) hd (norm_lE hH) (lE_GE hH)
    (norm_lE hH') (lE_GE hH') (by rw [GE, GE, finrank_SE, finrank_SE, hrk j ω hH, hrk j ω' hH'])
    hCq1 hq D.CT.2 D.Cp.2 D.Cy.2 D.κa.2 D.γ.2
    (mul_nonneg (mul_nonneg D.LF.2 hc₁) (Real.exp_pos 2).le) D.δ.2 D.δy.2
    (D.hop j hj hp.hj _ hp.hit hp.ret)
    (fun g hg => by
      obtain ⟨u, hu', rfl⟩ := hg
      have k1 := hGY j hj hp.hj _ hp.hit hp.ret u hu'
      have k2 := hGe j _ hp.hit u
      have k3 := D.hGt ω hK (L.Tm j 0 ω *ᵥ u)
      rw [← hω, ← hbe] at k1
      rw [← hω] at k2
      have k4 : TE (D.Ch ω) (WithLp.toLp 2 (L.Tm j 0 ω *ᵥ u)) = T (WithLp.toLp 2 u) := by
        rw [hTdef, TE_toLp, TE_toLp, mulVec_mulVec]
      rw [k4] at k3
      calc b * ‖(WithLp.toLp 2 u : EN n)‖ ≤ b * (Cf * nH j ω u) :=
            mul_le_mul_of_nonneg_left k2 hpos.le
        _ = Cf * (b * nH j ω u) := by ring
        _ ≤ Cf * (γH * (D.CI * ‖T (WithLp.toLp 2 u)‖)) :=
            mul_le_mul_of_nonneg_left (k1.trans (mul_le_mul_of_nonneg_left k3 hγH)) Cf.2
        _ = (Cf * D.CI * γH) * ‖T (WithLp.toLp 2 u)‖ := by ring
        _ ≤ D.γ * ‖T (WithLp.toLp 2 u)‖ := mul_le_mul_of_nonneg_right D.hγc (norm_nonneg _))
    hTq
    (fun u hum w hw => D.hang ω hK u (by
      rwa [hTdef, map_GE hH (D.hKt hK) hrk (hu j ω (D.hKt hK) hH)] at hum) w hw)
    hF' (D.hG N j p hj hp) haa (D.hy ω hK) (D.hy ω' hK') D.hsm
  obtain ⟨c, h1, h2, h3, h4⟩ := exists_depthPre Lo (norm_lE hH) (lE_GE hH) (norm_lE hH')
    (lE_GE hH') (qE_mem hH) (lE_qE hH) (qE_mem hH') (lE_qE hH') hq hpos
  exact ⟨c, by rw [h1, h2]; exact hq, by rw [h3, hb]; rfl, by rw [h4, hb']; rfl⟩

/-- the full record of the patch -/
noncomputable def PatchDepthIn.toIn (D : PatchDepthIn B L tF yr pc c₁ nH γH Cf) {r : ℕ}
    (hW0 : ∀ ω, W 0 ω = 0)
    (hHL : ∀ j, ∀ y ∈ Hc j, θ j y ∈ L.H j)
    (hqE : ∀ j, ∀ y ∈ Hc j, θ j y ∈ Rs j → ‖qE L j (θ j y)‖ ≤ Cf * Cq)
    (hGe : ∀ j, ∀ y ∈ Hc j, ∀ u : Fin n → ℝ,
      ‖(WithLp.toLp 2 u : EN n)‖ ≤ Cf * nH j (θ j y) u)
    (hrk : ∀ j, ∀ ω ∈ L.H j, Module.finrank ℝ (L.Gp (L.lbl j ω)) = r)
    (hu : ∀ j, ∀ ω ∈ L.H 0, ω ∈ L.H j → IsUnit (L.Tm j 0 ω))
    (hWt : ∀ j, 1 ≤ j → ∀ ω ∈ L.H j, W j ω = (j : ℝ) - tF ω + L.flatLog j ω)
    (hyT : ∀ j, ∀ ω ∈ L.H j, yr 0 ω = Real.exp (-(j : ℝ)) • (L.Tm j 0 ω *ᵥ yr j ω))
    (hγH : 0 ≤ γH) (hGY : ∀ j, 1 ≤ j → j₀ ≤ j → ∀ y ∈ Hc j, θ j y ∈ Rs j →
      ∀ u ∈ L.Gp (L.lbl j (θ j y)), Real.exp ((j : ℝ) - W j (θ j y)) * nH j (θ j y) u ≤
        γH * nH 0 (θ j y) (L.Tm j 0 (θ j y) *ᵥ u))
    (hc₁ : 0 ≤ c₁) (hsl : ∀ j, ∀ y ∈ Hc j, L.lbl j (θ j y) = B.gl y.1)
    (hbin : ∀ N j m a a', B.ψ N j m a' = B.ψ N j m a → ∀ k,
      |pc (B.gl a') k - pc (B.gl a) k| ≤ c₁ * Real.exp (-(m : ℝ))) :
    PatchBranchIn ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀ :=
  { B with
    E₀ := EN n
    E := EN n
    hdepthC := fun _ _ hj _ h1 h2 h3 h4 =>
      D.hdepthC hW0 hHL hqE hGe hrk hu hWt hyT hγH hGY hc₁ hsl hbin ⟨hj, h1, h2, h3, h4⟩ }

end Patch

end Sat11Depth
end RationalBilliards
