/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.SectionMapExpands
import RationalBilliards.Sec08_Matching.CorrectionNegativeStages

/-!
# The two numbers of the correction at the discrete stages

Paper, tex 3063–3075, 3093–3124.

`CorrBd` (the numbers `κ₀`, `σ` of eq:v0 in `Sat15Com.Partner`) from Lemma 8.3 and eq:yperp:

* `SizeH`: eq:HD, `h₀ = H + Δ`, `‖H‖ ≤ c₁ D_j`, `‖Δ‖ ≤ c₂ e^{-j}`, `Δ` with values in `Q`,
  `D_j = e^{-j} b_j`;
* `exists_corrBd_pos`: positive stages `ℓ < n`; `exists_corrBd_neg`: stages with `S = K`.
  In both `κ₀ = C₈ c₁ + c₂` and `σ = C_σ e^{-δ j}`, `C₈, C_σ` before the widths `c₁, c₂`.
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

/-- **eq:HD** (E/G at a matched pair: the graph `h₀ = H + Δ` of the partner's plane; tex 3063–3071):
`‖H‖ ≤ c₁ D_j` with `D_j = e^{-j} b_j`, and `Δ` has values in `Q` and size `c₂ e^{-j}` -/
def SizeH (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k) {r : ℕ} (hr1 : r + 1 ≤ I.G.V.N - 2)
    (j : ℕ) (Y : unitAreaLocus A) (Q : Submodule ℝ (Fin I.G.V.dV → ℝ))
    (h : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)) (c₁ c₂ : ℝ) : Prop :=
  ∃ H Δ : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ), (∀ v, h v = H v + Δ v) ∧
    (∀ v, ‖H v‖ ≤ c₁ * (Real.exp (-(j : ℝ)) * bT I FI Fl hr1 j Y) * ‖v‖) ∧ (∀ v, Δ v ∈ Q) ∧
      ∀ v, ‖Δ v‖ ≤ c₂ * Real.exp (-(j : ℝ)) * ‖v‖

/-- the numbers of the correction from Lemma 8.3 and eq:yperp (tex 3119–3124) -/
theorem corrBd_of {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ} {hr1 : r + 1 ≤ I.G.V.N - 2}
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} {P : PlaqueAtlas I.G Wf q}
    {a a' : P.𝒜} (ha : P.cmp a ∈ I.G.completeC) {x : Fin q → ℝ} {j : ℕ} {Y : unitAreaLocus A}
    {N Q : Submodule ℝ (Fin I.G.V.dV → ℝ)} {γ : I.G.Γ}
    {PY h : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)} (H : CorrOps P a a' N Q γ PY h)
    (hQK : Q ≤ I.G.V.K) {C₈ c₁ c₂ σ : ℝ} (hC₈ : 0 ≤ C₈) (hb : 0 < bT I FI Fl hr1 j Y)
    (hpyt : ∀ v, bT I FI Fl hr1 j Y * ‖PY (I.G.ρ γ⁻¹ v)‖ ≤ C₈ * ‖v‖)
    (hh : SizeH I FI Fl hr1 j Y Q h c₁ c₂)
    (hyp : ∀ u, I.G.V.Ωf u (I.G.ρ γ⁻¹ (I.G.dev (P.plaqueEv (a, x))).2) = 0 →
      Real.exp (-(j : ℝ)) * ‖I.G.ρ γ u‖ ≤ σ * ‖u‖) :
    CorrBd P a γ j PY h (C₈ * c₁ + c₂) σ := by
  obtain ⟨H', Δ, h1, h2, h3, h4⟩ := hh
  refine ⟨small_of_pyt hQK H.fix hb hC₈ hpyt h1 h2 h3 h4, fun u hu => hyp u ?_⟩
  rw [snd_const ha x 0]; exact hu

/-- **the numbers of the correction at a positive discrete stage** (tex 3063–3124) -/
theorem exists_corrBd_pos [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0} (hY : YTail I ν δ cy Cy) (hδ1 : δ.1 ≤ 1)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl)
    {ℓ r : ℕ} (hℓ : 2 * (ℓ + 1) ≤ I.G.V.N - 2) (hr : r + (ℓ + 1) = I.G.V.N - 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2) {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {CP Cq : ℝ} (hCP : 0 ≤ CP) (hCq : 0 ≤ Cq) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C₈ Cσ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ C₈ ∧ 0 ≤ Cσ ∧
      (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧
      ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
        (a a' : P.𝒜) (x : Fin q → ℝ) (j : ℕ) (Y : unitAreaLocus A), P.cmp a ∈ I.G.completeC →
        Y ∉ Bad j → P.plaqueEv (a, x) ∈ K → I.G.pr (P.plaqueEv (a, x)) ∈ I.G.good →
        I.G.sec (I.G.pr (P.plaqueEv (a, x))) = P.plaqueEv (a, x) →
        Y = SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a, x)) → I.G.sec Y ∈ L →
        I.qnPin FI Fl hr1 j Y ≤ Cq →
        (I.G.dev (P.plaqueEv (a, x))).2 ∈ planeX P a →
        (∀ u, I.ptLift FI Fl ℓ (P.plaqueEv (a, x)) *ᵥ u ∈ planeX P a) →
        ∀ (N Q : Submodule ℝ (Fin I.G.V.dV → ℝ))
          (PY h : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)),
          CorrOps P a a' N Q (Sat13Rel.trMat I.G j (P.plaqueEv (a, x))) PY h → Q ≤ I.G.V.K →
          (∀ v, ‖PY v‖ ≤ CP * ‖v‖) → ∀ (c₁ c₂ : ℝ), SizeH I FI Fl hr1 j Y Q h c₁ c₂ →
          CorrBd P a (Sat13Rel.trMat I.G j (P.plaqueEv (a, x))) j PY h (C₈ * c₁ + c₂)
            (Cσ * Real.exp (-(δ.1 * j))) := by
  obtain ⟨C₈, j₁, B₁, hC₈, hB₁, h8⟩ := exists_pyt hg hκ x₀ hμ herg hsupp hdich huniq hlen I
    FI O ν hU hsys hheight hgood hRd hgap hFl hℓ hr hr1 hK hL hCP hCq (ENNReal.half_pos hε).ne'
  obtain ⟨Cσ, hCσ, hyp⟩ := exists_yperp_num hrow hK hL
  obtain ⟨j₂, hj₂⟩ := yBad_late hY (ENNReal.half_pos hε).ne'
  have hpos := (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight hgood hFl.1 hr1
    one_pos).2
  set N0 : Set (unitAreaLocus A) := {Y | ¬ ∀ j, 0 < bT I FI Fl hr1 j Y} with hN0
  have hN0m : ν N0 = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hpos] with Y ⟨⟨h3, _⟩, h4, _⟩
    exact fun j => div_pos h3 (h4 j)
  refine ⟨C₈, Cσ, max j₁ j₂, fun j => B₁ j ∪ yBad I δ 0 j ∪ N0, hC₈, hCσ, fun j hj => ?_, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hN0m, add_zero]
    exact (measure_union_le _ _).trans ((add_le_add (hB₁ j ((le_max_left _ _).trans hj))
      (hj₂ j ((le_max_right _ _).trans hj))).trans_eq (ENNReal.add_halves ε))
  · intro Wf q P a a' x j Y ha hYB hpK hpg hps hYp hYL hq hy hE N Q PY h H hQK hPY c₁ c₂ hh
    simp only [mem_union, not_or] at hYB
    obtain ⟨⟨h1, h2⟩, h3⟩ := hYB
    rw [hN0, mem_ofPred_eq, not_not] at h3
    refine corrBd_of ha (x := x) H hQK hC₈ (h3 j) ?_ hh ?_
    · exact h8 j Y h1 _ hpK hpg hps hYp hYL hq (planeX P a)
        (Submodule.subset_span ⟨x, rfl⟩) hy hE PY hPY fun v hv => (H.ker _).2 (by
        rw [rho_cancel]; exact hv)
    · refine hyp δ.1 j _ hδ1 hpK hpg (by rw [← hYp]; exact hYL) ?_
      rw [← hYp]
      simpa only [yBad, mem_ofPred_eq, not_lt, Nat.cast_zero, neg_zero, SL2.aSL_zero,
        one_smul] using h2

/-- **the numbers of the correction at a stage with `S = K`** (tex 3063–3124), flag index
`k = r + 1 ≤ n` -/
theorem exists_corrBd_neg [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0} (hY : YTail I ν δ cy Cy) (hδ1 : δ.1 ≤ 1)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl)
    {r : ℕ} (hrn : r + 1 ≤ (I.G.V.N - 2) / 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2) {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {CP : ℝ} (hCP : 0 ≤ CP) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C₈ Cσ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ C₈ ∧ 0 ≤ Cσ ∧
      (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧
      ∀ {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {q : ℕ} (P : PlaqueAtlas I.G Wf q)
        (a a' : P.𝒜) (x : Fin q → ℝ) (j : ℕ) (Y : unitAreaLocus A), P.cmp a ∈ I.G.completeC →
        Y ∉ Bad j → P.plaqueEv (a, x) ∈ K → I.G.pr (P.plaqueEv (a, x)) ∈ I.G.good →
        I.G.sec (I.G.pr (P.plaqueEv (a, x))) = P.plaqueEv (a, x) →
        Y = SL2.aSL (j : ℝ) • I.G.pr (P.plaqueEv (a, x)) → I.G.sec Y ∈ L →
        (∀ v, (∀ u, I.G.V.Ωf v (I.ptLift FI Fl (r + 1) (P.plaqueEv (a, x)) *ᵥ u) = 0) →
          v ∈ planeX P a) →
        ∀ (N Q : Submodule ℝ (Fin I.G.V.dV → ℝ))
          (PY h : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)),
          CorrOps P a a' N Q (Sat13Rel.trMat I.G j (P.plaqueEv (a, x))) PY h → Q ≤ I.G.V.K →
          (∀ v, ‖PY v‖ ≤ CP * ‖v‖) → ∀ (c₁ c₂ : ℝ), SizeH I FI Fl hr1 j Y Q h c₁ c₂ →
          CorrBd P a (Sat13Rel.trMat I.G j (P.plaqueEv (a, x))) j PY h (C₈ * c₁ + c₂)
            (Cσ * Real.exp (-(δ.1 * j))) := by
  obtain ⟨C₈, j₁, B₁, hC₈, hB₁, h8⟩ := exists_pyt_neg hg hκ x₀ hμ herg hsupp hdich huniq I
    FI O ν hU hheight hgood hRd hgap hFl hrn hr1 hK hL hCP (ENNReal.half_pos hε).ne'
  obtain ⟨Cσ, hCσ, hyp⟩ := exists_yperp_num hrow hK hL
  obtain ⟨j₂, hj₂⟩ := yBad_late hY (ENNReal.half_pos hε).ne'
  have hpos := (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight hgood hFl.1 hr1
    one_pos).2
  set N0 : Set (unitAreaLocus A) := {Y | ¬ ∀ j, 0 < bT I FI Fl hr1 j Y} with hN0
  have hN0m : ν N0 = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hpos] with Y ⟨⟨h3, _⟩, h4, _⟩
    exact fun j => div_pos h3 (h4 j)
  refine ⟨C₈, Cσ, max j₁ j₂, fun j => B₁ j ∪ yBad I δ 0 j ∪ N0, hC₈, hCσ, fun j hj => ?_, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hN0m, add_zero]
    exact (measure_union_le _ _).trans ((add_le_add (hB₁ j ((le_max_left _ _).trans hj))
      (hj₂ j ((le_max_right _ _).trans hj))).trans_eq (ENNReal.add_halves ε))
  · intro Wf q P a a' x j Y ha hYB hpK hpg hps hYp hYL hD N Q PY h H hQK hPY c₁ c₂ hh
    simp only [mem_union, not_or] at hYB
    obtain ⟨⟨h1, h2⟩, h3⟩ := hYB
    rw [hN0, mem_ofPred_eq, not_not] at h3
    refine corrBd_of ha (x := x) H hQK hC₈ (h3 j) ?_ hh ?_
    · exact h8 j Y h1 _ hpK hpg hps hYp hYL _ hD PY hPY fun v hv => (H.ker _).2 (by
        rw [rho_cancel]; exact hv)
    · refine hyp δ.1 j _ hδ1 hpK hpg (by rw [← hYp]; exact hYL) ?_
      rw [← hYp]
      simpa only [yBad, mem_ofPred_eq, not_lt, Nat.cast_zero, neg_zero, SL2.aSL_zero,
        one_smul] using h2

end Sat15Com
end RationalBilliards
