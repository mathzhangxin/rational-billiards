/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec05_Flags.SecondRowContraction
import RationalBilliards.Sec08_Matching.ExceptionalSources
import RationalBilliards.Sec08_Matching.PartnerContinuation

/-!
# The numbers of the correction, from the tails

Paper, tex 1854–1864, 2003–2010, 3063–3071, 3121–3124, 4530–4533.

* `exists_yperp_num`: the number `σ` of `CorrBd` ("`‖R_T h₀‖ = o(1)` by eq:yperp at the terminal
  source"): off the exceptional set `yBad` of the present and the visit `j`, over compact sets,
  `e^{-j} ‖T⁻¹ u‖ ≤ C e^{-δ j} ‖u‖` for `u ∈ Y₂^⊥`;
* `yBad_late`: that exceptional set has small mass for late `j`;
* `small_of_pyt`: the number `κ₀` from Lemma 8.3 (`b_j ‖P_Y T‖ ≤ C`) and the size of `h₀ = H + Δ`.
-/

open MeasureTheory Set Filter Topology Matrix Metric ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open Dynamics Moduli Thm18 GeomAtlas Sat11Com Sat9Box StratumCharts Sat14Disc RelPrefix58

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **eq:yperp at the terminal source** (tex 1854–1864, 3123): `K` the marked lifts of the earlier
points, `L` of the terminal points; `C` depends on these compact sets only -/
theorem exists_yperp_num {G : Cover (g := g) (κ := κ) μ}
    (hrow : ∀ q : G.Mt, G.harmQ q (G.dev q).2 ≤ 1) {K L : Set G.Mt} (hK : IsCompact K)
    (hL : IsCompact L) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (j : ℕ) (p : G.Mt), δ ≤ 1 → p ∈ K →
      G.pr p ∈ G.good → G.sec (SL2.aSL (j : ℝ) • G.pr p) ∈ L →
      Real.sqrt (extNormSq 1 (G.relCocycle.M (SL2.aSL (-(j : ℝ))) (SL2.aSL (j : ℝ) • G.pr p))) ≤
        Real.exp ((1 - δ) * j) →
      ∀ u, G.V.Ωf u (G.ρ (Sat13Rel.trMat G j p)⁻¹ (G.dev p).2) = 0 →
        Real.exp (-(j : ℝ)) * ‖G.ρ (Sat13Rel.trMat G j p) u‖ ≤
          C * Real.exp (-(δ * j)) * ‖u‖ := by
  obtain ⟨CK, hCK, hcK⟩ := G.harmQ_comparable_on_compact K hK
  obtain ⟨CL, hCL, hcL⟩ := G.harmQ_comparable_on_compact L hL
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn G.dev_cont.continuousOn
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set c := (B * M) ^ 2 * CL with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨Real.sqrt (CK * ((6 * c + 4) * CL)), Real.sqrt_nonneg _,
    fun δ j p hδ hp hpg hpL hl u hu => ?_⟩
  set γ := Sat13Rel.trMat G j p with hγ
  set Y := SL2.aSL (j : ℝ) • G.pr p with hY
  have hYg : Y ∈ G.good := (G.smul_mem_good_iff _ _).2 hpg
  have hz : γ⁻¹ • SL2.aSL (j : ℝ) • p = G.sec Y := trMat_inv_smul hpg
  have hrow2 : (G.dev (G.sec Y)).2 = Real.exp (-(j : ℝ)) • G.ρ γ⁻¹ (G.dev p).2 := by
    rw [← hz, G.dev_deck, G.dev_aSL]; exact map_smul _ _ _
  have hu' : G.V.Ωf u (G.dev (G.sec Y)).2 = 0 := by rw [hrow2, map_smul, hu, smul_zero]
  have htc : ∀ w, G.V.Ωf (G.dev (G.sec Y)).1 w ^ 2 ≤ c * G.harmQ (G.sec Y) w := fun w => by
    have h1 := hΩ (G.dev (G.sec Y)).1 w
    have h2 : ‖(G.dev (G.sec Y)).1‖ ≤ M :=
      (norm_fst_le _).trans ((hM₀ _ hpL).trans (le_max_right _ _))
    have h3 : |G.V.Ωf (G.dev (G.sec Y)).1 w| ≤ B * M * ‖w‖ := h1.trans (by gcongr)
    calc G.V.Ωf (G.dev (G.sec Y)).1 w ^ 2 = |G.V.Ωf (G.dev (G.sec Y)).1 w| ^ 2 := (sq_abs _).symm
      _ ≤ (B * M * ‖w‖) ^ 2 := by gcongr
      _ = (B * M) ^ 2 * ‖w‖ ^ 2 := by ring
      _ ≤ (B * M) ^ 2 * (CL * G.harmQ (G.sec Y) w) := by gcongr; exact (hcL _ hpL w).1
      _ = _ := by rw [hc]; ring
  have h := Sat14Com.yperp_at G hrow hYg hδ hl hc0 htc hu'
  have hback : SL2.aSL (-(j : ℝ)) • G.sec Y = γ⁻¹ • p := by
    rw [← hz, ← G.deck_comm, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  have hq : G.harmQ (SL2.aSL (-(j : ℝ)) • G.sec Y) u = G.harmQ p (G.ρ γ u) := by
    rw [hback, ← G.harmQ_deck γ, smul_inv_smul]
  rw [hq] at h
  refine le_of_sq_le_sq ?_ (by positivity)
  have e1 : Real.exp (-(j : ℝ)) ^ 2 = Real.exp (-(2 * (j : ℝ))) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-(δ * j)) ^ 2 = Real.exp (-(2 * δ * j)) := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  have e3 : Real.sqrt (CK * ((6 * c + 4) * CL)) ^ 2 = CK * ((6 * c + 4) * CL) :=
    Real.sq_sqrt (by positivity)
  calc (Real.exp (-(j : ℝ)) * ‖G.ρ γ u‖) ^ 2
      = Real.exp (-(2 * (j : ℝ))) * ‖G.ρ γ u‖ ^ 2 := by rw [mul_pow, e1]
    _ ≤ Real.exp (-(2 * (j : ℝ))) * (CK * G.harmQ p (G.ρ γ u)) := by
        gcongr; exact (hcK p hp _).1
    _ = CK * (Real.exp (-(2 * (j : ℝ))) * G.harmQ p (G.ρ γ u)) := by ring
    _ ≤ CK * ((6 * c + 4) * Real.exp (-(2 * δ * j)) * G.harmQ (G.sec Y) u) := by gcongr
    _ ≤ CK * ((6 * c + 4) * Real.exp (-(2 * δ * j)) * (CL * ‖u‖ ^ 2)) := by
        gcongr; exact (hcL _ hpL u).2
    _ = (Real.sqrt (CK * ((6 * c + 4) * CL)) * Real.exp (-(δ * j)) * ‖u‖) ^ 2 := by
        rw [mul_pow, mul_pow, e2, e3]; ring

/-- exponential tails are small from some index on -/
lemma late_of_exp {C c : ℝ} (hc : 0 < c) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ENNReal.ofReal (C * Real.exp (-c * j)) ≤ ε :=
  ENNReal.tendsto_atTop_zero.1 (ENNReal.tendsto_atTop_zero_of_tsum_ne_top
    (Sat9Rel.tsum_exp_ne_top hc (C := C) fun _ => le_rfl)) ε (pos_iff_ne_zero.2 hε)

/-- **the exceptional sources of eq:yperp between the present and the visit `j` have small mass for
late `j`** (tex 1862, 3123) -/
theorem yBad_late {I : StratumInputs 𝔐 μ} {ρ : Measure (unitAreaLocus A)}
    {δ c : {c : ℝ // 0 < c}} {C : ℝ≥0} (h : YTail I ρ δ c C) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ρ (yBad I δ 0 j) ≤ ε := by
  obtain ⟨j₀, hj₀⟩ := late_of_exp (C := C) c.2 hε
  refine ⟨j₀, fun j hj => (h 0 j).trans (le_trans (le_of_eq ?_) (hj₀ j hj))⟩
  rw [neg_mul]

section Num

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas G Wf p}

/-- **the number `κ₀`** (tex 3063–3071, 3121–3122: "`‖T R_T h₀‖ ≪ (c + c_r) d`"): from Lemma 8.3 in
the form `b ‖P_Y T w‖ ≤ C₈ ‖w‖` and the size of `h₀ = H + Δ`, `Δ` with values in `Q ⊂ K`, which `T`
and `P_Y` fix -/
theorem small_of_pyt {γ : G.Γ} {j : ℕ} {PY h H Δ : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)}
    {Q : Submodule ℝ (Fin G.V.dV → ℝ)} (hQ : Q ≤ G.V.K) (hfix : ∀ v ∈ Q, PY v = v)
    {b C₈ c₁ c₂ : ℝ} (hb : 0 < b) (hC₈ : 0 ≤ C₈)
    (hpyt : ∀ w, b * ‖PY (G.ρ γ⁻¹ w)‖ ≤ C₈ * ‖w‖) (hh : ∀ v, h v = H v + Δ v)
    (hH : ∀ v, ‖H v‖ ≤ c₁ * (Real.exp (-(j : ℝ)) * b) * ‖v‖) (hΔQ : ∀ v, Δ v ∈ Q)
    (hΔ : ∀ v, ‖Δ v‖ ≤ c₂ * Real.exp (-(j : ℝ)) * ‖v‖) (v : Fin G.V.dV → ℝ) :
    Real.exp j * ‖PY (G.ρ γ⁻¹ (h v))‖ ≤ (C₈ * c₁ + c₂) * ‖v‖ := by
  have e : Real.exp (j : ℝ) * Real.exp (-(j : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : PY (G.ρ γ⁻¹ (h v)) = PY (G.ρ γ⁻¹ (H v)) + Δ v := by
    rw [hh, map_add, map_add, G.ρ_K γ⁻¹ (Δ v) (hQ (hΔQ v)), hfix _ (hΔQ v)]
  have h2 : ‖PY (G.ρ γ⁻¹ (H v))‖ ≤ C₈ * c₁ * Real.exp (-(j : ℝ)) * ‖v‖ := by
    refine le_of_mul_le_mul_left ((hpyt (H v)).trans ?_) hb
    calc C₈ * ‖H v‖ ≤ C₈ * (c₁ * (Real.exp (-(j : ℝ)) * b) * ‖v‖) := by gcongr; exact hH v
      _ = _ := by ring
  rw [h1]
  calc Real.exp (j : ℝ) * ‖PY (G.ρ γ⁻¹ (H v)) + Δ v‖
      ≤ Real.exp j * (C₈ * c₁ * Real.exp (-(j : ℝ)) * ‖v‖ + c₂ * Real.exp (-(j : ℝ)) * ‖v‖) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add h2 (hΔ v))
    _ = (Real.exp (j : ℝ) * Real.exp (-(j : ℝ))) * ((C₈ * c₁ + c₂) * ‖v‖) := by ring
    _ = _ := by rw [e, one_mul]

end Num

end Sat15Com
end RationalBilliards
