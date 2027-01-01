/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.ProjectionBounded

/-!
# The second row at the terminal end

Paper, tex 1782–1810 (Lemma 5.5 in degree one), 3143–3146, 3404–3407: "the second rows at the
terminal ends agree up to the factor `κ`": if `Ω(x, u) = 0` then `e^{-j} T u → 0`, since `T`
contracts `e^{-j} x` and grows slower than `e^{j}` on `π⁻¹B`.

* `relRate_one_lt`: the rate of the relative cocycle in degree one is less than one;
* `exists_rowY`: `e^{-j} ‖T u‖ ≤ C_y e^{-ε₂ j} ‖u‖` for `Ω(x, u) = 0`, off a set of small mass at
  late visits; applied to `u = y' - Ω(x, y') y`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open MixedCase Cor59Alg Sat14Com RelPrefix58 Sat10Rel Sat13Rel Sat15Com
open Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageCodingV3 Sat10Inc
open Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the rate in degree one is less than one** (tex 1782–1810: `max(Λ_0, Λ_1) < 1`) -/
lemma relRate_one_lt [IsProbabilityMeasure μ] (I : StratumInputs 𝔐 μ) :
    RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r 1 < 1 := by
  unfold RelCocycle.relRate
  split_ifs with hne
  · refine (Finset.sup'_lt_iff _).2 fun b hb => ?_
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hb
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with rfl | rfl
    · rw [I.Λ_zero]; exact one_pos
    · exact I.Λ_one_lt
  · exact one_pos

/-- the length of a vector as a volume of one column -/
lemma gramDet_oneCol {d : ℕ} (v : Fin d → ℝ) :
    gramDet (Matrix.of fun i (_ : Fin 1) => v i) = eucl v ^ 2 := by
  rw [eucl_sq, gramDet, Matrix.det_fin_one]
  simp [Matrix.mul_apply, dotProduct]

/-- **the growth on `π⁻¹B` in degree one at a visit** (tex 1782–1810) -/
lemma eucl_T_perp {I : StratumInputs 𝔐 μ} {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (j : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hup : ∀ u, eucl (frS I.G (SL2.aSL (j : ℝ) • I.G.pr p) u) ≤ a * eucl u)
    (hlo : ∀ u, b * eucl u ≤ eucl (frV I.G p u)) {v : Fin I.G.V.dV → ℝ}
    (hv : I.G.V.Ωf (I.G.dev p).1 v = 0 ∧ I.G.V.Ωf (I.G.dev p).2 v = 0) :
    eucl (I.G.ρ (trMat I.G j p)⁻¹ v) ≤ a / b *
      Real.sqrt (extNormSq 1 (I.G.relCocycle.M (SL2.aSL (j : ℝ)) (I.G.pr p))) * eucl v := by
  set M : Matrix (Fin I.G.V.dV) (Fin 1) ℝ := Matrix.of fun i _ => v i with hM
  have hMc : ∀ c, M *ᵥ c = c 0 • v := fun c => by
    funext i; simp [hM, Matrix.mulVec, dotProduct, mul_comm]
  have h1 := wedge_visit (I := I) hp j ha hb hup hlo M (fun c => by
    rw [hMc, map_smul, map_smul, hv.1, hv.2, smul_zero]; exact ⟨rfl, rfl⟩)
  have h2 : flatHom I.G (trMat I.G j p)⁻¹ * M =
      Matrix.of fun i (_ : Fin 1) => (I.G.ρ (trMat I.G j p)⁻¹ v) i := by
    ext i k
    rw [← flatHom_mulVec]; simp [hM, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [h2, gramDet_oneCol, hM, gramDet_oneCol, pow_one, ← mul_pow] at h1
  exact (pow_le_pow_iff_left₀ (eucl_nonneg _) (mul_nonneg (mul_nonneg (div_nonneg ha hb.le)
    (Real.sqrt_nonneg _)) (eucl_nonneg _)) two_ne_zero).1 h1

/-- **the second row of the partner at the terminal end** (tex 3143–3146, 3404–3407): for
`Ω(x, u) = 0`, `e^{-j} T u` is exponentially small at late visits off a set of small mass.
Order of the constants: compact sets `K, L`, the loss `ε`; then `C_y, ε₂, j₀, Bad` -/
theorem exists_rowY [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (hN : 1 ≤ I.G.V.N - 2) {K L : Set I.G.Mt} (hK : IsCompact K)
    (hL : IsCompact L) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (Cy ε₂ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ Cy ∧ 0 < ε₂ ∧
      (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧
      ∀ (j : ℕ) (Y : unitAreaLocus A), Y ∉ Bad j → ∀ p ∈ K, I.G.pr p ∈ I.G.good →
        Y = SL2.aSL (j : ℝ) • I.G.pr p → I.G.sec Y ∈ L →
        ∀ u, I.G.V.Ωf (I.G.dev p).1 u = 0 →
          Real.exp (-(j : ℝ)) * ‖I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ u‖ ≤
            Cy * Real.exp (-(ε₂ * j)) * ‖u‖ := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  obtain ⟨a₁, b₁, ha₁, hb₁, hF₁⟩ := exists_frBd I.G (hK.union hL)
  obtain ⟨B, Cs, hB, hCs0, hΩ, hCs⟩ := exists_splitBd I.G hK
  obtain ⟨M₀, hM₀⟩ := (hK.union hL).exists_bound_of_continuousOn I.G.dev_cont.continuousOn
  have hR := relRate_one_lt I
  set R := RelCocycle.relRate I.Λ (I.G.V.N - 2) I.G.V.r 1 with hRd
  have hδ : 0 < (1 - R) / 2 := by linarith
  obtain ⟨C, c, hc, h⟩ := ext_tail hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys hheight
    hgood (i := 1) (by omega) hδ
  obtain ⟨j₀, hj₀⟩ := late_of_exp (C := C) hc hε
  set d₁ : ℝ := (I.G.V.dV : ℝ) + 1 with hd₁
  have hd₁0 : 0 < d₁ := by positivity
  set M := d₁ * max 0 M₀ with hM
  have hM0 : 0 ≤ M := by positivity
  have hdM : ∀ q ∈ K ∪ L, eucl (I.G.dev q).1 ≤ M ∧ eucl (I.G.dev q).2 ≤ M := fun q hq => by
    have h1 := (hM₀ q hq).trans (le_max_right 0 _)
    exact ⟨(eucl_le_norm _).trans (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans h1) hd₁0.le),
      (eucl_le_norm _).trans (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans h1) hd₁0.le)⟩
  set ε₂ := min ((1 - R) / 2) 1 with hε₂
  have e1 : ε₂ ≤ (1 - R) / 2 := min_le_left _ _
  have e2 : ε₂ ≤ 1 := min_le_right _ _
  refine ⟨(B * M * M + a₁ / b₁ * Cs) * d₁, ε₂, j₀, fun j => {x | (1 - R) / 2 * j <
    |Real.log (extNormSq 1 (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x))) / 2 - j * R|},
    by positivity, lt_min hδ one_pos, fun j hj => (h j).trans (hj₀ j hj), ?_⟩
  intro j Y hYB p hpK hpg hYp hYL u hu
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hYb : SL2.aSL (-(j : ℝ)) • Y = I.G.pr p := by
    rw [hYp, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  rw [mem_ofPred_eq, not_lt, hYb] at hYB
  have hYg : Y ∈ I.G.good := by rw [hYp]; exact (I.G.smul_mem_good_iff _ _).2 hpg
  set E := extNormSq 1 (I.G.relCocycle.M (SL2.aSL (j : ℝ)) (I.G.pr p)) with hE
  have hE0 : 0 ≤ E := extNormSq_nonneg _
  have k4 : Real.sqrt E ≤ Real.exp ((R + (1 - R) / 2) * j) := by
    rcases hE0.eq_or_lt with h | h
    · rw [← h, Real.sqrt_zero]; exact (Real.exp_pos _).le
    · rw [← Real.exp_log (Real.sqrt_pos.2 h), Real.log_sqrt hE0]
      exact Real.exp_le_exp.2 (by have := (abs_le.1 hYB).2; linarith)
  obtain ⟨b, hb, hub⟩ := split_rows p u
  rw [hu, zero_smul, add_zero] at hub
  have hbn : eucl b ≤ Cs * eucl u := by
    have h1 := hCs p hpK u
    rw [hu, zero_smul, add_zero] at h1
    have h2 : b = u - I.G.V.Ωf u (I.G.dev p).2 • (I.G.dev p).1 := by
      rw [eq_sub_iff_add_eq, add_comm]; exact hub.symm
    rw [h2]; exact h1
  have hFY := hF₁ _ (Or.inr hYL) (by rw [I.G.pr_sec _ hYg.2]; exact hYg)
  have h3 := eucl_T_perp (I := I) hpg j ha₁.le hb₁ (fun u => by
    have := (hFY u).2
    rwa [frV_sec' hYg, hYp] at this) (fun u => (hF₁ p (Or.inl hpK) hpg u).1) hb
  have h4 : I.G.ρ (trMat I.G j p)⁻¹ u = I.G.V.Ωf u (I.G.dev p).2 •
      (Real.exp (-(j : ℝ)) • (I.G.dev (I.G.sec Y)).1) + I.G.ρ (trMat I.G j p)⁻¹ b := by
    conv_lhs => rw [hub]
    rw [map_add, map_smul, (rows_term hpg j).1, ← hYp]
  set t := I.G.V.Ωf u (I.G.dev p).2 with ht
  have h5 : |t| ≤ B * eucl u * M := (hΩ _ _).trans
    (mul_le_mul_of_nonneg_left (hdM p (Or.inl hpK)).2 (mul_nonneg hB (eucl_nonneg _)))
  have hu0 := eucl_nonneg u
  have x1 : 0 < Real.exp (-(j : ℝ)) := Real.exp_pos _
  have h6 : eucl (I.G.ρ (trMat I.G j p)⁻¹ u) ≤ B * eucl u * M * (Real.exp (-(j : ℝ)) * M) +
      a₁ / b₁ * Real.exp ((R + (1 - R) / 2) * j) * (Cs * eucl u) := by
    rw [h4]
    refine (eucl_add_le _ _).trans (add_le_add ?_ (h3.trans ?_))
    · rw [eucl_smul, eucl_smul, abs_of_pos x1]
      exact mul_le_mul h5 (mul_le_mul_of_nonneg_left (hdM _ (Or.inr hYL)).1 x1.le)
        (mul_nonneg x1.le (eucl_nonneg _)) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left k4 (by positivity)) hbn (eucl_nonneg _)
        (by positivity)
  have x2 : Real.exp (-(j : ℝ)) * Real.exp (-(j : ℝ)) ≤ Real.exp (-(ε₂ * j)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  have x3 : Real.exp (-(j : ℝ)) * Real.exp ((R + (1 - R) / 2) * j) ≤ Real.exp (-(ε₂ * j)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ Real.exp (-(j : ℝ)) * (B * eucl u * M * (Real.exp (-(j : ℝ)) * M) +
        a₁ / b₁ * Real.exp ((R + (1 - R) / 2) * j) * (Cs * eucl u)) :=
        mul_le_mul_of_nonneg_left ((Sat14Com.norm_le_eucl _).trans h6) x1.le
    _ = B * M * M * eucl u * (Real.exp (-(j : ℝ)) * Real.exp (-(j : ℝ))) +
        a₁ / b₁ * Cs * eucl u * (Real.exp (-(j : ℝ)) * Real.exp ((R + (1 - R) / 2) * j)) := by ring
    _ ≤ B * M * M * eucl u * Real.exp (-(ε₂ * j)) +
        a₁ / b₁ * Cs * eucl u * Real.exp (-(ε₂ * j)) :=
        add_le_add (mul_le_mul_of_nonneg_left x2 (by positivity))
          (mul_le_mul_of_nonneg_left x3 (by positivity))
    _ = (B * M * M + a₁ / b₁ * Cs) * Real.exp (-(ε₂ * j)) * eucl u := by ring
    _ ≤ (B * M * M + a₁ / b₁ * Cs) * Real.exp (-(ε₂ * j)) * (d₁ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (eucl_le_norm u) (by positivity)
    _ = _ := by ring

end Sat17Com
end RationalBilliards
