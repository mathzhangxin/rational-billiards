/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.TestObjects

/-!
# The wedge bound of Lemma 10.1 from Lemma 5.5

The numerator of the estimate of Lemma 10.1 (tex 4236–4243): "the numerator has upper rate `Λ_i +
max(λ_{i+1}, 0)`, by Lemma 5.5", for the transport `T` of the source on `π⁻¹ B_Z`.

* `WedgeGood G j ω k C R`: the exterior norm in degree `k` of the relative cocycle over the segment
  from `a_{-j} ω` to `ω` is at most `e^R` in the `J` norms (the event of Lemma 5.5), and the `J`
  norms at the two end lifts are comparable to the Euclidean ones in degree `k` ("on compact
  endpoint restrictions in the original norms", tex 1810–1812);
* `relRate_le`: the rate `M_{i+1}` is at most `Λ_i + max(λ_{i+1}, 0)` for `i ≤ n`;
* `wedge_mass`: the event of Lemma 5.5 fails with mass `C e^{-cj}`, for the measure of the top
  theorem.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Mix

open Thm18 Thm18.StratumInputs Dynamics Moduli FlatGr Thm18.Cover RelFlat
  StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7 Sat9Mix DiscreteAssembly StageMixRelV9

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Abs

variable (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- the coordinates of `V` in the Euclidean model -/
noncomputable def toEn : (Fin G.V.dV → ℝ) ≃ₗ[ℝ] En K.d :=
  (rowCastL G hd).trans (WithLp.linearEquiv 2 ℝ (Fin K.d → ℝ)).symm

lemma toEn_apply (v : Fin G.V.dV → ℝ) : toEn G hd v = WithLp.toLp 2 (rowCast G hd v) := rfl

lemma form_toEn (u v : Fin G.V.dV → ℝ) :
    omCLM (omK G hd) (toEn G hd u) (toEn G hd v) = G.V.Ωf u v := by
  rw [omCLM_apply]
  exact omK_apply G hd u v

/-- a change of the names of the rows does not change volumes -/
lemma gramDet_reindex {a b k : ℕ} (e : Fin a ≃ Fin b) (M : Matrix (Fin b) (Fin k) ℝ) :
    gramDet (M.submatrix e id) = gramDet M := by
  rw [gramDet, gramDet, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

/-- **The source is good for the wedge bound in degree `k`** (tex 1802–1812, 4236–4243) -/
structure WedgeGood (j : ℕ) (ω : unitAreaLocus A) (k : ℕ) (C R : ℝ) : Prop where
  good : ω ∈ G.good
  /-- (Lemma 5.5; the failure has mass `C e^{-cj}`, `wedge_mass`) -/
  ext : extNormSq k (G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • ω)) ≤ Real.exp R ^ 2
  /-- (G, compactness at the two ends, tex 1810–1812) -/
  cmp : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ C₁ * C₂ ≤ C ∧
    (∀ Y : Matrix _ (Fin k) ℝ, gramDet (Psi G (G.sec ω) * Y) ≤ C₁ ^ 2 * gramDet Y) ∧
    ∀ Y : Matrix _ (Fin k) ℝ, gramDet Y ≤
      C₂ ^ 2 * gramDet (Psi G (G.sec (SL2.aSL (-(j : ℝ)) • ω)) * Y)

/-- the deck element of the transport to time zero is that of the cocycle -/
lemma γint_zero (j : ℕ) {ω : unitAreaLocus A} (hω : ω ∈ G.good) :
    γint G j 0 ω = (G.deckElt (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • ω))⁻¹ := by
  have hx : SL2.aSL (-(j : ℝ)) • ω ∈ G.good := (G.smul_mem_good_iff _ ω).2 hω
  have e0 : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by simp [SL2.aSL_zero]
  have e1 : (SL2.aSL (((0 : ℕ) : ℝ) - j)) = SL2.aSL (-(j : ℝ)) := by simp
  have h1 := G.deckElt_spec (SL2.aSL j) hx
  have e2 : SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • ω = ω := by
    rw [smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  rw [e2] at h1
  rw [γint, e0, e1]
  refine G.deckElt_unique hω ?_
  have h2 : G.sec ω = (G.deckElt (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • ω))⁻¹ • SL2.aSL (j : ℝ) •
      G.sec (SL2.aSL (-(j : ℝ)) • ω) := by rw [← h1, inv_smul_smul]
  conv_rhs => rw [h2]
  rw [← G.deck_comm, smul_smul (SL2.aSL (-(j : ℝ))), SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero,
    one_smul]

/-- **The wedge bound of the transport of a source** (tex 4236–4243) -/
theorem WedgeGood.wedge {j : ℕ} {ω : unitAreaLocus A} {k : ℕ} {C R : ℝ} (H : WedgeGood G j ω k C R)
    {T : En K.d ≃L[ℝ] En K.d} (hT : ∀ v, T (toEn G hd v) = toEn G hd (G.ρ (γint G j 0 ω) v))
    (W : Matrix (Fin K.d) (Fin k) ℝ)
    (hW : ∀ a, omCLM (omK G hd) (WithLp.toLp 2 (W *ᵥ a)) (toEn G hd (rows G j ω).1) = 0 ∧
      omCLM (omK G hd) (WithLp.toLp 2 (W *ᵥ a)) (toEn G hd (rows G j ω).2) = 0) :
    gramDet (opM (T : En K.d →L[ℝ] En K.d) * W) ≤ (C * Real.exp R) ^ 2 * gramDet W := by
  set x := SL2.aSL (-(j : ℝ)) • ω with hx
  have hxg : x ∈ G.good := (G.smul_mem_good_iff _ ω).2 H.good
  have e2 : SL2.aSL (j : ℝ) • x = ω := by
    rw [hx, smul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  -- the frame in the coordinates of `V`
  set W' : Matrix (Fin G.V.dV) (Fin k) ℝ := W.submatrix (finCongr hd).symm id with hW'
  have hWW : W = W'.submatrix (finCongr hd) id := by
    ext a b; simp [hW']
  have hmv : ∀ a, WithLp.toLp 2 (W *ᵥ a) = toEn G hd (W' *ᵥ a) := fun a => by
    rw [toEn_apply]
    congr 1
  -- its columns lie in `π⁻¹ B`
  have hc : ∀ a, ∃ w, Psi G (G.sec x) *ᵥ w = W' *ᵥ a := fun a => by
    obtain ⟨h1, h2⟩ := hW a
    rw [hmv, form_toEn] at h1 h2
    have h3 : G.inB (G.sec x) (G.V.absP (W' *ᵥ a)) := by
      constructor
      · have := G.V.Ωf_self ((G.dev (G.sec x)).1 + W' *ᵥ a)
        simp only [map_add, LinearMap.add_apply, G.V.Ωf_self, zero_add, add_zero] at this
        have h1' : G.V.Ωf (W' *ᵥ a) (G.dev (G.sec x)).1 = 0 := h1
        rw [h1', zero_add] at this
        exact this
      · have := G.V.Ωf_self ((G.dev (G.sec x)).2 + W' *ᵥ a)
        simp only [map_add, LinearMap.add_apply, G.V.Ωf_self, zero_add, add_zero] at this
        have h1' : G.V.Ωf (W' *ᵥ a) (G.dev (G.sec x)).2 = 0 := h2
        rw [h1', zero_add] at this
        exact this
    obtain ⟨w, hw⟩ := (mem_range_psiL G _ _).2 h3
    exact ⟨w, by rw [Psi_mulVec]; exact hw⟩
  choose cf hcf using hc
  set c : Matrix _ (Fin k) ℝ := Matrix.of fun i b => cf (Pi.single b 1) i with hcdef
  have hPc : Psi G (G.sec x) * c = W' := by
    ext i b
    have h := congrFun (hcf (Pi.single b 1)) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h
    rw [← h]
    rfl
  -- the transport in the coordinates of the cocycle
  have hTm : opM (T : En K.d →L[ℝ] En K.d) * W =
      (Psi G (G.sec ω) * (G.relCocycle.M (SL2.aSL j) x * c)).submatrix (finCongr hd) id := by
    refine Matrix.ext_iff_mulVec.2 fun a => ?_
    have h1 : opM (T : En K.d →L[ℝ] En K.d) *ᵥ (W *ᵥ a) = rowCast G hd
      (G.ρ (γint G j 0 ω) (W' *ᵥ a)) := by
      have h2 := opM_mulVec (T : En K.d →L[ℝ] En K.d) (WithLp.toLp 2 (W *ᵥ a))
      rw [WithLp.ofLp_toLp] at h2
      rw [← h2, hmv]
      change WithLp.ofLp (T _) = _
      rw [hT, toEn_apply]
    have h3 : G.ρ (γint G j 0 ω) (W' *ᵥ a) =
        (Psi G (G.sec ω) * (G.relCocycle.M (SL2.aSL j) x * c)) *ᵥ a := by
      have h4 := transport_Psi G (SL2.aSL j) hxg
      rw [e2] at h4
      rw [γint_zero G j H.good, ← hPc, ← Matrix.mul_assoc, ← h4, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec _ (ρV G _), ρV_mulVec]
    rw [← Matrix.mulVec_mulVec, h1, h3]
    rfl
  obtain ⟨C₁, C₂, h1, h2, h12, hA, hB⟩ := H.cmp
  have hgW : gramDet W = gramDet W' := by rw [hWW, gramDet_reindex]
  rw [hTm, gramDet_reindex, hgW]
  have hE := extNormSq_nonneg (l := k) (G.relCocycle.M (SL2.aSL j) x)
  have hg0 := gramDet_nonneg W'
  have hcc := hB c
  rw [hPc] at hcc
  calc _ ≤ C₁ ^ 2 * gramDet (G.relCocycle.M (SL2.aSL j) x * c) := hA _
    _ ≤ C₁ ^ 2 * (Real.exp R ^ 2 * (C₂ ^ 2 * gramDet W')) := by
        refine mul_le_mul_of_nonneg_left ((gramDet_mul_le_extNormSq _ _).trans ?_) (sq_nonneg _)
        exact mul_le_mul H.ext hcc (gramDet_nonneg _) (sq_nonneg _)
    _ = (C₁ * C₂ * Real.exp R) ^ 2 * gramDet W' := by ring
    _ ≤ _ := by
        have : 0 ≤ C₁ * C₂ := mul_nonneg h1 h2
        gcongr

end Abs

/-! ## The mass of the event of Lemma 5.5 -/

section Mass

/-- **The rate `M_{i+1} ≤ Λ_i + max(λ_{i+1}, 0)` for `i ≤ n`** (tex 4240–4246) -/
lemma relRate_le [IsProbabilityMeasure μ] {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) {i : ℕ}
    (hi : 2 * i ≤ I.G.V.N - 2) {Λ' : ℕ → ℝ} (hΛ' : ∀ b ≤ I.G.V.N - 2, Λ' b = I.Λ b) (r : ℕ) :
    RelCocycle.relRate Λ' (I.G.V.N - 2) r (i + 1) ≤ I.Λ i + max (I.Λ (i + 1) - I.Λ i) 0 := by
  have h0 : 0 ≤ I.Λ i := I.Λ_nonneg (by omega)
  unfold RelCocycle.relRate
  split_ifs with hne
  · refine Finset.sup'_le _ _ fun b hb => ?_
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.1 hb
    rw [hΛ' b (by have := Finset.mem_range.1 h1; omega)]
    rcases Nat.lt_or_ge i b with h | h
    · have e : b = i + 1 := by omega
      rw [e]
      linarith [le_max_left (I.Λ (i + 1) - I.Λ i) 0]
    · have := L57R.Λ_mono I h hi
      linarith [le_max_right (I.Λ (i + 1) - I.Λ i) 0]
  · linarith [le_max_right (I.Λ (i + 1) - I.Λ i) 0]

/-- **The event of Lemma 5.5 in degree `i + 1` fails with mass `C e^{-cj}`** (tex 1802–1812), for
the measure of the top theorem; `i ≤ n`, every slack `ε > 0`.  So `WedgeGood.ext` holds at the
source of a row outside a summable loss, which goes to the exceptional points
(`Sat8Mix.MixFcAtR.Exc`). -/
theorem wedge_mass {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) {i : ℕ} (hi : 2 * i ≤ I.G.V.N - 2)
    (hir : i + 1 ≤ I.G.V.N - 2 + I.G.V.r) {ε : ℝ} (hε : 0 < ε) :
    ∃ C c : ℝ, 0 < c ∧ ∀ j : ℕ,
      ν {ω | ¬ extNormSq (i + 1) (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • ω)) ≤
        Real.exp ((I.Λ i + max (I.Λ (i + 1) - I.Λ i) 0 + ε) * j) ^ 2} ≤
        ENNReal.ofReal (C * Real.exp (-c * j)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨C, hC, hCs⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  let Λ' : ℕ → ℝ := fun b => if b ≤ I.G.V.N - 2 then I.Λ b else 0
  have hΛ' : ∀ b, 0 ≤ Λ' b := fun b => by
    by_cases hb : b ≤ I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact I.Λ_nonneg hb
    · simp only [Λ', hb, ↓reduceIte, le_refl]
  have hΛΛ' : ∀ b ≤ I.G.V.N - 2, I.Λ b = Λ' b := fun b hb => by simp only [Λ', hb, ↓reduceIte]
  have hnorm := RelCocycle.normRates_congr (Λ := I.Λ) (Λ' := Λ') _ _ hΛΛ'
    (Cover.normRates_backwardClass_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O ν hU hgood Cb hCb (fun j a => hH a j))
  have hstep := I.stepTails_backwardClass hg hκ ν ⟨C, hC, hCs⟩
  have hrate := relRate_le I hi (fun b hb => (hΛΛ' b hb).symm) I.G.V.r
  set Rt := I.Λ i + max (I.Λ (i + 1) - I.Λ i) 0 with hRt
  obtain ⟨C', c', hc', hbd⟩ := I.G.relCocycle.ext_norm_bound_inv measurable_smul_unitArea
    (backwardClass ν) (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm hstep hir hε
  refine ⟨C', c', hc', fun j => ?_⟩
  have hcl : backwardClass ν ν := by
    refine ⟨0, le_rfl, ?_⟩
    simp only [neg_zero, SL2.aSL_zero, one_smul, Measure.map_id']
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono ?_ (measure_ne_top _ _)).trans (hbd j _ hcl))
  intro x hx
  have hx' := not_le.1 hx
  have hE := (pow_pos (Real.exp_pos ((Rt + ε) * j)) 2).trans hx'
  have hlog := Real.log_lt_log (pow_pos (Real.exp_pos _) 2) hx'
  rw [Real.log_pow, Real.log_exp] at hlog
  change ε * j < |Real.log (extNormSq (i + 1) (I.G.relCocycle.M (SL2.aSL j)
      (SL2.aSL (-(j : ℝ)) • x))) / 2 - j * RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r (i + 1)|
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have := mul_le_mul_of_nonneg_left hrate hj
  refine lt_of_lt_of_le ?_ (le_abs_self _)
  push_cast at hlog
  nlinarith

end Mass

end Sat10Mix
end RationalBilliards
