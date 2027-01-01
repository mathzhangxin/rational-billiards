/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.CorrectionNumbersFromTails
import RationalBilliards.Sec08_Matching.CorrectionPositiveStage
import RationalBilliards.Sec08_Matching.CorrectionRates
import RationalBilliards.Sec08_Matching.PatchesCoverBoxes

/-!
# Lemma 8.3 at the late retained visits of a positive discrete stage

Paper, tex 3063–3117, eq:PYT, `S ≠ K` (`ℓ < n`).

* `ae_termRep`: at almost every terminal point the paper's representative of `F_Y/G_Y`
  (`StratumInputs.wCan`), normalized, is a `TermRep`, and `b_j` times its pull-back has the length
  `qnPin = ‖q_j‖`;
* `exists_pyt`: **eq:PYT of Lemma 8.3**: `b_j ‖P_Y T v‖ ≤ C₈ ‖v‖` at every late
  visit off a set of small mass,
  for the marked points in a compact set, `‖q_j‖ ≤ C_q` and `P_Y` bounded with kernel `T D`.

Only the first sentence of Lemma 8.3 (eq:PYT) is stated and proved here.  The second one (tex
3097–3100: the image of `b_j T` modulo `T D` lies in the terminal lifted next line up to `o(1)`,
with zero limiting `Q` component) is `Sat17Com.exists_line` (`Sec08_Matching/LiftedLine.lean`).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Cor59Alg Sat14Com RelPrefix58
open Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageCodingV3 Sat10Inc
open Thm18.Cover Thm18.Cover.FlatBundle

section Alg

/-- the symplectic complement of a plane is every plane of the complementary dimension that is
orthogonal to it (tex 1725–1726, 3112) -/
theorem annih_frame {d k l : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} (hJ : J.transpose * J = 1)
    {P : Matrix (Fin d) (Fin l) ℝ} {Q : Matrix (Fin d) (Fin k) ℝ} (hP : 0 < gramDet P)
    (hQ : 0 < gramDet Q) (hQP : ∀ u v, (Q *ᵥ u) ⬝ᵥ (J *ᵥ (P *ᵥ v)) = 0) (hkl : k + l = d)
    {α : Fin d → ℝ} (hα : ∀ v, α ⬝ᵥ (J *ᵥ (P *ᵥ v)) = 0) : ∃ e, Q *ᵥ e = α := by
  have iP := (gramDet_pos_iff _).1 hP
  have iQ := (gramDet_pos_iff _).1 hQ
  set M := J * P with hM
  have iM : Function.Injective M.mulVec := fun u v h => by
    rw [hM, ← mulVec_mulVec, ← mulVec_mulVec] at h
    have := congrArg (fun w => J.transpose *ᵥ w) h
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hJ, Matrix.one_mul] at this
    exact iP this
  set T := M.transpose.mulVecLin with hT
  have hker : ∀ β : Fin d → ℝ, (∀ v, β ⬝ᵥ (J *ᵥ (P *ᵥ v)) = 0) → β ∈ LinearMap.ker T := by
    intro β hβ
    rw [LinearMap.mem_ker, hT, mulVecLin_apply]
    refine dotProduct_self_eq_zero.1 ?_
    rw [dot_mulVec_l, transpose_transpose, hM, ← mulVec_mulVec]
    exact hβ _
  have hrT : LinearMap.range T = ⊤ :=
    LinearMap.range_eq_top.2 (AssemblyLin.transpose_mulVec_surjective M iM)
  have hrn := LinearMap.finrank_range_add_finrank_ker T
  rw [hrT, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
  have hle : LinearMap.range Q.mulVecLin ≤ LinearMap.ker T := by
    rintro _ ⟨u, rfl⟩
    exact hker _ fun v => hQP u v
  have hrQ : Module.finrank ℝ (LinearMap.range Q.mulVecLin) = k := by
    rw [LinearMap.finrank_range_of_inj (f := Q.mulVecLin) iQ, Module.finrank_fin_fun]
  have h := Submodule.eq_of_le_of_finrank_le hle (by omega)
  have h2 := hker α hα
  rw [← h] at h2
  exact h2

lemma eucl_sub_le {d : ℕ} (u v : Fin d → ℝ) : eucl (u - v) ≤ eucl u + eucl v := by
  have h : eucl (-v) = eucl v := by rw [← neg_one_smul ℝ v, eucl_smul]; simp
  rw [sub_eq_add_neg, ← h]; exact eucl_add_le _ _

end Alg

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the canonical flag is its own symplectic dual at almost every terminal point** (Prop. 5.3 (i),
tex 1725–1726), in the form of a pairing of frames -/
theorem ae_perp [𝔐.CoverFacts] (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) (ν : Measure (unitAreaLocus A))
    [IsProbabilityMeasure ν] {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k}
    (hFl : I.IsCanonFlag FI ν Fl) {k r : ℕ} (hk : k ≤ I.G.V.N - 2) (hr : r ≤ I.G.V.N - 2)
    (hkr : k + r = I.G.V.N - 2) :
    ∀ᵐ Y ∂ν, ∀ u v, (frS FI k (Fl k hk (τB FI Y)).1 *ᵥ u) ⬝ᵥ
      (I.G.V.Jb *ᵥ (frS FI r (Fl r hr (τB FI Y)).1 *ᵥ v)) = 0 := by
  obtain ⟨hm, hπ, hFU, -, hun, -⟩ := hFl
  obtain rfl : r = I.G.V.N - 2 - k := by omega
  have : IsProbabilityMeasure (ν.map (τB FI)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_τB FI).aemeasurable).2 inferInstance
  have h := ae_perpB_eq FI k (fun a : 𝔐.excludedLoci x₀ => a.1) (fun a => 𝔐.height hg hκ a.1)
    (fun a => 𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)) ⟨∅, Or.inl rfl⟩ hk
    (ν.map (τB FI)) (hm _ hk) (hπ _ hk) (hFU _ hk) (hm _ hr) (hπ _ hr) (hun _ hr)
  filter_upwards [ae_of_ae_map (measurable_τB FI).aemeasurable h] with Y hY u v
  have h1 := perpB_orth FI k hk (Fl k hk (τB FI Y))
  rw [hY] at h1
  have h2 : (frS FI _ (Fl _ hr (τB FI Y)).1 *ᵥ v) ⬝ᵥ (I.G.V.Jb *ᵥ
      (frS FI k (Fl k hk (τB FI Y)).1 *ᵥ u)) = 0 := by
    rw [dot_mulVec_l, mulVec_mulVec, mulVec_mulVec, h1, zero_mulVec,
      dotProduct_zero]
  have h3 : ∀ a b : Fin (I.G.V.N - 2) → ℝ, a ⬝ᵥ (I.G.V.Jb *ᵥ b) = -(b ⬝ᵥ (I.G.V.Jb *ᵥ a)) :=
    fun a b => by
    have h4 := dot_mulVec_l I.G.V.Jb b a
    rw [I.G.V.Jb_anti, neg_mulVec, dotProduct_neg, dotProduct_comm] at h4
    exact h4
  rw [h3, h2, neg_zero]

/-- **the terminal representative of `F_Y/G_Y`** (tex 1946–1956, 3112–3114): at almost every
terminal
point the normalized `wCan`, read in the Hodge frame at the section point, is a `TermRep`; `b_j`
times the length of its pull-back to the visit `j` is `‖q_j‖ = qnPin` -/
theorem ae_termRep [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} (hFl : I.IsCanonFlag FI ν Fl)
    {ℓ r : ℕ} (hℓ : 2 * (ℓ + 1) ≤ I.G.V.N - 2) (hr : r + (ℓ + 1) = I.G.V.N - 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2) :
    ∀ᵐ Y ∂ν, ∃ w, TermRep I FI Fl ℓ Y w ∧ ∀ j : ℕ, bT I FI Fl hr1 j Y *
      eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ w) = I.qnPin FI Fl hr1 j Y := by
  have hr' : r ≤ I.G.V.N - 2 := Nat.le_of_succ_le hr1
  have hℓ' : ℓ ≤ I.G.V.N - 2 := by omega
  have hℓ1 : ℓ + 1 ≤ I.G.V.N - 2 := by omega
  have h1 := (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight hgood hFl hr1
    one_pos).2
  filter_upwards [h1, hgood, ae_perp hg hκ x₀ I FI ν hFl hℓ' hr1 (by omega),
    ae_perp hg hκ x₀ I FI ν hFl hℓ1 hr' (by omega), hFl.2.2.2.2.2] with Y ⟨⟨a1, a2⟩, a3, u, a4⟩ hY
      b1 b2 b3
  set W := I.wCan FI (Fl r hr') (Fl (r + 1) hr1) (τB FI Y) with hW
  set Q := orthB FI Y with hQ
  have q1 : Q * Q.transpose = 1 := orthB_mul_transpose FI Y
  have q2 : Q.transpose * Q = 1 := orthB_orth FI Y
  have q3 : ∀ a b, (Q.transpose *ᵥ a) ⬝ᵥ (I.G.V.Jb *ᵥ (Q.transpose *ᵥ b)) = a ⬝ᵥ (I.G.V.Jb *ᵥ b) :=
    fun a b => by
    rw [dot_mulVec_l, transpose_transpose, mulVec_mulVec, mulVec_mulVec, I.orthB_Jb FI Y]
  have hcan : ∀ k (hk : k ≤ I.G.V.N - 2) (c : Fin k → ℝ), I.canonFrames FI Fl k Y *ᵥ c =
      Q.transpose *ᵥ (frS FI k (Fl k hk (τB FI Y)).1 *ᵥ c) := fun k hk c => by
    rw [Sat13Disc.canonFrames_eq I FI Fl hk, mulVec_mulVec]
  have hb : ∀ h, I.G.balCocycle h Y = (orthB FI (h • Y)).transpose * (cocB FI h (τB FI Y) * Q) :=
    fun h => by
    rw [cocB_mul_orthB FI h hY, ← Matrix.mul_assoc, orthB_orth, Matrix.one_mul]
  have hWn : eucl W ≠ 0 := a1.ne'
  refine ⟨(eucl W)⁻¹ • (Q.transpose *ᵥ W), ⟨?_, fun c => ?_, ?_, ?_⟩, fun j => ?_⟩
  · rw [eucl_smul, abs_of_pos (inv_pos.2 a1), RelPrefix58.eucl_orth_mulVec
      (by rw [transpose_transpose]; exact q1), inv_mul_cancel₀ hWn]
  · rw [hcan ℓ hℓ', mulVec_smul, dotProduct_smul, q3, a4, b1, smul_zero]
  · obtain ⟨e, he⟩ := annih_frame I.G.V.Jb_orth (frS_pos FI r (Fl r hr' (τB FI Y)))
      (frS_pos FI (ℓ + 1) (Fl (ℓ + 1) hℓ1 (τB FI Y))) b2 (by omega) (α := I.G.V.Jb *ᵥ W)
      (fun v => by
        rw [dot_mulVec_l, mulVec_mulVec, I.G.V.Jb_orth, one_mulVec, dotProduct_comm, dot_mulVec_l,
          a2, dotProduct_zero])
    refine ⟨(eucl W)⁻¹ • e, ?_⟩
    rw [mulVec_smul, hcan (ℓ + 1) hℓ1, he, mulVec_smul]
    congr 1
    have h2 : I.G.V.Jb *ᵥ W = Q *ᵥ (I.G.V.Jb *ᵥ (Q.transpose *ᵥ W)) := by
      rw [mulVec_mulVec, mulVec_mulVec, I.orthB_Jb FI Y]
    rw [h2, mulVec_mulVec, q2, one_mulVec]
  · have h2 := b3.2 ℓ hℓ
    have e : ∀ k (hk : k ≤ I.G.V.N - 2), I.canonFrames FI Fl k Y = relFrame FI k (Fl k hk) Y :=
      fun k hk => by rw [Sat13Disc.canonFrames_eq I FI Fl hk]; rfl
    rw [e ℓ hℓ', e (ℓ + 1) hℓ1]
    exact h2
  · rw [mulVec_smul, eucl_smul, abs_of_pos (inv_pos.2 a1), hb, ← mulVec_mulVec,
      ← mulVec_mulVec, RelPrefix58.eucl_orth_mulVec (by
        rw [transpose_transpose]; exact orthB_mul_transpose FI _), mulVec_mulVec _ Q, q1,
      one_mulVec, bT, StratumInputs.qnPin, theta]
    show eucl W / _ * ((eucl W)⁻¹ * eucl (Abw FI j (τB FI Y) *ᵥ W)) = _
    field_simp
    rfl

/-- **the constants of the harmonic frames over a compact set of marked points** (tex 812,
2954–2955)
-/
theorem exists_frBd (G : Cover (g := g) (κ := κ) μ) {K : Set G.Mt} (hK : IsCompact K) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ p ∈ K, G.pr p ∈ G.good → FrBd G a b p := by
  obtain ⟨C, hC, h⟩ := G.harmQ_comparable_on_compact K hK
  have hs : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  have hs2 : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  refine ⟨((G.V.dV : ℝ) + 1) * Real.sqrt C, (Real.sqrt C)⁻¹, by positivity, by positivity,
    fun p hp hpg u => ?_⟩
  have h1 := h p hp (Sat10Rel.frV G p u)
  rw [Sat10Rel.harmQ_frV hpg, ← eucl_sq] at h1
  have hn := norm_nonneg (Sat10Rel.frV G p u)
  constructor
  · rw [inv_mul_le_iff₀ hs]
    refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (mul_nonneg hs.le (eucl_nonneg _)) two_ne_zero).1
        ?_
    rw [mul_pow, hs2]
    exact h1.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hn (norm_le_eucl _) 2) hC.le)
  · have h2 : ‖Sat10Rel.frV G p u‖ ≤ Real.sqrt C * eucl u :=
      (pow_le_pow_iff_left₀ hn (mul_nonneg hs.le (eucl_nonneg _)) two_ne_zero).1
        (by rw [mul_pow, hs2]; exact h1.1)
    refine (eucl_le_norm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- the constant of the splitting off of the rows over a compact set (tex 3104) -/
theorem exists_splitBd (G : Cover (g := g) (κ := κ) μ) {K : Set G.Mt} (hK : IsCompact K) :
    ∃ B Cs : ℝ, 0 ≤ B ∧ 0 ≤ Cs ∧ (∀ u v, |G.V.Ωf u v| ≤ B * eucl u * eucl v) ∧ ∀ p ∈ K, ∀ v,
      eucl (v - (G.V.Ωf v (G.dev p).2 • (G.dev p).1 + G.V.Ωf (G.dev p).1 v • (G.dev p).2)) ≤
        Cs * eucl v := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  set M := ((G.V.dV : ℝ) + 1) * max 0 M₀ with hM
  have hM0 : 0 ≤ M := by positivity
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hΩ' : ∀ u v, |G.V.Ωf u v| ≤ B * eucl u * eucl v := fun u v =>
    (hΩ u v).trans (by
      have := norm_le_eucl u; have := norm_le_eucl v
      have := norm_nonneg v; have := eucl_nonneg u
      gcongr)
  refine ⟨B, 1 + 2 * (B * M * M), hB0, by positivity, hΩ', fun p hp v => ?_⟩
  have hd := (hM₀ p hp).trans (le_max_right 0 _)
  have h1 : eucl (G.dev p).1 ≤ M := (eucl_le_norm _).trans
    (mul_le_mul_of_nonneg_left ((norm_fst_le _).trans hd) (by positivity))
  have h2 : eucl (G.dev p).2 ≤ M := (eucl_le_norm _).trans
    (mul_le_mul_of_nonneg_left ((norm_snd_le _).trans hd) (by positivity))
  have hv := eucl_nonneg v
  have h3 : |G.V.Ωf v (G.dev p).2| ≤ B * eucl v * M := (hΩ' _ _).trans (by gcongr)
  have h4 : |G.V.Ωf (G.dev p).1 v| ≤ B * M * eucl v := (hΩ' _ _).trans (by gcongr)
  have h5 := eucl_nonneg (G.dev p).1
  have h6 := eucl_nonneg (G.dev p).2
  calc _ ≤ eucl v + eucl (G.V.Ωf v (G.dev p).2 • (G.dev p).1 +
        G.V.Ωf (G.dev p).1 v • (G.dev p).2) := eucl_sub_le _ _
    _ ≤ eucl v + (|G.V.Ωf v (G.dev p).2| * eucl (G.dev p).1 +
        |G.V.Ωf (G.dev p).1 v| * eucl (G.dev p).2) := by
        gcongr
        refine (eucl_add_le _ _).trans ?_
        rw [eucl_smul, eucl_smul]
    _ ≤ eucl v + (B * eucl v * M * M + B * M * eucl v * M) := by gcongr
    _ = _ := by ring

/-- **the relative planes at two ends of one source** (Lemma 5.7, second sentence; tex 1884–1890) at
almost every terminal point, for all visits and all `i ≤ n` -/
theorem ae_relPl {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} (hFl : FlagE I FI ν Kc Γm Γp Fl)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) :
    ∀ᵐ Y ∂ν, ∀ j : ℕ, ∀ i ≤ (I.G.V.N - 2) / 2, ∀ p : I.G.Mt, I.G.sec (I.G.pr p) = p →
      Y = SL2.aSL (j : ℝ) • I.G.pr p → LinearMap.range (I.relPl FI Fl i p).mulVecLin =
        (LinearMap.range (I.relPl FI Fl i (I.G.sec Y)).mulVecLin).map
          (I.G.ρ (Sat13Rel.trMat I.G j p)).toLinearMap := by
  have hRG : ∀ᵐ ω ∂ν, ∀ j : ℕ,
      I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) (SL2.aSL (-(j : ℝ)) • ω) :=
    ae_all_iff.2 fun j => ae_of_ae_map (measurable_aSL j).aemeasurable (hFl.2.2 j)
  filter_upwards [hRG, hgood] with Y h1 hY j i hi p hs hYp
  have hpg : I.G.pr p ∈ I.G.good := by
    rw [hYp] at hY; exact (I.G.smul_mem_good_iff _ _).1 hY
  have h2 := Sat13Disc.range_relPl_visit hRd hgap hi (j := 0) (l := j) hY.2 (h1 0) (h1 (0 + j))
  have hq : secAtJ I.G (0 + j) Y = p := by
    rw [secAtJ, hYp, smul_smul, SL2.aSL_mul, zero_add, neg_add_cancel, SL2.aSL_zero, one_smul, hs]
  have hq0 : secAtJ I.G 0 Y = I.G.sec Y := by
    rw [secAtJ, Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul]
  rw [hq, hq0] at h2
  rw [h2, hYp, γint_eq_trMat hpg hs]

/-- **eq:PYT of Lemma 8.3 at a positive discrete stage** (first sentence; tex 3093–3096, 3104–3117,
`S ≠ K`): "for unit inputs,
`b_j ‖P_Y T‖ ≪ 1`".

Order of the constants: compact sets `K` (marked earlier points) and `L` (marked terminal points),
the bounds `C_P` of the projections and `C_q` of `‖q_j‖`, the loss `ε`; then `C₈`, the first visit
`j₀` and the exceptional terminal points `Bad j`, of mass at most `ε` for `j ≥ j₀`.

At every visit `j`, for `Y ∉ Bad j`, `p ∈ K` the section point over `a_{-j} Y`, `T = ρ(trMat)⁻¹`,
every plane `D` with `x, y ∈ D` and `Ê_ℓ(p) ⊂ D` and every linear map `P_Y` bounded by `C_P` that
kills `T D`: `b_j ‖P_Y T v‖ ≤ C₈ ‖v‖`.

Hypotheses: those of Theorem 1.10 with its proved consequences (`hdich`, `huniq`, `hlen`, `O`), the
canonical flag at the visits (`FlagE`) and the return charts of Lemma 5.7 (`DiagCharts`, proved:
`Sat6.diagCharts`). -/
theorem exists_pyt [𝔐.CoverFacts] (hg : 2 ≤ g)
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
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Kc : ℕ → Set (unitAreaLocus A)}
    {Γm Γp : ℕ → ℝ} (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (hFl : FlagE I FI ν Kc Γm Γp Fl)
    {ℓ r : ℕ} (hℓ : 2 * (ℓ + 1) ≤ I.G.V.N - 2) (hr : r + (ℓ + 1) = I.G.V.N - 2)
    (hr1 : r + 1 ≤ I.G.V.N - 2) {K L : Set I.G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    {CP Cq : ℝ} (hCP : 0 ≤ CP) (hCq : 0 ≤ Cq) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ (C₈ : ℝ) (j₀ : ℕ) (Bad : ℕ → Set (unitAreaLocus A)), 0 ≤ C₈ ∧ (∀ j, j₀ ≤ j → ν (Bad j) ≤ ε) ∧
      ∀ (j : ℕ) (Y : unitAreaLocus A), Y ∉ Bad j → ∀ p ∈ K, I.G.pr p ∈ I.G.good →
        I.G.sec (I.G.pr p) = p → Y = SL2.aSL (j : ℝ) • I.G.pr p → I.G.sec Y ∈ L →
        I.qnPin FI Fl hr1 j Y ≤ Cq →
        ∀ D : Submodule ℝ (Fin I.G.V.dV → ℝ), (I.G.dev p).1 ∈ D → (I.G.dev p).2 ∈ D →
          (∀ u, I.ptLift FI Fl ℓ p *ᵥ u ∈ D) →
        ∀ PY : (Fin I.G.V.dV → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ), (∀ v, ‖PY v‖ ≤ CP * ‖v‖) →
          (∀ v ∈ D, PY (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v) = 0) →
        ∀ v, bT I FI Fl hr1 j Y * ‖PY (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v)‖ ≤ C₈ * ‖v‖ := by
  have hℓ1 : ℓ + 1 ≤ I.G.V.N - 2 := by omega
  have hℓn : ℓ + 1 ≤ (I.G.V.N - 2) / 2 := by omega
  obtain ⟨a₁, b₁, ha₁, hb₁, hF₁⟩ := exists_frBd I.G (hK.union hL)
  obtain ⟨B, Cs, hB, hCs0, hΩ, hCs⟩ := exists_splitBd I.G hK
  -- slopes of the lifts
  have LT := Sat8Rel.liftTail_stratum hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν hU hsys
      hheight
    hgood Fl hFl.2.1 (ℓ + 1) hℓn
  obtain ⟨η, hη0, hηε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (pos_iff_ne_zero.2 (ENNReal.div_ne_zero.2 ⟨hε, (by norm_num : (3 : ℝ≥0∞) ≠ ⊤)⟩))
  have hη : (η : ℝ≥0∞) ≠ 0 := hη0.ne'
  obtain ⟨C, hC, hLB⟩ := Sat11Com.exists_liftBd I.G (I.canonFrames FI Fl (ℓ + 1)) LT hη
  -- the ratio of rates
  obtain ⟨ε₁, hε₁, C₂, c₂, hc₂, hrt⟩ := ratio_tail hg hκ x₀ hμ herg hsupp hdich huniq hlen I FI O ν
    hU hsys hheight hgood hFl.1 hℓ hr hr1 hℓ1
  obtain ⟨j₀, hj₀⟩ := late_of_exp (C := C₂) hc₂ hη
  -- the null set
  have hnull := (ae_termRep hg hκ x₀ hμ herg hsupp hdich huniq I FI O ν hU hheight hgood hFl.1 hℓ
    hr hr1).and ((ae_relPl hRd hgap hFl hgood).and (bT_tail hg hκ x₀ hμ herg hsupp hdich huniq I FI
      O ν hU hheight hgood hFl.1 hr1 one_pos).2)
  set N0 : Set (unitAreaLocus A) := {Y | ¬ ((∃ w, TermRep I FI Fl ℓ Y w ∧ ∀ j : ℕ,
    bT I FI Fl hr1 j Y * eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ w) =
      I.qnPin FI Fl hr1 j Y) ∧ (∀ j : ℕ, ∀ i ≤ (I.G.V.N - 2) / 2, ∀ p : I.G.Mt,
      I.G.sec (I.G.pr p) = p → Y = SL2.aSL (j : ℝ) • I.G.pr p →
        LinearMap.range (I.relPl FI Fl i p).mulVecLin =
          (LinearMap.range (I.relPl FI Fl i (I.G.sec Y)).mulVecLin).map
            (I.G.ρ (Sat13Rel.trMat I.G j p)).toLinearMap) ∧ ∀ j, 0 ≤ bT I FI Fl hr1 j Y)} with hN0
  have hN0m : ν N0 = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [hnull] with Y ⟨h1, h2, ⟨h3, _⟩, h4, _⟩
    exact ⟨h1, h2, fun j => div_nonneg h3.le (h4 j).le⟩
  set S₀ : ℝ := Real.sqrt (b₁ ^ (2 * (ℓ + 1)) / (a₁ * (1 + C)) ^ (2 * (ℓ + 1))) with hS₀
  have hS₀p : 0 < S₀ := Real.sqrt_pos.2 (by positivity)
  set d₁ : ℝ := (I.G.V.dV : ℝ) + 1 with hd₁
  have hd₁0 : 0 < d₁ := by positivity
  set C₇ : ℝ := d₁ * CP * Cs * (a₁ * (1 + C) * (b₁⁻¹ * Cs * Cq) +
    (a₁ * (1 + C) * (B * a₁) + 1) * ((a₁ / b₁) ^ (ℓ + 2) / S₀)) with hC₇
  have hC₇0 : 0 ≤ C₇ := by positivity
  refine ⟨C₇ * d₁, j₀, fun j => {x | Real.exp (-(ε₁ * j)) *
      Real.exp (-(c FI (ℓ + 1) (SL2.aSL (-(j : ℝ))) (Fl (ℓ + 1) hℓ1 (τB FI x)).1)) <
        bT I FI Fl hr1 j x * Real.sqrt (extNormSq (ℓ + 2)
          (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x)))} ∪
      ((fun x : unitAreaLocus A => SL2.aSL (-((0 : ℕ) : ℝ)) • x) ⁻¹'
        (Sat11Com.LiftBd I.G (I.canonFrames FI Fl (ℓ + 1)) C)ᶜ ∪
       (fun x : unitAreaLocus A => SL2.aSL (-(j : ℝ)) • x) ⁻¹'
        (Sat11Com.LiftBd I.G (I.canonFrames FI Fl (ℓ + 1)) C)ᶜ) ∪ N0, by positivity,
    fun j hj => ?_, fun j Y hYB p hpK hpg hps hYp hYL hq D hx hy hED PY hPY hker v => ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [hN0m, add_zero]
    refine (measure_union_le _ _).trans ((add_le_add ((hrt j).trans (hj₀ j hj))
      ((measure_union_le _ _).trans (add_le_add (hLB 0) (hLB j)))).trans ?_)
    calc (η : ℝ≥0∞) + (η + η) ≤ ε / 3 + (ε / 3 + ε / 3) := by gcongr
      _ = ε := by rw [← add_assoc, ENNReal.add_thirds]
  · simp only [mem_union, mem_ofPred_eq, not_or, not_lt, mem_preimage, mem_compl_iff,
      not_not] at hYB
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hYB
    rw [hN0, mem_ofPred_eq, not_not] at h4
    obtain ⟨⟨w, hw, hwq⟩, h5, h6⟩ := h4
    have hYb : SL2.aSL (-(j : ℝ)) • Y = I.G.pr p := by
      rw [hYp, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
    rw [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul] at h2
    rw [hYb] at h1 h3
    have hYg : Y ∈ I.G.good := by rw [hYp]; exact (I.G.smul_mem_good_iff _ _).2 hpg
    have hbj := h6 j
    have hPY' : ∀ u, eucl (PY u) ≤ d₁ * CP * eucl u := fun u => by
      refine (eucl_le_norm _).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hPY u).trans
        (mul_le_mul_of_nonneg_left (norm_le_eucl u) hCP)) hd₁0.le
    have key := pyt_visit (FI := FI) (Fl := Fl) hℓ1 hpg hps j hYp ha₁.le hb₁ hC hB hCs0
      (hF₁ p (Or.inl hpK) hpg) (hF₁ _ (Or.inr hYL) (by rw [I.G.pr_sec _ hYg.2]; exact hYg)) h3 h2 hΩ
      (hCs p hpK) hFl.1.2.1 (fun i hi => h5 j i (hi.trans hℓn) p hps hYp) hw hx hy hED
      (by positivity) hPY' hker hbj v
    set θ := eucl (I.G.balCocycle (SL2.aSL (-(j : ℝ))) Y *ᵥ w) with hθ
    set E := Real.sqrt (extNormSq (ℓ + 2) (I.G.relCocycle.M (SL2.aSL (j : ℝ)) (I.G.pr p))) with hE
    set Jc := Real.exp (-(c FI (ℓ + 1) (SL2.aSL (-(j : ℝ))) (Fl (ℓ + 1) hℓ1 (τB FI Y)).1)) with hJc
    have hJ0 : 0 < Jc := Real.exp_pos _
    have k1 : bT I FI Fl hr1 j Y * (b₁⁻¹ * Cs * θ) ≤ b₁⁻¹ * Cs * Cq := by
      calc _ = b₁⁻¹ * Cs * (bT I FI Fl hr1 j Y * θ) := by ring
        _ ≤ _ := by rw [hwq j]; exact mul_le_mul_of_nonneg_left hq (by positivity)
    have k2 : bT I FI Fl hr1 j Y * ((a₁ / b₁) ^ (ℓ + 2) * E) / (Jc * S₀) ≤
        (a₁ / b₁) ^ (ℓ + 2) / S₀ := by
      have h7 : bT I FI Fl hr1 j Y * E ≤ Jc := h1.trans (by
        have : Real.exp (-(ε₁ * j)) ≤ 1 := Real.exp_le_one_iff.2 (by
          have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
          nlinarith)
        calc _ ≤ 1 * Jc := mul_le_mul_of_nonneg_right this hJ0.le
          _ = Jc := one_mul _)
      rw [div_le_div_iff₀ (by positivity) hS₀p]
      calc bT I FI Fl hr1 j Y * ((a₁ / b₁) ^ (ℓ + 2) * E) * S₀ =
            (a₁ / b₁) ^ (ℓ + 2) * S₀ * (bT I FI Fl hr1 j Y * E) := by ring
        _ ≤ (a₁ / b₁) ^ (ℓ + 2) * S₀ * Jc := mul_le_mul_of_nonneg_left h7 (by positivity)
        _ = _ := by ring
    calc bT I FI Fl hr1 j Y * ‖PY (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v)‖
        ≤ bT I FI Fl hr1 j Y * eucl (PY (I.G.ρ (Sat13Rel.trMat I.G j p)⁻¹ v)) :=
          mul_le_mul_of_nonneg_left (norm_le_eucl _) hbj
      _ ≤ C₇ * eucl v := by
          refine key.trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg v))
          rw [hC₇]
          gcongr
      _ ≤ C₇ * (d₁ * ‖v‖) := mul_le_mul_of_nonneg_left (eucl_le_norm v) hC₇0
      _ = _ := by ring

end Sat15Com
end RationalBilliards
