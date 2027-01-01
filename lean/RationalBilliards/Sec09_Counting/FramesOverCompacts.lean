/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.StagePlaneJacobian
import RationalBilliards.Sec10_Mixed.EnlargedIncidenceRetained
import RationalBilliards.Sec05_Flags.LiftsContracted

/-!
# The frames of the stage planes over compact sets

Paper, tex 812 ("On compact sets all comparisons between flat and Hodge norms are uniform") and
tex 3634–3642 ("by bounded graph slopes … up to compact constants"): the volumes of the frames of
`Sat14ComPlane` are bounded above and below at the marked points of a compact set.

* `posFr_bounds`: the frame `[x, y, S, Ê_i]`, where the lift `Ê_i` has slope at most `C`
  (Proposition 5.3 (iii));
* `negEq_bounds`: the equations of `F_k^⊥` (no slope is needed);
* `coneMat_bound`: the frame of the plaque cone, from below.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Com

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  FlatGr RelPrefix58 Sat10Inc Thm18.Cover Thm18.Cover.FlatBundle StageIncV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- a linear map is bounded for the Euclidean length -/
lemma exists_lin_bound {a b : ℕ} (f : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, eucl (f v) ≤ C * eucl v :=
  ⟨entrySum (LinearMap.toMatrix' f), entrySum_nonneg _, fun v => by
    have := eucl_mulVec_le (LinearMap.toMatrix' f) v
    rwa [LinearMap.toMatrix'_mulVec] at this⟩

lemma eucl_le_dim {n : ℕ} (v : Fin n → ℝ) : eucl v ≤ (n + 1) * ‖v‖ := by
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h : v ⬝ᵥ v ≤ n * ‖v‖ ^ 2 := by
    calc v ⬝ᵥ v ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i) 2
      _ = _ := by simp
  have h2 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [sq_nonneg ‖v‖]

lemma norm_le_eucl {n : ℕ} (v : Fin n → ℝ) : ‖v‖ ≤ eucl v :=
  (pi_norm_le_iff_of_nonneg (eucl_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have := Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg (v i))
      (Finset.mem_univ i)
    simpa [sq, dotProduct] using this

/-- **the constants of a compact set of marked points** (tex 812) -/
structure CptB (G : Cover (g := g) (κ := κ) μ) (Lc : Set G.Mt) (B : ℝ) : Prop where
  one : 1 ≤ B
  x : ∀ q ∈ Lc, eucl (G.dev q).1 ≤ B
  y : ∀ q ∈ Lc, eucl (G.dev q).2 ≤ B
  Hup : ∀ q ∈ Lc, ∀ w, w ⬝ᵥ (G.hodgeG q *ᵥ w) ≤ B ^ 2 * eucl w ^ 2
  Hlo : ∀ q ∈ Lc, ∀ w, eucl w ^ 2 ≤ B ^ 2 * (w ⬝ᵥ (G.hodgeG q *ᵥ w))
  Q : ∀ q ∈ Lc, ∀ v, eucl v ^ 2 ≤ B ^ 2 * G.harmQ q v
  absP : ∀ v, eucl (G.V.absP v) ≤ B * eucl v
  incl : ∀ w, eucl (G.V.incl w) ≤ B * eucl w
  absT : ∀ w, eucl ((Sat13Disc.absMx G.V).transpose *ᵥ w) ≤ B * eucl w
  Ω : ∀ v w, |G.V.Ωf v w| ≤ B * eucl v * eucl w

/-- such constants exist -/
theorem exists_cptB (G : Cover (g := g) (κ := κ) μ) {Lc : Set G.Mt} (hLc : IsCompact Lc) :
    ∃ B : ℝ, CptB G Lc B := by
  obtain ⟨X1, hX1⟩ := hLc.exists_bound_of_continuousOn
    (continuous_fst.comp G.dev_cont).continuousOn
  obtain ⟨Y1, hY1⟩ := hLc.exists_bound_of_continuousOn
    (continuous_snd.comp G.dev_cont).continuousOn
  obtain ⟨C, hC, hcmp⟩ := G.harmQ_comparable_on_compact Lc hLc
  obtain ⟨a, ha, haP⟩ := exists_lin_bound G.V.absP
  obtain ⟨b, hb, hbI⟩ := exists_lin_bound G.V.incl
  set e := entrySum (Sat13Disc.absMx G.V).transpose
  have he : 0 ≤ e := entrySum_nonneg _
  set D : ℝ := (G.V.dV : ℝ) + 1 with hD
  have hD0 : 0 ≤ D := by positivity
  set B : ℝ := 1 + D * max X1 0 + D * max Y1 0 + C * b ^ 2 + a ^ 2 * (D ^ 2 * C) + D ^ 2 * C + a +
    b + e + a ^ 2 with hB
  have p1 : 0 ≤ D * max X1 0 := by positivity
  have p2 : 0 ≤ D * max Y1 0 := by positivity
  have p3 : 0 ≤ C * b ^ 2 := by positivity
  have p4 : 0 ≤ a ^ 2 * (D ^ 2 * C) := by positivity
  have p5 : 0 ≤ D ^ 2 * C := by positivity
  have p6 : 0 ≤ a ^ 2 := by positivity
  have h1 : 1 ≤ B := by linarith
  have hsq : B ≤ B ^ 2 := by nlinarith
  have hD2 : ∀ v : Fin G.V.dV → ℝ, eucl v ^ 2 ≤ D ^ 2 * ‖v‖ ^ 2 := fun v => by
    rw [← mul_pow]; exact pow_le_pow_left₀ (eucl_nonneg _) (eucl_le_dim v) 2
  have hQ : ∀ q ∈ Lc, ∀ v, eucl v ^ 2 ≤ D ^ 2 * C * G.harmQ q v := fun q hq v => by
    refine (hD2 v).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcmp q hq v).1 (by positivity)
  have hH0 : ∀ q w, 0 ≤ w ⬝ᵥ (G.hodgeG q *ᵥ w) ∧
      ∃ v, G.V.absP v = w ∧ G.harmQ q v = w ⬝ᵥ (G.hodgeG q *ᵥ w) := fun q w => by
    have h2 : G.harmQ q (G.V.vec w (G.hs q *ᵥ w)) = w ⬝ᵥ (G.hodgeG q *ᵥ w) := by
      have h3 : (G.V.adapt (G.V.vec w (G.hs q *ᵥ w))).2 = G.hs q *ᵥ w := by simp [VModel.vec]
      rw [Cover.harmQ, VModel.quad, G.V.absP_vec, h3, sub_self, dotProduct_zero, add_zero]
    exact ⟨h2 ▸ G.harmQ_nonneg _ _, _, G.V.absP_vec _ _, h2⟩
  refine ⟨B, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    refine (eucl_le_dim _).trans (le_trans ?_ (show D * max X1 0 ≤ B by linarith))
    exact mul_le_mul_of_nonneg_left ((hX1 q hq).trans (le_max_left _ _)) hD0
  · intro q hq
    refine (eucl_le_dim _).trans (le_trans ?_ (show D * max Y1 0 ≤ B by linarith))
    exact mul_le_mul_of_nonneg_left ((hY1 q hq).trans (le_max_left _ _)) hD0
  · intro q hq w
    have h2 : w ⬝ᵥ (G.hodgeG q *ᵥ w) ≤ G.harmQ q (G.V.incl w) := by
      rw [Cover.harmQ, VModel.quad, G.V.absP_incl]
      exact le_add_of_nonneg_right (dotProduct_self_nonneg _)
    have h3 : ‖G.V.incl w‖ ^ 2 ≤ b ^ 2 * eucl w ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_eucl _).trans (hbI w)) 2
    calc _ ≤ C * ‖G.V.incl w‖ ^ 2 := h2.trans (hcmp q hq _).2
      _ ≤ C * (b ^ 2 * eucl w ^ 2) := mul_le_mul_of_nonneg_left h3 hC.le
      _ = C * b ^ 2 * eucl w ^ 2 := by ring
      _ ≤ B ^ 2 * eucl w ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · intro q hq w
    obtain ⟨h0, v, rfl, hv⟩ := hH0 q w
    have h2 : eucl (G.V.absP v) ^ 2 ≤ a ^ 2 * eucl v ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (eucl_nonneg _) (haP v) 2
    calc _ ≤ a ^ 2 * (D ^ 2 * C * G.harmQ q v) :=
          h2.trans (mul_le_mul_of_nonneg_left (hQ q hq v) p6)
      _ = a ^ 2 * (D ^ 2 * C) * G.harmQ q v := by ring
      _ ≤ B ^ 2 * G.harmQ q v :=
          mul_le_mul_of_nonneg_right (by linarith) (G.harmQ_nonneg _ _)
      _ = _ := by rw [hv]
  · intro q hq v
    exact (hQ q hq v).trans (mul_le_mul_of_nonneg_right (by linarith) (G.harmQ_nonneg _ _))
  · intro v
    exact (haP v).trans (mul_le_mul_of_nonneg_right (by linarith) (eucl_nonneg _))
  · intro w
    exact (hbI w).trans (mul_le_mul_of_nonneg_right (by linarith) (eucl_nonneg _))
  · intro w
    exact (eucl_mulVec_le _ w).trans (mul_le_mul_of_nonneg_right (by linarith) (eucl_nonneg _))
  · intro v w
    rw [VModel.Ωf_apply]
    refine (abs_dot_le _ _).trans ?_
    rw [eucl_orth_mulVec G.V.J_orth]
    calc _ ≤ (a * eucl v) * (a * eucl w) :=
          mul_le_mul (haP v) (haP w) (eucl_nonneg _) (mul_nonneg ha (eucl_nonneg _))
      _ = a ^ 2 * (eucl v * eucl w) := by ring
      _ ≤ B * (eucl v * eucl w) := mul_le_mul_of_nonneg_right (by linarith)
          (mul_nonneg (eucl_nonneg _) (eucl_nonneg _))
      _ = _ := by ring

section Flag

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {Lc : Set I.G.Mt} {B : ℝ}

/-- the frame `F_k` in the flat absolute coordinates over a compact set -/
lemma absFr_bounds (hB : CptB I.G Lc B) {k : ℕ} (hk : k ≤ I.G.V.N - 2) {x : unitAreaLocus A}
    (hq : I.G.sec x ∈ Lc) (u : Fin k → ℝ) :
    eucl (I.G.bframe (I.G.sec x) *ᵥ (onFrame I FI Fl k x *ᵥ u)) ≤ B * eucl u ∧
      eucl u ≤ B * eucl (I.G.bframe (I.G.sec x) *ᵥ (onFrame I FI Fl k x *ᵥ u)) := by
  set w := I.G.bframe (I.G.sec x) *ᵥ (onFrame I FI Fl k x *ᵥ u) with hw
  have h1 : w ⬝ᵥ (I.G.hodgeG (I.G.sec x) *ᵥ w) = eucl u ^ 2 := by
    rw [hw, dot_mulVec_l, mulVec_mulVec, mulVec_mulVec, I.G.bframe_orth,
      one_mulVec, dot_mulVec_mulVec, onFrame_orth hk, one_mulVec, MixedCase.eucl_sq]
  have hB0 : 0 ≤ B := zero_le_one.trans hB.one
  constructor
  · refine le_of_sq_le_sq ?_ (mul_nonneg hB0 (eucl_nonneg _))
    rw [mul_pow, ← h1]; exact hB.Hlo _ hq w
  · refine le_of_sq_le_sq ?_ (mul_nonneg hB0 (eucl_nonneg _))
    rw [mul_pow, ← h1]; exact hB.Hup _ hq w

/-- the frame of the lift `Ê_i` over a compact set, at a point of bounded slope (tex 1743–1752) -/
lemma liftFr_bound (hB : CptB I.G Lc B) {k : ℕ} (hk : k ≤ I.G.V.N - 2) {x : unitAreaLocus A}
    (hx : x ∈ I.G.good) (hq : I.G.sec x ∈ Lc) {CL : ℝ} (hCL : 0 ≤ CL)
    (hl : x ∈ Sat11Com.LiftBd I.G (I.canonFrames FI Fl k) CL) (u : Fin k → ℝ) :
    eucl (liftFr I FI Fl k (I.G.sec x) *ᵥ u) ≤ B * (1 + CL) * eucl u := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB.one
  have hpr : I.G.pr (I.G.sec x) = x := I.G.pr_sec x hx.2
  have h1 := Sat13Com.harmQ_ptLift I FI Fl hx k 0 (onR I FI Fl k x *ᵥ u)
  rw [kerCoord_zero, Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul,
    I.G.balCocycle_one, one_mulVec] at h1
  have h2 : I.canonFrames FI Fl k x *ᵥ (onR I FI Fl k x *ᵥ u) = onFrame I FI Fl k x *ᵥ u := by
    rw [mulVec_mulVec]; rfl
  have h3 : eucl (onFrame I FI Fl k x *ᵥ u) = eucl u := by
    rw [eucl, dot_mulVec_mulVec, onFrame_orth hk, one_mulVec]; rfl
  have h4 := hl (onR I FI Fl k x *ᵥ u)
  rw [h2, h3] at h4
  rw [h2, ← MixedCase.eucl_sq, ← MixedCase.eucl_sq, h3] at h1
  have h5 : liftFr I FI Fl k (I.G.sec x) *ᵥ u =
      I.ptLift FI Fl k (I.G.sec x) *ᵥ (onR I FI Fl k x *ᵥ u) := by
    rw [liftFr, hpr, mulVec_mulVec]
  refine le_of_sq_le_sq ?_ (by have := eucl_nonneg u; positivity)
  rw [h5]
  refine (hB.Q _ hq _).trans ?_
  rw [h1, mul_assoc, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have h6 := pow_le_pow_left₀ (eucl_nonneg _) h4 2
  have h7 := eucl_nonneg u
  nlinarith [mul_nonneg hCL (sq_nonneg (eucl u))]

/-- **the equations of the plane of a negative stage over a compact set** (tex 3640–3642: "up to
compact constants") -/
theorem negEq_bounds (hB : CptB I.G Lc B) {k : ℕ} (hk : k ≤ I.G.V.N - 2) {x : unitAreaLocus A}
    (hx : x ∈ I.G.good) (hq : I.G.sec x ∈ Lc) :
    (B ^ 2)⁻¹ ^ (2 * k) ≤ gd (negEq I FI Fl k (I.G.sec x)).transpose ∧
      gd (negEq I FI Fl k (I.G.sec x)).transpose ≤ (B ^ 2) ^ (2 * k) := by
  have hB0 : 0 < B := zero_lt_one.trans_le hB.one
  have hpr : I.G.pr (I.G.sec x) = x := I.G.pr_sec x hx.2
  have habs : ∀ v, Sat13Disc.absMx I.G.V *ᵥ v = I.G.V.absP v :=
    fun v => LinearMap.toMatrix'_mulVec _ _
  have hJ : I.G.V.J.transpose.transpose * I.G.V.J.transpose = 1 := by
    rw [transpose_transpose]; exact mul_eq_one_comm.1 I.G.V.J_orth
  have key : ∀ u, (B ^ 2)⁻¹ * eucl u ≤ eucl ((negEq I FI Fl k (I.G.sec x)).transpose *ᵥ u) ∧
      eucl ((negEq I FI Fl k (I.G.sec x)).transpose *ᵥ u) ≤ B ^ 2 * eucl u := fun u => by
    set f := I.G.bframe (I.G.sec x) *ᵥ (onFrame I FI Fl k x *ᵥ u) with hf
    set w := I.G.V.J.transpose *ᵥ f with hw
    have e1 : (negEq I FI Fl k (I.G.sec x)).transpose *ᵥ u =
        (Sat13Disc.absMx I.G.V).transpose *ᵥ w := by
      rw [negEq, hpr, transpose_mul, transpose_mul, transpose_transpose, hw, hf]
      simp only [mulVec_mulVec]
    have e2 : eucl w = eucl f := eucl_orth_mulVec hJ f
    obtain ⟨h1, h2⟩ := absFr_bounds hB hk hq u
    rw [← hf] at h1 h2
    have h3 : eucl w ^ 2 ≤ eucl ((Sat13Disc.absMx I.G.V).transpose *ᵥ w) * (B * eucl w) := by
      have h4 : w ⬝ᵥ w = ((Sat13Disc.absMx I.G.V).transpose *ᵥ w) ⬝ᵥ I.G.V.incl w := by
        have h5 := dot_mulVec_l (Sat13Disc.absMx I.G.V).transpose w (I.G.V.incl w)
        rw [h5, transpose_transpose, habs, I.G.V.absP_incl]
      rw [MixedCase.eucl_sq, h4]
      exact (le_abs_self _).trans ((abs_dot_le _ _).trans
        (mul_le_mul_of_nonneg_left (hB.incl w) (eucl_nonneg _)))
    set z := eucl ((Sat13Disc.absMx I.G.V).transpose *ᵥ w) with hz
    have hz0 : 0 ≤ z := eucl_nonneg _
    have hw0 : 0 ≤ eucl w := eucl_nonneg _
    have h5 : eucl w ≤ B * z := by
      rcases hw0.eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · refine le_of_mul_le_mul_right ?_ h0
        calc eucl w * eucl w = eucl w ^ 2 := (sq _).symm
          _ ≤ _ := h3
          _ = _ := by ring
    rw [e1, ← hz]
    constructor
    · rw [inv_mul_le_iff₀ (by positivity)]
      calc eucl u ≤ B * eucl w := by rw [e2]; exact h2
        _ ≤ B * (B * z) := mul_le_mul_of_nonneg_left h5 hB0.le
        _ = _ := by ring
    · calc z ≤ B * eucl w := hB.absT w
        _ ≤ B * (B * eucl u) := by rw [e2]; exact mul_le_mul_of_nonneg_left h1 hB0.le
        _ = _ := by ring
  have hc : (0 : ℝ) ≤ (B ^ 2)⁻¹ := by positivity
  constructor
  · have h := le_gram (negEq I FI Fl k (I.G.sec x)).transpose hc fun v => by
      rw [← MixedCase.eucl_sq, ← MixedCase.eucl_sq, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hc (eucl_nonneg _)) (key v).1 2
    rwa [Fintype.card_fin] at h
  · have h := gram_le (negEq I FI Fl k (I.G.sec x)).transpose (sq_nonneg B) fun v => by
      rw [← MixedCase.eucl_sq, ← MixedCase.eucl_sq, ← mul_pow]
      exact pow_le_pow_left₀ (eucl_nonneg _) (key v).2 2
    rwa [Fintype.card_fin] at h

set_option maxHeartbeats 1600000 in
/-- **the frame `[x, y, S, Ê_i]` of a positive stage over a compact set** (tex 3634–3642: "by
bounded graph slopes and the identity on `S`"): `S ⊂ K` has the orthonormal frame `σ`, the lift
`Ê_i` has slope at most `CL` at `x` -/
theorem posFr_bounds (hB : CptB I.G Lc B) {i : ℕ} (hi : i ≤ I.G.V.N - 2) {CL : ℝ} (hCL : 0 ≤ CL)
    (s : ℕ) : ∃ c U : ℝ, 0 < c ∧ ∀ x ∈ I.G.good, I.G.sec x ∈ Lc →
      x ∈ Sat11Com.LiftBd I.G (I.canonFrames FI Fl i) CL →
      ∀ σ : Matrix (Fin I.G.V.dV) (Fin s) ℝ, σ.transpose * σ = 1 → (∀ u, σ *ᵥ u ∈ I.G.V.K) →
        c ≤ gd (posFr I FI Fl σ i (I.G.sec x)) ∧ gd (posFr I FI Fl σ i (I.G.sec x)) ≤ U := by
  have hB1 := hB.one
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  set M : ℝ := B * (1 + CL) with hM
  have hM0 : 0 ≤ M := by positivity
  set t : ℝ := 1 + 2 * (B ^ 2 * B) with ht
  set u₀ : ℝ := B * (B * t) with hu0
  set s₀ : ℝ := t + M * u₀ with hs0
  set Kl : ℝ := 2 * B ^ 2 + s₀ + u₀ with hKl
  have hKl0 : 0 < Kl := by positivity
  set Ku : ℝ := 2 * B + 1 + M with hKu
  have hKu0 : 0 ≤ Ku := by positivity
  refine ⟨Kl⁻¹ ^ (2 * Fintype.card ((Unit ⊕ Unit) ⊕ (Fin s ⊕ Fin i))),
    Ku ^ (2 * Fintype.card ((Unit ⊕ Unit) ⊕ (Fin s ⊕ Fin i))), by positivity,
    fun x hx hq hl σ hσ hσK => ?_⟩
  set q := I.G.sec x with hqd
  set X₁ := (I.G.dev q).1 with hX
  set Y₁ := (I.G.dev q).2 with hY
  -- the parts of a vector
  have hsum : ∀ v : (Unit ⊕ Unit) ⊕ (Fin s ⊕ Fin i) → ℝ, v ⬝ᵥ v = v (.inl (.inl ())) ^ 2 +
      v (.inl (.inr ())) ^ 2 + eucl (fun k => v (.inr (.inl k))) ^ 2 +
        eucl (fun k => v (.inr (.inr k))) ^ 2 := fun v => by
    rw [MixedCase.eucl_sq, MixedCase.eucl_sq]
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton]
    ring
  have hσn : ∀ u, eucl (σ *ᵥ u) = eucl u := fun u => by
    rw [eucl, dot_mulVec_mulVec, hσ, one_mulVec]; rfl
  have hsm : ∀ (r : ℝ) (w : Fin I.G.V.dV → ℝ), eucl (r • w) = |r| * eucl w :=
    fun r w => MixedCase.eucl_smul r w
  have hpos : ∀ v : (Unit ⊕ Unit) ⊕ (Fin s ⊕ Fin i) → ℝ,
      Kl⁻¹ ^ 2 * (v ⬝ᵥ v) ≤ (posFr I FI Fl σ i q *ᵥ v) ⬝ᵥ (posFr I FI Fl σ i q *ᵥ v) ∧
      (posFr I FI Fl σ i q *ᵥ v) ⬝ᵥ (posFr I FI Fl σ i q *ᵥ v) ≤ Ku ^ 2 * (v ⬝ᵥ v) := fun v => by
    set a := v (.inl (.inl ()))
    set b := v (.inl (.inr ()))
    set z : Fin s → ℝ := fun k => v (.inr (.inl k))
    set u : Fin i → ℝ := fun k => v (.inr (.inr k))
    set w := posFr I FI Fl σ i q *ᵥ v with hw
    have hwe : w = (a • X₁ + b • Y₁) + (σ *ᵥ z + liftFr I FI Fl i q *ᵥ u) := posFr_mulVec σ i q v
    have hz0 := eucl_nonneg z
    have hu00 := eucl_nonneg u
    have hw0 := eucl_nonneg w
    have hLu : eucl (liftFr I FI Fl i q *ᵥ u) ≤ M * eucl u := liftFr_bound hB hi hx hq hCL hl u
    have hx1 : eucl (a • X₁) ≤ |a| * B := by
      rw [hsm]; exact mul_le_mul_of_nonneg_left (hB.x q hq) (abs_nonneg _)
    have hy1 : eucl (b • Y₁) ≤ |b| * B := by
      rw [hsm]; exact mul_le_mul_of_nonneg_left (hB.y q hq) (abs_nonneg _)
    -- upper bound
    have hup : eucl w ≤ |a| * B + |b| * B + (eucl z + M * eucl u) := by
      rw [hwe]
      refine (eucl_add_le _ _).trans (add_le_add ((eucl_add_le _ _).trans (add_le_add hx1 hy1))
        ((eucl_add_le _ _).trans (add_le_add (hσn z).le hLu)))
    -- the absolute part
    set f := I.G.bframe q *ᵥ (onFrame I FI Fl i x *ᵥ u) with hf
    have hLa : I.G.V.absP (liftFr I FI Fl i q *ᵥ u) = f := by
      rw [liftFr, ← mulVec_mulVec, hqd, Sat13Disc.absP_ptLift_sec hx hx.2, I.G.pr_sec x hx.2, hf,
        onFrame, mulVec_mulVec _ (I.canonFrames FI Fl i x)]
    have hσa : I.G.V.absP (σ *ᵥ z) = 0 := hσK z
    have hwa : I.G.V.absP w = a • I.G.V.absP X₁ + b • I.G.V.absP Y₁ + f := by
      rw [hwe]; simp only [map_add, map_smul, hσa, hLa, zero_add]
    have hf1 : I.G.V.absP X₁ ⬝ᵥ (I.G.V.J *ᵥ f) = 0 := (I.G.bframe_perp q _).1
    have hf2 : I.G.V.absP Y₁ ⬝ᵥ (I.G.V.J *ᵥ f) = 0 := (I.G.bframe_perp q _).2
    have harea : I.G.V.absP X₁ ⬝ᵥ (I.G.V.J *ᵥ I.G.V.absP Y₁) = 1 := I.G.dev_area q
    have hXX : ∀ e : Fin I.G.V.N → ℝ, e ⬝ᵥ (I.G.V.J *ᵥ e) = 0 := fun e => by
      have := Sat13Disc.dotJ_anti (I := I) e e; linarith
    have ha : I.G.V.Ωf w Y₁ = a := by
      rw [VModel.Ωf_apply, hwa, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
        harea, hXX, Sat13Disc.dotJ_anti f, hf2]
      simp
    have hb : I.G.V.Ωf X₁ w = b := by
      rw [VModel.Ωf_apply, hwa]
      simp only [mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, harea, hXX, hf1]
      simp
    have ha' : |a| ≤ B ^ 2 * eucl w := by
      rw [← ha]
      refine (hB.Ω _ _).trans ?_
      have := mul_le_mul_of_nonneg_left (hB.y q hq) (mul_nonneg hB0.le hw0)
      linarith [this, show B * eucl w * B = B ^ 2 * eucl w by ring]
    have hb' : |b| ≤ B ^ 2 * eucl w := by
      rw [← hb]
      refine (hB.Ω _ _).trans ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB.x q hq) hB0.le) hw0
      linarith [this, show B * B * eucl w = B ^ 2 * eucl w by ring]
    have hneg : ∀ e : Fin I.G.V.dV → ℝ, eucl (-e) = eucl e := fun e => eucl_neg e
    -- the rest `w - a x - b y`
    set w' := σ *ᵥ z + liftFr I FI Fl i q *ᵥ u with hw'
    have hw'1 : eucl w' ≤ t * eucl w := by
      have e : w' = w + -(a • X₁ + b • Y₁) := by rw [hwe]; abel
      rw [e]
      refine (eucl_add_le _ _).trans ?_
      rw [hneg]
      have h1 := (eucl_add_le (a • X₁) (b • Y₁)).trans (add_le_add hx1 hy1)
      have h2 := mul_le_mul_of_nonneg_right ha' hB0.le
      have h3 := mul_le_mul_of_nonneg_right hb' hB0.le
      calc _ ≤ eucl w + (B ^ 2 * eucl w * B + B ^ 2 * eucl w * B) := by linarith
        _ = t * eucl w := by rw [ht]; ring
    have hu1 : eucl u ≤ u₀ * eucl w := by
      have h1 := (absFr_bounds (FI := FI) (Fl := Fl) hB hi hq u).2
      rw [← hqd, ← hf] at h1
      have h2 : f = I.G.V.absP w' := by rw [hw', map_add, hσa, hLa, zero_add]
      have h3 : eucl f ≤ B * (t * eucl w) := by
        rw [h2]; exact (hB.absP w').trans (mul_le_mul_of_nonneg_left hw'1 hB0.le)
      calc _ ≤ B * (B * (t * eucl w)) := h1.trans (mul_le_mul_of_nonneg_left h3 hB0.le)
        _ = _ := by rw [hu0]; ring
    have hz1 : eucl z ≤ s₀ * eucl w := by
      have e : σ *ᵥ z = w' + -(liftFr I FI Fl i q *ᵥ u) := by rw [hw']; abel
      rw [← hσn z, e]
      refine (eucl_add_le _ _).trans ?_
      rw [hneg]
      have h1 := mul_le_mul_of_nonneg_left hu1 hM0
      calc _ ≤ t * eucl w + M * (u₀ * eucl w) := by linarith
        _ = _ := by rw [hs0]; ring
    have ha2 : a ^ 2 ≤ (B ^ 2 * eucl w) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha' 2
    have hb2 : b ^ 2 ≤ (B ^ 2 * eucl w) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
    have hu2 := pow_le_pow_left₀ hu00 hu1 2
    have hz2 := pow_le_pow_left₀ hz0 hz1 2
    rw [← MixedCase.eucl_sq w]
    constructor
    · rw [inv_pow, inv_mul_le_iff₀ (by positivity), hsum]
      have p1 : 0 ≤ s₀ := by positivity
      have p2 : 0 ≤ u₀ := by positivity
      have p3 : 0 ≤ B ^ 2 := by positivity
      calc _ ≤ (2 * (B ^ 2) ^ 2 + s₀ ^ 2 + u₀ ^ 2) * eucl w ^ 2 := by
            linarith [mul_pow (B ^ 2) (eucl w) 2, mul_pow s₀ (eucl w) 2, mul_pow u₀ (eucl w) 2]
        _ ≤ Kl ^ 2 * eucl w ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            rw [hKl]
            nlinarith [mul_nonneg p1 p2, mul_nonneg p1 p3, mul_nonneg p2 p3, sq_nonneg (B ^ 2)]
    · have hr : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ v ⬝ᵥ v → r ≤ Real.sqrt (v ⬝ᵥ v) :=
        fun r _ h => Real.le_sqrt_of_sq_le h
      have hs := hsum v
      set n := Real.sqrt (v ⬝ᵥ v) with hn
      have hn0 : 0 ≤ n := Real.sqrt_nonneg _
      have h1 : |a| ≤ n := hr _ (abs_nonneg _) (by
        rw [sq_abs, hs]; nlinarith [sq_nonneg b, sq_nonneg (eucl z), sq_nonneg (eucl u)])
      have h2 : |b| ≤ n := hr _ (abs_nonneg _) (by
        rw [sq_abs, hs]; nlinarith [sq_nonneg a, sq_nonneg (eucl z), sq_nonneg (eucl u)])
      have h3 : eucl z ≤ n := hr _ hz0 (by
        rw [hs]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (eucl u)])
      have h4 : eucl u ≤ n := hr _ hu00 (by
        rw [hs]; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (eucl z)])
      have h5 : eucl w ≤ Ku * n := by
        refine hup.trans ?_
        have := mul_le_mul_of_nonneg_right h1 hB0.le
        have := mul_le_mul_of_nonneg_right h2 hB0.le
        have := mul_le_mul_of_nonneg_left h4 hM0
        rw [hKu]; linarith
      have h6 := pow_le_pow_left₀ hw0 h5 2
      rwa [mul_pow, hn, Real.sq_sqrt (by rw [hs]; positivity)] at h6
  exact ⟨le_gram _ (inv_nonneg.2 hKl0.le) fun v => (hpos v).1, gram_le _ hKu0 fun v => (hpos v).2⟩

/-- **the frame of the plaque cone over a compact set, from below** (tex 2939–2967, 3634–3642):
`coneV a (u₀, u') = u₀ x_a + ι(L Σ u'_k f_k)` with the orthonormal frame `f`, `ι` isometric
(`SecIso`), the corner `x_a` bounded and `Ω(x_a, y) = 1` -/
theorem coneMat_bound (hιs : Sat11Mix.SecIso I.G) (hB : CptB I.G Lc B)
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (D : GeomAtlas.AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ q ∈ Lc, I.G.comp q ∈ I.G.completeC →
      ∀ a : (atl D Wf).𝒜, a = D.codeOf q → c ≤ gd (StageGoodBlocks.coneMat I.G (atl D Wf) a) := by
  have hB1 := hB.one
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  have hL := D.hL
  set R : ℝ := B + D.L * (p + 1) with hR
  have hR0 : 0 < R := by positivity
  set Kl : ℝ := B ^ 2 + (1 + B ^ 2 * R) / D.L with hKl
  have hKl0 : 0 < Kl := by positivity
  refine ⟨Kl⁻¹ ^ (2 * Fintype.card (Fin (p + 1))), by positivity, fun q hq hqc a ha => ?_⟩
  refine le_gram _ (inv_nonneg.2 hKl0.le) fun v => ?_
  set w := StageGoodBlocks.coneMat I.G (atl D Wf) a *ᵥ v with hw
  have hcmp : (atl D Wf).cmp a = I.G.comp q := by
    rw [ha]; exact D.cmpOf_codeOf q
  obtain ⟨hc1, hc2⟩ := cmpData_eq hqc
  obtain ⟨-, hs1, hs2, hs3⟩ := I.G.sec_spec hqc
  set ι := I.G.secι (I.G.comp q) with hι
  set v' : Fin p → ℝ := fun k => v k.succ with hv'
  have hιn : ∀ e, eucl (ι e) = eucl e := fun e => by rw [eucl, hιs _ hqc]; rfl
  have hLn : ∀ e : Fin p → ℝ, eucl ((atl D Wf).Lsec a e) = D.L * eucl e := fun e => by
    have h1 : (atl D Wf).Lsec a e = D.L • ∑ k, e k • D.frm (D.codeOf q) k := by
      rw [ha]; rfl
    have h2 : (∑ k, e k • D.frm (D.codeOf q) k) ⬝ᵥ (∑ k, e k • D.frm (D.codeOf q) k) = e ⬝ᵥ e := by
      simp only [sum_dotProduct, dotProduct_sum, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        GeomAtlas.AtlasData.frm, D.F.orth]
      simp [dotProduct]
    rw [h1, MixedCase.eucl_smul, abs_of_pos hL, eucl, h2]; rfl
  set P₀ := I.G.secX (I.G.comp q) + ι ((atl D Wf).w₀ a) with hP0
  have hwe : w = v 0 • P₀ + ι ((atl D Wf).Lsec a v') := by
    rw [hw, StageGoodBlocks.coneMat_mulVec, coneV_apply, hcmp, hc1, hc2]; rfl
  have hev : I.G.dev q = (P₀ + ι ((atl D Wf).Lsec a (D.zq q)),
      I.G.secY (I.G.comp q)) := by
    have h1 := D.ev_codeOf hqc
    rw [D.cmpOf_codeOf] at h1
    conv_lhs => rw [← h1]
    rw [hs3, map_add, ← add_assoc, hP0, ha]; rfl
  have hy : (I.G.dev q).2 = I.G.secY (I.G.comp q) := by rw [hev]
  have hw0 := eucl_nonneg w
  have hP : eucl P₀ ≤ R := by
    have e : P₀ = (I.G.dev q).1 + -(ι ((atl D Wf).Lsec a (D.zq q))) := by
      rw [hev]; exact (add_neg_cancel_right _ _).symm
    rw [e]
    refine (eucl_add_le _ _).trans ?_
    rw [eucl_neg, hιn, hLn]
    have h1 : eucl (D.zq q) ≤ p + 1 := by
      refine (eucl_le_dim _).trans ?_
      have h2 : ‖D.zq q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => by
        rw [Real.norm_eq_abs, abs_of_nonneg (D.zq_mem q k).1]; exact (D.zq_mem q k).2.le
      have h3 : (0 : ℝ) ≤ (p : ℝ) + 1 := by positivity
      nlinarith
    exact add_le_add (hB.x q hq) (mul_le_mul_of_nonneg_left h1 hL.le)
  have h0 : I.G.V.Ωf w (I.G.dev q).2 = v 0 := by
    rw [hwe, hy, map_add, LinearMap.add_apply, hs2, map_smul, LinearMap.smul_apply, hP0, map_add,
      LinearMap.add_apply, hs1, hs2]
    simp
  have h0' : |v 0| ≤ B ^ 2 * eucl w := by
    rw [← h0]
    refine (hB.Ω _ _).trans ?_
    have := mul_le_mul_of_nonneg_left (hB.y q hq) (mul_nonneg hB0.le hw0)
    linarith [this, show B * eucl w * B = B ^ 2 * eucl w by ring]
  have h1 : eucl v' ≤ (1 + B ^ 2 * R) / D.L * eucl w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL, mul_comm, ← hLn, ← hιn]
    have e : ι ((atl D Wf).Lsec a v') = w + -(v 0 • P₀) := by rw [hwe]; abel
    rw [e]
    refine (eucl_add_le _ _).trans ?_
    rw [eucl_neg, MixedCase.eucl_smul]
    have := mul_le_mul h0' hP (eucl_nonneg _) (by positivity)
    linarith [this, show B ^ 2 * eucl w * R = B ^ 2 * R * eucl w by ring]
  have hsum : v ⬝ᵥ v = v 0 ^ 2 + eucl v' ^ 2 := by
    rw [MixedCase.eucl_sq, dotProduct, Fin.sum_univ_succ, sq]; rfl
  rw [← MixedCase.eucl_sq w, inv_pow, inv_mul_le_iff₀ (by positivity), hsum]
  have h2 : v 0 ^ 2 ≤ (B ^ 2 * eucl w) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0' 2
  have h3 := pow_le_pow_left₀ (eucl_nonneg _) h1 2
  have p1 : 0 ≤ (1 + B ^ 2 * R) / D.L := by positivity
  calc _ ≤ ((B ^ 2) ^ 2 + ((1 + B ^ 2 * R) / D.L) ^ 2) * eucl w ^ 2 := by
        rw [mul_pow] at h2 h3; linarith
    _ ≤ Kl ^ 2 * eucl w ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [hKl]; nlinarith [mul_nonneg p1 (sq_nonneg B)]

end Flag

end Sat14Com
end RationalBilliards
