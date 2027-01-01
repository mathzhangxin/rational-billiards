/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PartnerContinuation
import Mathlib.Topology.Homotopy.Lifting

/-!
# The terminal end of the corrected partner is the end of a lifted segment

"Along the segment the area is positive and the developed image remains in the terminal chart",
"The enlarged chart has room to undo the small diagonal shift" (tex 3438–3446): `LiftSeg` says that
the developed segment between two marked points lifts to the cover; limits of such ends are such
ends (`liftSeg_lim`, tex 3425–3428, 3438–3441).
-/

open MeasureTheory Set Filter Topology Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open Dynamics Moduli Thm18 GeomAtlas Sat11Com Sat9Box GeomIn717 Sat15Com

section Seg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- the first row of the straight segment -/
def segX (u v : E × E) (s : ℝ) : E := u.1 + s • (v.1 - u.1)

/-- the second row of the straight segment -/
def segY (u v : E × E) (s : ℝ) : E := u.2 + s • (v.2 - u.2)

end Seg

/-- the straight segment between two pairs of rows, normalized to area one (tex 3146–3150) -/
noncomputable def segP (V : VModel) (u v : (Fin V.dV → ℝ) × (Fin V.dV → ℝ)) (s : ℝ) :
    (Fin V.dV → ℝ) × (Fin V.dV → ℝ) :=
  ((V.Ωf (segX u v s) (segY u v s))⁻¹ • segX u v s, segY u v s)

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **the segment from `q` to `q'` lifts** to a curve of the cover from `q` to `q'`, with positive
area along it (tex 3146–3150) -/
def LiftSeg {G : Cover (g := g) (κ := κ) μ} (q q' : G.Mt) : Prop :=
  ∃ c : Icc (0 : ℝ) 1 → G.Mt, Continuous c ∧ c ⟨0, by simp⟩ = q ∧ c ⟨1, by simp⟩ = q' ∧
    ∀ s : Icc (0 : ℝ) 1, 0 < G.V.Ωf (segX (G.dev q) (G.dev q') s) (segY (G.dev q) (G.dev q') s) ∧
      G.dev (c s) = segP G.V (G.dev q) (G.dev q') s

/-- the segment of `Sat11Com.exists_segment` with its formula -/
theorem exists_segmentF (V : VModel) {B M θ : ℝ} (hB : 1 ≤ B)
    (hΩ : ∀ u v : Fin V.dV → ℝ, |V.Ωf u v| ≤ B * ‖u‖ * ‖v‖) (hM : 1 ≤ M) (u₀ : HH V)
    (hx : ‖u₀.1.1‖ ≤ M) (hy : ‖u₀.1.2‖ ≤ M) (hθ0 : 0 ≤ θ)
    (hθ1 : (2 + 2 * M * (B * (2 * M + 1))) * θ < 1) {x₁ η : Fin V.dV → ℝ}
    (hx₁ : ‖x₁ - u₀.1.1‖ ≤ θ) (hη : ‖η - u₀.1.2‖ ≤ θ) :
    ∃ us : Icc (0 : ℝ) 1 → HH V, Continuous us ∧ us ⟨0, by simp⟩ = u₀ ∧
      (us ⟨1, by simp⟩).1 = ((V.Ωf x₁ η)⁻¹ • x₁, η) ∧ ∀ s,
        ‖(us s).1.1 - u₀.1.1‖ ≤ (2 + 2 * M * (B * (2 * M + 1))) * θ ∧
          (us s).1.2 - u₀.1.2 = (s : ℝ) • (η - u₀.1.2) ∧
            0 < V.Ωf (segX u₀.1 (x₁, η) s) (segY u₀.1 (x₁, η) s) ∧
              (us s).1 = segP V u₀.1 (x₁, η) s := by
  obtain ⟨⟨x, y⟩, hxy⟩ := u₀
  simp only at hx hy hx₁ hη hxy ⊢
  generalize hD : 2 + 2 * M * (B * (2 * M + 1)) = D at hθ1 ⊢
  have hMB : 0 ≤ B * (2 * M + 1) := by positivity
  have hD2 : 2 ≤ D := by nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * M) hMB]
  have hθle : θ ≤ 1 := by nlinarith
  have hBθ : B * (2 * M + 1) * θ ≤ 1 / 2 := by
    have : 2 * (B * (2 * M + 1)) ≤ D := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ M - 1) hMB]
    nlinarith
  obtain ⟨Xs, hXs⟩ : ∃ Xs : Icc (0 : ℝ) 1 → Fin V.dV → ℝ,
      ∀ s, Xs s = x + (s : ℝ) • (x₁ - x) := ⟨_, fun _ => rfl⟩
  obtain ⟨Ys, hYs⟩ : ∃ Ys : Icc (0 : ℝ) 1 → Fin V.dV → ℝ,
      ∀ s, Ys s = y + (s : ℝ) • (η - y) := ⟨_, fun _ => rfl⟩
  obtain ⟨w, hws⟩ : ∃ w : Icc (0 : ℝ) 1 → ℝ, ∀ s, w s = V.Ωf (Xs s) (Ys s) := ⟨_, fun _ => rfl⟩
  have hXc : Continuous Xs := by
    rw [funext hXs]; exact continuous_const.add (continuous_subtypeVal.smul continuous_const)
  have hYc : Continuous Ys := by
    rw [funext hYs]; exact continuous_const.add (continuous_subtypeVal.smul continuous_const)
  have hwc : Continuous w := by
    have h := (Sat9Top.cont_Ω V).comp (hXc.prodMk hYc)
    rw [Function.comp_def] at h
    rw [funext hws]; exact h
  have hseg : ∀ (a b : Fin V.dV → ℝ) (s : Icc (0 : ℝ) 1), ‖b - a‖ ≤ θ →
      ‖a + (s : ℝ) • (b - a) - a‖ ≤ θ := fun a b s h => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
    calc (s : ℝ) * ‖b - a‖ ≤ 1 * θ := mul_le_mul s.2.2 h (norm_nonneg _) zero_le_one
      _ = θ := one_mul _
  have hXb : ∀ s, ‖Xs s - x‖ ≤ θ := fun s => by rw [hXs]; exact hseg x x₁ s hx₁
  have hYb : ∀ s, ‖Ys s - y‖ ≤ θ := fun s => by rw [hYs]; exact hseg y η s hη
  have hw1 : ∀ s, |w s - 1| ≤ B * (2 * M + 1) * θ := fun s => by
    have e : w s - 1 = V.Ωf (Xs s - x) (Ys s) + V.Ωf x (Ys s - y) := by
      rw [hws]; simp only [map_sub, LinearMap.sub_apply, hxy]; ring
    have hY : ‖Ys s‖ ≤ M + 1 := by
      calc ‖Ys s‖ = ‖y + (Ys s - y)‖ := by rw [add_sub_cancel]
        _ ≤ ‖y‖ + ‖Ys s - y‖ := norm_add_le _ _
        _ ≤ M + 1 := add_le_add hy ((hYb s).trans hθle)
    have e1 : B * ‖Xs s - x‖ * ‖Ys s‖ ≤ B * θ * (M + 1) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hXb s) (by linarith)) hY (norm_nonneg _)
        (by positivity)
    have e2 : B * ‖x‖ * ‖Ys s - y‖ ≤ B * M * θ :=
      mul_le_mul (mul_le_mul_of_nonneg_left hx (by linarith)) (hYb s) (norm_nonneg _)
        (by positivity)
    rw [e]
    calc _ ≤ |V.Ωf (Xs s - x) (Ys s)| + |V.Ωf x (Ys s - y)| := abs_add_le _ _
      _ ≤ B * θ * (M + 1) + B * M * θ := add_le_add ((hΩ _ _).trans e1) ((hΩ _ _).trans e2)
      _ = _ := by ring
  have hw : ∀ s, 1 / 2 ≤ w s := fun s => by linarith [(abs_le.1 ((hw1 s).trans hBθ)).1]
  have hw0 : ∀ s, 0 < w s := fun s => by linarith [hw s]
  have hwi : ∀ s, (w s)⁻¹ ≤ 2 := fun s => by
    rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (hw s)
  have hFb : ∀ s, ‖(w s)⁻¹ • Xs s - x‖ ≤ D * θ := fun s => by
    have e : (w s)⁻¹ • Xs s - x = (w s)⁻¹ • ((Xs s - x) - (w s - 1) • x) := by
      have h0 := (hw0 s).ne'
      rw [smul_sub, smul_sub, smul_smul, mul_sub, inv_mul_cancel₀ h0, sub_smul, one_smul, mul_one]
      abel
    rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hw0 s))]
    have h3 : ‖(Xs s - x) - (w s - 1) • x‖ ≤ θ + B * (2 * M + 1) * θ * M := by
      refine (norm_sub_le _ _).trans (add_le_add (hXb s) ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hw1 s) hx (norm_nonneg _) (by positivity)
    calc _ ≤ 2 * (θ + B * (2 * M + 1) * θ * M) :=
          mul_le_mul (hwi s) h3 (norm_nonneg _) zero_le_two
      _ = _ := by rw [← hD]; ring
  have e0 : Xs ⟨0, by simp⟩ = x ∧ Ys ⟨0, by simp⟩ = y := by constructor <;> simp [hXs, hYs]
  have e1 : Xs ⟨1, by simp⟩ = x₁ ∧ Ys ⟨1, by simp⟩ = η := by constructor <;> simp [hXs, hYs]
  refine ⟨fun s => ⟨((w s)⁻¹ • Xs s, Ys s), ?_⟩, ?_, ?_, ?_, fun s => ⟨hFb s, ?_, ?_, ?_⟩⟩
  · show V.Ωf ((w s)⁻¹ • Xs s) (Ys s) = 1
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hws]
    exact inv_mul_cancel₀ (hw0 s).ne'
  · exact Continuous.subtype_mk (((hwc.inv₀ fun s => (hw0 s).ne').smul hXc).prodMk hYc) _
  · apply Subtype.ext
    show ((w _)⁻¹ • Xs _, Ys _) = (x, y)
    rw [hws, e0.1, e0.2, hxy, inv_one, one_smul]
  · show ((w _)⁻¹ • Xs _, Ys _) = _
    rw [hws, e1.1, e1.2]
  · show Ys s - y = _
    rw [hYs]; exact add_sub_cancel_left _ _
  · have h := hw0 s
    rw [hws, hXs, hYs] at h; exact h
  · show ((w s)⁻¹ • Xs s, Ys s) = _
    rw [hws, hXs, hYs]; rfl

variable {G : Cover (g := g) (κ := κ) μ}

/-- `Sat11Com.exists_pull` with the lifted curve -/
theorem exists_pullF {V : Set G.Mt} {B M Ct δ θ l : ℝ} (hB : 1 ≤ B)
    (hΩ : ∀ u v : Fin G.V.dV → ℝ, |G.V.Ωf u v| ≤ B * ‖u‖ * ‖v‖) (hM : 1 ≤ M) (hCt : 1 ≤ Ct)
    {q : G.Mt} (hx : ‖(G.dev q).1‖ ≤ M) (hy : ‖(G.dev q).2‖ ≤ M) {γ : G.Γ}
    (h1 : ∀ v, Real.exp (-l) * ‖G.ρ γ v‖ ≤ Ct * ‖v‖) {σt : HH G.V → G.Mt}
    (hσ : ContinuousOn σt (ball (dH G (γ • SL2.aSL (-l) • q)) δ))
    (hσV : MapsTo σt (ball (dH G (γ • SL2.aSL (-l) • q)) δ) V)
    (hσd : ∀ u ∈ ball (dH G (γ • SL2.aSL (-l) • q)) δ, dH G (σt u) = u)
    (hσz : σt (dH G (γ • SL2.aSL (-l) • q)) = γ • SL2.aSL (-l) • q) (hθ0 : 0 ≤ θ)
    (hθ1 : Ct * ((2 + 2 * M * (B * (2 * M + 1))) * θ) < 1)
    (hθδ : Ct * ((2 + 2 * M * (B * (2 * M + 1))) * θ) < δ) {x₁ η : Fin G.V.dV → ℝ}
    (hx₁ : ‖x₁ - (G.dev q).1‖ ≤ θ) (hη : ‖η - (G.dev q).2‖ ≤ θ)
    (hz : Real.exp l * ‖G.ρ γ (η - (G.dev q).2)‖ ≤ θ) :
    ∃ p : G.Mt, (∃ c : Icc (0 : ℝ) 1 → G.Mt, Continuous c ∧ c ⟨0, by simp⟩ = q ∧
        c ⟨1, by simp⟩ = p ∧ ∀ s : Icc (0 : ℝ) 1, 0 < G.V.Ωf (segX (G.dev q) (x₁, η) s) (segY (G.dev
            q) (x₁, η) s) ∧
          G.dev (c s) = segP G.V (G.dev q) (x₁, η) s) ∧ G.dev p = ((G.V.Ωf x₁ η)⁻¹ • x₁, η) ∧ γ •
              SL2.aSL (-l) • p ∈ V ∧
      ∀ (ρ : ℝ) (σ : HH G.V → G.Mt), δ ≤ ρ → ContinuousOn σ (ball (dH G q) ρ) →
        (∀ u ∈ ball (dH G q) ρ, dH G (σ u) = u) → σ (dH G q) = q → σ (dH G p) = p := by
  have hMB : 0 ≤ 2 * M * (B * (2 * M + 1)) := by positivity
  have hDθ0 : θ ≤ (2 + 2 * M * (B * (2 * M + 1))) * θ := by nlinarith
  have hDθ1 : (2 + 2 * M * (B * (2 * M + 1))) * θ ≤
      Ct * ((2 + 2 * M * (B * (2 * M + 1))) * θ) := le_mul_of_one_le_left (hθ0.trans hDθ0) hCt
  obtain ⟨us, huc, hu0, hu1, hu⟩ := exists_segmentF G.V hB hΩ hM (dH G q) hx hy hθ0
    (hDθ1.trans_lt hθ1) hx₁ hη
  generalize 2 + 2 * M * (B * (2 * M + 1)) = D at *
  have hub : ∀ s, dist (us s) (dH G q) ≤ D * θ := fun s => by
    rw [Subtype.dist_eq, Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [dist_eq_norm]; exact (hu s).1
    · rw [dist_eq_norm, (hu s).2.1, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
      calc (s : ℝ) * ‖η - (G.dev q).2‖ ≤ 1 * θ :=
            mul_le_mul s.2.2 hη (norm_nonneg _) zero_le_one
        _ ≤ D * θ := by rw [one_mul]; exact hDθ0
  have htb : ∀ s, TH γ l (us s) ∈ ball (dH G (γ • SL2.aSL (-l) • q)) δ := fun s => by
    refine mem_ball.2 (lt_of_le_of_lt ?_ hθδ)
    rw [dH_TH, Subtype.dist_eq, Prod.dist_eq]
    refine max_le ?_ ?_
    · show dist (Real.exp (-l) • G.ρ γ (us s).1.1) (Real.exp (-l) • G.ρ γ (dH G q).1.1) ≤ _
      rw [dist_eq_norm, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      exact (h1 _).trans (mul_le_mul_of_nonneg_left (hu s).1 (by linarith))
    · show dist (Real.exp l • G.ρ γ (us s).1.2) (Real.exp l • G.ρ γ (dH G q).1.2) ≤ _
      rw [dist_eq_norm, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, Real.abs_exp,
        (hu s).2.1, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
      calc Real.exp l * ((s : ℝ) * ‖G.ρ γ (η - (G.dev q).2)‖) =
            s * (Real.exp l * ‖G.ρ γ (η - (G.dev q).2)‖) := by ring
        _ ≤ 1 * θ := mul_le_mul s.2.2 hz (by positivity) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact hDθ0.trans hDθ1
  -- the lift, and its pull-back to the source
  have hctc : Continuous fun s => σt (TH γ l (us s)) :=
    hσ.comp_continuous ((continuous_TH γ l).comp huc) htb
  obtain ⟨c, hcd⟩ : ∃ c : Icc (0 : ℝ) 1 → G.Mt,
      c = fun s => SL2.aSL l • γ⁻¹ • σt (TH γ l (us s)) := ⟨_, rfl⟩
  have hc : Continuous c := by
    rw [hcd]
    exact G.act_cont.comp (continuous_const.prodMk ((G.deck_cont γ⁻¹).comp hctc))
  have hback : ∀ s, γ • SL2.aSL (-l) • c s = σt (TH γ l (us s)) := fun s => by
    simp only [hcd]
    rw [smul_smul (SL2.aSL _), SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul, smul_smul,
      mul_inv_cancel, one_smul]
  have hcu : ∀ s, dH G (c s) = us s := fun s => by
    refine TH_injective γ l ?_
    rw [← dH_TH, hback]
    exact hσd _ (htb s)
  have hc0 : c ⟨0, by simp⟩ = q := by
    simp only [hcd]
    rw [hu0, ← dH_TH, hσz, smul_smul γ⁻¹, inv_mul_cancel, one_smul, smul_smul, SL2.aSL_mul,
      add_neg_cancel, SL2.aSL_zero, one_smul]
  refine ⟨c ⟨1, by simp⟩, ⟨c, hc, hc0, rfl, fun s => ⟨(hu s).2.2.1, ?_⟩⟩, ?_, ?_,
    fun ρ σ hρ h4 h5 h6 => ?_⟩
  · exact (congrArg Subtype.val (hcu s)).trans (hu s).2.2.2
  · exact (congrArg Subtype.val (hcu ⟨1, by simp⟩)).trans hu1
  · rw [hback]; exact hσV (htb _)
  · have hub' : ∀ s, us s ∈ ball (dH G q) ρ := fun s =>
      mem_ball.2 (((hub s).trans hDθ1).trans_lt (hθδ.trans_le hρ))
    have h7 : (fun s => σ (us s)) = c := lift_unique G (h4.comp_continuous huc hub') hc
      (fun s => by rw [h5 _ (hub' s), hcu]) (by rw [hu0, h6, hc0])
    rw [hcu]
    exact congrFun h7 _

/-- `Sat15Com.exists_term_cont` with the lifted segment between the terminal points -/
theorem exists_term_contF {L Vt : Set G.Mt} (hL : IsCompact L) (hVt : IsOpen Vt) (hLV : L ⊆ Vt)
    {ρ : ℝ} (hρ : 0 < ρ) {Ct : ℝ} (hCt : 1 ≤ Ct) :
    ∃ θ > 0, ∀ (t r : ℝ) (p p' : G.Mt) (γ : G.Γ), γ • SL2.aSL t • p ∈ L →
      (∀ v, Real.exp (-t) * ‖G.ρ γ⁻¹ v‖ ≤ Ct * ‖v‖) → SameSheet G ρ r p p' →
      ‖(G.dev (γ • SL2.aSL t • p')).1 - (G.dev (γ • SL2.aSL t • p)).1‖ ≤ θ →
      ‖(G.dev (γ • SL2.aSL t • p')).2 - (G.dev (γ • SL2.aSL t • p)).2‖ ≤ θ →
      ‖(G.dev p').2 - (G.dev p).2‖ ≤ θ → γ • SL2.aSL t • p' ∈ Vt ∧
        LiftSeg (γ • SL2.aSL t • p) (γ • SL2.aSL t • p') := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn G.dev_cont.continuousOn
  obtain ⟨δ₀, hδ₀, hsh⟩ := exists_sheet G hL hVt hLV
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  set δ := min δ₀ ρ with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ hρ
  set D := 2 + 2 * M * (B * (2 * M + 1)) with hD
  have hD0 : 0 < D := by positivity
  have hCD : 0 < Ct * D := by positivity
  have hm : 0 < min 1 δ := lt_min one_pos hδ0
  set θ := min 1 δ / (2 * (Ct * D)) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθe : Ct * (D * θ) = min 1 δ / 2 := by rw [hθ]; field_simp
  have hθ1 : Ct * (D * θ) < 1 := by rw [hθe]; linarith [min_le_left 1 δ]
  have hθδ : Ct * (D * θ) < δ := by rw [hθe]; linarith [min_le_right 1 δ]
  have hθδ' : θ < δ := by
    have h1 : θ ≤ D * θ := by
      have : 0 ≤ 2 * M * (B * (2 * M + 1)) := by positivity
      nlinarith
    exact (h1.trans (le_mul_of_one_le_left (by positivity) hCt)).trans_lt hθδ
  refine ⟨θ, hθ0, ?_⟩
  rintro t r p p' γ hz h1 ⟨-, σ, hσ, hσd, hσq, hσq'⟩ hx hy hyy
  set z := γ • SL2.aSL t • p with hzd
  set z' := γ • SL2.aSL t • p' with hzd'
  have hback : ∀ q : G.Mt, γ⁻¹ • SL2.aSL (-t) • γ • SL2.aSL t • q = q := fun q => by
    rw [← G.deck_comm, inv_smul_smul, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero,
      one_smul]
  have hdz : ‖(G.dev z).1‖ ≤ M ∧ ‖(G.dev z).2‖ ≤ M :=
    ⟨(norm_fst_le _).trans ((hM₀ z hz).trans (le_max_right _ _)),
      (norm_snd_le _).trans ((hM₀ z hz).trans (le_max_right _ _))⟩
  have hsub : ball (dH G p) δ ⊆ ball (dH G p) ρ := ball_subset_ball (min_le_right _ _)
  obtain ⟨τ, t1, t2, t3, t4⟩ := hsh z hz
  have hyr : Real.exp t * ‖G.ρ γ⁻¹ ((G.dev z').2 - (G.dev z).2)‖ ≤ θ := by
    have e : G.ρ γ⁻¹ ((G.dev z').2 - (G.dev z).2) =
        Real.exp (-t) • ((G.dev p').2 - (G.dev p).2) := by
      rw [hzd, hzd', G.dev_deck, G.dev_deck, G.dev_aSL, G.dev_aSL]
      show G.ρ γ⁻¹ (G.ρ γ (Real.exp (-t) • (G.dev p').2) - G.ρ γ (Real.exp (-t) • (G.dev p).2)) = _
      rw [← map_sub, ← smul_sub]
      show (G.ρ γ⁻¹ * G.ρ γ) _ = _
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    rw [e, norm_smul, Real.norm_eq_abs, Real.abs_exp, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
    exact hyy
  obtain ⟨c, ⟨cv, v1, v2, v3, v4⟩, hc, hcV, hcs⟩ := exists_pullF (V := σ '' ball (dH G p) δ) hB hΩ
      hM1 hCt hdz.1 hdz.2
    (γ := γ⁻¹) (l := t) h1 (σt := σ) (δ := δ) (by rw [hzd, hback]; exact hσ.mono hsub)
    (by rw [hzd, hback]; exact mapsTo_image _ _)
    (by rw [hzd, hback]; exact fun u hu => hσd u (hsub hu))
    (by rw [hzd, hback]; exact hσq) hθ0.le hθ1 hθδ hx hy hyr
  rw [G.dev_area, inv_one, one_smul] at hc
  have hcz : dH G c = dH G z' := Subtype.ext hc
  have hcp : γ⁻¹ • SL2.aSL (-t) • c = p' := by
    obtain ⟨u, hu, hue⟩ := hcV
    have h2 : dH G (γ⁻¹ • SL2.aSL (-t) • c) = dH G p' := by
      rw [dH_TH, hcz, ← dH_TH, hzd', hback]
    have h3 : u = dH G p' := by rw [← h2, ← hue]; exact (hσd u (hsub hu)).symm
    rw [← hue, h3, hσq']
  have hcz' : c = z' := by
    rw [hzd', ← hcp, G.deck_comm, smul_inv_smul, smul_smul, SL2.aSL_mul, add_neg_cancel,
      SL2.aSL_zero, one_smul]
  have h5 : τ (dH G z') = z' := by
    have := hcs δ₀ τ (min_le_left _ _) t1 t3 t4
    rwa [hcz'] at this
  refine ⟨?_, cv, v1, v2, v3.trans hcz', fun s => v4 s⟩
  rw [← h5]
  refine t2 (mem_ball.2 (lt_of_le_of_lt ?_ (hθδ'.trans_le (min_le_left _ _))))
  rw [Subtype.dist_eq, Prod.dist_eq]
  exact max_le (by rw [dist_eq_norm]; exact hx) (by rw [dist_eq_norm]; exact hy)

/-- **`Sat15Com.exists_trMat_eq` with the lifted segment between the two terminal marked points** -/
theorem exists_trMat_eqF {𝔐 : SurfaceModel g κ A} (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 G)
    {K L Vt : Set G.Mt} (hK : IsCompact K) (hL : IsCompact L) (hLf : L ⊆ interior (fdom G))
    (hVt : IsOpen Vt) (hLV : L ⊆ Vt) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ θ > 0, θ ≤ 1 / 2 ∧ ∀ (j : ℕ) (p p' : G.Mt) (w : Fin G.V.dV → ℝ) (ω r : ℝ), p ∈ K →
      G.pr p ∈ G.good → G.sec (SL2.aSL (j : ℝ) • G.pr p) ∈ L → SameSheet G ρ r p p' →
      (G.dev p').1 = ω⁻¹ • ((G.dev p).1 + w) → |ω - 1| ≤ θ → ‖(G.dev p').2 - (G.dev p).2‖ ≤ θ →
      Real.exp j * ‖G.ρ (Sat13Rel.trMat G j p)⁻¹ w‖ ≤ θ →
      Sat13Rel.trMat G j p' = Sat13Rel.trMat G j p ∧
        G.sec (SL2.aSL (j : ℝ) • G.pr p') ∈ Vt ∧
          LiftSeg (G.sec (SL2.aSL (j : ℝ) • G.pr p)) (G.sec (SL2.aSL (j : ℝ) • G.pr p')) := by
  obtain ⟨C, hC, hT⟩ := exists_transport hlb G hsh (hK.union hL)
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn G.dev_cont.continuousOn
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  obtain ⟨θ₁, hθ₁, h⟩ := exists_term_contF hL (hVt.inter isOpen_interior)
    (subset_inter hLV hLf) hρ (Ct := C + 1) (by linarith)
  have hd : 0 < 2 * (1 + M) + (C + 1) + 1 := by positivity
  set θ := min (1 / 2) (θ₁ / (2 * (1 + M) + (C + 1) + 1)) with hθ
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos hθ₁ hd)
  have hθ2 : θ * (2 * (1 + M) + (C + 1) + 1) ≤ θ₁ := (le_div_iff₀ hd).1 (min_le_right _ _)
  refine ⟨θ, hθ0, min_le_left _ _, fun j p p' w ω r hp hpg hpL hs hx hω hy hw => ?_⟩
  set γ := (Sat13Rel.trMat G j p)⁻¹ with hγ
  have hz : γ • SL2.aSL (j : ℝ) • p ∈ L := by rw [hγ, trMat_inv_smul hpg]; exact hpL
  have hb := hT j (Nat.cast_nonneg j) p (Or.inl hp) γ (Or.inl (Or.inr hz))
  have hsq : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a ^ 2 ≤ C * Real.exp (2 * j) * b ^ 2 →
      Real.exp (-(j : ℝ)) * a ≤ (C + 1) * b := fun {a b} ha hb h => by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : Real.exp (2 * (j : ℝ)) = Real.exp j ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    have e2 : Real.exp (-(j : ℝ)) * Real.exp j = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [e] at h
    calc (Real.exp (-(j : ℝ)) * a) ^ 2 = Real.exp (-(j : ℝ)) ^ 2 * a ^ 2 := by ring
      _ ≤ Real.exp (-(j : ℝ)) ^ 2 * (C * Real.exp j ^ 2 * b ^ 2) := by gcongr
      _ = C * b ^ 2 * (Real.exp (-(j : ℝ)) * Real.exp j) ^ 2 := by ring
      _ = C * b ^ 2 := by rw [e2]; ring
      _ ≤ (C + 1) ^ 2 * b ^ 2 := by gcongr; nlinarith
      _ = _ := by ring
  have hdev : ∀ q : G.Mt, G.dev (γ • SL2.aSL (j : ℝ) • q) =
      (Real.exp j • G.ρ γ (G.dev q).1, Real.exp (-(j : ℝ)) • G.ρ γ (G.dev q).2) := fun q => by
    rw [G.dev_deck, G.dev_aSL, map_smul, map_smul]
  have hXn : ‖Real.exp (j : ℝ) • G.ρ γ (G.dev p).1‖ ≤ M := by
    have h1 := congrArg Prod.fst (hdev p)
    simp only at h1
    rw [← h1]
    exact (norm_fst_le _).trans ((hM₀ _ hz).trans (le_max_right _ _))
  have hmem := h j r p p' γ hz (fun v => by
      refine hsq (norm_nonneg _) (norm_nonneg _) ?_
      have h1 := (hb (G.ρ γ⁻¹ v)).2
      have e : G.ρ γ (G.ρ γ⁻¹ v) = v := by
        show (G.ρ γ * G.ρ γ⁻¹) v = v
        rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rwa [e] at h1) hs
    (by
      rw [hdev, hdev]
      show ‖Real.exp (j : ℝ) • G.ρ γ (G.dev p').1 - Real.exp (j : ℝ) • G.ρ γ (G.dev p).1‖ ≤ _
      have e : Real.exp (j : ℝ) • G.ρ γ (G.dev p').1 = ω⁻¹ • (Real.exp (j : ℝ) • G.ρ γ (G.dev p).1 +
          Real.exp (j : ℝ) • G.ρ γ w) := by
        rw [hx, map_smul, map_add, ← smul_add, smul_comm]
      rw [e]
      refine (norm_scaled_sub_le hω (min_le_left _ _) hXn (by
        rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]; exact hw)).trans ?_
      nlinarith)
    (by
      rw [hdev, hdev]
      show ‖Real.exp (-(j : ℝ)) • G.ρ γ (G.dev p').2 -
        Real.exp (-(j : ℝ)) • G.ρ γ (G.dev p).2‖ ≤ _
      rw [← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      refine (hsq (norm_nonneg _) (norm_nonneg _) (hb _).1).trans ?_
      have : (C + 1) * ‖(G.dev p').2 - (G.dev p).2‖ ≤ (C + 1) * θ := by gcongr
      nlinarith)
    (hy.trans (by nlinarith))
  have hf : G.sec (G.pr (γ • SL2.aSL (j : ℝ) • p')) = γ • SL2.aSL (j : ℝ) • p' :=
    interior_subset hmem.1.2
  have hpr : G.pr (γ • SL2.aSL (j : ℝ) • p') = SL2.aSL (j : ℝ) • G.pr p' := by
    rw [G.pr_deck, G.pr_smul]
  rw [hpr] at hf
  refine ⟨mk_unique' ?_, by rw [hf]; exact hmem.1.1,
    by rw [hf, ← trMat_inv_smul hpg]; exact hmem.2⟩
  rw [G.pr_smul, hf, hγ, smul_inv_smul]

/-- the starting points and end rows whose segment lifts -/
def LiftTy (G : Cover (g := g) (κ := κ) μ) : Type :=
  {z : G.Mt × ((Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)) // ∃ c : Icc (0 : ℝ) 1 → G.Mt,
    Continuous c ∧ c ⟨0, by simp⟩ = z.1 ∧ ∀ s : Icc (0 : ℝ) 1,
      0 < G.V.Ωf (segX (G.dev z.1) z.2 s) (segY (G.dev z.1) z.2 s) ∧
        G.dev (c s) = segP G.V (G.dev z.1) z.2 s}

instance (G : Cover (g := g) (κ := κ) μ) : TopologicalSpace (LiftTy G) :=
  instTopologicalSpaceSubtype

lemma liftTy_mk {G : Cover (g := g) (κ := κ) μ} {b b' : G.Mt} (h : LiftSeg b b') :
    ∃ c : Icc (0 : ℝ) 1 → G.Mt, Continuous c ∧ c ⟨0, by simp⟩ = b ∧ ∀ s : Icc (0 : ℝ) 1,
      0 < G.V.Ωf (segX (G.dev b) (G.dev b') s) (segY (G.dev b) (G.dev b') s) ∧
        G.dev (c s) = segP G.V (G.dev b) (G.dev b') s := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h; exact ⟨c, h1, h2, h4⟩

/-- the lift -/
noncomputable def LiftTy.cc {G : Cover (g := g) (κ := κ) μ} (z : LiftTy G) :
    Icc (0 : ℝ) 1 → G.Mt := z.2.choose

/-- the segments of all pairs -/
noncomputable def LiftTy.f (G : Cover (g := g) (κ := κ) μ) (z : Icc (0 : ℝ) 1 × LiftTy G) :
    HH G.V := dH G (z.2.cc z.1)

lemma LiftTy.f_val {G : Cover (g := g) (κ := κ) μ} (z : Icc (0 : ℝ) 1 × LiftTy G) :
    (LiftTy.f G z).1 = segP G.V (G.dev z.2.1.1) z.2.1.2 z.1 := (z.2.2.choose_spec.2.2 z.1).2

lemma LiftTy.continuous_f (G : Cover (g := g) (κ := κ) μ) : Continuous (LiftTy.f G) := by
  have hd : Continuous fun z : Icc (0 : ℝ) 1 × LiftTy G => G.dev z.2.1.1 :=
    G.dev_cont.comp (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))
  have he2 : Continuous fun z : Icc (0 : ℝ) 1 × LiftTy G => z.2.1.2 :=
    continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)
  have hs : Continuous fun z : Icc (0 : ℝ) 1 × LiftTy G => (z.1 : ℝ) :=
    continuous_subtypeVal.comp continuous_fst
  have hX : Continuous fun z : Icc (0 : ℝ) 1 × LiftTy G => segX (G.dev z.2.1.1) z.2.1.2 z.1 :=
    (continuous_fst.comp hd).add (hs.smul ((continuous_fst.comp he2).sub (continuous_fst.comp hd)))
  have hY : Continuous fun z : Icc (0 : ℝ) 1 × LiftTy G => segY (G.dev z.2.1.1) z.2.1.2 z.1 :=
    (continuous_snd.comp hd).add (hs.smul ((continuous_snd.comp he2).sub (continuous_snd.comp hd)))
  have hw : Continuous fun z : Icc (0 : ℝ) 1 × LiftTy G =>
      G.V.Ωf (segX (G.dev z.2.1.1) z.2.1.2 z.1) (segY (G.dev z.2.1.1) z.2.1.2 z.1) := by
    have h := (Sat9Top.cont_Ω G.V).comp (hX.prodMk hY)
    rw [Function.comp_def] at h
    exact h
  have h0 : ∀ z : Icc (0 : ℝ) 1 × LiftTy G,
      G.V.Ωf (segX (G.dev z.2.1.1) z.2.1.2 z.1) (segY (G.dev z.2.1.1) z.2.1.2 z.1) ≠ 0 :=
    fun z => (z.2.2.choose_spec.2.2 z.1).1.ne'
  refine continuous_induced_rng.2 ?_
  have e : (Subtype.val ∘ LiftTy.f G) = fun z => segP G.V (G.dev z.2.1.1) z.2.1.2 z.1 :=
    funext fun z => LiftTy.f_val z
  rw [e]
  exact ((hw.inv₀ h0).smul hX).prodMk hY

/-- **the end of the lift is a continuous function** of the start and the end rows -/
lemma LiftTy.continuous_end (G : Cover (g := g) (κ := κ) μ) :
    Continuous fun z : LiftTy G => z.cc ⟨1, by simp⟩ := by
  have hcont : Continuous fun z : Icc (0 : ℝ) 1 × LiftTy G => z.2.cc z.1 := by
    refine (dH_local G).continuous_lift (T2Space.isSeparatedMap (dH G))
      ⟨LiftTy.f G, LiftTy.continuous_f G⟩ (g := fun z => z.2.cc z.1) rfl ?_
        fun z => z.2.choose_spec.1
    have e : (fun z : LiftTy G => z.cc (0 : Icc (0 : ℝ) 1)) = fun z => z.1.1 :=
      funext fun z => z.2.choose_spec.2.1
    show Continuous fun z : LiftTy G => z.cc (0 : Icc (0 : ℝ) 1)
    rw [e]; exact continuous_fst.comp continuous_subtypeVal
  exact hcont.comp (continuous_const.prodMk continuous_id)

lemma LiftTy.end_eq {G : Cover (g := g) (κ := κ) μ} {b b' : G.Mt} (hb : LiftSeg b b') :
    LiftTy.cc (G := G) ⟨(b, G.dev b'), liftTy_mk hb⟩ ⟨1, by simp⟩ = b' := by
  obtain ⟨c, h1, h2, h3, h4⟩ := id hb
  have hz := (⟨(b, G.dev b'), liftTy_mk hb⟩ : LiftTy G).2.choose_spec
  refine (congrFun (lift_unique G hz.1 h1 (fun s => Subtype.ext ?_) (hz.2.1.trans h2.symm))
    _).trans h3
  exact (hz.2.2 s).2.trans (h4 s).2.symm

/-- **limits of the ends of lifted segments** (tex 3425–3428, 3438–3441): if `q_i → q`, `q'_i → q'`
and the segments from `q_i` to `q'_i` lift, and the segment from `q` to `q''` lifts with
`dev q'' = dev q'`, then `q'' = q'` -/
theorem liftSeg_lim {G : Cover (g := g) (κ := κ) μ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {a a' : ι → G.Mt} {q q' q'' : G.Mt} (ha : Tendsto a l (𝓝 q)) (ha' : Tendsto a' l (𝓝 q'))
    (h : ∀ i, LiftSeg (a i) (a' i)) (h' : LiftSeg q q'') (he : G.dev q'' = G.dev q') :
    q'' = q' := by
  have ht : Tendsto (fun i => (⟨(a i, G.dev (a' i)), liftTy_mk (h i)⟩ : LiftTy G)) l
      (𝓝 ⟨(q, G.dev q''), liftTy_mk h'⟩) := by
    refine tendsto_subtype_rng.2 ?_
    refine ha.prodMk_nhds ?_
    rw [he]; exact (G.dev_cont.tendsto _).comp ha'
  have h5 := ((LiftTy.continuous_end G).tendsto _).comp ht
  rw [LiftTy.end_eq h'] at h5
  refine tendsto_nhds_unique (h5.congr fun i => ?_) ha'
  exact LiftTy.end_eq (h i)

end Sat17Com
end RationalBilliards
