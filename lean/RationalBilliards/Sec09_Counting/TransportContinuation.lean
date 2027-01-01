/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.AtlasOfStage
import RationalBilliards.Sec07_Leaves.CompletenessBorel

/-!
# Continuation of the transport between compact patches

Paper, Convention 7.1 (`conv:continuation`) and its use in the row packing lemma (tex
3763–3771): "The conical point `(x_c, z)` is in the enlarged source chart … Its image computed with
`A_i` differs from the actual next point by at most `C‖x_c - x_i‖ + a₀ρ_b`.  Choose the coarse cells
and `a₀` so that both errors lie within the margins.  The straight segment stays in the positive
cone, and its developed segment stays in the enlarged target chart.  By Convention 7.1 the actual
transport at `(x_c, z)` in these fixed frames is `A_i`.  Thus all indices at `z` have the same
matrix `A`."

* `exists_sheet`: local sheets of the developing map with a uniform margin over a compact set.
* `SameSheet`: two marked points in one sheet with a margin `ρ` ("the same source patch").
* `exists_pull`: the straight segment of the text, normalised to the area-one locus, and its image.
* `deck_eq_of_close`: **the two transports are equal**.  The next points must lie over a compact
  set of regular points of the marked section (interior of its fundamental domain): that is where
  "in these fixed frames" is used.
-/

open MeasureTheory Set Filter Topology Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat11Com

open Dynamics Moduli Thm18 GeomAtlas

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable (G : Cover (g := g) (κ := κ) μ)

/-- the area-one pairs of rows -/
abbrev HH (V : VModel) : Type :=
  {q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) // V.Ωf q.1 q.2 = 1}

/-- the developing map into the area-one pairs -/
def dH (p : G.Mt) : HH G.V := ⟨G.dev p, G.dev_area p⟩

lemma dH_local : IsLocalHomeomorph (dH G) := G.dev_local

/-- **one sheet near a point**, inside an open set `V`, with a margin -/
theorem exists_sheet_at {V : Set G.Mt} (hV : IsOpen V) {q₀ : G.Mt} (hq₀ : q₀ ∈ V) :
    ∃ N : Set G.Mt, IsOpen N ∧ q₀ ∈ N ∧ ∃ δ > 0, ∃ σ : HH G.V → G.Mt,
      (∀ q ∈ N, ContinuousOn σ (ball (dH G q) δ) ∧ MapsTo σ (ball (dH G q) δ) V ∧
        ∀ u ∈ ball (dH G q) δ, dH G (σ u) = u) ∧ ∀ q ∈ N, σ (dH G q) = q := by
  obtain ⟨e, he, hfe⟩ := dH_local G q₀
  have hef : ∀ q, e q = dH G q := fun q => (congrFun hfe q).symm
  have hO : IsOpen (e.target ∩ e.symm ⁻¹' V) := e.isOpen_inter_preimage_symm hV
  have h0 : dH G q₀ ∈ e.target ∩ e.symm ⁻¹' V := by
    rw [← hef]
    exact ⟨e.map_source he, by rw [mem_preimage, e.left_inv he]; exact hq₀⟩
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO _ h0
  have hsub : ∀ q ∈ e.source ∩ dH G ⁻¹' ball (dH G q₀) (R / 2),
      ball (dH G q) (R / 2) ⊆ e.target ∩ e.symm ⁻¹' V := fun q hq u hu => hball (by
    have h1 : dist (dH G q) (dH G q₀) < R / 2 := hq.2
    have h2 : dist u (dH G q) < R / 2 := hu
    exact mem_ball.2 (by linarith [dist_triangle u (dH G q) (dH G q₀)]))
  refine ⟨e.source ∩ dH G ⁻¹' ball (dH G q₀) (R / 2),
    e.open_source.inter (isOpen_ball.preimage (dH_local G).continuous),
    ⟨he, mem_preimage.2 (mem_ball_self (half_pos hR))⟩, R / 2, half_pos hR, e.symm, fun q hq =>
        ⟨?_, ?_, ?_⟩, ?_⟩
  · exact e.continuousOn_symm.mono fun u hu => (hsub q hq hu).1
  · exact fun u hu => (hsub q hq hu).2
  · intro u hu
    rw [← hef]; exact e.right_inv (hsub q hq hu).1
  · intro q hq
    rw [← hef]; exact e.left_inv hq.1

/-- **sheets with a uniform margin over a compact set** (tex 2184–2185, 3764–3767) -/
theorem exists_sheet {K V : Set G.Mt} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ δ > 0, ∀ q ∈ K, ∃ σ : HH G.V → G.Mt, ContinuousOn σ (ball (dH G q) δ) ∧
      MapsTo σ (ball (dH G q) δ) V ∧ (∀ u ∈ ball (dH G q) δ, dH G (σ u) = u) ∧
        σ (dH G q) = q := by
  classical
  have h : ∀ q : G.Mt, ∃ N : Set G.Mt, IsOpen N ∧ q ∈ N ∧ ∃ δ > 0, (q ∈ V → ∃ σ : HH G.V → G.Mt,
      (∀ q ∈ N, ContinuousOn σ (ball (dH G q) δ) ∧ MapsTo σ (ball (dH G q) δ) V ∧
        ∀ u ∈ ball (dH G q) δ, dH G (σ u) = u) ∧ ∀ q ∈ N, σ (dH G q) = q) := fun q => by
    by_cases hq : q ∈ V
    · obtain ⟨N, h1, h2, δ, h3, h4⟩ := exists_sheet_at G hV hq
      exact ⟨N, h1, h2, δ, h3, fun _ => h4⟩
    · exact ⟨univ, isOpen_univ, mem_univ _, 1, one_pos, fun h => absurd h hq⟩
  choose N hN hqN δ hδ hσ using h
  obtain ⟨T, hTK, hT⟩ := hK.elim_nhds_subcover N fun q _ => (hN q).mem_nhds (hqN q)
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · subst hTe
    refine ⟨1, one_pos, fun q hq => ?_⟩
    have := hT hq
    simp at this
  · refine ⟨T.inf' hTne δ, (Finset.lt_inf'_iff _).2 fun q _ => hδ q, fun q hq => ?_⟩
    obtain ⟨q₁, hq₁, hqq⟩ := mem_iUnion₂.1 (hT hq)
    obtain ⟨σ, h1, h2⟩ := hσ q₁ (hKV (hTK _ hq₁))
    have hb : ball (dH G q) (T.inf' hTne δ) ⊆ ball (dH G q) (δ q₁) :=
      ball_subset_ball (Finset.inf'_le _ hq₁)
    exact ⟨σ, (h1 q hqq).1.mono hb, (h1 q hqq).2.1.mono_left hb,
      fun u hu => (h1 q hqq).2.2 u (hb hu), h2 q hqq⟩

/-- **two marked points in the same source patch**: closer than `r` in the period coordinates, in
one sheet with margin `ρ` (tex 3764–3767, "the enlarged source chart") -/
def SameSheet (ρ r : ℝ) (q q' : G.Mt) : Prop :=
  dist (dH G q) (dH G q') < r ∧ ∃ σ : HH G.V → G.Mt, ContinuousOn σ (ball (dH G q) ρ) ∧
    (∀ u ∈ ball (dH G q) ρ, dH G (σ u) = u) ∧ σ (dH G q) = q ∧ σ (dH G q') = q'

/-- **the source patches exist**: over a compact set there is a margin `ρ` such that, for every
`r`, finitely many open sets cover it, and the points of one of them are in the same sheet -/
theorem exists_patches {K : Set G.Mt} (hK : IsCompact K) : ∃ ρ > 0, ∀ r > 0,
    ∃ (n : ℕ) (W : Fin n → Set G.Mt), (∀ i, IsOpen (W i)) ∧ K ⊆ ⋃ i, W i ∧
      ∀ i, ∀ q ∈ W i, ∀ q' ∈ W i, SameSheet G ρ r q q' := by
  classical
  have h := fun q : G.Mt => exists_sheet_at G isOpen_univ (mem_univ q)
  choose N hN hqN δ hδ σ hσ hσ' using h
  obtain ⟨T, -, hT⟩ := hK.elim_nhds_subcover N fun q _ => (hN q).mem_nhds (hqN q)
  obtain ⟨ρ, hρ, hρT⟩ : ∃ ρ > 0, ∀ q ∈ T, ρ ≤ δ q := by
    rcases T.eq_empty_or_nonempty with hTe | hTne
    · exact ⟨1, one_pos, fun q hq => by simp [hTe] at hq⟩
    · exact ⟨T.inf' hTne δ, (Finset.lt_inf'_iff _).2 fun q _ => hδ q,
        fun q hq => Finset.inf'_le _ hq⟩
  refine ⟨ρ, hρ, fun r hr => ?_⟩
  -- the small open sets
  have h2 : ∀ q : G.Mt, ∃ W : Set G.Mt, IsOpen W ∧ q ∈ W ∧ (q ∈ K → ∀ p ∈ W, ∀ p' ∈ W,
      SameSheet G ρ r p p') := fun q => by
    by_cases hq : q ∈ K
    · obtain ⟨q₁, hq₁, hqq⟩ := mem_iUnion₂.1 (hT hq)
      refine ⟨N q₁ ∩ dH G ⁻¹' ball (dH G q) (r / 2),
        (hN q₁).inter (isOpen_ball.preimage (dH_local G).continuous),
        ⟨hqq, mem_preimage.2 (mem_ball_self (half_pos hr))⟩, fun _ p hp p' hp' => ⟨?_, σ q₁, ?_,
            ?_, ?_, ?_⟩⟩
      · have h3 : dist (dH G p) (dH G q) < r / 2 := hp.2
        have h4 : dist (dH G p') (dH G q) < r / 2 := hp'.2
        linarith [dist_triangle_right (dH G p) (dH G p') (dH G q)]
      · exact (hσ q₁ p hp.1).1.mono (ball_subset_ball (hρT _ hq₁))
      · exact fun u hu => (hσ q₁ p hp.1).2.2 u (ball_subset_ball (hρT _ hq₁) hu)
      · exact hσ' q₁ p hp.1
      · exact hσ' q₁ p' hp'.1
    · exact ⟨univ, isOpen_univ, mem_univ _, fun h => absurd h hq⟩
  choose W hW hqW hWs using h2
  obtain ⟨T', hTK', hT'⟩ := hK.elim_nhds_subcover W fun q _ => (hW q).mem_nhds (hqW q)
  refine ⟨T'.card, fun i => W (T'.equivFin.symm i), fun i => hW _, fun q hq => ?_,
    fun i => hWs _ (hTK' _ (T'.equivFin.symm i).2)⟩
  obtain ⟨q₁, hq₁, hqq⟩ := mem_iUnion₂.1 (hT' hq)
  exact mem_iUnion.2 ⟨T'.equivFin ⟨q₁, hq₁⟩, by simpa using hqq⟩

/-- **uniqueness of continuation** (Convention 7.1) -/
lemma lift_unique {c c' : Icc (0 : ℝ) 1 → G.Mt} (hc : Continuous c) (hc' : Continuous c')
    (h : ∀ s, dH G (c s) = dH G (c' s)) (h0 : c ⟨0, by simp⟩ = c' ⟨0, by simp⟩) : c = c' := by
  have : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  exact (T2Space.isSeparatedMap (dH G)).eq_of_comp_eq (dH_local G).isLocallyInjective hc hc'
    (funext h) _ h0

/-- the pairing is bounded -/
lemma exists_Ω_bound (V : VModel) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ u v : Fin V.dV → ℝ, |V.Ωf u v| ≤ B * ‖u‖ * ‖v‖ := by
  let L : (Fin V.dV → ℝ) →L[ℝ] (Fin V.dV → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := Fin V.dV → ℝ) (F' := ℝ)).toLinearMap ∘ₗ V.Ωf)
  refine ⟨max 1 ‖L‖, le_max_left _ _, fun u v => ?_⟩
  have h : ‖L u v‖ ≤ ‖L‖ * ‖u‖ * ‖v‖ := L.le_opNorm₂ u v
  exact h.trans (by gcongr; exact le_max_right _ _)

/-- **the straight segment normalised to area one** (tex 2196–2197, 3763–3770): from `(x, y)` to
`(x₁ / Ω(x₁, η), η)`, with the size of the change of the first row -/
theorem exists_segment (V : VModel) {B M θ : ℝ} (hB : 1 ≤ B)
    (hΩ : ∀ u v : Fin V.dV → ℝ, |V.Ωf u v| ≤ B * ‖u‖ * ‖v‖) (hM : 1 ≤ M) (u₀ : HH V)
    (hx : ‖u₀.1.1‖ ≤ M) (hy : ‖u₀.1.2‖ ≤ M) (hθ0 : 0 ≤ θ)
    (hθ1 : (2 + 2 * M * (B * (2 * M + 1))) * θ < 1) {x₁ η : Fin V.dV → ℝ}
    (hx₁ : ‖x₁ - u₀.1.1‖ ≤ θ) (hη : ‖η - u₀.1.2‖ ≤ θ) :
    ∃ us : Icc (0 : ℝ) 1 → HH V, Continuous us ∧ us ⟨0, by simp⟩ = u₀ ∧
      (us ⟨1, by simp⟩).1 = ((V.Ωf x₁ η)⁻¹ • x₁, η) ∧ ∀ s,
        ‖(us s).1.1 - u₀.1.1‖ ≤ (2 + 2 * M * (B * (2 * M + 1))) * θ ∧
          (us s).1.2 - u₀.1.2 = (s : ℝ) • (η - u₀.1.2) := by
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
  refine ⟨fun s => ⟨((w s)⁻¹ • Xs s, Ys s), ?_⟩, ?_, ?_, ?_, fun s => ⟨hFb s, ?_⟩⟩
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

variable {G}

/-- the action of `γ a_{-l}` on the pairs of rows (tex 3719–3720) -/
noncomputable def TH (γ : G.Γ) (l : ℝ) (u : HH G.V) : HH G.V :=
  ⟨(Real.exp (-l) • G.ρ γ u.1.1, Real.exp l • G.ρ γ u.1.2), by
    show G.V.Ωf (Real.exp (-l) • G.ρ γ u.1.1) (Real.exp l • G.ρ γ u.1.2) = 1
    rw [map_smul, map_smul, LinearMap.smul_apply, G.ρ_symp, u.2, smul_eq_mul, smul_eq_mul,
      mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]⟩

lemma continuous_TH (γ : G.Γ) (l : ℝ) : Continuous (TH γ l) := by
  have hρc : Continuous fun v => G.ρ γ v := LinearMap.continuous_of_finiteDimensional _
  have h1 : Continuous fun u : HH G.V => u.1.1 := continuous_fst.comp continuous_subtypeVal
  have h2 : Continuous fun u : HH G.V => u.1.2 := continuous_snd.comp continuous_subtypeVal
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact (hρc.comp h1).const_smul (Real.exp (-l))
  · exact (hρc.comp h2).const_smul (Real.exp l)

lemma dH_TH (γ : G.Γ) (l : ℝ) (q : G.Mt) :
    dH G (γ • SL2.aSL (-l) • q) = TH γ l (dH G q) := by
  apply Subtype.ext
  show G.dev _ = (_, _)
  rw [G.dev_deck, G.dev_aSL, neg_neg, map_smul, map_smul]
  rfl

lemma TH_injective (γ : G.Γ) (l : ℝ) : Function.Injective (TH (G := G) γ l) := by
  intro u u' h
  have h1 := congrArg (fun z : HH G.V => z.1) h
  have hi : Function.Injective fun v => G.ρ γ v := by
    refine Function.LeftInverse.injective (g := fun v => G.ρ γ⁻¹ v) fun v => ?_
    show (G.ρ γ⁻¹ * G.ρ γ) v = v
    rw [← map_mul, inv_mul_cancel, map_one]; rfl
  refine Subtype.ext (Prod.ext ?_ ?_)
  · exact hi (smul_right_injective _ (Real.exp_pos (-l)).ne' (congrArg Prod.fst h1))
  · exact hi (smul_right_injective _ (Real.exp_pos l).ne' (congrArg Prod.snd h1))

/-- **the image of the segment** (tex 3763–3770): from a marked point `q = (x, y)` and a row
`(x₁, η)` near `(x, y)` whose second row has image near that of `y`, the segment lifts to a path
from `q` to a point `p` with rows `(x₁ / Ω(x₁, η), η)`, whose image under the transport ends in the
target sheet; every source sheet of `q` with margin contains `p` -/
theorem exists_pull {V : Set G.Mt} {B M Ct δ θ l : ℝ} (hB : 1 ≤ B)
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
    ∃ p : G.Mt, G.dev p = ((G.V.Ωf x₁ η)⁻¹ • x₁, η) ∧ γ • SL2.aSL (-l) • p ∈ V ∧
      ∀ (ρ : ℝ) (σ : HH G.V → G.Mt), δ ≤ ρ → ContinuousOn σ (ball (dH G q) ρ) →
        (∀ u ∈ ball (dH G q) ρ, dH G (σ u) = u) → σ (dH G q) = q → σ (dH G p) = p := by
  have hMB : 0 ≤ 2 * M * (B * (2 * M + 1)) := by positivity
  have hDθ0 : θ ≤ (2 + 2 * M * (B * (2 * M + 1))) * θ := by nlinarith
  have hDθ1 : (2 + 2 * M * (B * (2 * M + 1))) * θ ≤
      Ct * ((2 + 2 * M * (B * (2 * M + 1))) * θ) := le_mul_of_one_le_left (hθ0.trans hDθ0) hCt
  obtain ⟨us, huc, hu0, hu1, hu⟩ := exists_segment G.V hB hΩ hM (dH G q) hx hy hθ0
    (hDθ1.trans_lt hθ1) hx₁ hη
  generalize 2 + 2 * M * (B * (2 * M + 1)) = D at *
  have hub : ∀ s, dist (us s) (dH G q) ≤ D * θ := fun s => by
    rw [Subtype.dist_eq, Prod.dist_eq]
    refine max_le ?_ ?_
    · rw [dist_eq_norm]; exact (hu s).1
    · rw [dist_eq_norm, (hu s).2, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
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
        (hu s).2, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg s.2.1]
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
  refine ⟨c ⟨1, by simp⟩, ?_, ?_, fun ρ σ hρ h4 h5 h6 => ?_⟩
  · exact (congrArg Subtype.val (hcu ⟨1, by simp⟩)).trans hu1
  · rw [hback]; exact hσV (htb _)
  · have hub' : ∀ s, us s ∈ ball (dH G q) ρ := fun s =>
      mem_ball.2 (((hub s).trans hDθ1).trans_lt (hθδ.trans_le hρ))
    have h7 : (fun s => σ (us s)) = c := lift_unique G (h4.comp_continuous huc hub') hc
      (fun s => by rw [h5 _ (hub' s), hcu]) (by rw [hu0, h6, hc0])
    rw [hcu]
    exact congrFun h7 _

/-- **The two transports are equal** (tex 3763–3771): `q, q'` are marked points of a compact set in
one source sheet, `z = γ a_{-l} q`, `z' = γ' a_{-l} q'` are marked points of a compact set of
regular points, and one row `η` has images within `a` of the next rows of both.  Then `γ = γ'`.
The constants `r, a` depend on the compact sets, the margin and the transport constant only. -/
theorem deck_eq_of_close {K L : Set G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    (hLf : L ⊆ interior (fdom G)) {ρ : ℝ} (hρ : 0 < ρ) {Ct : ℝ} (hCt : 1 ≤ Ct) :
    ∃ r > 0, ∃ a > 0, r ≤ ρ ∧ ∀ (l : ℝ) (q q' : G.Mt) (γ γ' : G.Γ), q ∈ K → q' ∈ K →
      SameSheet G ρ r q q' → γ • SL2.aSL (-l) • q ∈ L → γ' • SL2.aSL (-l) • q' ∈ L →
      (∀ v, Real.exp (-l) * ‖G.ρ γ v‖ ≤ Ct * ‖v‖) →
      (∀ v, Real.exp (-l) * ‖G.ρ γ' v‖ ≤ Ct * ‖v‖) →
      (∀ v, ‖v‖ ≤ Ct * (Real.exp l * ‖G.ρ γ v‖)) →
      (∀ v, ‖v‖ ≤ Ct * (Real.exp l * ‖G.ρ γ' v‖)) →
      ∀ η, Real.exp l * ‖G.ρ γ (η - (G.dev q).2)‖ ≤ a →
        Real.exp l * ‖G.ρ γ' (η - (G.dev q').2)‖ ≤ a → γ = γ' := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  obtain ⟨δ₀, hδ₀, hsh⟩ := exists_sheet G hL isOpen_interior hLf
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hdev : ∀ q ∈ K, ‖(G.dev q).1‖ ≤ M ∧ ‖(G.dev q).2‖ ≤ M := fun q hq =>
    ⟨(norm_fst_le _).trans ((hM₀ q hq).trans (le_max_right _ _)),
      (norm_snd_le _).trans ((hM₀ q hq).trans (le_max_right _ _))⟩
  set δ := min δ₀ (ρ / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (half_pos hρ)
  set D := 2 + 2 * M * (B * (2 * M + 1)) with hD
  have hD0 : 0 < D := by positivity
  set θ := min 1 δ / (2 * (Ct * D)) with hθ
  have hCD : 0 < Ct * D := by positivity
  have hm : 0 < min 1 δ := lt_min one_pos hδ0
  have hθ0 : 0 < θ := by positivity
  have hθe : Ct * (D * θ) = min 1 δ / 2 := by rw [hθ]; field_simp
  have hθ1 : Ct * (D * θ) < 1 := by rw [hθe]; linarith [min_le_left 1 δ]
  have hθδ : Ct * (D * θ) < δ := by rw [hθe]; linarith [min_le_right 1 δ]
  have hθρ : θ ≤ ρ / 2 := by
    have h1 : θ ≤ D * θ := by
      have : 0 ≤ 2 * M * (B * (2 * M + 1)) := by positivity
      nlinarith
    have h2 : D * θ ≤ Ct * (D * θ) := le_mul_of_one_le_left (by positivity) hCt
    linarith [min_le_right δ₀ (ρ / 2)]
  refine ⟨θ, hθ0, θ / Ct, by positivity, hθρ.trans (by linarith), ?_⟩
  rintro l q q' γ γ' hq hq' ⟨hd, σ, hσ, hσd, hσq, hσq'⟩ hz hz' h1 h1' h2 h2' η hη hη'
  have ha : θ / Ct ≤ θ := div_le_self hθ0.le hCt
  have hCa : Ct * (θ / Ct) = θ := by field_simp
  have hηy : ‖η - (G.dev q).2‖ ≤ θ := (h2 _).trans (by rw [← hCa]; gcongr)
  have hηy' : ‖η - (G.dev q').2‖ ≤ θ := (h2' _).trans (by rw [← hCa]; gcongr)
  have hdx : ‖(G.dev q').1 - (G.dev q).1‖ ≤ θ := by
    rw [← dist_eq_norm, dist_comm]
    have h3 : dist (G.dev q) (G.dev q') < θ := hd
    rw [Prod.dist_eq] at h3
    exact (le_max_left _ _).trans h3.le
  have hsub : ∀ z : HH G.V, ball z δ ⊆ ball z δ₀ := fun z => ball_subset_ball (min_le_left _ _)
  obtain ⟨τ, t1, t2, t3, t4⟩ := hsh _ hz
  obtain ⟨τ', t1', t2', t3', t4'⟩ := hsh _ hz'
  obtain ⟨p, hp, hpV, hps⟩ := exists_pull hB hΩ hM1 hCt (hdev q hq).1 (hdev q hq).2 h1
    (t1.mono (hsub _)) (t2.mono_left (hsub _)) (fun u hu => t3 u (hsub _ hu)) t4 hθ0.le hθ1 hθδ
    (x₁ := (G.dev q').1) hdx hηy (hη.trans ha)
  obtain ⟨p', hp', hpV', hps'⟩ := exists_pull hB hΩ hM1 hCt (hdev q' hq').1 (hdev q' hq').2 h1'
    (t1'.mono (hsub _)) (t2'.mono_left (hsub _)) (fun u hu => t3' u (hsub _ hu)) t4' hθ0.le hθ1 hθδ
    (x₁ := (G.dev q').1) (by simpa using hθ0.le) hηy' (hη'.trans ha)
  have hb : ball (dH G q') (ρ / 2) ⊆ ball (dH G q) ρ := fun u hu => by
    have h3 : dist u (dH G q') < ρ / 2 := hu
    refine mem_ball.2 ?_
    linarith [dist_triangle_right u (dH G q) (dH G q'), dist_triangle u (dH G q') (dH G q),
      dist_comm (dH G q) (dH G q')]
  have e1 : σ (dH G p) = p := hps ρ σ ((min_le_right _ _).trans (by linarith)) hσ hσd hσq
  have e2 : σ (dH G p') = p' := hps' (ρ / 2) σ (min_le_right _ _) (hσ.mono hb)
    (fun u hu => hσd u (hb hu)) hσq'
  have e3 : dH G p = dH G p' := Subtype.ext (hp.trans hp'.symm)
  have e4 : p = p' := by rw [← e1, ← e2, e3]
  subst e4
  have f1 : G.sec (G.pr (γ • SL2.aSL (-l) • p)) = γ • SL2.aSL (-l) • p := interior_subset hpV
  have f2 : G.sec (G.pr (γ' • SL2.aSL (-l) • p)) = γ' • SL2.aSL (-l) • p := interior_subset hpV'
  rw [G.pr_deck] at f1 f2
  have f3 : (γ'⁻¹ * γ) • SL2.aSL (-l) • p = SL2.aSL (-l) • p := by
    rw [mul_smul, ← f1, f2, inv_smul_smul]
  have := G.deck_free _ _ f3
  rw [inv_mul_eq_one] at this
  exact this.symm

end Sat11Com
end RationalBilliards
