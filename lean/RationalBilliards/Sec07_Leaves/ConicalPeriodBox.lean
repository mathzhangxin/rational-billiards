/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.TransportContinuation
import RationalBilliards.Sec11_Relative.PartnerIsMatched

/-!
# The conical period box of a small patch

Paper, tex 2187–2188 ("Local charts below are restrictions of conical period charts"),
2943–2957, 4783–4787.

`Sat11Rel.PatchBox`: the source and the plaque of its partner lie in one conical period box. Here
it is proved for two points of one sheet with a margin (`Sat11Com.SameSheet`), over a compact set,
for patches of small size: the box `(u, v) ↦ (u / Ω(u, v), v)` is the sheet read in cone
coordinates.

* `exists_patchBox_num`: the radius of the boxes and the size of the patches after the compact set
  and the margin.
-/

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Rel

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3 StageTestsV4 Sat10Rel Sat11Rel
  Sat11Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable (G : Cover (g := g) (κ := κ) μ)

open Classical in
/-- `(u, v) ↦ (u / Ω(u, v), v)`, a pair of rows of area one -/
noncomputable def coneH (p : G.Mt) (w : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)) : HH G.V :=
  if h : G.V.Ωf w.1 w.2 ≠ 0 then ⟨((G.V.Ωf w.1 w.2)⁻¹ • w.1, w.2), by
    show G.V.Ωf ((G.V.Ωf w.1 w.2)⁻¹ • w.1) w.2 = 1
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ h]⟩ else dH G p

variable {G}

lemma coneH_val {p : G.Mt} {w : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)} (h : G.V.Ωf w.1 w.2 ≠ 0) :
    (coneH G p w).1 = ((G.V.Ωf w.1 w.2)⁻¹ • w.1, w.2) := by
  rw [coneH, dite_eq_left_of_eq_true (eq_true h)]

lemma coneH_dev (p q : G.Mt) : coneH G p (G.dev q) = dH G q := by
  have h1 : G.V.Ωf (G.dev q).1 (G.dev q).2 = 1 := G.dev_area q
  refine Subtype.ext ?_
  rw [coneH_val (by rw [h1]; exact one_ne_zero), h1, inv_one, one_smul]
  rfl

/-- **the boxes of the patches** (tex 2187–2188, 2943–2957): after a compact set and a margin of the
sheets there are a radius `r₀` of the boxes and a size `r₁` of the patches such that two points of
one sheet, closer than `r₁`, lie in one conical period box of radius `r₀` -/
theorem exists_patchBox_num {K : Set G.Mt} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q : ℝ × ℝ, 0 < q.1 ∧ 0 < q.2 ∧ ∀ p ∈ K, ∀ (p' : G.Mt) (r : ℝ), r ≤ q.2 →
      SameSheet G ρ r p p' →
      (∃ σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt, ConeBox G p q.1 σ ∧
        ∀ v ∈ ball (G.dev p).1 q.1, G.comp (σ (v, (G.dev p').2)) = G.comp p') ∧
      |G.V.Ωf (G.dev p).1 (G.dev p').2 - 1| * ‖(G.dev p).2‖ < q.1 ∧
      (G.dev p').2 ∈ ball (G.dev p).2 q.1 := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMK : ∀ q ∈ K, ‖G.dev q‖ ≤ M := fun q hq => (hM₀ q hq).trans (le_max_right _ _)
  set E := B * (2 * M + 1) with hE
  have hE0 : 0 ≤ E := by positivity
  set r₀ := min 1 (min (1 / (2 * E + 2)) (ρ / (2 * E * (M + 1) + 2))) with hr₀
  have hd1 : 0 < 2 * E + 2 := by positivity
  have hd2 : 0 < 2 * E * (M + 1) + 2 := by positivity
  have h0 : 0 < r₀ := lt_min one_pos (lt_min (div_pos one_pos hd1) (div_pos hρ hd2))
  have h01 : r₀ ≤ 1 := min_le_left _ _
  have h02 : r₀ * (2 * E + 2) ≤ 1 :=
    (le_div_iff₀ hd1).1 ((min_le_right _ _).trans (min_le_left _ _))
  have h03 : r₀ * (2 * E * (M + 1) + 2) ≤ ρ :=
    (le_div_iff₀ hd2).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hd3 : 0 < B * M * M + 2 := by positivity
  refine ⟨(r₀, min r₀ (r₀ / (B * M * M + 2))), h0, lt_min h0 (div_pos h0 hd3), ?_⟩
  rintro p hp p' r hr ⟨hdist, σ, hσc, hσd, hσp, hσp'⟩
  simp only at hr ⊢
  have hx : ‖(G.dev p).1‖ ≤ M := (norm_fst_le _).trans (hMK p hp)
  have hy : ‖(G.dev p).2‖ ≤ M := (norm_snd_le _).trans (hMK p hp)
  have hxy : G.V.Ωf (G.dev p).1 (G.dev p).2 = 1 := G.dev_area p
  -- the pairing on the box
  have hpair : ∀ w ∈ ball (G.dev p).1 r₀ ×ˢ ball (G.dev p).2 r₀,
      |G.V.Ωf w.1 w.2 - 1| ≤ E * r₀ ∧ ‖w.1‖ ≤ M + 1 := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only at hu hv ⊢
    rw [mem_ball, dist_eq_norm] at hu hv
    have h1 : G.V.Ωf u v - 1 = G.V.Ωf (u - (G.dev p).1) v +
        G.V.Ωf (G.dev p).1 (v - (G.dev p).2) := by
      rw [map_sub, LinearMap.sub_apply, map_sub, hxy]; ring
    have h2 : ‖v‖ ≤ M + 1 := by
      have : v = (v - (G.dev p).2) + (G.dev p).2 := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    have h3 : ‖u‖ ≤ M + 1 := by
      have : u = (u - (G.dev p).1) + (G.dev p).1 := by abel
      rw [this]; exact (norm_add_le _ _).trans (by linarith)
    refine ⟨?_, h3⟩
    rw [h1]
    calc _ ≤ |G.V.Ωf (u - (G.dev p).1) v| + |G.V.Ωf (G.dev p).1 (v - (G.dev p).2)| := abs_add_le _ _
      _ ≤ B * ‖u - (G.dev p).1‖ * ‖v‖ + B * ‖(G.dev p).1‖ * ‖v - (G.dev p).2‖ :=
          add_le_add (hΩ _ _) (hΩ _ _)
      _ ≤ B * r₀ * (M + 1) + B * M * r₀ := by gcongr
      _ = E * r₀ := by rw [hE]; ring
  have hhalf : E * r₀ ≤ 1 / 2 := by nlinarith
  have hpos : ∀ w ∈ ball (G.dev p).1 r₀ ×ˢ ball (G.dev p).2 r₀, 1 / 2 ≤ G.V.Ωf w.1 w.2 :=
    fun w hw => by have := abs_le.1 ((hpair w hw).1.trans hhalf); linarith
  have hne : ∀ w ∈ ball (G.dev p).1 r₀ ×ˢ ball (G.dev p).2 r₀, G.V.Ωf w.1 w.2 ≠ 0 :=
    fun w hw => by have := hpos w hw; linarith
  -- the box lies in the sheet
  have hin : ∀ w ∈ ball (G.dev p).1 r₀ ×ˢ ball (G.dev p).2 r₀,
      coneH G p w ∈ ball (dH G p) ρ := fun w hw => by
    obtain ⟨h1, h2⟩ := hpair w hw
    have h3 := hpos w hw
    have h4 : w.1 ∈ ball (G.dev p).1 r₀ := hw.1
    have h5 : w.2 ∈ ball (G.dev p).2 r₀ := hw.2
    rw [mem_ball]
    show dist (coneH G p w).1 (G.dev p) < ρ
    rw [coneH_val (hne w hw), Prod.dist_eq]
    have hrρ : r₀ < ρ := by
      have : 0 ≤ r₀ * (2 * E * (M + 1)) := by positivity
      nlinarith
    refine max_lt ?_ ((mem_ball.1 h5).trans hrρ)
    have h6 : ‖(G.V.Ωf w.1 w.2)⁻¹ • w.1 - w.1‖ ≤ 2 * (E * r₀) * (M + 1) := by
      have e : (G.V.Ωf w.1 w.2)⁻¹ • w.1 - w.1 =
          ((G.V.Ωf w.1 w.2)⁻¹ * (1 - G.V.Ωf w.1 w.2)) • w.1 := by
        rw [mul_sub, mul_one, inv_mul_cancel₀ (hne w hw), sub_smul, one_smul]
      rw [e, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 (by linarith)),
          abs_sub_comm]
      have h7 : (G.V.Ωf w.1 w.2)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) two_pos]; linarith
      exact mul_le_mul (mul_le_mul h7 h1 (abs_nonneg _) two_pos.le) h2 (norm_nonneg _)
        (by positivity)
    calc dist ((G.V.Ωf w.1 w.2)⁻¹ • w.1) (G.dev p).1
        ≤ dist ((G.V.Ωf w.1 w.2)⁻¹ • w.1) w.1 + dist w.1 (G.dev p).1 := dist_triangle _ _ _
      _ < 2 * (E * r₀) * (M + 1) + r₀ := by
          rw [dist_eq_norm (_ • _)]; exact add_lt_add_of_le_of_lt h6 (mem_ball.1 h4)
      _ ≤ ρ := by nlinarith
  have hcont : ContinuousOn (coneH G p) (ball (G.dev p).1 r₀ ×ˢ ball (G.dev p).2 r₀) := by
    refine (Topology.IsInducing.subtypeVal
      (t := {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) | G.V.Ωf q.1 q.2 = 1})).continuousOn_iff.2 ?_
    have h1 : Continuous fun w : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) => G.V.Ωf w.1 w.2 :=
      Sat7.continuous_Ωf G.V
    refine ContinuousOn.congr (f := fun w : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) =>
      ((G.V.Ωf w.1 w.2)⁻¹ • w.1, w.2)) ?_ fun w hw => coneH_val (hne w hw)
    exact ((h1.continuousOn.inv₀ hne).smul continuousOn_fst).prodMk continuousOn_snd
  have hbox : ConeBox G p r₀ fun w => σ (coneH G p w) :=
    { cont := hσc.comp hcont hin
      pos := fun w hw => by have := hpos w hw; linarith
      dev := fun w hw => by
        have h1 := congrArg Subtype.val (hσd _ (hin w hw))
        rw [coneH_val (hne w hw)] at h1
        exact h1
      base := by
        show σ (coneH G p (G.dev p)) = p
        rw [coneH_dev, hσp] }
  have hd' : dist (G.dev p) (G.dev p') < r := hdist
  rw [Prod.dist_eq] at hd'
  have hr1 : r ≤ r₀ := hr.trans (min_le_left _ _)
  have hx' : (G.dev p').1 ∈ ball (G.dev p).1 r₀ := by
    rw [mem_ball, dist_comm]; exact ((le_max_left _ _).trans_lt hd').trans_le hr1
  have hy' : (G.dev p').2 ∈ ball (G.dev p).2 r₀ := by
    rw [mem_ball, dist_comm]; exact ((le_max_right _ _).trans_lt hd').trans_le hr1
  refine ⟨⟨_, hbox, fun v hv => ?_⟩, ?_, hy'⟩
  · have hc : IsPreconnected ((fun v => σ (coneH G p (v, (G.dev p').2))) '' ball (G.dev p).1 r₀) :=
      (convex_ball _ _).isPreconnected.image _ (hbox.cont.comp
        (Continuous.prodMk_left _).continuousOn fun u hu => ⟨hu, hy'⟩)
    have hdv : ∀ u ∈ ball (G.dev p).1 r₀, (G.dev (σ (coneH G p (u, (G.dev p').2)))).2 =
        (G.dev p').2 := fun u hu => by
      have h := congrArg Prod.snd (hbox.dev (u, (G.dev p').2) ⟨hu, hy'⟩)
      exact h
    have hself : σ (coneH G p ((G.dev p').1, (G.dev p').2)) = p' := by
      rw [show ((G.dev p').1, (G.dev p').2) = G.dev p' from rfl, coneH_dev, hσp']
    refine G.comp_eq_of_isPreconnected hc ⟨_, hx', hself⟩ ⟨v, hv, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact hdv u hu
  · have h1 : G.V.Ωf (G.dev p).1 (G.dev p').2 - 1 =
        G.V.Ωf (G.dev p).1 ((G.dev p').2 - (G.dev p).2) := by rw [map_sub, hxy]
    have h2 : ‖(G.dev p').2 - (G.dev p).2‖ ≤ r := by
      rw [← dist_eq_norm, dist_comm]; exact (le_max_right _ _).trans hd'.le
    have hr0 : 0 ≤ r := (norm_nonneg _).trans h2
    have h3 : r * (B * M * M + 2) ≤ r₀ := (le_div_iff₀ hd3).1 (hr.trans (min_le_right _ _))
    rw [h1]
    calc _ ≤ (B * ‖(G.dev p).1‖ * ‖(G.dev p').2 - (G.dev p).2‖) * ‖(G.dev p).2‖ :=
          mul_le_mul_of_nonneg_right (hΩ _ _) (norm_nonneg _)
      _ ≤ (B * M * r) * M := by gcongr
      _ < r₀ := by
          rcases hr0.eq_or_lt with h4 | h4
          · rw [← h4]; simpa using h0
          · nlinarith

/-- the radius of the boxes and the size of the patches after the compact set and the margin -/
noncomputable def boxNum {K : Set G.Mt} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) : ℝ × ℝ :=
  (exists_patchBox_num hK hρ).choose

/-- **the source and the partner's plaque lie in one conical period box** -/
theorem patchBox_of_sheet {K : Set G.Mt} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p₁ : ℕ} (P : PlaqueAtlas G Wf p₁)
    {p : G.Mt} (hp : p ∈ K) {a' : ℕ × P.𝒜} (ha' : P.cmp a'.2 ∈ G.completeC) {x : Fin p₁ → ℝ} {r : ℝ}
    (hr : r ≤ (boxNum hK hρ).2) (h : SameSheet G ρ r p (P.plaqueEv (a'.2, x))) :
    PatchBox P (boxNum hK hρ).1 p a' := by
  have h1 := (exists_patchBox_num hK hρ).choose_spec.2.2 p hp _ r hr h
  rw [labRow_eq G P ha' x, P.comp_plaqueEv (y := (a'.2, x)) ha'] at h1
  exact h1

end Sat15Rel
end RationalBilliards
