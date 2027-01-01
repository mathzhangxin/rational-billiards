/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LiftedSegment
import RationalBilliards.Sec08_Matching.SectionMapExpands

/-!
# Lemma 8.5 with the lifted segment of the terminal ends

Paper, tex 3143–3150: "Thus the terminal points stay in one lifted chart … the segment from the
source to the partner lifts", used at tex 3404–3413 to pass to the limit of the terminal pairs.

* `LiftAll`: at the pairs of `Sat15Com.Lem85`, the two marked terminal lifts are joined by the
  lifted segment (`LiftSeg`);
* `RowSm`: the second rows of a patch are close enough for `κ = Ω(x, y') ∈ [1/2, 3/2]`;
* `exists_lem85S`: one choice of the numbers `r₀, θ, C_T` serves `Lem85`, `LiftAll`, `RowSm`.
-/

open MeasureTheory Set Filter Topology Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat17Com

open Dynamics Moduli Thm18 GeomAtlas Sat11Com Sat9Box GeomIn717 StratumCharts StageChartsV2
open Sat14Disc Sat15Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **the two terminal lifts of a pair are the ends of one lifted segment** (proved by
`exists_lem85S`; tex 3143–3150): hypotheses of `Sat15Com.Lem85`, further conclusion -/
def LiftAll (G : Cover (g := g) (κ := κ) μ) (K L : Set G.Mt) (ρ δ c₁ C₂ r₀ θ : ℝ) : Prop :=
  ∀ {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p) (r : ℝ)
    (a a' : P.𝒜), r ≤ r₀ → PairBd P K ρ r δ c₁ C₂ a a' →
    ∀ (j : ℕ) (Dom : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → Fin p → ℝ) (κ₀ σ : ℝ), 0 ≤ κ₀ → 0 ≤ σ →
      κ₀ ≤ θ → σ * κ₀ ≤ θ → Dom ⊆ Icc 0 1 →
      (∀ x ∈ Dom, G.pr (P.plaqueEv (a, x)) ∈ G.good) →
      (∀ x ∈ Dom, G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a, x))) ∈ L) →
      Partner P j a a' Dom Φ κ₀ σ →
      ∀ x ∈ Dom, LiftSeg (G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a, x))))
        (G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a', Φ x))))

/-- **the numbers of `LiftAll` exist**; order of the constants as in `Sat15Com.exists_lem85` -/
theorem exists_liftAll {G : Cover (g := g) (κ := κ) μ} (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 G)
    {K L : Set G.Mt} (hK : IsCompact K) (hL : IsCompact L) (hLf : L ⊆ interior (fdom G))
    {ρ : ℝ} (hρ : 0 < ρ) {δ c₁ C₂ : ℝ} (hδ : 0 < δ) (hc₁ : 0 < c₁) :
    ∃ r₀ > 0, ∃ θ > 0, LiftAll G K L ρ δ c₁ C₂ r₀ θ := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  obtain ⟨θ₁, hθ₁, hθ₁', hcont⟩ := exists_trMat_eqF hlb hsh hK hL hLf isOpen_univ (subset_univ L) hρ
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hMK : ∀ q ∈ K, ‖G.dev q‖ ≤ M := fun q hq => (hM₀ q hq).trans (le_max_right _ _)
  set θ := min θ₁ (c₁ * δ / (2 * (2 * (1 + M)))) with hθ
  have hd : 0 < 2 * (2 * (1 + M)) := by positivity
  have hθ0 : 0 < θ := lt_min hθ₁ (div_pos (mul_pos hc₁ hδ) hd)
  have hθ2 : 2 * (1 + M) * θ ≤ c₁ * δ / 2 := by
    have := (le_div_iff₀ hd).1 (min_le_right θ₁ (c₁ * δ / (2 * (2 * (1 + M)))))
    rw [← hθ] at this
    linarith
  have hθ3 : θ ≤ 1 / 2 := (min_le_left _ _).trans hθ₁'
  have hB0 : 0 ≤ B := by linarith
  have hd2 : 0 < B * (M + 1) + 1 := by positivity
  set r₀ := min (min θ (c₁ * δ / 2)) (θ / (B * (M + 1) + 1)) with hr₀
  have hr0 : 0 < r₀ := lt_min (lt_min hθ0 (by positivity)) (div_pos hθ0 hd2)
  have hrθ : r₀ ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have hrc : r₀ ≤ c₁ * δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrB : B * (M + 1) * r₀ ≤ θ := by
    have := (le_div_iff₀ hd2).1 (min_le_right (min θ (c₁ * δ / 2)) (θ / (B * (M + 1) + 1)))
    rw [← hr₀] at this
    nlinarith
  have hdM : 0 < 2 * M := by linarith
  refine ⟨r₀, hr0, min (1 / 2) (θ / (2 * M)), lt_min (by norm_num) (div_pos hθ0 hdM), ?_⟩
  intro Wf p P r a a' hr hab j Dom Φ κ₀ σ hκ hσ hκθ hσκ hDI hgd hter ⟨N, Q, PY, h, hP⟩ x hx
  obtain ⟨hC, hBd, w, hw1, hw2⟩ := hP x hx
  have hX : ‖rowX P a x‖ ≤ M := (norm_fst_le _).trans (hMK _ (hab.mem x (hDI hx)))
  have hs : σ * κ₀ ≤ 1 / 2 := hσκ.trans (min_le_left _ _)
  have h1 : κ₀ * (2 * M) ≤ θ := (le_div_iff₀ hdM).1 (hκθ.trans (min_le_right _ _))
  have h2 : σ * κ₀ * (2 * M) ≤ θ := (le_div_iff₀ hdM).1 (hσκ.trans (min_le_right _ _))
  have hf := corr_facts (hC.toOp hBd hab.cmpl x) hσ hκ hs hX hw1
  have hE : PartnerAt P a a' x (Φ x) w := ⟨hf.1, hw2⟩
  obtain ⟨h3, h4⟩ := partner_place hB0 hΩ hMK (by linarith) hab hc₁ hθ3
    (le_trans (mul_le_mul_of_nonneg_left hr (by positivity)) hrB) (by linarith) (hDI hx)
    (hf.2.1.trans h2) hE
  obtain ⟨r', hsh'⟩ := hab.sheet x (hDI hx) (Φ x) h4
  have hy : ‖(G.dev (P.plaqueEv (a', Φ x))).2 - (G.dev (P.plaqueEv (a, x))).2‖ ≤ r := by
    rw [snd_const hab.cmpl' (Φ x) x]; exact sheet_snd (hab.near x (hDI hx))
  exact (hcont j _ _ w _ r' (hab.mem x (hDI hx)) (hgd x hx) (hter x hx) hsh' hw2
    (h3.trans (min_le_left _ _)) (hy.trans (hr.trans (hrθ.trans (min_le_left _ _))))
    ((hf.2.2.trans h1).trans (min_le_left _ _))).2.2

/-- the numbers may be made smaller -/
lemma lem85_mono {G : Cover (g := g) (κ := κ) μ} {K L Vt : Set G.Mt} {ρ δ c₁ C₂ r₀ θ r₀' θ' : ℝ}
    {CT : ℝ≥0} (hr : r₀' ≤ r₀) (hθ : θ' ≤ θ) (H : Lem85 G K L Vt ρ δ c₁ C₂ r₀ θ CT) :
    Lem85 G K L Vt ρ δ c₁ C₂ r₀' θ' CT := by
  intro Wf p P r a a' h1 h2 j Dom Φ κ₀ σ h3 h4 h5 h6
  exact H P r a a' (h1.trans hr) h2 j Dom Φ κ₀ σ h3 h4 (h5.trans hθ) (h6.trans hθ)

lemma liftAll_mono {G : Cover (g := g) (κ := κ) μ} {K L : Set G.Mt} {ρ δ c₁ C₂ r₀ θ r₀' θ' : ℝ}
    (hr : r₀' ≤ r₀) (hθ : θ' ≤ θ) (H : LiftAll G K L ρ δ c₁ C₂ r₀ θ) :
    LiftAll G K L ρ δ c₁ C₂ r₀' θ' := by
  intro Wf p P r a a' h1 h2 j Dom Φ κ₀ σ h3 h4 h5 h6
  exact H P r a a' (h1.trans hr) h2 j Dom Φ κ₀ σ h3 h4 (h5.trans hθ) (h6.trans hθ)

/-- **the second rows of one patch are close** (C; tex 2841–2842: "The second rows need only lie in
a common small chart"; tex 3814–3816: the pairing of a first row with the second row of a partner is
bounded away from zero): with rows `y'` within `r` of the second row of a point `p` of `K`,
`Ω(x + w, y')` is within `1/2` of one for all small `w ⟂ y` -/
def RowSm (G : Cover (g := g) (κ := κ) μ) (K : Set G.Mt) (r : ℝ) : Prop :=
  r ≤ 1 ∧ ∀ p ∈ K, ∀ y' : Fin G.V.dV → ℝ, ‖y' - (G.dev p).2‖ ≤ r → ∀ w,
    G.V.Ωf w (G.dev p).2 = 0 → ‖w‖ ≤ 1 → |G.V.Ωf ((G.dev p).1 + w) y' - 1| ≤ 1 / 2

theorem exists_rowSm (G : Cover (g := g) (κ := κ) μ) {K : Set G.Mt} (hK : IsCompact K) :
    ∃ r > 0, RowSm G K r := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  have hB0 : 0 < B := by linarith
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  refine ⟨1 / (2 * (B * (M + 1))), by positivity, ?_, fun p hp y' hy w hw hw1 => ?_⟩
  · rw [div_le_one (by positivity)]; nlinarith
  have h1 : G.V.Ωf ((G.dev p).1 + w) y' - 1 =
      G.V.Ωf ((G.dev p).1 + w) (y' - (G.dev p).2) := by
    rw [map_sub, map_add, LinearMap.add_apply, LinearMap.add_apply, hw, add_zero]
    congr 1
    exact (G.dev_area _).symm
  have h2 : ‖(G.dev p).1 + w‖ ≤ M + 1 := (norm_add_le _ _).trans (add_le_add
    ((norm_fst_le _).trans ((hM₀ p hp).trans (le_max_right _ _))) hw1)
  rw [h1]
  calc _ ≤ B * ‖(G.dev p).1 + w‖ * ‖y' - (G.dev p).2‖ := hΩ _ _
    _ ≤ B * (M + 1) * (1 / (2 * (B * (M + 1)))) := by gcongr
    _ = 1 / 2 := by field_simp

/-- **Lemma 8.5 with the lifted segment** (tex 3143–3150, 3224–3246): the numbers of
`Sat15Com.exists_lem85` can be chosen so that also `LiftAll` and `RowSm` hold -/
theorem exists_lem85S {G : Cover (g := g) (κ := κ) μ} (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 G)
    {K L Vt : Set G.Mt} (hK : IsCompact K) (hL : IsCompact L) (hLf : L ⊆ interior (fdom G))
    (hVt : IsOpen Vt) (hLV : L ⊆ Vt) {ρ : ℝ} (hρ : 0 < ρ) {δ c₁ C₂ : ℝ} (hδ : 0 < δ)
    (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) :
    ∃ r₀ > 0, ∃ θ > 0, ∃ CT : ℝ≥0, Lem85 G K L Vt ρ δ c₁ C₂ r₀ θ CT ∧
      LiftAll G K L ρ δ c₁ C₂ r₀ θ ∧ RowSm G K r₀ := by
  obtain ⟨r₁, hr₁, θ₁, hθ₁, CT, H₁⟩ := exists_lem85 hlb hsh hK hL hLf hVt hLV hρ hδ hc₁ hC₂
  obtain ⟨r₂, hr₂, θ₂, hθ₂, H₂⟩ := exists_liftAll (C₂ := C₂) hlb hsh hK hL hLf hρ hδ hc₁
  obtain ⟨r₃, hr₃, H₃⟩ := exists_rowSm G hK
  exact ⟨min (min r₁ r₂) r₃, lt_min (lt_min hr₁ hr₂) hr₃, min θ₁ θ₂, lt_min hθ₁ hθ₂, CT,
    lem85_mono ((min_le_left _ _).trans (min_le_left _ _)) (min_le_left _ _) H₁,
    liftAll_mono ((min_le_left _ _).trans (min_le_right _ _)) (min_le_right _ _) H₂,
    (min_le_right _ _).trans H₃.1, fun p hp y' hy => H₃.2 p hp y' (hy.trans (min_le_right _ _))⟩

end Sat17Com
end RationalBilliards
