/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.ChangeOfVariables
import RationalBilliards.Sec08_Matching.PartnerContinuation

/-!
# Lemma 8.5 for the discrete and the mixed case

"It is one-to-one, by the displayed inverse. The images of the retained domains for distinct `T`
are disjoint": for two labels of a small patch (`PairBd`) the map `x ↦ x' = (x + w) / Ω(x + w, y')`
is studied; the corrected point lies on the partner's plane (`corr_mem`, tex 3129).
`exists_lemma85_corr` is the lemma (tex 3101–3150, 3224–3260).
-/

open MeasureTheory Set Filter Topology Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open Dynamics Moduli Thm18 GeomAtlas Sat11Com Sat9Box GeomIn717 StratumCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ}

section Defs

variable {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)

/-- the first row of the point `z` of the plaque `a` -/
noncomputable def rowX (a : P.𝒜) (z : Fin p → ℝ) : Fin G.V.dV → ℝ := (G.dev (P.plaqueEv (a, z))).1

/-- **Two labels of one small patch** (C; tex 2943–2957, 4785–4786): the cube of `a` lies over the
compact set `K`; points of the two plaques with one cube coordinate are at distance `< r`; with cube
coordinates that differ by at most `δ` they lie in one sheet of margin `ρ`; the plaques are
parametrized with constants `c₁, C₂` -/
structure PairBd (K : Set G.Mt) (ρ r δ c₁ C₂ : ℝ) (a a' : P.𝒜) : Prop where
  cmpl : P.cmp a ∈ G.completeC
  cmpl' : P.cmp a' ∈ G.completeC
  mem : ∀ z ∈ Icc (0 : Fin p → ℝ) 1, P.plaqueEv (a, z) ∈ K
  near : ∀ z ∈ Icc (0 : Fin p → ℝ) 1, SameSheet G ρ r (P.plaqueEv (a, z)) (P.plaqueEv (a', z))
  sheet : ∀ z ∈ Icc (0 : Fin p → ℝ) 1, ∀ z', dist z z' ≤ δ →
    ∃ r', SameSheet G ρ r' (P.plaqueEv (a, z)) (P.plaqueEv (a', z'))
  lo : ∀ z z', c₁ * dist z z' ≤ ‖rowX P a z - rowX P a z'‖
  lo' : ∀ z z', c₁ * dist z z' ≤ ‖rowX P a' z - rowX P a' z'‖
  up' : ∀ z z', ‖rowX P a' z - rowX P a' z'‖ ≤ C₂ * dist z z'

/-- **The equation of the corrected partner** (D; tex 3127–3141, 4786–4788): before division the
correction `w` is orthogonal to `y`; the point `Φ` of the partner's plaque has first row
`(x + w) / Ω(x + w, y')` -/
structure PartnerAt (a a' : P.𝒜) (x Φ : Fin p → ℝ) (w : Fin G.V.dV → ℝ) : Prop where
  perp : G.V.Ωf w (G.dev (P.plaqueEv (a, x))).2 = 0
  row : rowX P a' Φ = (G.V.Ωf (rowX P a x + w) (G.dev (P.plaqueEv (a', Φ))).2)⁻¹ •
    (rowX P a x + w)

variable {P}

lemma snd_const {a : P.𝒜} (ha : P.cmp a ∈ G.completeC) (z z' : Fin p → ℝ) :
    (G.dev (P.plaqueEv (a, z))).2 = (G.dev (P.plaqueEv (a, z'))).2 := by
  refine G.comp_fiber _ _ ?_
  rw [P.comp_plaqueEv (y := (a, z)) ha, P.comp_plaqueEv (y := (a, z')) ha]

lemma sheet_fst {ρ r : ℝ} {q q' : G.Mt} (h : SameSheet G ρ r q q') :
    ‖(G.dev q').1 - (G.dev q).1‖ ≤ r := by
  rw [← dist_eq_norm, dist_comm]
  have h1 : dist (G.dev q) (G.dev q') < r := h.1
  rw [Prod.dist_eq] at h1
  exact (le_max_left _ _).trans h1.le

lemma sheet_snd {ρ r : ℝ} {q q' : G.Mt} (h : SameSheet G ρ r q q') :
    ‖(G.dev q').2 - (G.dev q).2‖ ≤ r := by
  rw [← dist_eq_norm, dist_comm]
  have h1 : dist (G.dev q) (G.dev q') < r := h.1
  rw [Prod.dist_eq] at h1
  exact (le_max_right _ _).trans h1.le

/-- **the place of the partner** (tex 2950–2955, 3143–3146): the divisor is near `1`, the partner is
near the source in the cube coordinate -/
theorem partner_place {K : Set G.Mt} {ρ r δ c₁ C₂ B M θ : ℝ} {a a' : P.𝒜}
    (hB : 0 ≤ B) (hΩ : ∀ u v : Fin G.V.dV → ℝ, |G.V.Ωf u v| ≤ B * ‖u‖ * ‖v‖)
    (hM : ∀ q ∈ K, ‖G.dev q‖ ≤ M) (hM0 : 0 ≤ M) (hab : PairBd P K ρ r δ c₁ C₂ a a')
    (hc₁ : 0 < c₁) (hθ : θ ≤ 1 / 2) (hrθ : B * (M + 1) * r ≤ θ)
    (hsm : 2 * (1 + M) * θ + r ≤ c₁ * δ) {x Φ : Fin p → ℝ} {w : Fin G.V.dV → ℝ}
    (hx : x ∈ Icc (0 : Fin p → ℝ) 1) (hw : ‖w‖ ≤ θ) (hE : PartnerAt P a a' x Φ w) :
    |G.V.Ωf (rowX P a x + w) (G.dev (P.plaqueEv (a', Φ))).2 - 1| ≤ θ ∧ dist x Φ ≤ δ := by
  have hs := hab.near x hx
  have hr0 : 0 ≤ r := dist_nonneg.trans hs.1.le
  have hX : ‖rowX P a x‖ ≤ M := (norm_fst_le _).trans (hM _ (hab.mem x hx))
  have h1 : |G.V.Ωf (rowX P a x + w) (G.dev (P.plaqueEv (a', Φ))).2 - 1| ≤ θ := by
    have e : G.V.Ωf (rowX P a x + w) (G.dev (P.plaqueEv (a', Φ))).2 - 1 =
        G.V.Ωf (rowX P a x + w) ((G.dev (P.plaqueEv (a', Φ))).2 -
          (G.dev (P.plaqueEv (a, x))).2) := by
      rw [map_sub, map_add, LinearMap.add_apply, LinearMap.add_apply, hE.perp, add_zero]
      congr 1
      exact (G.dev_area _).symm
    rw [e]
    refine (hΩ _ _).trans (le_trans ?_ hrθ)
    have h2 : ‖(G.dev (P.plaqueEv (a', Φ))).2 - (G.dev (P.plaqueEv (a, x))).2‖ ≤ r := by
      rw [snd_const hab.cmpl' Φ x]; exact sheet_snd hs
    have h3 : ‖rowX P a x + w‖ ≤ M + 1 := (norm_add_le _ _).trans (by linarith)
    gcongr
  refine ⟨h1, ?_⟩
  have h4 := norm_scaled_sub_le h1 hθ hX hw
  rw [← hE.row] at h4
  have h5 : ‖rowX P a' x - rowX P a x‖ ≤ r := sheet_fst hs
  have h6 : ‖rowX P a' x - rowX P a' Φ‖ ≤ r + 2 * (1 + M) * θ := by
    have e : rowX P a' x - rowX P a' Φ =
      (rowX P a' x - rowX P a x) - (rowX P a' Φ - rowX P a x) := by abel
    rw [e]; exact (norm_sub_le _ _).trans (add_le_add h5 h4)
  exact le_of_mul_le_mul_left ((hab.lo' x Φ).trans (by linarith)) hc₁

/-- **Lemma 8.5 for one pair of labels** (tex 3224–3246, 4796–4801), see the head of the file.  The
numbers `r₀` (size of the patches), `θ` (size of the correction at both ends) and the constant `CT`
come after the compact sets `K`, `L`, the neighbourhood `Vt`, the margin `ρ` and the constants of
the plaques, and serve every atlas, time, pair and domain. -/
theorem exists_lemma85 {𝔐 : SurfaceModel g κ A} (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 G)
    {K L Vt : Set G.Mt} (hK : IsCompact K) (hL : IsCompact L) (hLf : L ⊆ interior (fdom G))
    (hVt : IsOpen Vt) (hLV : L ⊆ Vt) {ρ : ℝ} (hρ : 0 < ρ) {δ c₁ C₂ CN : ℝ} (hδ : 0 < δ)
    (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) (hCN : 0 ≤ CN) :
    ∃ r₀ > 0, ∃ θ > 0, ∃ CT : ℝ≥0, ∀ {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
      (P : PlaqueAtlas G Wf p) (r : ℝ) (a a' : P.𝒜), r ≤ r₀ → PairBd P K ρ r δ c₁ C₂ a a' →
      ∀ (j : ℕ) (Dom : Set (Fin p → ℝ)) (w : (Fin p → ℝ) → Fin G.V.dV → ℝ)
        (Φ : (Fin p → ℝ) → Fin p → ℝ), MeasurableSet Dom → Dom ⊆ Icc 0 1 →
      (∀ x ∈ Dom, G.pr (P.plaqueEv (a, x)) ∈ G.good) →
      (∀ x ∈ Dom, G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a, x))) ∈ L) →
      (∀ x ∈ Dom, PartnerAt P a a' x (Φ x) (w x)) →
      (∀ x ∈ Dom, ‖w x‖ ≤ θ ∧
        Real.exp j * ‖G.ρ (Sat13Rel.trMat G j (P.plaqueEv (a, x)))⁻¹ (w x)‖ ≤ θ) →
      (∀ x₁ ∈ Dom, ∀ x₂ ∈ Dom, Sat13Rel.trMat G j (P.plaqueEv (a, x₁)) =
        Sat13Rel.trMat G j (P.plaqueEv (a, x₂)) →
          ‖rowX P a x₁ - rowX P a x₂‖ ≤ CN * ‖(rowX P a x₁ + w x₁) - (rowX P a x₂ + w x₂)‖) →
      Sat12Rel.ExpandsOn Dom Φ 1 CT ∧ ∀ x ∈ Dom, dist x (Φ x) ≤ δ ∧
        Sat13Rel.trMat G j (P.plaqueEv (a', Φ x)) = Sat13Rel.trMat G j (P.plaqueEv (a, x)) ∧
        G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a', Φ x))) ∈ Vt := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  obtain ⟨θ₁, hθ₁, hθ₁', hcont⟩ := exists_trMat_eq hlb hsh hK hL hLf hVt hLV hρ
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
  have hd2 : 0 < B * (M + 1) + 1 := by positivity
  set r₀ := min (min θ (c₁ * δ / 2)) (θ / (B * (M + 1) + 1)) with hr₀
  have hr0 : 0 < r₀ := lt_min (lt_min hθ0 (by positivity)) (div_pos hθ0 hd2)
  have hrθ : r₀ ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have hrc : r₀ ≤ c₁ * δ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hrB : B * (M + 1) * r₀ ≤ θ := by
    have := (le_div_iff₀ hd2).1 (min_le_right (min θ (c₁ * δ / 2)) (θ / (B * (M + 1) + 1)))
    rw [← hr₀] at this
    nlinarith
  set C := CN * (3 / 2 * (1 + B * M * (M + 1))) * C₂ / c₁ with hC
  have hC0 : 0 ≤ C := by positivity
  refine ⟨r₀, hr0, θ, hθ0, C.toNNReal, ?_⟩
  intro Wf p P r a a' hr hab j Dom w Φ hDm hDI hgd hter hE hsm hnear
  -- the single points
  have hpt : ∀ x ∈ Dom, |G.V.Ωf (rowX P a x + w x) (G.dev (P.plaqueEv (a', Φ x))).2 - 1| ≤ θ ∧
      dist x (Φ x) ≤ δ := fun x hx => by
    refine partner_place (by linarith) hΩ hMK (by linarith) hab hc₁ hθ3 (le_trans ?_ hrB)
      (by linarith) (hDI hx) (hsm x hx).1 (hE x hx)
    gcongr
  have hall : ∀ x ∈ Dom, dist x (Φ x) ≤ δ ∧
      Sat13Rel.trMat G j (P.plaqueEv (a', Φ x)) = Sat13Rel.trMat G j (P.plaqueEv (a, x)) ∧
      G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a', Φ x))) ∈ Vt := fun x hx => by
    obtain ⟨h1, h2⟩ := hpt x hx
    obtain ⟨r', hs⟩ := hab.sheet x (hDI hx) (Φ x) h2
    have hy : ‖(G.dev (P.plaqueEv (a', Φ x))).2 - (G.dev (P.plaqueEv (a, x))).2‖ ≤ r := by
      rw [snd_const hab.cmpl' (Φ x) x]; exact sheet_snd (hab.near x (hDI hx))
    exact ⟨h2, hcont j _ _ (w x) _ r' (hab.mem x (hDI hx)) (hgd x hx) (hter x hx) hs (hE x hx).row
      (h1.trans (min_le_left _ _)) (hy.trans (hr.trans (hrθ.trans (min_le_left _ _))))
      ((hsm x hx).2.trans (min_le_left _ _))⟩
  refine ⟨?_, hall⟩
  have hmk : ∀ {x : Fin p → ℝ}, x ∈ Dom → Sat13Rel.trMat G j (P.plaqueEv (a, x)) •
      G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a, x))) =
        SL2.aSL (j : ℝ) • P.plaqueEv (a, x) := fun {x} hx => by
    rw [← trMat_inv_smul (hgd x hx), smul_inv_smul]
  let _ : Encodable G.Γ := Encodable.ofCountable _
  let Br : ℕ → Set (Fin p → ℝ) := fun k => ⋃ γ : G.Γ, ⋃ _ : Encodable.encode γ = k,
    {x | γ • G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a, x))) =
      SL2.aSL (j : ℝ) • P.plaqueEv (a, x)}
  have hT : ∀ {x : Fin p → ℝ} {k : ℕ}, x ∈ Br k →
      Encodable.encode (Sat13Rel.trMat G j (P.plaqueEv (a, x))) = k := by
    intro x k hxk
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 hxk
    obtain ⟨hk, hγ⟩ := mem_iUnion.1 hγ
    rw [← hk]
    refine congrArg _ (mk_unique' ?_)
    rw [G.pr_smul]; exact hγ
  refine ⟨fun _ k => Dom ∩ Br k, fun _ k => ?_, fun x hx => ?_, ?_, ?_⟩
  · refine hDm.inter (MeasurableSet.iUnion fun γ => MeasurableSet.iUnion fun _ => ?_)
    have h1 : Measurable fun x : Fin p → ℝ => P.plaqueEv (a, x) :=
      P.measurable_plaqueEv.comp measurable_prodMk_left
    refine measurableSet_eq_fun ((G.deck_cont γ).measurable.comp (G.sec_meas.comp
      ((continuous_const_smul (SL2.aSL (j : ℝ))).measurable.comp
        (G.pr_cont.measurable.comp h1)))) ?_
    exact (G.continuous_smul_const _).measurable.comp h1
  · exact mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨_, hx, mem_iUnion.2 ⟨_, mem_iUnion.2 ⟨rfl, hmk hx⟩⟩⟩⟩
  · intro _ k k' x hx x' hx' he
    rw [← hT hx.2, ← hT hx'.2, ← (hall x hx.1).2.1, ← (hall x' hx'.1).2.1, he]
  · intro _ k x₁ hx₁ x₂ hx₂
    have h4 : Sat13Rel.trMat G j (P.plaqueEv (a, x₁)) = Sat13Rel.trMat G j (P.plaqueEv (a, x₂)) :=
      Encodable.encode_injective ((hT hx₁.2).trans (hT hx₂.2).symm)
    have h5 := hnear x₁ hx₁.1 x₂ hx₂.1 h4
    have hy : (G.dev (P.plaqueEv (a, x₁))).2 = (G.dev (P.plaqueEv (a, x₂))).2 :=
      snd_const hab.cmpl _ _
    set y := (G.dev (P.plaqueEv (a, x₂))).2 with hyd
    have hyM : ‖y‖ ≤ M := (norm_snd_le _).trans (hMK _ (hab.mem x₂ (hDI hx₂.1)))
    have hφ : ∀ v, |G.V.Ωf.flip y v| ≤ B * M * ‖v‖ := fun v => by
      refine (hΩ v y).trans ?_
      calc B * ‖v‖ * ‖y‖ ≤ B * ‖v‖ * M := by gcongr
        _ = _ := by ring
    have hone : ∀ x ∈ Dom, (G.dev (P.plaqueEv (a, x))).2 = y →
        G.V.Ωf.flip y (rowX P a x + w x) = 1 := fun x hx hxy => by
      have h6 := (hE x hx).perp
      have h7 := G.dev_area (P.plaqueEv (a, x))
      rw [hxy] at h6 h7
      show G.V.Ωf (rowX P a x + w x) y = 1
      rw [map_add, LinearMap.add_apply, h6, add_zero]
      exact h7
    have ho := fun x (hx : x ∈ Dom) => abs_le.1 ((hpt x hx).1.trans hθ3)
    have h8 := Sat13Rel.dist_le_of_radial hφ (hone x₁ hx₁.1 hy) (hone x₂ hx₂.1 rfl)
      (ω₁ := G.V.Ωf (rowX P a x₁ + w x₁) (G.dev (P.plaqueEv (a', Φ x₁))).2)
      (ω₂ := G.V.Ωf (rowX P a x₂ + w x₂) (G.dev (P.plaqueEv (a', Φ x₂))).2)
      (by linarith [(ho x₁ hx₁.1).1]) (by linarith [(ho x₂ hx₂.1).1])
    rw [← (hE x₁ hx₁.1).row, ← (hE x₂ hx₂.1).row] at h8
    have h9 : ‖rowX P a x₂ + w x₂‖ ≤ M + 1 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_fst_le _).trans
        (hMK _ (hab.mem x₂ (hDI hx₂.1)))) ?_)
      linarith [(hsm x₂ hx₂.1).1]
    have h10 : ‖(rowX P a x₁ + w x₁) - (rowX P a x₂ + w x₂)‖ ≤
        3 / 2 * (1 + B * M * (M + 1)) * (C₂ * dist (Φ x₁) (Φ x₂)) := by
      refine h8.trans (mul_le_mul ?_ (hab.up' _ _) (norm_nonneg _) (by positivity))
      refine mul_le_mul (by linarith [(ho x₁ hx₁.1).2]) (by gcongr) (by positivity) (by norm_num)
    have h11 : c₁ * dist x₁ x₂ ≤
        CN * (3 / 2 * (1 + B * M * (M + 1))) * C₂ * dist (Φ x₁) (Φ x₂) := by
      refine (hab.lo x₁ x₂).trans (h5.trans ?_)
      calc _ ≤ CN * (3 / 2 * (1 + B * M * (M + 1)) * (C₂ * dist (Φ x₁) (Φ x₂))) := by gcongr
        _ = _ := by ring
    rw [Real.coe_toNNReal _ hC0, hC, div_mul_eq_mul_div, le_div_iff₀ hc₁, mul_comm]
    exact h11

end Defs

/-! ## The correction of the discrete and mixed cases -/

section Corr

/-- **the equation of the correction** (D; tex eq:v0): `v₀ = T⁻¹ P_Y T h₀ π_D (x + v₀)`, with
`T = ρ(γ)⁻¹` for the marking `γ` of the branch; `h = h₀ π_D` -/
def IsCorr (γ : G.Γ) (PY h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)) (x w : Fin G.V.dV → ℝ) :
    Prop :=
  w = G.ρ γ (PY (G.ρ γ⁻¹ (h (x + w))))

/-- **the image of `P_Y` is in `Y₂^⊥`** (D; tex 3085–3089), `T y` being a multiple of `Y₂`, and the
two numbers of tex 3121–3123: `‖P_Y T h₀ π_D‖ ≤ κ₀ e^{-j}` (Lemma PYT with the size of `h₀`) and
`‖T⁻¹ u‖ ≤ σ e^{j} ‖u‖` for `u ∈ Y₂^⊥` (eq:yperp at the terminal source) -/
structure CorrOp (γ : G.Γ) (j : ℕ) (y : Fin G.V.dV → ℝ)
    (PY h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)) (κ₀ σ : ℝ) : Prop where
  perp : ∀ v, G.V.Ωf (PY v) (G.ρ γ⁻¹ y) = 0
  small : ∀ v, Real.exp j * ‖PY (G.ρ γ⁻¹ (h v))‖ ≤ κ₀ * ‖v‖
  yperp : ∀ u, G.V.Ωf u (G.ρ γ⁻¹ y) = 0 → Real.exp (-(j : ℝ)) * ‖G.ρ γ u‖ ≤ σ * ‖u‖

lemma rho_cancel (γ : G.Γ) (v : Fin G.V.dV → ℝ) : G.ρ γ (G.ρ γ⁻¹ v) = v := by
  show (G.ρ γ * G.ρ γ⁻¹) v = v
  rw [← map_mul, mul_inv_cancel, map_one]; rfl

lemma rho_cancel' (γ : G.Γ) (v : Fin G.V.dV → ℝ) : G.ρ γ⁻¹ (G.ρ γ v) = v := by
  show (G.ρ γ⁻¹ * G.ρ γ) v = v
  rw [← map_mul, inv_mul_cancel, map_one]; rfl

variable {γ : G.Γ} {j : ℕ} {y : Fin G.V.dV → ℝ}
  {PY h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)} {κ₀ σ : ℝ}

/-- `‖T⁻¹ P_Y T h₀ π_D‖ ≤ σ κ₀` (tex 3122–3123) -/
lemma CorrOp.norm_le (H : CorrOp γ j y PY h κ₀ σ) (hσ : 0 ≤ σ) (v : Fin G.V.dV → ℝ) :
    ‖G.ρ γ (PY (G.ρ γ⁻¹ (h v)))‖ ≤ σ * κ₀ * ‖v‖ := by
  have e : Real.exp j * Real.exp (-(j : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc ‖G.ρ γ (PY (G.ρ γ⁻¹ (h v)))‖
      = Real.exp j * (Real.exp (-(j : ℝ)) * ‖G.ρ γ (PY (G.ρ γ⁻¹ (h v)))‖) := by
        rw [← mul_assoc, e, one_mul]
    _ ≤ Real.exp j * (σ * ‖PY (G.ρ γ⁻¹ (h v))‖) :=
        mul_le_mul_of_nonneg_left (H.yperp _ (H.perp _)) (Real.exp_pos _).le
    _ = σ * (Real.exp j * ‖PY (G.ρ γ⁻¹ (h v))‖) := by ring
    _ ≤ σ * (κ₀ * ‖v‖) := mul_le_mul_of_nonneg_left (H.small v) hσ
    _ = _ := by ring

/-- **the correction is small at both ends and orthogonal to `y`** (tex 3121–3130, 3143–3146) -/
theorem corr_facts (H : CorrOp γ j y PY h κ₀ σ) (hσ : 0 ≤ σ) (hκ : 0 ≤ κ₀) (hs : σ * κ₀ ≤ 1 / 2)
    {x w : Fin G.V.dV → ℝ} {M : ℝ} (hx : ‖x‖ ≤ M) (hw : IsCorr γ PY h x w) :
    G.V.Ωf w y = 0 ∧ ‖w‖ ≤ σ * κ₀ * (2 * M) ∧ Real.exp j * ‖G.ρ γ⁻¹ w‖ ≤ κ₀ * (2 * M) := by
  have h1 : ‖w‖ ≤ σ * κ₀ * ‖x + w‖ := by
    conv_lhs => rw [hw]
    exact H.norm_le hσ _
  have h2 : ‖x + w‖ ≤ 2 * M := by
    have h3 : ‖x + w‖ ≤ ‖x‖ + ‖w‖ := norm_add_le _ _
    have h4 : σ * κ₀ * ‖x + w‖ ≤ 1 / 2 * ‖x + w‖ := by gcongr
    linarith
  refine ⟨?_, h1.trans (by gcongr), ?_⟩
  · have h5 := H.perp (G.ρ γ⁻¹ (h (x + w)))
    rw [← G.ρ_symp γ, rho_cancel, ← show w = G.ρ γ (PY (G.ρ γ⁻¹ (h (x + w)))) from hw] at h5
    exact h5
  · have e : G.ρ γ⁻¹ w = PY (G.ρ γ⁻¹ (h (x + w))) := by
      conv_lhs => rw [hw]
      exact rho_cancel' _ _
    rw [e]
    exact (H.small _).trans (by gcongr)

/-- **"At fixed labels and matrix this is a linear map differing from inclusion by `o(1)`"** (tex
3130–3133): near-inclusion with the constant `3/2` -/
theorem near_of_corr (H : CorrOp γ j y PY h κ₀ σ) (hσ : 0 ≤ σ) (hs : σ * κ₀ ≤ 1 / 2)
    {x₁ x₂ w₁ w₂ : Fin G.V.dV → ℝ} (h₁ : IsCorr γ PY h x₁ w₁) (h₂ : IsCorr γ PY h x₂ w₂) :
    ‖x₁ - x₂‖ ≤ 3 / 2 * ‖(x₁ + w₁) - (x₂ + w₂)‖ := by
  set d := (x₁ + w₁) - (x₂ + w₂) with hd
  have e : w₁ - w₂ = G.ρ γ (PY (G.ρ γ⁻¹ (h d))) := by
    rw [hd]; simp only [map_sub]
    rw [← show w₁ = G.ρ γ (PY (G.ρ γ⁻¹ (h (x₁ + w₁)))) from h₁,
      ← show w₂ = G.ρ γ (PY (G.ρ γ⁻¹ (h (x₂ + w₂)))) from h₂]
  have h3 : ‖w₁ - w₂‖ ≤ 1 / 2 * ‖d‖ := by
    rw [e]; exact (H.norm_le hσ d).trans (by gcongr)
  have e2 : x₁ - x₂ = d - (w₁ - w₂) := by rw [hd]; abel
  rw [e2]
  exact (norm_sub_le _ _).trans (by linarith)

/-- **the corrected point lies on the partner's plane** (tex 3129: "`x + v₀ ∈ D'` because `R_T` is
the identity modulo `D`"): `D` the source plane, `N = 𝒩_a ⊕ Q`, `P_Y` a projection with kernel
`T D`, `D'` the graph of `h₀` over `D` -/
theorem corr_mem {D N D' : Submodule ℝ (Fin G.V.dV → ℝ)}
    (hker : ∀ v, PY v = 0 → G.ρ γ v ∈ D) (hproj : ∀ v, PY (PY v) = PY v)
    (hhN : ∀ v ∈ N, h v = 0) (hgr : ∀ v ∈ D, v + h v ∈ D') (hhm : ∀ v, h v ∈ N)
    {x w : Fin G.V.dV → ℝ} (hx : x ∈ D) (hw : IsCorr γ PY h x w) : x + w ∈ D' := by
  -- `w - h(x+w) ∈ D`
  have h1 : w - h (x + w) ∈ D := by
    have h2 := hker (PY (G.ρ γ⁻¹ (h (x + w))) - G.ρ γ⁻¹ (h (x + w)))
      (by rw [map_sub, hproj, sub_self])
    rw [map_sub, rho_cancel, ← show w = G.ρ γ (PY (G.ρ γ⁻¹ (h (x + w)))) from hw] at h2
    exact h2
  set u := x + (w - h (x + w)) with hu
  have hu' : u ∈ D := D.add_mem hx h1
  have e : x + w = u + h (x + w) := by rw [hu]; abel
  have e2 : h (x + w) = h u := by
    conv_lhs => rw [e, map_add, hhN _ (hhm _), add_zero]
  rw [e, e2]
  exact hgr u hu'

end Corr

/-- **Lemma 8.5 for the discrete and the mixed cases** (tex 3101–3150, 3224–3246, 4248–4262): the
corrected partner is `x' = (x + v₀) / Ω(x + v₀, y')`, `v₀ = T⁻¹ P_Y T h₀ π_D (x + v₀)`; the operator
`h = h₀ π_D` belongs to the pair of labels, `P_Y` to the pair and the matrix `T = ρ(γ)⁻¹`.  Only the
two numbers `κ₀, σ` of tex 3121–3123 are asked of the stage. -/
theorem exists_lemma85_corr {𝔐 : SurfaceModel g κ A} (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 G)
    {K L Vt : Set G.Mt} (hK : IsCompact K) (hL : IsCompact L) (hLf : L ⊆ interior (fdom G))
    (hVt : IsOpen Vt) (hLV : L ⊆ Vt) {ρ : ℝ} (hρ : 0 < ρ) {δ c₁ C₂ : ℝ} (hδ : 0 < δ)
    (hc₁ : 0 < c₁) (hC₂ : 0 ≤ C₂) :
    ∃ r₀ > 0, ∃ θ > 0, ∃ CT : ℝ≥0, ∀ {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
      (P : PlaqueAtlas G Wf p) (r : ℝ) (a a' : P.𝒜), r ≤ r₀ → PairBd P K ρ r δ c₁ C₂ a a' →
      ∀ (j : ℕ) (Dom : Set (Fin p → ℝ)) (Φ : (Fin p → ℝ) → Fin p → ℝ)
        (PY : G.Γ → (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ))
        (h : (Fin G.V.dV → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ)) (κ₀ σ : ℝ), 0 ≤ κ₀ → 0 ≤ σ → κ₀ ≤ θ →
      σ * κ₀ ≤ θ → MeasurableSet Dom → Dom ⊆ Icc 0 1 →
      (∀ x ∈ Dom, G.pr (P.plaqueEv (a, x)) ∈ G.good) →
      (∀ x ∈ Dom, G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a, x))) ∈ L) →
      (∀ x ∈ Dom, CorrOp (Sat13Rel.trMat G j (P.plaqueEv (a, x))) j (G.dev (P.plaqueEv (a, x))).2
        (PY (Sat13Rel.trMat G j (P.plaqueEv (a, x)))) h κ₀ σ) →
      (∀ x ∈ Dom, ∃ w, IsCorr (Sat13Rel.trMat G j (P.plaqueEv (a, x)))
        (PY (Sat13Rel.trMat G j (P.plaqueEv (a, x)))) h (rowX P a x) w ∧
          rowX P a' (Φ x) = (G.V.Ωf (rowX P a x + w) (G.dev (P.plaqueEv (a', Φ x))).2)⁻¹ •
            (rowX P a x + w)) →
      Sat12Rel.ExpandsOn Dom Φ 1 CT ∧ ∀ x ∈ Dom, dist x (Φ x) ≤ δ ∧
        Sat13Rel.trMat G j (P.plaqueEv (a', Φ x)) = Sat13Rel.trMat G j (P.plaqueEv (a, x)) ∧
        G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a', Φ x))) ∈ Vt := by
  classical
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  obtain ⟨r₀, hr₀, θ, hθ, CT, H⟩ := exists_lemma85 hlb hsh hK hL hLf hVt hLV hρ hδ hc₁ hC₂
    (CN := 3 / 2) (by norm_num)
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hd : 0 < 2 * M := by linarith
  refine ⟨r₀, hr₀, min (1 / 2) (θ / (2 * M)), lt_min (by norm_num) (div_pos hθ hd), CT, ?_⟩
  intro Wf p P r a a' hr hab j Dom Φ PY h κ₀ σ hκ hσ hκθ hσκ hDm hDI hgd hter hop hw
  choose! w hw1 hw2 using hw
  have hX : ∀ x ∈ Dom, ‖rowX P a x‖ ≤ M := fun x hx => (norm_fst_le _).trans
    ((hM₀ _ (hab.mem x (hDI hx))).trans (le_max_right _ _))
  have hs : σ * κ₀ ≤ 1 / 2 := hσκ.trans (min_le_left _ _)
  have h1 : κ₀ * (2 * M) ≤ θ := (le_div_iff₀ hd).1 (hκθ.trans (min_le_right _ _))
  have h2 : σ * κ₀ * (2 * M) ≤ θ := (le_div_iff₀ hd).1 (hσκ.trans (min_le_right _ _))
  have hf := fun x (hx : x ∈ Dom) => corr_facts (hop x hx) hσ hκ hs (hX x hx) (hw1 x hx)
  refine H P r a a' hr hab j Dom w Φ hDm hDI hgd hter (fun x hx => ⟨(hf x hx).1, hw2 x hx⟩)
    (fun x hx => ⟨(hf x hx).2.1.trans h2, (hf x hx).2.2.trans h1⟩) fun x₁ hx₁ x₂ hx₂ he => ?_
  have h3 := hw1 x₂ hx₂
  rw [← he] at h3
  exact near_of_corr (hop x₁ hx₁) hσ hs (hw1 x₁ hx₁) h3

end Sat15Com
end RationalBilliards
