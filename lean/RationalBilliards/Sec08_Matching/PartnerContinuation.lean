/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.TransportContinuation
import RationalBilliards.Sec05_Flags.TransportBetweenCompacts
import RationalBilliards.Sec11_Relative.PartnerBranches

/-!
# The continuation fact at the corrected partner

Paper, tex 3135–3150, 3235–3243, 4799–4802, Convention 7.1 (tex 2189–2200): "Interpolate in the
two conical charts.  Along the segment the area is positive and the developed image remains in the
terminal chart, so the matrix at the actual partner is `T`"; "The computed terminal points belong to
a common enlarged chart, by interpolation".

* `exists_term_cont`: two earlier points of one sheet whose *computed* terminal rows, in the marking
  of the first, are close: the terminal point of the second lies in a prescribed neighbourhood `Vt`
  of the compact set of the first.  Proof: the segment between the rows at the terminal end is
  lifted from the terminal point of `p`; its image at the earlier end stays in the sheet of `p, p'`,
  so it ends at `p'`.
* `mk_unique'`: uniqueness of the marking at any point;
* `exists_trMat_eq`: **the matrix at the corrected partner is the matrix of the source**, from the
  equation of the partner before division, `x' = ω⁻¹ (x + w)`, and one number, `e^j ‖T w‖`; the
  estimate `d T y' = d T y + O(|y' - y|)` (tex 3143: "by the forward subunit bound") is proved.
-/

open MeasureTheory Set Filter Topology Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open Dynamics Moduli Thm18 GeomAtlas Sat11Com Sat9Box GeomIn717

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable {G : Cover (g := g) (κ := κ) μ}

/-- the marking of a point of the cover is unique, at any point -/
lemma mk_unique' {p : G.Mt} {γ : G.Γ} (h : γ • G.sec (G.pr p) = p) : Sat10Rel.mk G p = γ := by
  have hex : ∃ γ : G.Γ, γ • G.sec (G.pr p) = p := ⟨γ, h⟩
  have h1 : Sat10Rel.mk G p • G.sec (G.pr p) = p := by
    simp only [Sat10Rel.mk, hex, ↓reduceDIte]
    exact hex.choose_spec
  have h2 : (γ⁻¹ * Sat10Rel.mk G p) • G.sec (G.pr p) = G.sec (G.pr p) := by
    rw [mul_smul, h1, inv_smul_eq_iff, h]
  have := G.deck_free _ _ h2
  rw [inv_mul_eq_one] at this
  exact this.symm

/-- **The interpolation at the terminal end** (tex 3135–3150), see the head of the file -/
theorem exists_term_cont {L Vt : Set G.Mt} (hL : IsCompact L) (hVt : IsOpen Vt) (hLV : L ⊆ Vt)
    {ρ : ℝ} (hρ : 0 < ρ) {Ct : ℝ} (hCt : 1 ≤ Ct) :
    ∃ θ > 0, ∀ (t r : ℝ) (p p' : G.Mt) (γ : G.Γ), γ • SL2.aSL t • p ∈ L →
      (∀ v, Real.exp (-t) * ‖G.ρ γ⁻¹ v‖ ≤ Ct * ‖v‖) → SameSheet G ρ r p p' →
      ‖(G.dev (γ • SL2.aSL t • p')).1 - (G.dev (γ • SL2.aSL t • p)).1‖ ≤ θ →
      ‖(G.dev (γ • SL2.aSL t • p')).2 - (G.dev (γ • SL2.aSL t • p)).2‖ ≤ θ →
      ‖(G.dev p').2 - (G.dev p).2‖ ≤ θ → γ • SL2.aSL t • p' ∈ Vt := by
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
  obtain ⟨c, hc, hcV, hcs⟩ := exists_pull (V := σ '' ball (dH G p) δ) hB hΩ hM1 hCt hdz.1 hdz.2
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
  rw [← h5]
  refine t2 (mem_ball.2 (lt_of_le_of_lt ?_ (hθδ'.trans_le (min_le_left _ _))))
  rw [Subtype.dist_eq, Prod.dist_eq]
  exact max_le (by rw [dist_eq_norm]; exact hx) (by rw [dist_eq_norm]; exact hy)

/-- the numbers of the terminal displacement: `X' = ω⁻¹ (X + W)` -/
lemma norm_scaled_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X W : E} {ω θ M : ℝ}
    (hω : |ω - 1| ≤ θ) (hθ : θ ≤ 1 / 2) (hX : ‖X‖ ≤ M) (hW : ‖W‖ ≤ θ) :
    ‖ω⁻¹ • (X + W) - X‖ ≤ 2 * (1 + M) * θ := by
  have h1 := abs_le.1 hω
  have hω0 : 1 / 2 ≤ ω := by linarith
  have hp : 0 < ω := by linarith
  have hi : ω⁻¹ ≤ 2 := by rw [inv_le_comm₀ hp two_pos]; linarith
  have e : ω⁻¹ • (X + W) - X = ω⁻¹ • (W - (ω - 1) • X) := by
    rw [smul_sub, smul_smul, mul_sub, inv_mul_cancel₀ hp.ne', mul_one, sub_smul, one_smul, smul_add]
    abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
  have h2 : ‖W - (ω - 1) • X‖ ≤ θ + θ * M := (norm_sub_le _ _).trans (add_le_add hW (by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hω hX (norm_nonneg _) ((abs_nonneg _).trans hω)))
  calc _ ≤ 2 * (θ + θ * M) := mul_le_mul hi h2 (norm_nonneg _) two_pos.le
    _ = _ := by ring

/-- the terminal point of `p` in the marking of its branch is the section point -/
lemma trMat_inv_smul {j : ℕ} {p : G.Mt} (hp : G.pr p ∈ G.good) :
    (Sat13Rel.trMat G j p)⁻¹ • SL2.aSL (j : ℝ) • p = G.sec (SL2.aSL (j : ℝ) • G.pr p) := by
  have h := Sat10Rel.mk_spec (p := SL2.aSL (j : ℝ) • p)
    (by rw [G.pr_smul]; exact (G.smul_mem_good_iff _ _).2 hp)
  rw [G.pr_smul] at h
  rw [inv_smul_eq_iff]
  exact h.symm

/-- **The matrix at the corrected partner is `T`** (tex 3135–3150, 3235–3243, 4799–4802), and its
terminal point lies in the prescribed neighbourhood `Vt` of the compact set of terminal points.
`K`: marked lifts of the retained earlier points; `L`: of the retained terminal points, regular
points of the section; the number `θ` depends on these compact sets, `Vt` and the margin `ρ` of the
sheets only, not on the time `j`, the labels or the matrix. -/
theorem exists_trMat_eq {𝔐 : SurfaceModel g κ A} (hlb : SysLB 𝔐 μ) (hsh : ShearBound 𝔐 G)
    {K L Vt : Set G.Mt} (hK : IsCompact K) (hL : IsCompact L) (hLf : L ⊆ interior (fdom G))
    (hVt : IsOpen Vt) (hLV : L ⊆ Vt) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ θ > 0, θ ≤ 1 / 2 ∧ ∀ (j : ℕ) (p p' : G.Mt) (w : Fin G.V.dV → ℝ) (ω r : ℝ), p ∈ K →
      G.pr p ∈ G.good → G.sec (SL2.aSL (j : ℝ) • G.pr p) ∈ L → SameSheet G ρ r p p' →
      (G.dev p').1 = ω⁻¹ • ((G.dev p).1 + w) → |ω - 1| ≤ θ → ‖(G.dev p').2 - (G.dev p).2‖ ≤ θ →
      Real.exp j * ‖G.ρ (Sat13Rel.trMat G j p)⁻¹ w‖ ≤ θ →
      Sat13Rel.trMat G j p' = Sat13Rel.trMat G j p ∧
        G.sec (SL2.aSL (j : ℝ) • G.pr p') ∈ Vt := by
  obtain ⟨C, hC, hT⟩ := exists_transport hlb G hsh (hK.union hL)
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn G.dev_cont.continuousOn
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  obtain ⟨θ₁, hθ₁, h⟩ := exists_term_cont hL (hVt.inter isOpen_interior)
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
    interior_subset hmem.2
  have hpr : G.pr (γ • SL2.aSL (j : ℝ) • p') = SL2.aSL (j : ℝ) • G.pr p' := by
    rw [G.pr_deck, G.pr_smul]
  rw [hpr] at hf
  refine ⟨mk_unique' ?_, by rw [hf]; exact hmem.1⟩
  rw [G.pr_smul, hf, hγ, smul_inv_smul]

end Sat15Com
end RationalBilliards
