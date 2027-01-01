/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.FlagFlow
import RationalBilliards.Sec07_Leaves.BoxesAndLifts

/-!
# The return charts of Lemma 5.7 after a diagonal move

`Sat6.diagCharts`: let `a_{-t} p'` lie on the component of `p`. At a late return of `p` to a
compact set a deck map brings `a_{-l} p` into a compact subset of the marked cover, where the flat
and the Hodge norms are comparable, and the two points lie in one chart (tex 1884–1925).
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat6

open Dynamics Moduli Thm18

section Margin

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **A uniform first-row margin on a compact subset of the marked cover** ("Their margins in the
local flat norms are uniform", tex 2224–2226). -/
theorem exists_margin_on_compact (G : Cover (g := g) (κ := κ) μ) (I7 : Sec7Inputs G)
    {L : Set G.Mt} (hL : IsCompact L) :
    ∃ (L' : Set G.Mt) (δ : ℝ), IsCompact L' ∧ 0 < δ ∧
      ∀ b ∈ G.completeC, ∀ w, G.Φ b w ∈ L → ∀ v : Fin (G.V.dV - 1) → ℝ,
        ‖(G.dev (G.Φ b (w + v))).1 - (G.dev (G.Φ b w)).1‖ ≤ δ → G.Φ b (w + v) ∈ L' := by
  choose W' W δ hW'o _ hpW' _ hWc _ hδ hmar using exists_patch G I7
  obtain ⟨t, ht⟩ := hL.elim_finite_subcover W' hW'o (fun p _ => mem_iUnion.2 ⟨p, hpW' p⟩)
  rcases t.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, 1, isCompact_empty, one_pos, fun b _ w hw => ?_⟩
    simpa using ht hw
  · refine ⟨⋃ p ∈ t, closure (W p), t.inf' hne δ, t.isCompact_biUnion fun p _ => hWc p,
      (Finset.lt_inf'_iff hne).2 fun p _ => hδ p, fun b hb w hw v hv => ?_⟩
    obtain ⟨p, hp, hwp⟩ := mem_iUnion₂.1 (ht hw)
    exact mem_iUnion₂.2 ⟨p, hp, subset_closure (hmar p b hb w hwp v
      (hv.trans (Finset.inf'_le _ hp)))⟩

end Margin

section Diag

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- the adapted coordinates are onto -/
lemma exists_acoord (G : Cover (g := g) (κ := κ) μ) (z : Fin (G.V.N + G.V.r) → ℝ) :
    ∃ v, G.acoord v = z := by
  refine ⟨G.V.adapt.symm (fun i => z (Fin.castAdd _ i), fun i => z (Fin.natAdd _ i)), ?_⟩
  rw [Cover.acoord, LinearEquiv.apply_symm_apply]
  exact Fin.append_castAdd_natAdd

/-- a comparison of the ambient harmonic norms gives one of the Hodge norms -/
lemma hodge_le_of_harmQ_le (G : Cover (g := g) (κ := κ) μ) {q q' : G.Mt} {C : ℝ}
    (h : ∀ v, G.harmQ q v ≤ C * G.harmQ q' v) (a : Fin G.V.N → ℝ) :
    a ⬝ᵥ (G.hodgeG q *ᵥ a) ≤ C * a ⬝ᵥ (G.hodgeG q' *ᵥ a) := by
  have h1 := (G.quad_le_harmQ q _).trans (h (G.V.vec a (G.hs q' *ᵥ a)))
  have h2 : G.harmQ q' (G.V.vec a (G.hs q' *ᵥ a)) = a ⬝ᵥ (G.hodgeG q' *ᵥ a) := by
    unfold Cover.harmQ VModel.quad
    rw [VModel.absP_vec]
    have h3 : (G.V.adapt (G.V.vec a (G.hs q' *ᵥ a))).2 = G.hs q' *ᵥ a := by
      simp [VModel.vec]
    rw [h3, sub_self]
    simp
  rw [h2] at h1
  unfold VModel.quad at h1
  rwa [VModel.absP_vec] at h1

/-- **The hypothesis `hDiag` of Theorem 1.10** (`FlagFlow.DiagCharts`), proved. -/
theorem diagCharts (I : StratumInputs 𝔐 μ) (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (hdeck : I.G.DeckPermutesComponents)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (hKc : ∀ n, IsCompact (Kc n))
    (hexh : ∀ K : Set (unitAreaLocus A), IsCompact K → ∃ n, K ⊆ Kc n) (Γm Γp : ℕ → ℝ) :
    FlagFlow.DiagCharts I FI Fl Kc Γm Γp := by
  intro t p p' hp hp' hcomp
  obtain ⟨n₀, hfreq⟩ := hp.2.2.1
  have hyp : I.G.YperpEventually p := hp.2.1
  have hcγ : ∀ γ : I.G.Γ, I.G.comp (γ • p) ∈ I.G.completeC := fun γ =>
    I.complete_of _ (I.G.yperpEventually_deck γ hyp) ⟨Kc n₀, hKc n₀, by
      rw [I.G.pr_deck]; exact hfreq⟩
  obtain ⟨q, hq⟩ : ∃ q, q = SL2.aSL (-t) • p' := ⟨_, rfl⟩
  rw [← hq] at hcomp
  have hp'q : p' = SL2.aSL t • q := by
    rw [hq, ← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  set u := (I.G.dev q).1 - (I.G.dev p).1 with hu
  have hy : (I.G.dev q).2 = (I.G.dev p).2 := I.G.comp_fiber _ _ hcomp
  have huy : I.G.V.Ωf u (I.G.dev p).2 = 0 := by
    have h1 := I.G.dev_area q
    rw [hy] at h1
    rw [hu, map_sub, LinearMap.sub_apply, h1, I.G.dev_area p, sub_self]
  -- compact sets of the cover
  obtain ⟨L₀, hL₀, hcov⟩ := FI.proper (Kc n₀) (hKc n₀)
  obtain ⟨L₁, δ₁, hL₁, hδ₁, hmar⟩ := exists_margin_on_compact I.G I7 hL₀
  obtain ⟨C₀, hC₀, hcmp₀⟩ := I.G.harmQ_comparable_on_compact L₀ hL₀
  set L₂ : Set I.G.Mt := (fun r => SL2.aSL t • r) '' L₁ with hL₂
  have hL₂c : IsCompact L₂ := hL₁.image (I.G.continuous_smul_const _)
  obtain ⟨C₂, hC₂, hcmp₂⟩ := I.G.harmQ_comparable_on_compact (L₀ ∪ L₂) (hL₀.union hL₂c)
  obtain ⟨n, hn⟩ := hexh (Kc n₀ ∪ I.G.pr '' L₂) ((hKc n₀).union (hL₂c.image I.G.pr_cont))
  -- the displacement at late returns is below the margin
  obtain ⟨C, δ, hδ, hev⟩ := hyp
  have hlim : Tendsto (fun l : ℕ => C₀ * ((C * Real.exp (-(δ * l))) ^ 2 * I.G.harmQ p u)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun l : ℕ => Real.exp (-(δ * (l : ℝ)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
    have h2 := (((h1.const_mul C).pow 2).mul_const (I.G.harmQ p u)).const_mul C₀
    simpa using h2
  have hsm : ∀ᶠ l : ℕ in atTop,
      C₀ * ((C * Real.exp (-(δ * l))) ^ 2 * I.G.harmQ p u) < δ₁ ^ 2 :=
    hlim.eventually (gt_mem_nhds (pow_pos hδ₁ 2))
  have hP : ∃ᶠ l : ℕ in atTop, ∃ γ : I.G.Γ, γ • SL2.aSL (-(l : ℝ)) • p ∈ L₀ ∧
      γ • SL2.aSL (-(l : ℝ)) • p' ∈ L₂ ∧ l ∈ I.retK Kc n₀ p := by
    refine (hfreq.and_eventually (hev.and hsm)).mono ?_
    rintro l ⟨hret, hyl, hsl⟩
    obtain ⟨γ, hγ⟩ := hcov (SL2.aSL (-(l : ℝ)) • p) (by rw [I.G.pr_smul]; exact hret)
    refine ⟨γ, hγ, ?_, hret⟩
    set r := γ • SL2.aSL (-(l : ℝ)) • p with hr
    set r' := γ • SL2.aSL (-(l : ℝ)) • q with hr'
    have hrc : I.G.comp r ∈ I.G.completeC := by
      rw [hr, I.G.deck_comm, I.G.comp_a]
      exact I.G.complete_τa _ _ (hcγ γ)
    have hrr' : I.G.comp r' = I.G.comp r :=
      hdeck γ _ _ (by rw [I.G.comp_a, I.G.comp_a, hcomp])
    obtain ⟨w₁, hw₁⟩ := I.G.surj_Φ _ hrc r rfl
    obtain ⟨w₂, hw₂⟩ := I.G.surj_Φ _ hrc r' hrr'
    have hdisp : (I.G.dev r').1 - (I.G.dev r).1 = I.G.ρ γ (Real.exp (-(l : ℝ)) • u) := by
      rw [hr, hr', I.G.dev_deck, I.G.dev_deck, I.G.dev_aSL, I.G.dev_aSL, hu, smul_sub, map_sub]
    have hnorm : ‖(I.G.dev r').1 - (I.G.dev r).1‖ ≤ δ₁ := by
      have h1 := (hcmp₀ r hγ (I.G.ρ γ (Real.exp (-(l : ℝ)) • u))).1
      rw [hr, I.G.harmQ_deck, I.G.harmQ_smul] at h1
      have h2 := hyl u huy
      have h3 : Real.exp (-(l : ℝ)) ^ 2 = Real.exp (-(2 * (l : ℝ))) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [h3] at h1
      have h4 : ‖I.G.ρ γ (Real.exp (-(l : ℝ)) • u)‖ ^ 2 ≤ δ₁ ^ 2 :=
        (h1.trans (mul_le_mul_of_nonneg_left h2 hC₀.le)).trans hsl.le
      rw [hdisp]
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hδ₁.le two_ne_zero).1 h4
    have h5 := hmar _ hrc w₁ (hw₁.symm ▸ hγ) (w₂ - w₁) (by
      rw [add_sub_cancel, hw₁, hw₂]; exact hnorm)
    rw [add_sub_cancel, hw₂] at h5
    refine ⟨r', h5, ?_⟩
    change SL2.aSL t • γ • SL2.aSL (-(l : ℝ)) • q = γ • SL2.aSL (-(l : ℝ)) • p'
    rw [hp'q, ← I.G.deck_comm, ← mul_smul, ← mul_smul, SL2.aSL_mul, SL2.aSL_mul, add_comm]
  obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop hP
  have hQ : ∀ (j : ℕ) v, I.G.harmQ (SL2.aSL (-(φ j : ℝ)) • p) v ≤
      C₂ ^ 2 * I.G.harmQ (SL2.aSL (-(φ j : ℝ)) • p') v := by
    intro j v
    obtain ⟨γ, h1, h2, -⟩ := hφP j
    rw [← I.G.harmQ_deck γ, ← I.G.harmQ_deck γ (SL2.aSL (-(φ j : ℝ)) • p')]
    have h3 := (hcmp₂ _ (Or.inl h1) (I.G.ρ γ v)).2
    have h4 := (hcmp₂ _ (Or.inr h2) (I.G.ρ γ v)).1
    calc _ ≤ C₂ * ‖I.G.ρ γ v‖ ^ 2 := h3
      _ ≤ C₂ * (C₂ * _) := mul_le_mul_of_nonneg_left h4 hC₂.le
      _ = _ := by ring
  refine ⟨⟨⟨φ, hφ.tendsto_atTop, C₂ ^ 2, fun j a => hodge_le_of_harmQ_le I.G (hQ j) a⟩,
    fun j z => ?_⟩, n, fun j => ⟨?_, ?_⟩⟩
  · obtain ⟨v, rfl⟩ := exists_acoord I.G z
    have h1 := hQ j v
    rwa [I.G.harmQ_eq_hLr, I.G.harmQ_eq_hLr] at h1
  · exact hn (Or.inl (hφP j).choose_spec.2.2)
  · obtain ⟨γ, -, h2, -⟩ := hφP j
    refine hn (Or.inr ⟨_, h2, ?_⟩)
    rw [I.G.pr_deck, I.G.pr_smul]

end Diag

end Sat6
end RationalBilliards
