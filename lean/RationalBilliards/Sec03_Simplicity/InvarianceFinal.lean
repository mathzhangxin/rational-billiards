/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.InvarianceDefs

/-!
# The invariance lemma (Lemma 3.2): the last step

Let `S : InvarianceSetup Ω Y`.  The main part of the proof of the invariance lemma shows that the
conditional law `S.mker (x, s) = (ψ s x)_* ν_{h_s x}` of `v` given `(x, s)` does not depend on
`s ∈ [0, 1)`, almost everywhere.  This file proves the last step: this implies that `ν` is
equivariant under the unipotent flow `h_s` for *every* `s`
(`InvarianceSetup.equivariant_of_ae_const`).

The idea is the one of the paper.  The set `E` of parameters `u` such that
`(φh u x)_* ν_x = ν_{h_u x}` for almost every `x` is a subgroup of `ℝ`
(`InvarianceSetup.equivSubgroup`).  By Fubini there is a conull set `G ⊆ [0, 1)` of parameters `s`
with `S.mker (x, s) = M x` for almost every `x`; comparing two parameters `s, s' ∈ G` and changing
the base point to `h_{s'} x` gives `s - s' ∈ E`.  Since `G` is conull in `[0, 1)`, every
`u ∈ (-1, 1)` is such a difference, by translation invariance of Lebesgue measure.  Hence
`(-1, 1) ⊆ E`, and therefore `E = ℝ`.

No topology on `Y` is used.
-/

open MeasureTheory ProbabilityTheory Filter

namespace RationalBilliards

namespace InvarianceSetup

variable {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y] [MeasurableSpace Y]
  (S : InvarianceSetup Ω Y)

/-- A property that holds at `h u x` for almost every `x` holds almost everywhere: `h u` is a
measure-preserving bijection. -/
private lemma ae_of_ae_h (u : ℝ) {P : Ω → Prop} (hP : ∀ᵐ x ∂S.μ, P (S.h u x)) :
    ∀ᵐ z ∂S.μ, P z := by
  have h1 := (S.h_pres (-u)).quasiMeasurePreserving.ae hP
  filter_upwards [h1] with z hz
  rwa [S.h_neg'] at hz

/-- Comparing the measures `(ψ s x)_* ν_{h_s x}` at two parameters `s`, `s'` and changing the base
point to `h_{s'} x` gives equivariance for the parameter `s - s'`. -/
private lemma ae_map_sub_of_ae_eq {s s' : ℝ}
    (hss : ∀ᵐ x ∂S.μ, (S.ν (S.h s x)).map (S.ψ s x) = (S.ν (S.h s' x)).map (S.ψ s' x)) :
    ∀ᵐ x ∂S.μ, (S.ν x).map (S.φh (s - s') x) = S.ν (S.h (s - s') x) := by
  refine S.ae_of_ae_h s' ?_
  filter_upwards [hss] with x hx
  have h1 : ((S.ν (S.h s x)).map (S.ψ s x)).map (S.φh s x) = S.ν (S.h s x) := by
    rw [Measure.map_map (S.measurable_φh _ _) (S.measurable_ψ _ _)]
    have hid : S.φh s x ∘ S.ψ s x = id := funext fun y => S.φh_ψ s x y
    rw [hid, Measure.map_id]
  have h2 : ((S.ν (S.h s' x)).map (S.ψ s' x)).map (S.φh s x) =
      (S.ν (S.h s' x)).map (S.φh (s - s') (S.h s' x)) := by
    rw [Measure.map_map (S.measurable_φh _ _) (S.measurable_ψ _ _)]
    have hcomp : S.φh s x ∘ S.ψ s' x = S.φh (s - s') (S.h s' x) := by
      funext y
      have h3 := S.φh_add s (-s') (S.h s' x) y
      rw [S.h_neg] at h3
      rw [sub_eq_add_neg, h3]
      rfl
    rw [hcomp]
  have h3 : S.h (s - s') (S.h s' x) = S.h s x := by rw [← S.h_add, sub_add_cancel]
  rw [h3, ← h2, ← hx, h1]

/-- The parameters `u` such that `ν` is equivariant under `h_u`, i.e.
`(φh u x)_* ν_x = ν_{h_u x}` for almost every `x`, form a subgroup of `ℝ`. -/
def equivSubgroup : AddSubgroup ℝ where
  carrier := {u | ∀ᵐ x ∂S.μ, (S.ν x).map (S.φh u x) = S.ν (S.h u x)}
  zero_mem' := by
    rw [Set.mem_ofPred_eq]
    refine Eventually.of_forall fun x => ?_
    have hid : S.φh 0 x = id := funext fun y => S.φh_zero x y
    rw [hid, Measure.map_id, S.h_zero]
  add_mem' := by
    intro u u' hu hu'
    rw [Set.mem_ofPred_eq] at hu hu' ⊢
    have h1 := (S.h_pres u').quasiMeasurePreserving.ae hu
    filter_upwards [h1, hu'] with x hx hx'
    have hcomp : S.φh (u + u') x = S.φh u (S.h u' x) ∘ S.φh u' x :=
      funext fun y => S.φh_add u u' x y
    rw [hcomp, ← Measure.map_map (S.measurable_φh _ _) (S.measurable_φh _ _), hx', hx, S.h_add]
  neg_mem' := by
    intro u hu
    rw [Set.mem_ofPred_eq] at hu ⊢
    have h1 : ∀ᵐ x ∂S.μ, (S.ν (S.h 0 x)).map (S.ψ 0 x) = (S.ν (S.h u x)).map (S.ψ u x) := by
      filter_upwards [hu] with x hx
      have hid0 : S.ψ 0 x = id := by
        funext y
        simp only [ψ, neg_zero, S.h_zero, S.φh_zero, id]
      have hid : S.ψ u x ∘ S.φh u x = id := funext fun y => S.ψ_φh u x y
      rw [hid0, Measure.map_id, S.h_zero, ← hx,
        Measure.map_map (S.measurable_ψ _ _) (S.measurable_φh _ _), hid, Measure.map_id]
    have h2 := S.ae_map_sub_of_ae_eq h1
    simpa only [zero_sub] using h2

end InvarianceSetup

/-- A conull subset `G` of `[0, 1)` satisfies `(-1, 1) ⊆ G - G`. -/
private lemma exists_sub_eq_of_ae_lam {G : Set ℝ} (hG : ∀ᵐ s ∂lam, s ∈ G) {u : ℝ}
    (hu : |u| < 1) : ∃ s ∈ G, ∃ s' ∈ G, s - s' = u := by
  by_contra hcon
  have hA : volume (Set.Ico (0 : ℝ) 1 \ G) = 0 := by
    unfold lam at hG
    rw [ae_restrict_iff' measurableSet_Ico] at hG
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hG] with s hs h
    exact h.2 (hs h.1)
  have hB : volume ((fun s : ℝ => s + -u) ⁻¹' (Set.Ico (0 : ℝ) 1 \ G)) = 0 := by
    rw [measure_preimage_add_right, hA]
  have hsub : Set.Ico (max 0 u) (min 1 (1 + u)) ⊆
      (Set.Ico (0 : ℝ) 1 \ G) ∪ (fun s : ℝ => s + -u) ⁻¹' (Set.Ico (0 : ℝ) 1 \ G) := by
    intro s hs
    obtain ⟨hs1, hs2⟩ := hs
    have h0 : 0 ≤ s := le_trans (le_max_left _ _) hs1
    have hu0 : u ≤ s := le_trans (le_max_right _ _) hs1
    have h1 : s < 1 := lt_of_lt_of_le hs2 (min_le_left _ _)
    have hu1 : s < 1 + u := lt_of_lt_of_le hs2 (min_le_right _ _)
    by_cases hsG : s ∈ G
    · right
      refine ⟨⟨by linarith, by linarith⟩, fun hsu => hcon ⟨s, hsG, s + -u, hsu, by ring⟩⟩
    · exact Or.inl ⟨⟨h0, h1⟩, hsG⟩
  have hJ : volume (Set.Ico (max 0 u) (min 1 (1 + u))) = 0 :=
    measure_mono_null hsub (measure_union_null hA hB)
  rw [Real.volume_Ico, ENNReal.ofReal_eq_zero] at hJ
  have hu' := abs_lt.1 hu
  rcases le_total 0 u with h | h
  · rw [max_eq_right h, min_eq_left (by linarith)] at hJ
    linarith
  · rw [max_eq_left h, min_eq_right (by linarith)] at hJ
    linarith

/-- Last step of the invariance lemma: if the conditional law `S.mker (x, s)` of `v` given
`(x, s)` does not depend on `s` (almost everywhere), then `ν` is equivariant under the unipotent
flow. -/
theorem InvarianceSetup.equivariant_of_ae_const {Ω Y : Type*} [MeasurableSpace Ω] [MetricSpace Y]
    [MeasurableSpace Y] (S : InvarianceSetup Ω Y) (M : Ω → MeasureTheory.Measure Y)
    (hM : ∀ᵐ p ∂(S.μ.prod lam), S.mker p = M p.1) :
    ∀ s : ℝ, ∀ᵐ x ∂S.μ, (S.ν x).map (S.φh s x) = S.ν (S.h s x) := by
  -- Fubini: for almost every `s`, the identity holds for almost every `x`
  have hswap : ∀ᵐ q ∂(lam.prod S.μ), S.mker (q.2, q.1) = M q.2 :=
    (Measure.measurePreserving_swap (μ := lam) (ν := S.μ)).quasiMeasurePreserving.ae hM
  have hG : ∀ᵐ s ∂lam, s ∈ {s : ℝ | ∀ᵐ x ∂S.μ, S.mker (x, s) = M x} :=
    Measure.ae_ae_of_ae_prod hswap
  -- differences of good parameters are parameters of equivariance
  have hdiff : ∀ u : ℝ, |u| < 1 → u ∈ S.equivSubgroup := by
    intro u hu
    obtain ⟨s, hs, s', hs', rfl⟩ := exists_sub_eq_of_ae_lam hG hu
    refine S.ae_map_sub_of_ae_eq ?_
    filter_upwards [hs, hs'] with x hx hx'
    rw [← S.mker_apply, ← S.mker_apply, hx, hx']
  -- a subgroup of `ℝ` containing `(-1, 1)` is everything
  intro s
  obtain ⟨n, hn⟩ := exists_nat_gt |s|
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (abs_nonneg s) hn
  have hmem : s / n ∈ S.equivSubgroup := by
    refine hdiff _ ?_
    rw [abs_div, abs_of_pos hn0, div_lt_one hn0]
    exact hn
  have hs : s = n • (s / n) := by
    rw [nsmul_eq_mul]
    field_simp
  have h := S.equivSubgroup.nsmul_mem hmem n
  rw [← hs] at h
  exact h

end RationalBilliards
