/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.RowListCovers

/-!
# The row frames of the relative stage with bounded partner rows

"The radius bound follows from compactness" (tex 4925–4926): the partner is drawn from the plaque
measure of the same cell and patch (tex 4783–4788), so its row is bounded for almost every partner
of the kernel (`RelRowFramesA`).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace Sat7Rel

open StageMixRelV9 ExperimentCore StratumDisc DiscreteAssembly MixedCase

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The row frames with the partner row bounded for almost every partner of the kernel**
(`hradA`): for almost every label `a` of the kernel of a message, if `a` passes the tests of a
retained source with this message, its row is bounded (G: "The radius bound follows from
compactness", tex 4925–4926; tex 4783–4788) -/
structure RelRowFramesA (S : Skeleton K p₀) (h : ℕ) (τ : ℝ) (yP : S.Pt → Fin K.d → ℝ)
    (Rf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ) (Good : ℕ → ℕ → S.X → Prop) (Cm : ℝ)
    (bj : ℕ → S.X → ℝ) where
  Q₀ : Matrix (Fin K.d) (Fin K.m) ℝ
  hQ₀ : Q₀.transpose * Q₀ = 1
  hRf : ∀ N j ω, Good N j ω → (Rf N j ω).transpose * Rf N j ω = 1
  Crad : ℝ
  hrad : ∀ N j ω, Good N j ω → eucl (S.y N j ω) ≤ Crad
  hradA : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
    (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
    a ∈ S.Suc N j ω → eucl (yP a) ≤ Crad
  gm : ℕ → ℕ → S.Msg → ℝ
  hgm0 : ∀ N j m, 0 ≤ gm N j m
  hgap : ∀ N j ω ω', Good N j ω → Good N j ω' → S.msg N j ω = S.msg N j ω' →
    ∀ v ∈ LinearMap.range (Rf N j ω).mulVecLin,
      distTo (LinearMap.range (Rf N j ω').mulVecLin) v ≤ gm N j (S.msg N j ω) * eucl v
  cl : ℝ
  hlate : ∀ N j ω, Good N j ω → gm N j (S.msg N j ω) ≤ cl * K.ρb * Real.exp (-(4 * h))
  Cn : ℝ
  hCn : 0 ≤ Cn
  hA : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
    nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ (Cn * Real.exp h) ^ 2 * nsq v
  hAi : ∀ N j ω, Good N j ω → ∀ v : Fin K.d → ℝ,
    nsq v ≤ (Cn * Real.exp h) ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)
  hτ0 : 0 ≤ τ
  hrowC : 2 * τ + cl * K.ρb * Real.exp (-(4 * h)) * (2 * Crad + τ) <
    K.C₀ * K.ρb * Real.exp (-(4 * h))
  hh1 : cl * K.ρb * Real.exp (-(4 * h)) ≤ 1 / 2
  hh2 : 2 * Cn ^ 2 * cl * K.ρb * Real.exp (-(2 * h)) ≤ 1
  hcmp : ∀ N j ω, Good N j ω →
    Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Rf N j ω)) ≤ Real.exp Cm * bj j ω

private lemma nsq_le_sq_of_eucl_le' {d : ℕ} {v : Fin d → ℝ} {r : ℝ} (h : eucl v ≤ r) :
    nsq v ≤ r ^ 2 := by
  have h0 := eucl_nonneg v
  have : nsq v = eucl v ^ 2 := (MixedCase.eucl_sq v).symm
  rw [this]
  exact pow_le_pow_left₀ h0 h 2

private lemma eucl_sub_le' {d : ℕ} (u v : Fin d → ℝ) : eucl (u - v) ≤ eucl u + eucl v := by
  rw [sub_eq_add_neg]
  exact (eucl_add_le _ _).trans (by rw [eucl_neg])

/-- **`PlaneData` from the row forecast through success** -/
theorem RelRowFramesA.planeData {S : Skeleton K p₀} {h : ℕ} {lamJ γ τ : ℝ}
    {yP : S.Pt → Fin K.d → ℝ} {Rf : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin K.m) ℝ}
    {Good : ℕ → ℕ → S.X → Prop} {Cm : ℝ} {bj : ℕ → S.X → ℝ}
    (Fr : RelRowFramesA S h τ yP Rf Good Cm bj)
    (hb : ∀ N j ω, Good N j ω → bj j ω ≤ K.KJ * Real.exp (-Cm) * Real.exp ((-lamJ + γ) * h))
    (hgood : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → Good N j ω)
    (hrow : ∀ N j ω a, Good N j ω → a ∈ S.Suc N j ω → ∃ c : Fin K.m → ℝ,
      eucl (yP a - S.y N j ω - Rf N j ω *ᵥ c) ≤ τ) :
    PlaneData S h lamJ γ := by
  have hjac : ∀ N j ω, Good N j ω →
      Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Rf N j ω)) ≤
        K.KJ * Real.exp ((-lamJ + γ) * h) := fun N j ω hg => by
    calc _ ≤ Real.exp Cm * bj j ω := Fr.hcmp N j ω hg
      _ ≤ Real.exp Cm * (K.KJ * Real.exp (-Cm) * Real.exp ((-lamJ + γ) * h)) :=
          mul_le_mul_of_nonneg_left (hb N j ω hg) (Real.exp_pos _).le
      _ = K.KJ * Real.exp ((-lamJ + γ) * h) := by
          rw [show Real.exp Cm * (K.KJ * Real.exp (-Cm) * Real.exp ((-lamJ + γ) * h)) =
            K.KJ * Real.exp ((-lamJ + γ) * h) * (Real.exp Cm * Real.exp (-Cm)) by ring,
            ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  classical
  intro N ζ j m T hT hinj
  filter_upwards [Fr.hradA N ζ j m] with a hra ha
  have hG : ∀ ω ∈ T, Good N j ω := fun ω hω =>
    hgood N j ω (hT ω hω).1.1.2 (hT ω hω).1.2
  have hmsg : ∀ ω ∈ T, S.msg N j ω = m := fun ω hω => (hT ω hω).2
  set g := Fr.gm N j m with hgdef
  have hg0 : 0 ≤ g := Fr.hgm0 N j m
  set L := Fr.cl * K.ρb * Real.exp (-(4 * (h : ℝ))) with hL
  have hgle : ∀ ω ∈ T, g ≤ L := fun ω hω => by
    have := Fr.hlate N j ω (hG ω hω)
    rwa [hmsg ω hω] at this
  set δ := K.C₀ * K.ρb * Real.exp (-(4 * (h : ℝ))) with hδ
  -- the plane part, common to both cases
  have hframe : ∀ ω ∈ T, ∀ Q : Matrix (Fin K.d) (Fin K.m) ℝ,
      (∀ w : Fin K.m → ℝ, distTo (LinearMap.range (Rf N j ω).mulVecLin) (Q *ᵥ w) ≤
        g * eucl (Q *ᵥ w)) →
      ∃ (Pi : Matrix (Fin K.d) (Fin K.m) ℝ) (g' an bn : ℝ), Pi.transpose * Pi = 1 ∧
        0 ≤ g' ∧ g' < 1 ∧
        (∀ w : Fin K.m → ℝ,
          distTo (LinearMap.range Pi.mulVecLin) (Q *ᵥ w) ≤ g' * eucl (Q *ᵥ w)) ∧
        0 ≤ an ∧ 0 ≤ bn ∧
        (∀ v : Fin K.d → ℝ, nsq (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ an ^ 2 * nsq v) ∧
        (∀ v : Fin K.d → ℝ, nsq v ≤ bn ^ 2 * nsq (S.A (S.out N j (j + h) ω) *ᵥ v)) ∧
        an * bn * (g' / (1 - g')) ≤ 1 ∧
        Real.sqrt (gramDet (S.A (S.out N j (j + h) ω) * Pi)) ≤
          K.KJ * Real.exp ((-lamJ + γ) * h) := by
    intro ω hωT Q hQ
    have hgL := hgle ω hωT
    have hL2 : L ≤ 1 / 2 := Fr.hh1
    have hg1 : g < 1 := by linarith
    set an := Fr.Cn * Real.exp (h : ℝ) with han
    have ha0 : 0 ≤ an := mul_nonneg Fr.hCn (Real.exp_pos _).le
    refine ⟨Rf N j ω, g, an, an, Fr.hRf N j ω (hG ω hωT), hg0, hg1, hQ, ha0, ha0,
      Fr.hA N j ω (hG ω hωT), Fr.hAi N j ω (hG ω hωT), ?_, hjac N j ω (hG ω hωT)⟩
    have hdiv : g / (1 - g) ≤ 2 * g := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have hexp : Real.exp (h : ℝ) * Real.exp (h : ℝ) * Real.exp (-(4 * (h : ℝ))) =
        Real.exp (-(2 * (h : ℝ))) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have haa : 0 ≤ an * an := mul_nonneg ha0 ha0
    calc an * an * (g / (1 - g)) ≤ an * an * (2 * L) :=
          mul_le_mul_of_nonneg_left (hdiv.trans (by linarith)) haa
      _ = 2 * Fr.Cn ^ 2 * Fr.cl * K.ρb * (Real.exp (h : ℝ) * Real.exp (h : ℝ) *
            Real.exp (-(4 * (h : ℝ)))) := by rw [han, hL]; ring
      _ = 2 * Fr.Cn ^ 2 * Fr.cl * K.ρb * Real.exp (-(2 * (h : ℝ))) := by rw [hexp]
      _ ≤ 1 := Fr.hh2
  by_cases hTn : T.Nonempty
  · obtain ⟨ω₀, hω₀⟩ := hTn
    refine ⟨Rf N j ω₀, S.y N j ω₀, Fr.hRf N j ω₀ (hG ω₀ hω₀), fun _ => ⟨ω₀, hω₀, rfl⟩,
      fun ω hωT => ⟨?_, ?_⟩⟩
    · -- the row estimate through success, at the common partner `a`
      obtain ⟨c₀, hc₀⟩ := hrow N j ω₀ a (hG ω₀ hω₀) (ha ω₀ hω₀)
      obtain ⟨cω, hcω⟩ := hrow N j ω a (hG ω hωT) (ha ω hωT)
      set r := Rf N j ω *ᵥ cω with hr
      have hrlen : eucl r ≤ 2 * Fr.Crad + τ := by
        have e : r = (yP a - S.y N j ω) - (yP a - S.y N j ω - r) := by abel
        rw [e]
        refine (eucl_sub_le' _ _).trans ?_
        have h1 := eucl_sub_le' (yP a) (S.y N j ω)
        have h2 := hra ω (hT ω hωT) (ha ω hωT)
        have h3 := Fr.hrad N j ω (hG ω hωT)
        linarith
      have hgap := Fr.hgap N j ω ω₀ (hG ω hωT) (hG ω₀ hω₀)
        ((hmsg ω hωT).trans (hmsg ω₀ hω₀).symm) r ⟨cω, rfl⟩
      rw [hmsg ω hωT] at hgap
      have hslack : 0 < δ - (2 * τ + L * (2 * Fr.Crad + τ)) := by
        have := Fr.hrowC
        rw [hδ, hL]
        linarith
      obtain ⟨u, hu, hlt⟩ := exists_eucl_sub_lt (LinearMap.range (Rf N j ω₀).mulVecLin) r hslack
      obtain ⟨c', rfl⟩ := hu
      refine ⟨c₀ - c', nsq_le_sq_of_eucl_le' ?_⟩
      have e : S.y N j ω₀ + Rf N j ω₀ *ᵥ (c₀ - c') - S.y N j ω =
          (yP a - S.y N j ω - r) - (yP a - S.y N j ω₀ - Rf N j ω₀ *ᵥ c₀) +
            (r - (Rf N j ω₀).mulVecLin c') := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec_sub]
        abel
      rw [e]
      have hgL := hgle ω hωT
      have hr0 : 0 ≤ 2 * Fr.Crad + τ := (eucl_nonneg r).trans hrlen
      have hgr : g * eucl r ≤ L * (2 * Fr.Crad + τ) :=
        mul_le_mul hgL hrlen (eucl_nonneg r) (hg0.trans hgL)
      calc eucl ((yP a - S.y N j ω - r) - (yP a - S.y N j ω₀ - Rf N j ω₀ *ᵥ c₀) +
            (r - (Rf N j ω₀).mulVecLin c'))
          ≤ eucl ((yP a - S.y N j ω - r) - (yP a - S.y N j ω₀ - Rf N j ω₀ *ᵥ c₀)) +
            eucl (r - (Rf N j ω₀).mulVecLin c') := eucl_add_le _ _
        _ ≤ (τ + τ) + (g * eucl r + (δ - (2 * τ + L * (2 * Fr.Crad + τ)))) := by
            gcongr
            · exact (eucl_sub_le' _ _).trans (add_le_add hcω hc₀)
            · exact hlt.le.trans (by linarith)
        _ ≤ δ := by linarith
    · exact hframe ω hωT (Rf N j ω₀) fun w => by
        have := Fr.hgap N j ω₀ ω (hG ω₀ hω₀) (hG ω hωT)
          ((hmsg ω₀ hω₀).trans (hmsg ω hωT).symm) _ ⟨w, rfl⟩
        rwa [hmsg ω₀ hω₀] at this
  · refine ⟨Fr.Q₀, 0, Fr.hQ₀, fun h' => absurd h' hTn, fun ω hω => absurd ⟨ω, hω⟩ hTn⟩

end Sat7Rel
end RationalBilliards
