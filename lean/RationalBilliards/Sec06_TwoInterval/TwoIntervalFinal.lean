/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec06_TwoInterval.TwoInterval
import RationalBilliards.Sec06_TwoInterval.Simultaneity

/-!
# Proposition 6.1: the two-interval estimate

The paper's Proposition 6.1 says that, except on a set of planes `z` of mass `C e^{-c m}`, for
ALL affine pencils `W(s) = v + s w` of covectors of the plane with `‖v‖ + ‖w‖ = 1`, the set of
`s ∈ [-1, 1]` where the `(k-1)`-vector dual to `W(s)`, transported by `a_R u_s` (`R = L m`), has
norm less than `e^{Λ_l R - D_loss m}` has length at most `C e^{-c m}`.

It is obtained by combining two results:

* `two_interval_tested` (`Sec06_TwoInterval/TwoInterval.lean`): the integrated bound `C₀ e^{-c₀ m}`
  for the
  `(ν ⊗ unifShear)`-mass of the exceptional set of `(z, s)` for every *measurably chosen*
  pencil `Θ z = (v, w)`;
* `simultaneous_of_tested_Icc` (`Sec06_TwoInterval/Simultaneity.lean`): the passage from all
  measurably chosen
  parameters to a bound simultaneous in the parameters, using that the transported volume
  `hypVolSq X (v + s w)` is continuous in `(v, w)` and jointly measurable in `(z, s)`.

With `δ = 2 C₀ e^{-c₀ m}` (the factor `2` is the total mass of Lebesgue measure on `[-1, 1]`) and
`η = e^{-(c₀/2) m}`, the exceptional set of planes has mass at most `δ / η = 2 C₀ e^{-(c₀/2) m}`
and outside it all pencils have exceptional length at most `η`.
-/

open MeasureTheory
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-! ### Regularity of the transported volume -/

section Regularity

variable {d k : ℕ}

/-- `hypVolSq` is jointly continuous in the frame and the covector -/
private lemma continuous_hypVolSq :
    Continuous fun p : Matrix (Fin d) (Fin k) ℝ × (Fin k → ℝ) => hypVolSq p.1 p.2 := by
  unfold hypVolSq
  exact continuous_snd.dotProduct
    (((continuous_fst.matrix_transpose.matrix_mul continuous_fst).matrix_adjugate).matrix_mulVec
      continuous_snd)

/-- for a fixed frame and a fixed parameter `s`, the volume of the pencil `v + s w` at `s` is
continuous in `(v, w)` -/
private lemma continuous_hypVolSq_pencil (X : Matrix (Fin d) (Fin k) ℝ) (s : ℝ) :
    Continuous fun p : (Fin k → ℝ) × (Fin k → ℝ) => hypVolSq X (p.1 + s • p.2) := by
  have h : Continuous fun p : (Fin k → ℝ) × (Fin k → ℝ) =>
      ((X, p.1 + s • p.2) : Matrix (Fin d) (Fin k) ℝ × (Fin k → ℝ)) :=
    continuous_const.prodMk (continuous_fst.add (continuous_snd.const_smul s))
  have h' := continuous_hypVolSq.comp h
  simp only [Function.comp_def] at h'
  exact h'

variable {Ω Z ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] (B : PlaneBundle Ω Z ι d k)

/-- for a measurably chosen pencil, the transported volume is jointly measurable in the plane and
the parameter -/
private lemma measurable_transported_hypVolSq (g : SL(2, ℝ))
    {Θ : Z → (Fin k → ℝ) × (Fin k → ℝ)} (hΘ : Measurable Θ) :
    Measurable fun q : Z × ℝ =>
      hypVolSq (B.A (g * SL2.uSL q.2) (B.π q.1) * B.frame q.1)
        ((Θ q.1).1 + q.2 • (Θ q.1).2) := by
  have hfst : Measurable (Prod.fst : Z × ℝ → Z) := measurable_fst
  have hsnd : Measurable (Prod.snd : Z × ℝ → ℝ) := measurable_snd
  -- the cocycle along `g u_s`
  have hA : Measurable fun r : ℝ × Ω => B.A (g * SL2.uSL r.1) r.2 := by
    simp only [B.A_mul]
    have h := (B.A_meas g).comp B.actΩ_meas_u
    simp only [Function.comp_def] at h
    exact measurable_matrix_mul h B.A_meas_u
  have h1 := hA.comp (hsnd.prodMk (B.π_cont.measurable.comp hfst))
  have h2 := B.frame_meas.comp hfst
  simp only [Function.comp_def] at h1 h2
  have hX : Measurable fun q : Z × ℝ =>
      B.A (g * SL2.uSL q.2) (B.π q.1) * B.frame q.1 := measurable_matrix_mul h1 h2
  have hφ : Measurable fun q : Z × ℝ => (Θ q.1).1 + q.2 • (Θ q.1).2 :=
    (measurable_fst.comp (hΘ.comp hfst)).add (hsnd.smul (measurable_snd.comp (hΘ.comp hfst)))
  have h := continuous_hypVolSq.measurable.comp (hX.prodMk hφ)
  simp only [Function.comp_def] at h
  exact h

end Regularity

/-! ### Lebesgue measure on `[-1, 1]` and the uniform law -/

private lemma restrict_Icc_eq_smul_unifShear :
    (volume.restrict (Set.Icc (-1 : ℝ) 1) : Measure ℝ) = (2 : ℝ≥0∞) • unifShear := by
  rw [unifShear, smul_smul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_smul]

/-- the mass of a measurable set for `ν ⊗ Leb_{[-1, 1]}` is twice its mass for `ν ⊗ unifShear` -/
private lemma prod_restrict_Icc_real {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] {E : Set (Z × ℝ)} (hE : MeasurableSet E) :
    (ν.prod (volume.restrict (Set.Icc (-1 : ℝ) 1))).real E = 2 * (ν.prod unifShear).real E := by
  have h : (ν.prod (volume.restrict (Set.Icc (-1 : ℝ) 1))) E = 2 * (ν.prod unifShear) E := by
    rw [Measure.prod_apply hE, Measure.prod_apply hE,
      ← lintegral_const_mul _ (measurable_measure_prodMk_left hE)]
    refine lintegral_congr fun z => ?_
    rw [restrict_Icc_eq_smul_unifShear, smul_apply, smul_eq_mul]
  rw [Measure.real, h, ENNReal.toReal_mul]
  rfl

/-! ### The two-interval estimate -/

section Main

variable {Ω Zk Zl ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Zk] [SecondCountableTopology Zk] [MeasurableSpace Zk]
  [BorelSpace Zk] [MulAction SL(2, ℝ) Zk] [MetricSpace Zl] [SecondCountableTopology Zl]
  [MeasurableSpace Zl] [BorelSpace Zl] [MulAction SL(2, ℝ) Zl] {d k l : ℕ}
  (Bk : PlaneBundle Ω Zk ι d k) (Bl : PlaneBundle Ω Zl ι d l)

/-- **Proposition 6.1 (two-interval estimate).**  Except on a set of mass `C e^{-cm}`, for all
affine pencils `W(s) = v + s w` with `‖v‖ + ‖w‖ = 1`, the set of `s ∈ [-1, 1]` with
`‖T_R^{[l]}(s) W(s)‖ < e^{Λ_l R - D_loss m}` has length at most `C e^{-cm}`. -/
theorem two_interval (hkl : l + 1 = k) (hkd : k ≤ d) (hA : Bl.A = Bk.A)
    (hfΩ : Bl.fΩ = Bk.fΩ)
    (horth : ∀ z, (Bk.frame z).transpose * Bk.frame z = 1)
    (Λk Λl lam1 : ℝ) (hratek : Bk.HasRate Λk) (hratel : Bl.HasRate Λl)
    (Cb : ι → ℝ≥0∞) (hCb : ∀ a, Cb a ≠ ∞)
    (hnorm1 : ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ (N : ℕ) (ρ : Measure Ω),
      IsProbabilityMeasure ρ → (∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) →
      Bk.HeightBound Cb ρ →
      ρ.real {x | ε * N <
        |Real.log (extNormSq 1 (Bk.A (SL2.aSL (-(N : ℝ))) x)) / 2 - N * lam1|} ≤
        C * Real.exp (-c * N))
    {Dloss : ℝ} (hD1 : lam1 - (Λk - Λl) < Dloss) (hD2 : Dloss < 2) (L : ℕ) (hL : 2 ≤ L) :
    ∃ C c : ℝ, 0 < c ∧ ∀ (m J : ℕ) (ρ₀ : Measure Ω), IsProbabilityMeasure ρ₀ →
      (∀ t : ℝ, ρ₀.map (fun x => SL2.uSL t • x) = ρ₀) → Bk.HeightBound Cb ρ₀ → L * m ≤ J →
      ∀ ν : Measure Zk, IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) →
      ν.map Bk.π = ρ₀.map (fun x => SL2.aSL (-(J : ℝ)) • x) →
      ∃ B : Set Zk, MeasurableSet B ∧ ν.real B ≤ C * Real.exp (-c * m) ∧
        ∀ z, z ∉ B → ∀ v w : Fin k → ℝ, ‖v‖ + ‖w‖ = 1 →
          (volume {s : ℝ | s ∈ Set.Icc (-1 : ℝ) 1 ∧
            hypVolSq (Bk.A (SL2.aSL ((L * m : ℕ) : ℝ) * SL2.uSL s) (Bk.π z) * Bk.frame z)
              (v + s • w) < Real.exp (2 * (Λl * (L * m : ℕ) - Dloss * m))}).toReal ≤
            C * Real.exp (-c * m) := by
  obtain ⟨C₀, c₀, hc₀, H₀⟩ := two_interval_tested Bk Bl hkl hkd hA hfΩ horth Λk Λl lam1 hratek
    hratel Cb hCb hnorm1 hD1 hD2 L hL
  refine ⟨max (2 * max C₀ 0) 1, c₀ / 2, by positivity, ?_⟩
  intro m J ρ₀ hρ₀ hρ₀U hH hJ ν hν hνU hνπ
  have H₁ := H₀ m J ρ₀ hρ₀ hρ₀U hH hJ ν hν hνU hνπ
  -- abbreviations for the group element and the threshold
  obtain ⟨g, hg⟩ : ∃ g : SL(2, ℝ), g = SL2.aSL ((L * m : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨thr, hthr⟩ : ∃ thr : ℝ, thr = Real.exp (2 * (Λl * (L * m : ℕ) - Dloss * m)) :=
    ⟨_, rfl⟩
  rw [← hg, ← hthr]
  rw [← hg, ← hthr] at H₁
  clear H₀ hg hthr
  -- the normalised pencils
  obtain ⟨S, hSdef⟩ : ∃ S : Set ((Fin k → ℝ) × (Fin k → ℝ)),
      S = {p | ‖p.1‖ + ‖p.2‖ = 1} := ⟨_, rfl⟩
  have hk : 0 < k := by omega
  have hS : S.Nonempty := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    refine ⟨(fun _ => 1, 0), ?_⟩
    rw [hSdef]
    change ‖(fun _ : Fin k => (1 : ℝ))‖ + ‖(0 : Fin k → ℝ)‖ = 1
    rw [norm_zero, add_zero, pi_norm_const, norm_one]
  -- the constants of the simultaneity principle
  have hC₀' : 0 ≤ max C₀ 0 := le_max_right _ _
  have hem : 0 < Real.exp (-c₀ * m) := Real.exp_pos _
  have hη : 0 < Real.exp (-(c₀ / 2) * m) := Real.exp_pos _
  have hδ : 0 ≤ 2 * max C₀ 0 * Real.exp (-c₀ * m) := by positivity
  -- the transported volume of the pencil
  obtain ⟨h, hh⟩ : ∃ h : Zk → ℝ → (Fin k → ℝ) × (Fin k → ℝ) → ℝ,
      ∀ z s p, h z s p =
        hypVolSq (Bk.A (g * SL2.uSL s) (Bk.π z) * Bk.frame z) (p.1 + s • p.2) :=
    ⟨fun z s p => _, fun _ _ _ => rfl⟩
  have hmeas : ∀ p : (Fin k → ℝ) × (Fin k → ℝ), Measurable fun q : Zk × ℝ => h q.1 q.2 p := by
    intro p
    simp only [hh]
    exact measurable_transported_hypVolSq Bk g (Θ := fun _ => p) measurable_const
  have hcont : ∀ z s, Continuous (h z s) := by
    intro z s
    have h' := continuous_hypVolSq_pencil (Bk.A (g * SL2.uSL s) (Bk.π z) * Bk.frame z) s
    refine h'.congr fun p => ?_
    rw [hh]
  have htest : ∀ Θ : Zk → (Fin k → ℝ) × (Fin k → ℝ), Measurable Θ → (∀ z, Θ z ∈ S) →
      (ν.prod (volume.restrict (Set.Icc (-1 : ℝ) 1))).real
        {q : Zk × ℝ | h q.1 q.2 (Θ q.1) < thr} ≤ 2 * max C₀ 0 * Real.exp (-c₀ * m) := by
    intro Θ hΘ hΘS
    have hΘS' : ∀ z, ‖(Θ z).1‖ + ‖(Θ z).2‖ = 1 := by
      intro z
      have h := hΘS z
      rw [hSdef] at h
      exact h
    simp only [hh]
    have hE : MeasurableSet {q : Zk × ℝ |
        hypVolSq (Bk.A (g * SL2.uSL q.2) (Bk.π q.1) * Bk.frame q.1)
          ((Θ q.1).1 + q.2 • (Θ q.1).2) < thr} :=
      measurableSet_lt (measurable_transported_hypVolSq Bk g (Θ := Θ) hΘ) measurable_const
    have key := H₁ Θ hΘ hΘS'
    rw [prod_restrict_Icc_real ν hE]
    calc 2 * (ν.prod unifShear).real _ ≤ 2 * (C₀ * Real.exp (-c₀ * m)) :=
          mul_le_mul_of_nonneg_left key (by norm_num)
      _ ≤ 2 * (max C₀ 0 * Real.exp (-c₀ * m)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hem.le) (by norm_num)
      _ = 2 * max C₀ 0 * Real.exp (-c₀ * m) := by ring
  obtain ⟨B, hB, hνB, hBz⟩ :=
    simultaneous_of_tested_Icc ν S hS h hmeas hcont thr hδ hη htest
  have hC1 : (1 : ℝ) ≤ max (2 * max C₀ 0) 1 := le_max_right _ _
  have hC2 : 2 * max C₀ 0 ≤ max (2 * max C₀ 0) 1 := le_max_left _ _
  refine ⟨B, hB, ?_, ?_⟩
  · -- the mass of the exceptional set
    have hquot : 2 * max C₀ 0 * Real.exp (-c₀ * m) / Real.exp (-(c₀ / 2) * m) =
        2 * max C₀ 0 * Real.exp (-(c₀ / 2) * m) := by
      rw [mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    rw [hquot] at hνB
    exact hνB.trans (mul_le_mul_of_nonneg_right hC2 hη.le)
  · -- outside the exceptional set, all pencils have a short exceptional set
    intro z hz v w hvw
    by_contra hcon
    have hlt := not_le.1 hcon
    refine hz (hBz z ⟨(v, w), ?_, ?_⟩)
    · rw [hSdef]
      exact hvw
    · simp only [hh]
      refine lt_of_le_of_lt ?_ hlt
      calc Real.exp (-(c₀ / 2) * m) = 1 * Real.exp (-(c₀ / 2) * m) := (one_mul _).symm
        _ ≤ max (2 * max C₀ 0) 1 * Real.exp (-(c₀ / 2) * m) :=
            mul_le_mul_of_nonneg_right hC1 hη.le

end Main

end RationalBilliards
