/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.Kappa
import RationalBilliards.Sec03_Simplicity.Beta
import RationalBilliards.Sec03_Simplicity.Dense
import RationalBilliards.Sec03_Simplicity.SphereProj

/-!
# Sections 3.3–3.4: the multiplicity is one

This file finishes the simplicity argument: in the setting `SimplicitySetup` the quotient `L/H`
has dimension `k ≤ 1`.

* `SimplicitySetup.orbit_pair` (Section 3.3): for a pair `(ξ, η)` with `ηξ ≠ 1` and almost every
  `x`, the backward flag at `ū_ξ x` and the forward flag at `u_η x`, both transported to the
  fibre at `x`, are transverse, and their pairing maps `κ(ū_ξ x)` to `β(u_η x)`.  The reason is
  the identity `u_{η'} ū_ξ = p u_η` in `SL(2, ℝ)`, with `η' = η / (1 - ηξ)` and `p` lower
  triangular: at the point `y = u_{η'} ū_ξ x = p u_η x` the two flags are transverse and paired
  by `τ y`, the backward flag and `κ` are transported from `ū_ξ x` to `y` by the upper triangular
  element `u_{η'}`, and the forward flag and `β` are transported from `u_η x` to `y` by the
  lower triangular element `p`.
* `SimplicitySetup.orbit_pair_ae`: by Fubini, for almost every `x` this holds for almost every
  pair `(ξ, η)`.
* `SimplicitySetup.multiplicity_one` (Section 3.4): for almost every `x` the two families of
  flags `ξ ↦ F(ū_ξ x)`, `η ↦ F'(u_η x)` in the fibre at `x` are Zariski dense (Lemma 3.4) and
  decorated by measures which correspond under the pairings, which is impossible for `k ≥ 2` by
  `four_flags`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixGroups

namespace RationalBilliards

namespace SL2

/-- `u_{η'} ū_ξ u_{-η}` is lower triangular for `η' = η / (1 - ηξ)`. -/
private lemma uSL_mul_ubarSL_mul_uSL_val_01 (ξ η : ℝ) (h : 1 - η * ξ ≠ 0) :
    (uSL (η / (1 - η * ξ)) * ubarSL ξ * uSL (-η)).1 0 1 = 0 := by
  change (u (η / (1 - η * ξ)) * ubar ξ * u (-η)) 0 1 = 0
  simp [u, ubar, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- The decomposition `u_{η'} ū_ξ = p u_η` with `p` lower triangular. -/
private lemma uSL_mul_ubarSL_eq (ξ η : ℝ) :
    uSL (η / (1 - η * ξ)) * ubarSL ξ =
      uSL (η / (1 - η * ξ)) * ubarSL ξ * uSL (-η) * uSL η := by
  rw [mul_assoc _ (uSL (-η)), uSL_mul, neg_add_cancel, uSL_zero, mul_one]

end SL2

variable {N m k : ℕ}

/-- The upper left block of a Gram matrix after a change of both frames. -/
private lemma toBlocks₁₁_frameChange_mul (G : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ)
    (gh gh' : Matrix (Fin m) (Fin m) ℝ) (y y' : Matrix (Fin m) (Fin k) ℝ)
    (gl gl' : Matrix (Fin k) (Fin k) ℝ) :
    ((frameChange gh y gl).transpose * G * frameChange gh' y' gl').toBlocks₁₁ =
      gh.transpose * G.toBlocks₁₁ * gh' := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, G = Matrix.fromBlocks a b c d :=
    ⟨_, _, _, _, (Matrix.fromBlocks_toBlocks G).symm⟩
  simp only [frameChange, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
    Matrix.toBlocks_fromBlocks₁₁, Matrix.transpose_zero, Matrix.zero_mul, add_zero,
    Matrix.mul_zero]

namespace SimplicitySetup

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (S : SimplicitySetup Ω N m k)

/-- The pointwise algebra of Section 3.3.  If `u₁ b = p c` with `u₁` upper and `p` lower
triangular, then the backward flag at `b x` and the forward flag at `c x`, transported to the
fibre at `x`, have the same Gram matrix as the two flags at `y = u₁ b x = p c x` up to the
changes of frames given by `u₁` and `p`, provided the backward flag is defined at `b x` and the
forward flag at `c x`. -/
private lemma pair_aux (x : Ω) {u₁ b p c : SL(2, ℝ)} (hu : u₁.1 1 0 = 0) (hp : p.1 0 1 = 0)
    (hg : u₁ * b = p * c) (hb : b • x ∈ S.reg) (hc : c • x ∈ S.reg') :
    ∃ (gh gh' : Matrix (Fin m) (Fin m) ℝ), IsUnit gh.det ∧ IsUnit gh'.det ∧
      (gram S.J ((S.A b x)⁻¹ * S.Φ (b • x)) ((S.A c x)⁻¹ * S.Φ' (c • x))).toBlocks₁₁ =
        gh.transpose * (gram S.J (S.Φ (u₁ • b • x)) (S.Φ' (u₁ • b • x))).toBlocks₁₁ * gh' ∧
      schurAdj S.J ((S.A b x)⁻¹ * S.Φ (b • x)) ((S.A c x)⁻¹ * S.Φ' (c • x)) =
        (gh.det * gh'.det) •
          ((S.D u₁ (b • x)).transpose * S.τ (u₁ • b • x) * S.D' p (c • x)) := by
  have hy : p • c • x = u₁ • b • x := by rw [← mul_smul, ← mul_smul, hg]
  obtain ⟨gh, yy, hgh, e⟩ := S.A_mul_Φ u₁ hu (b • x) hb
  obtain ⟨gh', yy', hgh', e'⟩ := S.A_mul_Φ' p hp (c • x) hc
  rw [hy] at e'
  have E : S.A (u₁ * b) x * ((S.A b x)⁻¹ * S.Φ (b • x)) =
      S.Φ (u₁ • b • x) * frameChange gh yy (S.D u₁ (b • x)) := by
    rw [S.A_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (S.A_det b x), e]
  have E' : S.A (u₁ * b) x * ((S.A c x)⁻¹ * S.Φ' (c • x)) =
      S.Φ' (u₁ • b • x) * frameChange gh' yy' (S.D' p (c • x)) := by
    rw [hg, S.A_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (S.A_det c x), e']
  refine ⟨gh, gh', hgh, hgh', ?_, ?_⟩
  · rw [← S.gram_A (u₁ * b) x, E, E', gram_frameChange_left, gram_frameChange_right,
      ← Matrix.mul_assoc, toBlocks₁₁_frameChange_mul]
  · rw [← S.schurAdj_A (u₁ * b) x, E, E', schurAdj_frameChange_left, schurAdj_frameChange_right,
      τ, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- Section 3.3: for every pair `(ξ, η)` off the hyperbola `ηξ = 1`, for almost every `x`, the
flags `F(ū_ξ x)` and `F'(u_η x)`, transported to the fibre at `x`, are transverse and their
pairing maps `κ(ū_ξ x)` to `β(u_η x)`. -/
theorem orbit_pair (ξ η : ℝ) (h : 1 - η * ξ ≠ 0) : ∀ᵐ x ∂S.μ,
    IsUnit (gram S.J (S.orbΦ ξ x) (S.orbΦ' η x)).toBlocks₁₁.det ∧
    IsUnit (schurAdj S.J (S.orbΦ ξ x) (S.orbΦ' η x)).det ∧
    (S.κ (SL2.ubarSL ξ • x)).map
      (sphAct (schurAdj S.J (S.orbΦ ξ x) (S.orbΦ' η x)).transpose) = S.β (SL2.uSL η • x) := by
  obtain ⟨η', p, hp, hg⟩ : ∃ (η' : ℝ) (p : SL(2, ℝ)), p.1 0 1 = 0 ∧
      SL2.uSL η' * SL2.ubarSL ξ = p * SL2.uSL η :=
    ⟨_, _, SL2.uSL_mul_ubarSL_mul_uSL_val_01 ξ η h, SL2.uSL_mul_ubarSL_eq ξ η⟩
  have hu : (SL2.uSL η').1 1 0 = 0 := SL2.uSL_lower η'
  -- the three almost everywhere statements
  have Ha : ∀ᵐ x ∂S.μ, (S.κ (SL2.ubarSL ξ • x)).map
      (sphAct (S.D (SL2.uSL η') (SL2.ubarSL ξ • x))) = S.κ (SL2.uSL η' • SL2.ubarSL ξ • x) :=
    (S.pres (SL2.ubarSL ξ)).quasiMeasurePreserving.ae (S.κ_tri _ hu)
  have Hb : ∀ᵐ x ∂S.μ, (S.β (SL2.uSL η • x)).map
      (sphAct (S.E' p (SL2.uSL η • x))) = S.β (p • SL2.uSL η • x) :=
    (S.pres (SL2.uSL η)).quasiMeasurePreserving.ae (S.β_tri p hp)
  have Hc : ∀ᵐ x ∂S.μ,
      IsUnit (gram S.J (S.Φ (SL2.uSL η' • SL2.ubarSL ξ • x))
        (S.Φ' (SL2.uSL η' • SL2.ubarSL ξ • x))).toBlocks₁₁.det ∧
      IsUnit (schurAdj S.J (S.Φ (SL2.uSL η' • SL2.ubarSL ξ • x))
        (S.Φ' (SL2.uSL η' • SL2.ubarSL ξ • x))).det :=
    (S.pres (SL2.ubarSL ξ)).quasiMeasurePreserving.ae
      ((S.pres (SL2.uSL η')).quasiMeasurePreserving.ae S.transverse)
  have Hr : ∀ᵐ x ∂S.μ, SL2.ubarSL ξ • x ∈ S.reg :=
    (S.pres (SL2.ubarSL ξ)).quasiMeasurePreserving.ae S.reg_ae
  have Hr' : ∀ᵐ x ∂S.μ, SL2.uSL η • x ∈ S.reg' :=
    (S.pres (SL2.uSL η)).quasiMeasurePreserving.ae S.reg'_ae
  filter_upwards [Ha, Hb, Hc, Hr, Hr'] with x ha hb hc hr hr'
  have hy : p • SL2.uSL η • x = SL2.uSL η' • SL2.ubarSL ξ • x := by
    rw [← mul_smul, ← mul_smul, hg]
  rw [hy] at hb
  obtain ⟨gh, gh', hgh, hgh', eG, eS⟩ := S.pair_aux x hu hp hg hr hr'
  have hτ : IsUnit (S.τ (SL2.uSL η' • SL2.ubarSL ξ • x)).det := hc.2
  have hgl : IsUnit (S.D (SL2.uSL η') (SL2.ubarSL ξ • x)).det := S.D_det _ hu _
  have hgl' : IsUnit (S.D' p (SL2.uSL η • x)).det := S.D'_det _ hp _
  have hc₀ : gh.det * gh'.det ≠ 0 := mul_ne_zero hgh.ne_zero hgh'.ne_zero
  have hglT : IsUnit (S.D (SL2.uSL η') (SL2.ubarSL ξ • x)).transpose.det := by
    rw [Matrix.det_transpose]
    exact hgl
  have hglT' : IsUnit (S.D' p (SL2.uSL η • x)).transpose.det := by
    rw [Matrix.det_transpose]
    exact hgl'
  have hτT : IsUnit (S.τ (SL2.uSL η' • SL2.ubarSL ξ • x)).transpose.det := by
    rw [Matrix.det_transpose]
    exact hτ
  unfold orbΦ orbΦ'
  refine ⟨?_, ?_, ?_⟩
  · rw [eG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hgh.mul hc.1).mul hgh'
  · rw [eS, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul]
    exact ((isUnit_iff_ne_zero.2 hc₀).pow _).mul ((hglT.mul hτ).mul hgl')
  · have hM : IsUnit ((S.τ (SL2.uSL η' • SL2.ubarSL ξ • x)).transpose *
        S.D (SL2.uSL η') (SL2.ubarSL ξ • x)).det := by
      rw [Matrix.det_mul]
      exact hτT.mul hgl
    have hM' : IsUnit ((S.D' p (SL2.uSL η • x)).transpose *
        ((S.τ (SL2.uSL η' • SL2.ubarSL ξ • x)).transpose *
          S.D (SL2.uSL η') (SL2.ubarSL ξ • x))).det := by
      rw [Matrix.det_mul]
      exact hglT'.mul hM
    have h1 : (S.D' p (SL2.uSL η • x)).transpose * S.E' p (SL2.uSL η • x) = 1 := by
      rw [E', ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hgl', Matrix.transpose_one]
    have hid : sphAct (1 : Matrix (Fin k) (Fin k) ℝ) = id := funext sphAct_one
    rw [eS, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, map_sphAct_smul (S.κ_symm _) hc₀ hM',
      ← map_map_sphAct _ hglT' hM, ← map_map_sphAct _ hτT hgl, ha]
    change (S.β (SL2.uSL η' • SL2.ubarSL ξ • x)).map _ = _
    rw [← hb, map_map_sphAct _ hglT' (S.E'_det p hp _), h1, hid, Measure.map_id]

/-- The conclusion of `orbit_pair`, as a predicate of the point and of the pair of parameters. -/
private def PairProp (x : Ω) (p : ℝ × ℝ) : Prop :=
  IsUnit (gram S.J (S.orbΦ p.1 x) (S.orbΦ' p.2 x)).toBlocks₁₁.det ∧
  IsUnit (schurAdj S.J (S.orbΦ p.1 x) (S.orbΦ' p.2 x)).det ∧
  (S.κ (SL2.ubarSL p.1 • x)).map
    (sphAct (schurAdj S.J (S.orbΦ p.1 x) (S.orbΦ' p.2 x)).transpose) = S.β (SL2.uSL p.2 • x)

/-- The conclusion of `orbit_pair` is a measurable condition on the point and the parameters. -/
private lemma measurableSet_pairProp :
    MeasurableSet {q : Ω × (ℝ × ℝ) | S.PairProp q.1 q.2} := by
  have hπ : Measurable fun q : Ω × (ℝ × ℝ) => (q.2.1, q.1) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hπ' : Measurable fun q : Ω × (ℝ × ℝ) => (q.2.2, q.1) :=
    (measurable_snd.comp measurable_snd).prodMk measurable_fst
  have hF : Measurable fun q : Ω × (ℝ × ℝ) => S.orbΦ q.2.1 q.1 := by
    have h := S.measurable_orbΦ.comp hπ
    simp only [Function.comp_def] at h
    exact h
  have hF' : Measurable fun q : Ω × (ℝ × ℝ) => S.orbΦ' q.2.2 q.1 := by
    have h := S.measurable_orbΦ'.comp hπ'
    simp only [Function.comp_def] at h
    exact h
  have hG : Measurable fun q : Ω × (ℝ × ℝ) => gram S.J (S.orbΦ q.2.1 q.1) (S.orbΦ' q.2.2 q.1) :=
    measurable_matrix_mul (measurable_matrix_mul (measurable_matrix_transpose hF)
      measurable_const) hF'
  have h11 : Measurable fun q : Ω × (ℝ × ℝ) =>
      (gram S.J (S.orbΦ q.2.1 q.1) (S.orbΦ' q.2.2 q.1)).toBlocks₁₁ :=
    Measurable.of_eval_matrix _ fun i j => hG.eval_matrix (i := Sum.inl i) (j := Sum.inl j)
  have hd1 : Measurable fun q : Ω × (ℝ × ℝ) =>
      (gram S.J (S.orbΦ q.2.1 q.1) (S.orbΦ' q.2.2 q.1)).toBlocks₁₁.det :=
    measurable_matrix_det h11
  have hT : Measurable fun q : Ω × (ℝ × ℝ) =>
      schurAdj S.J (S.orbΦ q.2.1 q.1) (S.orbΦ' q.2.2 q.1) :=
    measurable_schurAdj S.J hF hF'
  have hd2 : Measurable fun q : Ω × (ℝ × ℝ) =>
      (schurAdj S.J (S.orbΦ q.2.1 q.1) (S.orbΦ' q.2.2 q.1)).det :=
    measurable_matrix_det hT
  have hf : Measurable fun q : Ω × (ℝ × ℝ) => SL2.ubarSL q.2.1 • q.1 := by
    have h := S.meas_ubar.comp hπ
    simp only [Function.comp_def] at h
    exact h
  have hg : Measurable fun q : Ω × (ℝ × ℝ) => SL2.uSL q.2.2 • q.1 := by
    have h := S.meas_u.comp hπ'
    simp only [Function.comp_def] at h
    exact h
  have h3 := measurableSet_map_sphAct_eq S.κ S.βker hf hg (measurable_matrix_transpose hT)
  simp only [βker_apply] at h3
  have e : {q : Ω × (ℝ × ℝ) | S.PairProp q.1 q.2} =
      (fun q : Ω × (ℝ × ℝ) =>
        (gram S.J (S.orbΦ q.2.1 q.1) (S.orbΦ' q.2.2 q.1)).toBlocks₁₁.det) ⁻¹' {0}ᶜ ∩
      ((fun q : Ω × (ℝ × ℝ) =>
        (schurAdj S.J (S.orbΦ q.2.1 q.1) (S.orbΦ' q.2.2 q.1)).det) ⁻¹' {0}ᶜ ∩
      {q : Ω × (ℝ × ℝ) | (S.κ (SL2.ubarSL q.2.1 • q.1)).map
        (sphAct (schurAdj S.J (S.orbΦ q.2.1 q.1) (S.orbΦ' q.2.2 q.1)).transpose) =
          S.β (SL2.uSL q.2.2 • q.1)}) := by
    ext q
    simp only [PairProp, isUnit_iff_ne_zero, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff]
  rw [e]
  exact (hd1 (measurableSet_singleton 0).compl).inter
    ((hd2 (measurableSet_singleton 0).compl).inter h3)

/-- Section 3.3, for almost every pair of parameters: for almost every `x`, the conclusion of
`orbit_pair` holds for almost every pair `(ξ, η)`. -/
theorem orbit_pair_ae : ∀ᵐ x ∂S.μ, ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)),
    IsUnit (gram S.J (S.orbΦ p.1 x) (S.orbΦ' p.2 x)).toBlocks₁₁.det ∧
    IsUnit (schurAdj S.J (S.orbΦ p.1 x) (S.orbΦ' p.2 x)).det ∧
    (S.κ (SL2.ubarSL p.1 • x)).map
      (sphAct (schurAdj S.J (S.orbΦ p.1 x) (S.orbΦ' p.2 x)).transpose) = S.β (SL2.uSL p.2 • x) := by
  -- almost every pair is off the hyperbola `ηξ = 1`
  have hne : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), 1 - p.2 * p.1 ≠ 0 := by
    have hmeas : MeasurableSet {p : ℝ × ℝ | 1 - p.2 * p.1 ≠ 0} :=
      (measurable_const.sub (measurable_snd.mul measurable_fst)) (measurableSet_singleton 0).compl
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    refine ae_of_all _ fun ξ => ?_
    filter_upwards [(Set.countable_singleton ξ⁻¹).ae_notMem (volume : Measure ℝ)] with η hη h0
    exact hη (eq_inv_of_mul_eq_one_left (by linarith))
  have H : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ᵐ x ∂S.μ,
      S.PairProp x p := by
    filter_upwards [hne] with p hp using S.orbit_pair p.1 p.2 hp
  exact (Measure.ae_ae_comm (μ := S.μ) (ν := (volume : Measure ℝ).prod (volume : Measure ℝ))
    (p := S.PairProp) S.measurableSet_pairProp).2 H

include S in
/-- **Sections 3.2–3.4 (abstract form of Theorem 1.11)**: in the setting `SimplicitySetup`, the
quotient `L/H` has dimension at most one. -/
theorem multiplicity_one : k ≤ 1 := by
  by_contra hk1
  have hk : 2 ≤ k := by omega
  obtain ⟨x, hstar, hdense, hdense'⟩ :=
    (Filter.Eventually.and S.orbit_pair_ae
      (Filter.Eventually.and S.frameDense_orbΦ S.frameDense_orbΦ')).exists
  have hne : (volume : Measure ℝ) ≠ 0 := NeZero.ne _
  refine four_flags hk S.J_anti (volume : Measure ℝ) (volume : Measure ℝ) hne hne
    (fun ξ => S.orbΦ ξ x) (fun η => S.orbΦ' η x)
    (ae_of_all _ fun ξ => S.orbΦ_iso ξ x) (ae_of_all _ fun η => S.orbΦ'_iso η x)
    (fun ξ => (S.κ (SL2.ubarSL ξ • x)).map Subtype.val)
    (fun η => (S.β (SL2.uSL η • x)).map Subtype.val)
    (ae_of_all _ fun ξ => ⟨isProbabilityMeasure_map_val _, map_val_singleton_zero _⟩)
    ?_ hdense hdense'
  filter_upwards [hstar] with p hp
  refine ⟨hp.1, hp.2.1, projMap_of_map_sphAct ?_ hp.2.2⟩
  rw [Matrix.det_transpose]
  exact hp.2.1

end SimplicitySetup

end RationalBilliards
