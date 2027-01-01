/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.FrameDenseHull
import RationalBilliards.Sec04_Walks.FrameForm
import RationalBilliards.Sec03_Simplicity.Basic
import RationalBilliards.Sec03_Simplicity.Orbit

/-!
# Lemma 3.4: Zariski density of the flags along a group orbit

For almost every `x`, the family of backward flags `ξ ↦ orbΦ ξ x` along the `ū`-orbit of `x`
(transported to the fibre at `x`), and the family of forward flags `η ↦ orbΦ' η x` along the
`u`-orbit, are Zariski dense in the variety of isotropic flags (`frameDense_orbΦ`,
`frameDense_orbΦ'`).

The idea: the family at `g x` is the image under the cocycle `A g x` of the family at `x`,
reparametrised by a Möbius map and up to changes of adapted frames (`orbΦ_smul`, `orbΦ'_smul`):
an element `ū_ξ g` with nonzero lower right entry factors as `p ū_ξ'` with `p` upper triangular,
and the backward flag is equivariant under upper triangular elements on the regular set `reg`.
This is used at points `x` of `orbReg` (the `ū`-orbit of `x` lies in `reg` for almost every
parameter), a conull set by Fubini (`orbReg_ae`) which is invariant under the whole group
because Möbius maps preserve Lebesgue null sets (`orbReg_smul`).  Möbius maps pull Lebesgue
null sets back to null sets, so the spaces of polynomials vanishing along the families are
equivariant under the cocycle.  These spaces are the kernels of the measurable family of forms
`frameForm`, so by the computation of the algebraic hull (`SimplicitySetup.hull`) they are
invariant under the symplectic group, and `frameDense_of_symplectic_invariant` applies.
-/

open MeasureTheory
open scoped MatrixGroups

namespace RationalBilliards

/-! ### Möbius maps pull null sets back to null sets -/

/-- For a Möbius map `ξ ↦ (α ξ + β) / (γ ξ + δ)` with `α δ - β γ = 1`, the set where the
denominator vanishes is Lebesgue null, and the preimage of a null set is null. -/
private lemma mobius_null {α β γ δ : ℝ} (hdet : α * δ - β * γ = 1) :
    volume {ξ : ℝ | γ * ξ + δ = 0} = 0 ∧ ∀ s : Set ℝ, volume s = 0 →
      volume ((fun ξ : ℝ => (α * ξ + β) / (γ * ξ + δ)) ⁻¹' s) = 0 := by
  have h0 : volume {ξ : ℝ | γ * ξ + δ = 0} = 0 := by
    refine Set.Subsingleton.measure_zero (fun ξ hξ ξ' hξ' => ?_) _
    have h1 : γ * ξ + δ = 0 := hξ
    have h2 : γ * ξ' + δ = 0 := hξ'
    have hγ : γ ≠ 0 := by
      rintro rfl
      have hδ : δ = 0 := by linarith
      rw [hδ] at hdet
      linarith
    have h3 : γ * (ξ - ξ') = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h hγ
    · linarith
  refine ⟨h0, fun s hs => ?_⟩
  -- the inverse Möbius map
  have himg : volume ((fun ζ : ℝ => (δ * ζ - β) / (-γ * ζ + α)) ''
      (s ∩ {ζ | -γ * ζ + α ≠ 0})) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume ?_
      (measure_mono_null Set.inter_subset_left hs)
    intro ζ hζ
    have hnum : DifferentiableAt ℝ (fun ζ : ℝ => δ * ζ - β) ζ := by fun_prop
    have hden : DifferentiableAt ℝ (fun ζ : ℝ => -γ * ζ + α) ζ := by fun_prop
    exact (hnum.div hden hζ.2).differentiableWithinAt
  refine measure_mono_null ?_ (measure_union_null h0 himg)
  intro ξ hξ
  by_cases hd : γ * ξ + δ = 0
  · exact Or.inl hd
  · right
    have hden : -γ * ((α * ξ + β) / (γ * ξ + δ)) + α = 1 / (γ * ξ + δ) := by
      rw [eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]
      linear_combination hdet
    have hnum : δ * ((α * ξ + β) / (γ * ξ + δ)) - β = ξ / (γ * ξ + δ) := by
      rw [eq_div_iff hd, sub_mul, mul_assoc, div_mul_cancel₀ _ hd]
      linear_combination ξ * hdet
    refine ⟨(α * ξ + β) / (γ * ξ + δ), ⟨hξ, ?_⟩, ?_⟩
    · show -γ * ((α * ξ + β) / (γ * ξ + δ)) + α ≠ 0
      rw [hden]
      exact one_div_ne_zero hd
    · show (δ * ((α * ξ + β) / (γ * ξ + δ)) - β) / (-γ * ((α * ξ + β) / (γ * ξ + δ)) + α) = ξ
      rw [hden, hnum, div_div_div_cancel_right₀ hd, div_one]

/-! ### Entries of `ū_ξ g` and `u_η g` -/

namespace SL2

lemma ubarSL_mul_val_10 (ξ : ℝ) (g : SL(2, ℝ)) :
    (ubarSL ξ * g).1 1 0 = g.1 0 0 * ξ + g.1 1 0 := by
  change (ubar ξ * g.1) 1 0 = _
  simp [ubar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma ubarSL_mul_val_11 (ξ : ℝ) (g : SL(2, ℝ)) :
    (ubarSL ξ * g).1 1 1 = g.1 0 1 * ξ + g.1 1 1 := by
  change (ubar ξ * g.1) 1 1 = _
  simp [ubar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma uSL_mul_val_00 (η : ℝ) (g : SL(2, ℝ)) :
    (uSL η * g).1 0 0 = g.1 1 0 * η + g.1 0 0 := by
  change (u η * g.1) 0 0 = _
  simp [u, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, add_comm]

lemma uSL_mul_val_01 (η : ℝ) (g : SL(2, ℝ)) :
    (uSL η * g).1 0 1 = g.1 1 1 * η + g.1 0 1 := by
  change (u η * g.1) 0 1 = _
  simp [u, Matrix.mul_apply, Fin.sum_univ_two, mul_comm, add_comm]

/-- `h ū_{-ξ'}` is upper triangular for `ξ' = h₁₀ / h₁₁`. -/
private lemma mul_ubarSL_val_10 (h : SL(2, ℝ)) (h11 : h.1 1 1 ≠ 0) :
    (h * ubarSL (-(h.1 1 0 / h.1 1 1))).1 1 0 = 0 := by
  change (h.1 * ubar (-(h.1 1 0 / h.1 1 1))) 1 0 = 0
  simp [ubar, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- `h u_{-η'}` is lower triangular for `η' = h₀₁ / h₀₀`. -/
private lemma mul_uSL_val_01 (h : SL(2, ℝ)) (h00 : h.1 0 0 ≠ 0) :
    (h * uSL (-(h.1 0 1 / h.1 0 0))).1 0 1 = 0 := by
  change (h.1 * u (-(h.1 0 1 / h.1 0 0))) 0 1 = 0
  simp [u, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

end SL2

namespace SimplicitySetup

variable {N m k : ℕ} {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
  (S : SimplicitySetup Ω N m k)

/-! ### Basic properties of the orbit families -/

lemma A_inv (g : SL(2, ℝ)) (x : Ω) : (S.A g x)⁻¹ = S.A g⁻¹ (g • x) :=
  Matrix.inv_eq_left_inv (S.A_inv_mul g x)

lemma measurable_orbΦ : Measurable fun p : ℝ × Ω => S.orbΦ p.1 p.2 :=
  measurable_matrix_mul (measurable_matrix_inv S.A_meas_ubar) (S.Φ_meas.comp S.meas_ubar)

lemma measurable_orbΦ' : Measurable fun p : ℝ × Ω => S.orbΦ' p.1 p.2 :=
  measurable_matrix_mul (measurable_matrix_inv S.A_meas_u) (S.Φ'_meas.comp S.meas_u)

/-- The inverse of the cocycle maps isotropic frames to isotropic frames. -/
private lemma isotropic_A_inv_mul (g : SL(2, ℝ)) (x : Ω)
    {Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hΨ : Isotropic S.J Ψ) :
    Isotropic S.J ((S.A g x)⁻¹ * Ψ) := by
  have h := S.gram_A g⁻¹ (g • x) Ψ Ψ
  rw [← S.A_inv] at h
  exact h.trans hΨ

/-- The inverse of the cocycle maps frames with independent columns to such frames. -/
private lemma injective_A_inv_mul (g : SL(2, ℝ)) (x : Ω)
    {Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hΨ : Function.Injective Ψ.mulVec) :
    Function.Injective ((S.A g x)⁻¹ * Ψ).mulVec := by
  intro v w hvw
  apply hΨ
  have h := congrArg (S.A g x).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (S.A_det g x),
    Matrix.one_mul] using h

lemma orbΦ_iso (ξ : ℝ) (x : Ω) : Isotropic S.J (S.orbΦ ξ x) :=
  S.isotropic_A_inv_mul _ x (S.Φ_iso _)

lemma orbΦ'_iso (η : ℝ) (x : Ω) : Isotropic S.J (S.orbΦ' η x) :=
  S.isotropic_A_inv_mul _ x (S.Φ'_iso _)

lemma orbΦ_inj (ξ : ℝ) (x : Ω) : Function.Injective (S.orbΦ ξ x).mulVec :=
  S.injective_A_inv_mul _ x (S.Φ_inj _)

lemma orbΦ'_inj (η : ℝ) (x : Ω) : Function.Injective (S.orbΦ' η x).mulVec :=
  S.injective_A_inv_mul _ x (S.Φ'_inj _)

/-! ### Equivariance of the orbit families -/

/-- If `u g = p q` and the family of frames `Ψ` is equivariant under `p` at the point `q x`,
then the frame `Ψ (u g x)` transported by `u` to the fibre at `g x` is, up to a change of adapted
frame, the image under `A g x` of the frame `Ψ (q x)` transported by `q` to the fibre at `x`. -/
private lemma orb_smul_aux (Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) {u g p q : SL(2, ℝ)}
    (hfac : u * g = p * q) (x : Ω)
    (hp : ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A p (q • x) * Ψ (q • x) = Ψ (p • q • x) * frameChange gh y gl) :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      (S.A u (g • x))⁻¹ * Ψ (u • g • x) =
        S.A g x * ((S.A q x)⁻¹ * Ψ (q • x)) * frameChange gh y gl := by
  obtain ⟨gh, y, gl, hgh, hgl, e⟩ := hp
  have hpt : u • g • x = p • q • x := by rw [← mul_smul, hfac, mul_smul]
  have hmul : S.A u (g • x) * S.A g x = S.A p (q • x) * S.A q x := by
    rw [← S.A_mul, hfac, S.A_mul]
  have hmid : gh * -(gh⁻¹ * y * gl⁻¹) + y * gl⁻¹ = 0 := by
    rw [Matrix.mul_neg, Matrix.mul_assoc gh⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ hgh,
      neg_add_cancel]
  have hinv : frameChange gh y gl * frameChange gh⁻¹ (-(gh⁻¹ * y * gl⁻¹)) gl⁻¹ = 1 := by
    rw [frameChange_mul, hmid, Matrix.mul_nonsing_inv _ hgh, Matrix.mul_nonsing_inv _ hgl,
      frameChange_one]
  have e1 : (S.A u (g • x))⁻¹ * S.A p (q • x) = S.A g x * (S.A q x)⁻¹ := by
    calc (S.A u (g • x))⁻¹ * S.A p (q • x)
        = (S.A u (g • x))⁻¹ * (S.A p (q • x) * S.A q x) * (S.A q x)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ (S.A_det q x)]
      _ = S.A g x * (S.A q x)⁻¹ := by
          rw [← hmul, Matrix.nonsing_inv_mul_cancel_left _ _ (S.A_det u (g • x))]
  have e2 : Ψ (p • q • x) =
      S.A p (q • x) * Ψ (q • x) * frameChange gh⁻¹ (-(gh⁻¹ * y * gl⁻¹)) gl⁻¹ := by
    rw [e, Matrix.mul_assoc, hinv, Matrix.mul_one]
  refine ⟨gh⁻¹, -(gh⁻¹ * y * gl⁻¹), gl⁻¹, Matrix.isUnit_nonsing_inv_det _ hgh,
    Matrix.isUnit_nonsing_inv_det _ hgl, ?_⟩
  rw [hpt, e2]
  simp only [← Matrix.mul_assoc]
  rw [e1]

/-- The orbit family of backward flags at `g x` is the image under the cocycle of the orbit
family at `x`, reparametrised by a Möbius map. -/
lemma orbΦ_smul (g : SL(2, ℝ)) (ξ : ℝ) (hξ : (SL2.ubarSL ξ * g).1 1 1 ≠ 0) (x : Ω)
    (hq : SL2.ubarSL ((SL2.ubarSL ξ * g).1 1 0 / (SL2.ubarSL ξ * g).1 1 1) • x ∈ S.reg) :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.orbΦ ξ (g • x) = S.A g x *
        S.orbΦ ((SL2.ubarSL ξ * g).1 1 0 / (SL2.ubarSL ξ * g).1 1 1) x * frameChange gh y gl := by
  have hfac : SL2.ubarSL ξ * g =
      (SL2.ubarSL ξ * g *
        SL2.ubarSL (-((SL2.ubarSL ξ * g).1 1 0 / (SL2.ubarSL ξ * g).1 1 1))) *
      SL2.ubarSL ((SL2.ubarSL ξ * g).1 1 0 / (SL2.ubarSL ξ * g).1 1 1) := by
    rw [mul_assoc (SL2.ubarSL ξ * g), SL2.ubarSL_mul, neg_add_cancel, SL2.ubarSL_zero, mul_one]
  exact S.orb_smul_aux S.Φ hfac x (S.Φ_tri _ (SL2.mul_ubarSL_val_10 _ hξ) _ hq)

/-- The orbit family of forward flags at `g x` is the image under the cocycle of the orbit
family at `x`, reparametrised by a Möbius map. -/
lemma orbΦ'_smul (g : SL(2, ℝ)) (η : ℝ) (hη : (SL2.uSL η * g).1 0 0 ≠ 0) (x : Ω)
    (hq : SL2.uSL ((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0) • x ∈ S.reg') :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.orbΦ' η (g • x) = S.A g x *
        S.orbΦ' ((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0) x * frameChange gh y gl := by
  have hfac : SL2.uSL η * g =
      (SL2.uSL η * g * SL2.uSL (-((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0))) *
      SL2.uSL ((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0) := by
    rw [mul_assoc (SL2.uSL η * g), SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, mul_one]
  exact S.orb_smul_aux S.Φ' hfac x (S.Φ'_tri _ (SL2.mul_uSL_val_01 _ hη) _ hq)

/-! ### Points whose orbit families are defined almost everywhere -/

/-- The points `x` such that the backward flag is defined at `ū_ξ x` for almost every `ξ`. -/
def orbReg : Set Ω := {x | ∀ᵐ ξ : ℝ, SL2.ubarSL ξ • x ∈ S.reg}

/-- The points `x` such that the forward flag is defined at `u_η x` for almost every `η`. -/
def orbReg' : Set Ω := {x | ∀ᵐ η : ℝ, SL2.uSL η • x ∈ S.reg'}

/-- By Fubini, almost every point is in `orbReg`. -/
lemma orbReg_ae : ∀ᵐ x ∂S.μ, x ∈ S.orbReg := by
  have hmeas : MeasurableSet {q : Ω × ℝ | SL2.ubarSL q.2 • q.1 ∈ S.reg} := by
    have h := S.meas_ubar.comp (measurable_snd.prodMk measurable_fst :
      Measurable fun q : Ω × ℝ => (q.2, q.1))
    exact h S.reg_meas
  have H : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ᵐ x ∂S.μ, SL2.ubarSL ξ • x ∈ S.reg :=
    ae_of_all _ fun ξ => (S.pres (SL2.ubarSL ξ)).quasiMeasurePreserving.ae S.reg_ae
  exact (Measure.ae_ae_comm (μ := S.μ) (ν := (volume : Measure ℝ))
    (p := fun x ξ => SL2.ubarSL ξ • x ∈ S.reg) hmeas).2 H

/-- By Fubini, almost every point is in `orbReg'`. -/
lemma orbReg'_ae : ∀ᵐ x ∂S.μ, x ∈ S.orbReg' := by
  have hmeas : MeasurableSet {q : Ω × ℝ | SL2.uSL q.2 • q.1 ∈ S.reg'} := by
    have h := S.meas_u.comp (measurable_snd.prodMk measurable_fst :
      Measurable fun q : Ω × ℝ => (q.2, q.1))
    exact h S.reg'_meas
  have H : ∀ᵐ η ∂(volume : Measure ℝ), ∀ᵐ x ∂S.μ, SL2.uSL η • x ∈ S.reg' :=
    ae_of_all _ fun η => (S.pres (SL2.uSL η)).quasiMeasurePreserving.ae S.reg'_ae
  exact (Measure.ae_ae_comm (μ := S.μ) (ν := (volume : Measure ℝ))
    (p := fun x η => SL2.uSL η • x ∈ S.reg') hmeas).2 H

/-- At a point of `orbReg`, the backward flag is defined at `ū_{ρ ξ} x` for almost every `ξ`,
for every Möbius map `ρ`. -/
private lemma ae_mobius_mem_reg {x : Ω} (hx : x ∈ S.orbReg) {α β γ δ : ℝ}
    (hdet : α * δ - β * γ = 1) :
    ∀ᵐ ξ : ℝ, SL2.ubarSL ((α * ξ + β) / (γ * ξ + δ)) • x ∈ S.reg := by
  have hx' : volume {ξ : ℝ | ¬ SL2.ubarSL ξ • x ∈ S.reg} = 0 := ae_iff.1 hx
  exact ae_iff.2 ((mobius_null hdet).2 _ hx')

/-- At a point of `orbReg'`, the forward flag is defined at `u_{ρ η} x` for almost every `η`,
for every Möbius map `ρ`. -/
private lemma ae_mobius_mem_reg' {x : Ω} (hx : x ∈ S.orbReg') {α β γ δ : ℝ}
    (hdet : α * δ - β * γ = 1) :
    ∀ᵐ η : ℝ, SL2.uSL ((α * η + β) / (γ * η + δ)) • x ∈ S.reg' := by
  have hx' : volume {η : ℝ | ¬ SL2.uSL η • x ∈ S.reg'} = 0 := ae_iff.1 hx
  exact ae_iff.2 ((mobius_null hdet).2 _ hx')

/-- `orbReg` is invariant under the whole group: `ū_ξ g = p ū_{ξ'}` with `p` upper triangular
and `ξ'` a Möbius function of `ξ`, and `reg` is invariant under the upper triangular group. -/
lemma orbReg_smul (g : SL(2, ℝ)) {x : Ω} (hx : x ∈ S.orbReg) : g • x ∈ S.orbReg := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 1 0 * g.1 0 1 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    linarith
  have hae : ∀ᵐ ξ : ℝ, g.1 0 1 * ξ + g.1 1 1 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using (mobius_null hdet).1
  show ∀ᵐ ξ : ℝ, SL2.ubarSL ξ • g • x ∈ S.reg
  filter_upwards [hae, S.ae_mobius_mem_reg hx hdet] with ξ hξ hq
  have h11 : (SL2.ubarSL ξ * g).1 1 1 ≠ 0 := by rwa [SL2.ubarSL_mul_val_11]
  have hq' : SL2.ubarSL ((SL2.ubarSL ξ * g).1 1 0 / (SL2.ubarSL ξ * g).1 1 1) • x ∈ S.reg := by
    rw [SL2.ubarSL_mul_val_10, SL2.ubarSL_mul_val_11]
    exact hq
  have hfac : SL2.ubarSL ξ * g =
      (SL2.ubarSL ξ * g *
        SL2.ubarSL (-((SL2.ubarSL ξ * g).1 1 0 / (SL2.ubarSL ξ * g).1 1 1))) *
      SL2.ubarSL ((SL2.ubarSL ξ * g).1 1 0 / (SL2.ubarSL ξ * g).1 1 1) := by
    rw [mul_assoc (SL2.ubarSL ξ * g), SL2.ubarSL_mul, neg_add_cancel, SL2.ubarSL_zero, mul_one]
  rw [← mul_smul, hfac, mul_smul]
  exact S.reg_tri _ (SL2.mul_ubarSL_val_10 _ h11) hq'

/-- `orbReg'` is invariant under the whole group. -/
lemma orbReg'_smul (g : SL(2, ℝ)) {x : Ω} (hx : x ∈ S.orbReg') : g • x ∈ S.orbReg' := by
  have hdet : g.1 1 1 * g.1 0 0 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    linarith
  have hae : ∀ᵐ η : ℝ, g.1 1 0 * η + g.1 0 0 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using (mobius_null hdet).1
  show ∀ᵐ η : ℝ, SL2.uSL η • g • x ∈ S.reg'
  filter_upwards [hae, S.ae_mobius_mem_reg' hx hdet] with η hη hq
  have h00 : (SL2.uSL η * g).1 0 0 ≠ 0 := by rwa [SL2.uSL_mul_val_00]
  have hq' : SL2.uSL ((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0) • x ∈ S.reg' := by
    rw [SL2.uSL_mul_val_01, SL2.uSL_mul_val_00]
    exact hq
  have hfac : SL2.uSL η * g =
      (SL2.uSL η * g * SL2.uSL (-((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0))) *
      SL2.uSL ((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0) := by
    rw [mul_assoc (SL2.uSL η * g), SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, mul_one]
  rw [← mul_smul, hfac, mul_smul]
  exact S.reg'_tri _ (SL2.mul_uSL_val_01 _ h00) hq'

/-! ### Equivariance of the vanishing sets -/

/-- If `Ψ ↦ f (A g x * Ψ)` vanishes along the orbit family at `x`, then `f` vanishes along the
orbit family at `g x`. -/
lemma mem_vanishSet_orbΦ_smul (g : SL(2, ℝ)) (x : Ω) (hx : x ∈ S.orbReg)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ)
    (hf : frameSubst (S.A g x) f ∈ vanishSet (volume : Measure ℝ) (fun ξ => S.orbΦ ξ x)) :
    f ∈ vanishSet (volume : Measure ℝ) (fun ξ => S.orbΦ ξ (g • x)) := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 1 0 * g.1 0 1 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    linarith
  obtain ⟨h0, hρ⟩ := mobius_null hdet
  refine mem_vanishSet_of_reparam volume _ _ (S.A g x)
    (fun ξ => (g.1 0 0 * ξ + g.1 1 0) / (g.1 0 1 * ξ + g.1 1 1)) hρ ?_ hf
  have hae : ∀ᵐ ξ : ℝ, g.1 0 1 * ξ + g.1 1 1 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using h0
  filter_upwards [hae, S.ae_mobius_mem_reg hx hdet] with ξ hξ hq
  have h := S.orbΦ_smul g ξ (by rwa [SL2.ubarSL_mul_val_11]) x
    (by rw [SL2.ubarSL_mul_val_10, SL2.ubarSL_mul_val_11]; exact hq)
  rwa [SL2.ubarSL_mul_val_10, SL2.ubarSL_mul_val_11] at h

/-- If `Ψ ↦ f (A g x * Ψ)` vanishes along the orbit family at `x`, then `f` vanishes along the
orbit family at `g x`. -/
lemma mem_vanishSet_orbΦ'_smul (g : SL(2, ℝ)) (x : Ω) (hx : x ∈ S.orbReg')
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ)
    (hf : frameSubst (S.A g x) f ∈ vanishSet (volume : Measure ℝ) (fun η => S.orbΦ' η x)) :
    f ∈ vanishSet (volume : Measure ℝ) (fun η => S.orbΦ' η (g • x)) := by
  have hdet : g.1 1 1 * g.1 0 0 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    linarith
  obtain ⟨h0, hρ⟩ := mobius_null hdet
  refine mem_vanishSet_of_reparam volume _ _ (S.A g x)
    (fun η => (g.1 1 1 * η + g.1 0 1) / (g.1 1 0 * η + g.1 0 0)) hρ ?_ hf
  have hae : ∀ᵐ η : ℝ, g.1 1 0 * η + g.1 0 0 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using h0
  filter_upwards [hae, S.ae_mobius_mem_reg' hx hdet] with η hη hq
  have h := S.orbΦ'_smul g η (by rwa [SL2.uSL_mul_val_00]) x
    (by rw [SL2.uSL_mul_val_01, SL2.uSL_mul_val_00]; exact hq)
  rwa [SL2.uSL_mul_val_01, SL2.uSL_mul_val_00] at h

/-! ### Lemma 3.4 -/

/-- A measurable family `Ψ ξ x` of isotropic frames, whose vanishing sets are equivariant under
the cocycle on a conull invariant set `G`, is Zariski dense for almost every `x`: by the
computation of the algebraic hull, the vanishing sets are invariant under the symplectic
group. -/
private theorem frameDense_of_vanishSet_equivariant
    (Ψ : ℝ → Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (hΨ : Measurable fun p : ℝ × Ω => Ψ p.1 p.2)
    (hiso : ∀ ξ x, Isotropic S.J (Ψ ξ x)) (hinj : ∀ ξ x, Function.Injective (Ψ ξ x).mulVec)
    (G : Set Ω) (hG : ∀ᵐ x ∂S.μ, x ∈ G) (hGinv : ∀ (g : SL(2, ℝ)) (x : Ω), x ∈ G → g • x ∈ G)
    (hequiv : ∀ (g : SL(2, ℝ)) (x : Ω), x ∈ G → ∀ (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ),
      frameSubst (S.A g x) f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ x) →
        f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ (g • x))) :
    ∀ᵐ x ∂S.μ, FrameDense S.J (volume : Measure ℝ) (fun ξ => Ψ ξ x) := by
  have hiff : ∀ (g : SL(2, ℝ)) (x : Ω), x ∈ G →
      ∀ (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ),
      f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ (g • x)) ↔
        frameSubst (S.A g x) f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ x) := by
    intro g x hx f
    refine ⟨fun hf => ?_, hequiv g x hx f⟩
    have h := hequiv g⁻¹ (g • x) (hGinv g x hx) (frameSubst (S.A g x) f)
    rw [frameSubst_frameSubst, S.A_mul_inv, frameSubst_one, inv_smul_smul] at h
    exact h hf
  have hall : ∀ d : ℕ, ∀ᵐ x ∂S.μ, ∀ σ : Matrix (Fin N) (Fin N) ℝ,
      σ.transpose * S.J * σ = S.J → ∀ f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ,
        f.totalDegree ≤ d → frameForm Ψ x f f = 0 →
          frameForm Ψ x (frameSubst σ f) (frameSubst σ f) = 0 := by
    intro d
    refine S.hull d (fun x => frameForm Ψ x) (measurable_frameForm hΨ)
      (fun x f => frameForm_self_nonneg Ψ x f) (fun x f g => frameForm_symm Ψ x f g) ?_
    intro g _
    filter_upwards [hG] with x hx f _
    rw [frameForm_self_eq_zero_iff hΨ, frameForm_self_eq_zero_iff hΨ]
    exact hiff g x hx f
  filter_upwards [ae_all_iff.2 hall] with x hx
  refine frameDense_of_symplectic_invariant S.J_anti S.J_det volume (NeZero.ne _)
    (fun ξ => Ψ ξ x) (ae_of_all _ fun ξ => hiso ξ x) (ae_of_all _ fun ξ => hinj ξ x) ?_
  intro σ hσ f hf
  rw [← frameForm_self_eq_zero_iff hΨ] at hf ⊢
  exact hx f.totalDegree σ hσ f le_rfl hf

/-- **Lemma 3.4** (for the backward flags along a `ū`-orbit): for almost every `x`, the family
of the backward flags at the points `ū_ξ x`, transported to the fibre at `x`, is Zariski dense
in the variety of isotropic flags. -/
theorem frameDense_orbΦ :
    ∀ᵐ x ∂S.μ, FrameDense S.J (volume : Measure ℝ) (fun ξ => S.orbΦ ξ x) :=
  S.frameDense_of_vanishSet_equivariant (fun ξ x => S.orbΦ ξ x) S.measurable_orbΦ S.orbΦ_iso
    S.orbΦ_inj S.orbReg S.orbReg_ae (fun g _ hx => S.orbReg_smul g hx) S.mem_vanishSet_orbΦ_smul

/-- **Lemma 3.4** (for the forward flags along a `u`-orbit): for almost every `x`, the family
of the forward flags at the points `u_η x`, transported to the fibre at `x`, is Zariski dense
in the variety of isotropic flags. -/
theorem frameDense_orbΦ' :
    ∀ᵐ x ∂S.μ, FrameDense S.J (volume : Measure ℝ) (fun η => S.orbΦ' η x) :=
  S.frameDense_of_vanishSet_equivariant (fun η x => S.orbΦ' η x) S.measurable_orbΦ'
    S.orbΦ'_iso S.orbΦ'_inj S.orbReg' S.orbReg'_ae (fun g _ hx => S.orbReg'_smul g hx)
    S.mem_vanishSet_orbΦ'_smul

end SimplicitySetup

end RationalBilliards
