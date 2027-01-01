/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.HaarToHorocycle

/-!
# Lemma 4.1 on the relative frames

Proof of Lemma 11.5 (tex 4583–4589): "The absolute projection of the essential span contains the
volume lines of all Lagrangians … by the determinant-line argument in the proof of Lemma 4.1". The
projected frames of `N` are equivariant under the lower triangular group (`Qfr_equiv`, Remark 11.3,
tex 4609–4614), which gives the density of the frames (`Thm18.hdense_of_inputs`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace FrameDensity

/-! ### Copies of private auxiliaries of `Sec04_Walks/HullOrbit.lean` -/

private lemma mobius_null2 {α β γ δ : ℝ} (hdet : α * δ - β * γ = 1) :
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

private lemma mul_uSL_val_01_2 (h : SL(2, ℝ)) (h00 : h.1 0 0 ≠ 0) :
    (h * SL2.uSL (-(h.1 0 1 / h.1 0 0))).1 0 1 = 0 := by
  change (h.1 * SL2.u (-(h.1 0 1 / h.1 0 0))) 0 1 = 0
  simp [SL2.u, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

end FrameDensity

namespace HullSetup

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {N m k : ℕ} (H : HullSetup Ω N)

/-- (copy of the private `orb_smul_aux` of `Sec04_Walks/HullOrbit.lean`) -/
private lemma orb_smul_aux2 (Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) {u g p q : SL(2, ℝ)}
    (hfac : u * g = p * q) (x : Ω)
    (hp : ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      H.A p (q • x) * Ψ (q • x) = Ψ (p • q • x) * frameChange gh y gl) :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      (H.A u (g • x))⁻¹ * Ψ (u • g • x) =
        H.A g x * ((H.A q x)⁻¹ * Ψ (q • x)) * frameChange gh y gl := by
  obtain ⟨gh, y, gl, hgh, hgl, e⟩ := hp
  have hpt : u • g • x = p • q • x := by rw [← mul_smul, hfac, mul_smul]
  have hmul : H.A u (g • x) * H.A g x = H.A p (q • x) * H.A q x := by
    rw [← H.A_mul, hfac, H.A_mul]
  have hmid : gh * -(gh⁻¹ * y * gl⁻¹) + y * gl⁻¹ = 0 := by
    rw [Matrix.mul_neg, Matrix.mul_assoc gh⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ hgh,
      neg_add_cancel]
  have hinv : frameChange gh y gl * frameChange gh⁻¹ (-(gh⁻¹ * y * gl⁻¹)) gl⁻¹ = 1 := by
    rw [frameChange_mul, hmid, Matrix.mul_nonsing_inv _ hgh, Matrix.mul_nonsing_inv _ hgl,
      frameChange_one]
  have e1 : (H.A u (g • x))⁻¹ * H.A p (q • x) = H.A g x * (H.A q x)⁻¹ := by
    calc (H.A u (g • x))⁻¹ * H.A p (q • x)
        = (H.A u (g • x))⁻¹ * (H.A p (q • x) * H.A q x) * (H.A q x)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ (H.A_det q x)]
      _ = H.A g x * (H.A q x)⁻¹ := by
          rw [← hmul, Matrix.nonsing_inv_mul_cancel_left _ _ (H.A_det u (g • x))]
  have e2 : Ψ (p • q • x) =
      H.A p (q • x) * Ψ (q • x) * frameChange gh⁻¹ (-(gh⁻¹ * y * gl⁻¹)) gl⁻¹ := by
    rw [e, Matrix.mul_assoc, hinv, Matrix.mul_one]
  refine ⟨gh⁻¹, -(gh⁻¹ * y * gl⁻¹), gl⁻¹, Matrix.isUnit_nonsing_inv_det _ hgh,
    Matrix.isUnit_nonsing_inv_det _ hgl, ?_⟩
  rw [hpt, e2]
  simp only [← Matrix.mul_assoc]
  rw [e1]

/-- **The orbit families at `g x` and at `x`, with equivariance only between good points.**
If `Ψ` is equivariant under the lower triangular group between any two points of `E`
(`y ∈ E`, `p y ∈ E`), and `u_ξ x ∈ E`, `u_ξ g x ∈ E` for almost every `ξ`, then a polynomial `f`
with `f ∘ A(g, x)` vanishing along the orbit family at `x` vanishes along the orbit family at
`g x`.  (Equivariance is used at `u_{η'} x` for the lower triangular `p` with
`u_η g = p u_{η'}`, so `p u_{η'} x = u_η g x`.) -/
theorem mem_vanishSet_orb_smul_ae2 (Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) {E : Set Ω}
    (hequiv : ∀ g : SL(2, ℝ), g.1 0 1 = 0 → ∀ x ∈ E, g • x ∈ E → ∃ gh y gl,
      IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧ IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      H.A g x * Ψ x = Ψ (g • x) * frameChange gh y gl)
    (g : SL(2, ℝ)) (x : Ω) (hx : ∀ᵐ ξ ∂(volume : Measure ℝ), SL2.uSL ξ • x ∈ E)
    (hgx : ∀ᵐ ξ ∂(volume : Measure ℝ), SL2.uSL ξ • g • x ∈ E)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ)
    (hf : frameSubst (H.A g x) f ∈ vanishSet (volume : Measure ℝ) (fun η => H.orb Ψ η x)) :
    f ∈ vanishSet (volume : Measure ℝ) (fun η => H.orb Ψ η (g • x)) := by
  have hdet : g.1 1 1 * g.1 0 0 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    linarith
  obtain ⟨h0, hρ⟩ := FrameDensity.mobius_null2 hdet
  refine mem_vanishSet_of_reparam volume _ _ (H.A g x)
    (fun η => (g.1 1 1 * η + g.1 0 1) / (g.1 1 0 * η + g.1 0 0)) hρ ?_ hf
  have hae : ∀ᵐ η : ℝ, g.1 1 0 * η + g.1 0 0 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using h0
  have hxρ : ∀ᵐ η : ℝ,
      SL2.uSL ((g.1 1 1 * η + g.1 0 1) / (g.1 1 0 * η + g.1 0 0)) • x ∈ E := by
    rw [ae_iff] at hx ⊢
    exact hρ _ hx
  filter_upwards [hae, hxρ, hgx] with η hη hηE hηg
  have hη' : (SL2.uSL η * g).1 0 0 ≠ 0 := by rwa [SL2.uSL_mul_val_00]
  have hfac : SL2.uSL η * g =
      (SL2.uSL η * g * SL2.uSL (-((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0))) *
      SL2.uSL ((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0) := by
    rw [mul_assoc (SL2.uSL η * g), SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, mul_one]
  have hmem : SL2.uSL ((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0) • x ∈ E := by
    rw [SL2.uSL_mul_val_01, SL2.uSL_mul_val_00]
    exact hηE
  have hmem2 : (SL2.uSL η * g * SL2.uSL (-((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0))) •
      SL2.uSL ((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0) • x ∈ E := by
    rw [← mul_smul, ← hfac, mul_smul]
    exact hηg
  have h := H.orb_smul_aux2 Ψ hfac x
    (hequiv _ (FrameDensity.mul_uSL_val_01_2 _ hη') _ hmem hmem2)
  rwa [SL2.uSL_mul_val_01, SL2.uSL_mul_val_00] at h

/-- Density from equivariance of the vanishing sets between points of a conull set `G`, with
isotropy and independence of the frames only for almost every parameter at almost every point
(copy of the private `frameDense_of_vanishSet_equivariant_ae` of `Sec04_Walks/RateConull.lean`,
weakened
hypotheses). -/
private theorem frameDense_of_vanishSet_equivariant_ae2
    (Ψ : ℝ → Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (hΨ : Measurable fun p : ℝ × Ω => Ψ p.1 p.2)
    (hiso : ∀ᵐ x ∂H.μ, ∀ᵐ ξ ∂(volume : Measure ℝ), Isotropic H.J (Ψ ξ x) ∧
      Function.Injective (Ψ ξ x).mulVec)
    {G : Set Ω} (hG : ∀ᵐ x ∂H.μ, x ∈ G)
    (hequiv : ∀ (g : SL(2, ℝ)) (x : Ω), x ∈ G → g • x ∈ G →
      ∀ f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ,
      frameSubst (H.A g x) f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ x) →
        f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ (g • x))) :
    ∀ᵐ x ∂H.μ, FrameDense H.J (volume : Measure ℝ) (fun ξ => Ψ ξ x) := by
  have hiff : ∀ (g : SL(2, ℝ)) (x : Ω), x ∈ G → g • x ∈ G →
      ∀ f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ,
      f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ (g • x)) ↔
        frameSubst (H.A g x) f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ x) := by
    intro g x hx hgx f
    refine ⟨fun hf => ?_, hequiv g x hx hgx f⟩
    have h := hequiv g⁻¹ (g • x) hgx (by rwa [inv_smul_smul]) (frameSubst (H.A g x) f)
    rw [frameSubst_frameSubst, H.A_mul_inv, frameSubst_one, inv_smul_smul] at h
    exact h hf
  have hall : ∀ d : ℕ, ∀ᵐ x ∂H.μ, ∀ σ : Matrix (Fin N) (Fin N) ℝ,
      σ.transpose * H.J * σ = H.J → ∀ f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ,
        f.totalDegree ≤ d → frameForm Ψ x f f = 0 →
          frameForm Ψ x (frameSubst σ f) (frameSubst σ f) = 0 := by
    intro d
    refine H.hull m k d (fun x => frameForm Ψ x) (measurable_frameForm hΨ)
      (fun x f => frameForm_self_nonneg Ψ x f) (fun x f g => frameForm_symm Ψ x f g) ?_
    intro g _
    filter_upwards [hG, (H.pres g).quasiMeasurePreserving.ae hG] with x hx hgx f _
    rw [frameForm_self_eq_zero_iff hΨ, frameForm_self_eq_zero_iff hΨ]
    exact hiff g x hx hgx f
  filter_upwards [ae_all_iff.2 hall, hiso] with x hx hxi
  refine frameDense_of_symplectic_invariant H.J_anti H.J_det volume (NeZero.ne _)
    (fun ξ => Ψ ξ x) (hxi.mono fun ξ h => h.1) (hxi.mono fun ξ h => h.2) ?_
  intro σ hσ f hf
  rw [← frameForm_self_eq_zero_iff hΨ] at hf ⊢
  exact hx f.totalDegree σ hσ f le_rfl hf

/-- The inverse cocycle preserves isotropy (pointwise form of `HullSetup.orb_iso`). -/
lemma isotropic_A_inv_mul2 (g : SL(2, ℝ)) (x : Ω)
    {Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hΨ : Isotropic H.J Ψ) :
    Isotropic H.J ((H.A g x)⁻¹ * Ψ) := by
  have h := H.gram_A g⁻¹ (g • x) Ψ Ψ
  rw [← H.A_inv] at h
  exact h.trans hΨ

/-- The inverse cocycle preserves independence of columns. -/
lemma injective_A_inv_mul2 (g : SL(2, ℝ)) (x : Ω)
    {Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} (hΨ : Function.Injective Ψ.mulVec) :
    Function.Injective ((H.A g x)⁻¹ * Ψ).mulVec := by
  intro v w hvw
  apply hΨ
  have h := congrArg (H.A g x).mulVec hvw
  simpa only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (H.A_det g x),
    Matrix.one_mul] using h

/-- **Lemma 3.4 / Lemma 4.1, density part, in the form needed for Lemma 11.4**: a measurable
family of frames `Q`, isotropic with independent columns at almost every point, and equivariant
under the lower triangular group between any two points of a conull set `E` (no measurability
or invariance of `E`), is Zariski dense along almost every `u`-orbit. -/
theorem frameDense_orb_ae2 (Q : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (hQ : Measurable Q)
    (hiso : ∀ᵐ x ∂H.μ, Isotropic H.J (Q x) ∧ Function.Injective (Q x).mulVec)
    {E : Set Ω} (hE : ∀ᵐ x ∂H.μ, x ∈ E)
    (hequiv : ∀ g : SL(2, ℝ), g.1 0 1 = 0 → ∀ x ∈ E, g • x ∈ E → ∃ gh y gl,
      IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧ IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      H.A g x * Q x = Q (g • x) * frameChange gh y gl) :
    ∀ᵐ x ∂H.μ, FrameDense H.J (volume : Measure ℝ) (fun η => H.orb Q η x) := by
  have hiso' : ∀ᵐ x ∂H.μ, ∀ᵐ ξ ∂(volume : Measure ℝ), Isotropic H.J (H.orb Q ξ x) ∧
      Function.Injective (H.orb Q ξ x).mulVec := by
    filter_upwards [H.ae_ae_uSL_mem (E := {y | Isotropic H.J (Q y) ∧
      Function.Injective (Q y).mulVec}) hiso] with x hx
    filter_upwards [hx] with ξ hξ
    exact ⟨H.isotropic_A_inv_mul2 _ x hξ.1, H.injective_A_inv_mul2 _ x hξ.2⟩
  refine H.frameDense_of_vanishSet_equivariant_ae2 (fun η x => H.orb Q η x)
    (H.measurable_orb hQ) hiso' (G := {x | ∀ᵐ ξ ∂(volume : Measure ℝ), SL2.uSL ξ • x ∈ E})
    (H.ae_ae_uSL_mem hE) (fun g x hx hgx f hf => ?_)
  exact H.mem_vanishSet_orb_smul_ae2 Q hequiv g x hx hgx f hf

end HullSetup

namespace FrameDensity

open Dynamics Moduli Thm18 StratumRel RelDirections StageRelV6 StageRelV7 Top17
open scoped Matrix

/-! ### Linear algebra -/

/-- Two independent `n`-families with the first in the span of the second differ by an
invertible change of coordinates. -/
lemma exists_change {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (v w : Fin n → V)
    (hv : LinearIndependent ℝ v) (hmem : ∀ k, v k ∈ Submodule.span ℝ (Set.range w)) :
    ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P.det ∧ ∀ k, v k = ∑ l, P l k • w l := by
  choose c hc using fun k => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hmem k)
  refine ⟨Matrix.of fun l k => c k l, ?_, fun k => (hc k).symm⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  have hker : ∀ a : Fin n → ℝ, (Matrix.of fun l k => c k l) *ᵥ a = 0 → a = 0 := by
    intro a ha
    have h0 : ∑ k, a k • v k = 0 := by
      calc ∑ k, a k • v k = ∑ k, a k • ∑ l, c k l • w l := by simp only [hc]
        _ = ∑ l, ((Matrix.of fun l k => c k l) *ᵥ a) l • w l := by
          simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.smul_sum, smul_smul,
            Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [mul_comm (a k)]
        _ = 0 := by simp [ha]
    exact funext fun k => Fintype.linearIndependent_iff.1 hv a h0 k
  intro a b hab
  have := hker (a - b) (by rw [Matrix.mulVec_sub, hab, sub_self])
  exact sub_eq_zero.1 this

/-- products with a frame given by columns -/
lemma mul_frameOf {N N' n : ℕ} (M : Matrix (Fin N') (Fin N) ℝ) (X : Fin n → Fin N → ℝ) :
    M * frameOf X = frameOf (fun k => M *ᵥ X k) := by
  ext i (e | k)
  · exact e.elim0
  · simp [frameOf, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- the Gram matrix of a frame given by columns -/
lemma gram_frameOf {N n : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (X : Fin n → Fin N → ℝ)
    (a b : Fin n) : ((frameOf X).transpose * J * frameOf X) (Sum.inr a) (Sum.inr b) =
      X a ⬝ᵥ (J *ᵥ X b) := by
  rw [Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, frameOf, Matrix.of_apply, Sum.elim_inr,
    dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- `|a ⬝ J b| ≤ (∑ |J i j|) ‖a‖ ‖b‖` (sup norms) -/
lemma abs_dot_mulVec_le {N : ℕ} (J : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N → ℝ) :
    |a ⬝ᵥ (J *ᵥ b)| ≤ (∑ i, ∑ j, |J i j|) * ‖a‖ * ‖b‖ := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs (s := Finset.univ) _).trans
    (Finset.sum_le_sum fun i _ => ?_)
  refine (abs_mul _ _).le.trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  have ha : |a i| ≤ ‖a‖ := by simpa using norm_le_pi_norm a i
  have hb : |b j| ≤ ‖b‖ := by simpa using norm_le_pi_norm b j
  calc |a i| * (|J i j| * |b j|) ≤ ‖a‖ * (|J i j| * ‖b‖) := by gcongr
    _ = |J i j| * ‖a‖ * ‖b‖ := by ring

/-- invariance of the pairing under a matrix: `(M a) ⬝ J (M b) = a ⬝ (Mᵀ J M) b` -/
lemma dot_symp {N : ℕ} (M J : Matrix (Fin N) (Fin N) ℝ) (a b : Fin N → ℝ) :
    (M *ᵥ a) ⬝ᵥ (J *ᵥ (M *ᵥ b)) = a ⬝ᵥ ((M.transpose * J * M) *ᵥ b) := by
  rw [Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    show M *ᵥ a = a ᵥ* M.transpose from (Matrix.vecMul_transpose M a).symm,
    Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, Matrix.mul_assoc]

/-- a nonnegative quantity bounded by an exponentially decaying sequence is zero -/
lemma le_zero_of_le_exp {a B δ : ℝ} (hδ : 0 < δ) (h : ∀ k : ℕ, a ≤ B * Real.exp (-(δ * k))) :
    a ≤ 0 := by
  have ht : Tendsto (fun k : ℕ => B * Real.exp (-(δ * k))) atTop (𝓝 (B * 0)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Tendsto.const_mul_atTop hδ tendsto_natCast_atTop_atTop))).const_mul B
  rw [mul_zero] at ht
  exact ge_of_tendsto' ht h

/-- frame density transfers along a cast of the row index -/
lemma frameDense_cast {a b n : ℕ} (h : a = b) (J : Matrix (Fin b) (Fin b) ℝ)
    {Ξ : Type*} [MeasurableSpace Ξ] (lam : Measure Ξ) (X : Ξ → Fin n → Fin b → ℝ)
    (hd : FrameDense J lam (fun ξ => frameOf (X ξ))) :
    FrameDense (Matrix.reindex (finCongr h.symm) (finCongr h.symm) J) lam
      (fun ξ => frameOf (fun k i => X ξ k (Fin.cast h i))) := by
  subst h
  simpa using hd

/-! ### The relative cocycle and the absolute coordinates -/

section Stratum

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)}

/-- the absolute coordinates `π : 𝓑 → B` of the fibre `𝓑 = ℝ^{N-2} ⊕ ℝ^r` (first block) -/
noncomputable def pi0 (G : Cover (g := g) (κ := κ) μ) :
    Vrel G →ₗ[ℝ] (Fin (G.V.N - 2) → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Fin.castAdd G.V.r)

lemma pi0_apply (G : Cover (g := g) (κ := κ) μ) (v : Vrel G) (j : Fin (G.V.N - 2)) :
    pi0 G v j = v (Fin.castAdd G.V.r j) := rfl

lemma norm_pi0_le (G : Cover (g := g) (κ := κ) μ) (v : Vrel G) : ‖pi0 G v‖ ≤ ‖v‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun _ => norm_le_pi_norm v _

/-- the relative cocycle in block form `[[A_B, 0], [C, 1]]` -/
lemma relArel_eq_append (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (x : unitAreaLocus A)
    (v : Vrel G) : relArel G h x v = Fin.append (G.balCocycle h x *ᵥ pi0 G v)
      (G.shearB h x *ᵥ pi0 G v + fun q => v (Fin.natAdd (G.V.N - 2) q)) := by
  rw [relArel_apply]
  conv_lhs => rw [← Fin.append_castAdd_natAdd (f := v)]
  exact extMat_mulVec _ _ _ _

/-- **the absolute projection intertwines the relative cocycle with the cocycle on `B`** -/
lemma pi0_relArel (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (x : unitAreaLocus A)
    (v : Vrel G) : pi0 G (relArel G h x v) = G.balCocycle h x *ᵥ pi0 G v := by
  funext i
  rw [pi0_apply, relArel_eq_append, Fin.append_left]

/-- the relative cocycle fixes the kernel `K` (vectors with vanishing absolute part) -/
lemma relArel_of_pi0_eq_zero (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ))
    (x : unitAreaLocus A) {v : Vrel G} (hv : pi0 G v = 0) : relArel G h x v = v := by
  rw [relArel_eq_append, hv, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add]
  conv_rhs => rw [← Fin.append_castAdd_natAdd (f := v)]
  congr 1
  funext i
  exact (congrFun hv i).symm

lemma isUnit_det_balCocycle (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ))
    (x : unitAreaLocus A) : IsUnit (G.balCocycle h x).det := by
  have e := G.balCocycle_mul h⁻¹ h x
  rw [inv_mul_cancel, G.balCocycle_one] at e
  have := congrArg Matrix.det e
  rw [Matrix.det_mul, Matrix.det_one] at this
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact this.symm)

lemma pi0_relArel_symm (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (x : unitAreaLocus A)
    (v : Vrel G) : pi0 G ((relArel G h x).symm v) = (G.balCocycle h x)⁻¹ *ᵥ pi0 G v := by
  conv_rhs => rw [← (relArel G h x).apply_symm_apply v, pi0_relArel]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_det_balCocycle G h x),
    Matrix.one_mulVec]

/-- vectors of the forward contracting space with vanishing absolute part vanish (`K` is fixed
by the cocycle, so does not decay) -/
lemma eq_zero_of_mem_fwdSub (G : Cover (g := g) (κ := κ) μ) {x : unitAreaLocus A}
    {v : Vrel G} (hv : v ∈ fwdSub G x) (h0 : pi0 G v = 0) : v = 0 := by
  obtain ⟨δ, hδ, C, hC⟩ := mem_fwdSub.1 hv
  have h : ‖v‖ ≤ 0 := le_zero_of_le_exp hδ fun k => by
    have := hC k
    rwa [relArel_of_pi0_eq_zero G _ x h0] at this
  exact norm_le_zero_iff.1 h

/-- **the absolute projection of the forward contracting space is isotropic** for `J_B`: the
pairing is invariant (`balCocycle_symp`) and bounded by the product of two decaying norms -/
lemma pi0_isotropic (G : Cover (g := g) (κ := κ) μ) {x : unitAreaLocus A} {v w : Vrel G}
    (hv : v ∈ fwdSub G x) (hw : w ∈ fwdSub G x) : pi0 G v ⬝ᵥ (G.V.Jb *ᵥ pi0 G w) = 0 := by
  obtain ⟨δ, hδ, C, hC⟩ := mem_fwdSub.1 hv
  obtain ⟨δ', hδ', C', hC'⟩ := mem_fwdSub.1 hw
  set S := ∑ i, ∑ j, |G.V.Jb i j|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hinv : ∀ k : ℕ, pi0 G v ⬝ᵥ (G.V.Jb *ᵥ pi0 G w) =
      pi0 G (relArel G (SL2.aSL k) x v) ⬝ᵥ (G.V.Jb *ᵥ pi0 G (relArel G (SL2.aSL k) x w)) := by
    intro k
    rw [pi0_relArel, pi0_relArel]
    rw [dot_symp, G.balCocycle_symp]
  have hb : ∀ k : ℕ, |pi0 G v ⬝ᵥ (G.V.Jb *ᵥ pi0 G w)| ≤
      S * |C| * |C'| * Real.exp (-(δ * k)) := by
    intro k
    rw [hinv k]
    refine (abs_dot_mulVec_le _ _ _).trans ?_
    have h1 : ‖pi0 G (relArel G (SL2.aSL k) x v)‖ ≤ |C| * Real.exp (-(δ * k)) :=
      (norm_pi0_le G _).trans ((hC k).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.exp_pos _).le))
    have h2 : ‖pi0 G (relArel G (SL2.aSL k) x w)‖ ≤ |C'| :=
      (norm_pi0_le G _).trans ((hC' k).trans ((mul_le_mul_of_nonneg_right (le_abs_self C')
        (Real.exp_pos _).le).trans (mul_le_of_le_one_right (abs_nonneg _)
          (Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) k; nlinarith)))))
    calc S * ‖pi0 G (relArel G (SL2.aSL k) x v)‖ * ‖pi0 G (relArel G (SL2.aSL k) x w)‖
        ≤ S * (|C| * Real.exp (-(δ * k))) * |C'| := by gcongr
      _ = S * |C| * |C'| * Real.exp (-(δ * k)) := by ring
  exact abs_nonpos_iff.1 (le_zero_of_le_exp hδ hb)

/-! ### The projected frames of the forward contracting space -/

/-- **the projected frame of `N`**: the frame of `B` with columns `π N_y` (a basis of `N_y` at
regular points) -/
noncomputable def Qfr (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (y : unitAreaLocus A) :
    Matrix (Fin (G.V.N - 2)) (Fin 0 ⊕ Fin n) ℝ :=
  frameOf (fun k => pi0 G (relNfr G n y k))

/-- `π N_y` is isotropic for `J_B` at regular points -/
lemma Qfr_isotropic (G : Cover (g := g) (κ := κ) μ) (n : ℕ) {y : unitAreaLocus A}
    (hy : y ∈ relGood G n) : Isotropic G.V.Jb (Qfr G n y) := by
  refine Matrix.ext fun i j => ?_
  rcases i with e | a
  · exact e.elim0
  rcases j with e | b
  · exact e.elim0
  rw [Qfr, gram_frameOf]
  exact pi0_isotropic G (relNfr_mem G n hy a) (relNfr_mem G n hy b)

lemma Qfr_mulVec (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (y : unitAreaLocus A)
    (c : Fin 0 ⊕ Fin n → ℝ) :
    Qfr G n y *ᵥ c = pi0 G (∑ k, c (Sum.inr k) • relNfr G n y k) := by
  funext i
  rw [map_sum]
  simp [Qfr, frameOf, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, pi0_apply, mul_comm]

/-- `π` is injective on `N_y`, so the projected frame has independent columns at regular
points -/
lemma Qfr_injective (G : Cover (g := g) (κ := κ) μ) (n : ℕ) {y : unitAreaLocus A}
    (hy : y ∈ relGood G n) : Function.Injective (Qfr G n y).mulVec := by
  intro c c' hcc
  have h0 : Qfr G n y *ᵥ (c - c') = 0 := by rw [Matrix.mulVec_sub, hcc, sub_self]
  rw [Qfr_mulVec] at h0
  have hmem : ∑ k, (c - c') (Sum.inr k) • relNfr G n y k ∈ fwdSub G y :=
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (relNfr_mem G n hy k)
  have hz := eq_zero_of_mem_fwdSub G hmem h0
  have hc := Fintype.linearIndependent_iff.1 (linearIndependent_relNfr G n hy) _ hz
  funext j
  rcases j with e | k
  · exact e.elim0
  · have := hc k
    simp only [Pi.sub_apply] at this
    exact sub_eq_zero.1 this

/-- lower triangular elements are `± a_t ū_r` -/
lemma exists_lowSL (h : SL(2, ℝ)) (h01 : h.1 0 1 = 0) : ∃ ε t r, h = lowSL ε t r := by
  rcases SL2.lower_eq h h01 with e | e
  · refine ⟨false, Real.log |h.1 0 0|, h.1 0 0 * h.1 1 0, ?_⟩
    simp only [lowSL, sgnSL, Bool.false_eq_true, ite_false, one_mul]
    exact e
  · refine ⟨true, Real.log |h.1 0 0|, h.1 0 0 * h.1 1 0, ?_⟩
    simp only [lowSL, sgnSL, ite_true]
    rw [mul_assoc, neg_one_mul]
    exact e

/-- **equivariance of the projected frames under the lower triangular group between good points**
(Remark 11.3, forward characterization of `N`; `map_fwdSub_le` and equality by dimension) -/
lemma Qfr_equiv (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (ℓr : unitAreaLocus A → ℝ)
    {C₁ q₁ : ℝ} (hq₁ : 0 ≤ q₁)
    (hMg : ∀ (h : SL(2, ℝ)), ∀ z ∈ G.good, ∀ w : Vrel G,
      ‖relArel G h z w‖ ≤ C₁ * Real.exp (q₁ * ℓr z) * RelFlat.sz h ^ 3 * ‖w‖)
    (h : SL(2, ℝ)) (h01 : h.1 0 1 = 0) {y : unitAreaLocus A} (hy : GoodPt G n ℓr y)
    (hhy : GoodPt G n ℓr (h • y)) :
    ∃ gh y' gl, IsUnit (gh : Matrix (Fin 0) (Fin 0) ℝ).det ∧
      IsUnit (gl : Matrix (Fin n) (Fin n) ℝ).det ∧
      G.balCocycle h y * Qfr G n y = Qfr G n (h • y) * frameChange gh y' gl := by
  obtain ⟨ε, t, r, rfl⟩ := exists_lowSL h h01
  have hle := map_fwdSub_le G ℓr hq₁ hMg hy.2.1 hy.2.2 ε t r
  have heq : (fwdSub G y).map (relArel G (lowSL ε t r) y : Vrel G →ₗ[ℝ] Vrel G) =
      fwdSub G (lowSL ε t r • y) := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [LinearEquiv.finrank_map_eq]
    exact hy.1.trans hhy.1.symm
  have hmem : ∀ k, relArel G (lowSL ε t r) y (relNfr G n y k) ∈
      Submodule.span ℝ (Set.range (relNfr G n (lowSL ε t r • y))) := by
    intro k
    rw [span_relNfr G n hhy.1, ← heq]
    exact ⟨_, relNfr_mem G n hy.1 k, rfl⟩
  have hv : LinearIndependent ℝ (fun k => relArel G (lowSL ε t r) y (relNfr G n y k)) :=
    (linearIndependent_relNfr G n hy.1).map'
      (relArel G (lowSL ε t r) y : Vrel G →ₗ[ℝ] Vrel G) (LinearEquiv.ker _)
  obtain ⟨P, hP, hPe⟩ := exists_change _ _ hv hmem
  refine ⟨1, 0, P, by simp, hP, ?_⟩
  rw [Qfr, Qfr, mul_frameOf]
  refine Matrix.ext fun i j => ?_
  rcases j with e | k
  · exact e.elim0
  have e1 : G.balCocycle (lowSL ε t r) y *ᵥ pi0 G (relNfr G n y k) =
      pi0 G (∑ l, P l k • relNfr G n (lowSL ε t r • y) l) := by
    rw [← pi0_relArel, hPe k]
  simp only [frameOf, Matrix.of_apply, Sum.elim_inr]
  rw [e1, map_sum]
  simp [Matrix.mul_apply, Fintype.sum_sum_type, frameChange, pi0_apply, mul_comm]

lemma relNfr_eq_PhiH (G : Cover (g := g) (κ := κ) μ) (n : ℕ) (y : unitAreaLocus A) :
    relNfr G n y = PhiH G n y 1 := by
  funext k
  simp only [PhiH, one_smul]
  exact ((LinearEquiv.symm_apply_eq _).2 (relArel_one G y _).symm).symm

/-- the projected frames are measurable, from the measurability of the generating frames
(`hΦm`, at `h = 1`) -/
lemma measurable_Qfr (G : Cover (g := g) (κ := κ) μ) (n : ℕ)
    (hΦm : Measurable fun p : unitAreaLocus A × SL(2, ℝ) => PhiH G n p.1 p.2) :
    Measurable (Qfr G n) := by
  have hc : Continuous fun F : Fin n → Vrel G => frameOf (fun k => pi0 G (F k)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    rcases j with e | k
    · exact e.elim0
    · show Continuous fun F : Fin n → Vrel G => F k (Fin.castAdd G.V.r i)
      exact (continuous_apply _).comp (continuous_apply k)
  have h1 : Measurable fun y : unitAreaLocus A => PhiH G n y 1 := by
    have h2 := hΦm.comp (measurable_id.prodMk
      (measurable_const : Measurable fun _ : unitAreaLocus A => (1 : SL(2, ℝ))))
    simp only [Function.comp_def] at h2
    exact h2
  have e : Qfr G n = fun y => frameOf (fun k => pi0 G (PhiH G n y 1 k)) := by
    funext y
    rw [Qfr, relNfr_eq_PhiH]
  rw [e]
  exact hc.measurable.comp h1

/-- the orbit family of the projected frames is the projection of the generating frames of the
essential span along the horocycle -/
lemma orb_Qfr {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (n : ℕ) (η : ℝ)
    (x : unitAreaLocus A) :
    (I.hullSetup hμ).orb (Qfr I.G n) η x =
      frameOf (fun k => pi0 I.G (PhiH I.G n x (SL2.uSL η) k)) := by
  show (I.G.balCocycle (SL2.uSL η) x)⁻¹ * Qfr I.G n (SL2.uSL η • x) = _
  rw [Qfr, mul_frameOf]
  congr 1
  funext k
  rw [← pi0_relArel_symm]
  rfl

end Stratum

end FrameDensity

namespace Thm18

section FrameDense

open Dynamics Moduli StratumRel RelDirections StageRelV6 StageRelV7 Top17 FrameDensity

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)}

/-- **Lemma 4.1 (frame density) on the relative frames.** -/
theorem hdense_of_inputs {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ) (FI : FlatInputs I.G)
    {d₀ : ℕ} {Λ : ℝ} (O114 : OseledetsRelX I.G μ ((I.G.V.N - 2) / 2) d₀ Λ)
    (ℓr : unitAreaLocus A → ℝ) (hℓr : ∀ k : ℕ, Measurable fun x => ℓr (SL2.aSL k • x))
    {pm : ℝ} (hpm : 0 < pm) {Mm : ℝ≥0∞} (hMm : Mm ≠ ⊤)
    (hmom : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (Real.exp (pm * ℓr (SL2.aSL k • x))) ∂μ ≤ Mm)
    {C₁ q₁ : ℝ} (hq₁ : 0 ≤ q₁)
    (hMg : ∀ (h : SL(2, ℝ)), ∀ z ∈ I.G.good, ∀ w : Vrel I.G,
      ‖relArel I.G h z w‖ ≤ C₁ * Real.exp (q₁ * ℓr z) * RelFlat.sz h ^ 3 * ‖w‖)
    (hΦm : Measurable fun p : unitAreaLocus A × SL(2, ℝ) =>
      PhiH I.G ((I.G.V.N - 2) / 2) p.1 p.2) :
    ∀ᵐ x ∂μ, FrameDense (relJ I) volume (fun s => frameOf (fun k => relPi I
      ((relPlaneModelFwd I.G ((I.G.V.N - 2) / 2)
        (RelFlat.RelBundle.projW FI ((I.G.V.N - 2) / 2 + I.G.V.r))
        (RelFlat.RelBundle.planeW FI ((I.G.V.N - 2) / 2 + I.G.V.r))
        (RelFlat.RelBundle.projW_smul FI _) (RelFlat.RelBundle.planeW_smul FI _)).Ψ
          x s k))) := by
  set n := (I.G.V.N - 2) / 2
  have hP : ∀ᵐ y ∂μ, GoodPt I.G n ℓr y := by
    filter_upwards [O114.hdim, RelFlat.ae_good I.G,
      ae_sublinear_of_moment μ (fun k x => ℓr (SL2.aSL (k : ℝ) • x)) hℓr hpm hMm hmom]
      with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hQ : ∀ᵐ y ∂μ, Isotropic I.G.V.Jb (Qfr I.G n y) ∧
      Function.Injective (Qfr I.G n y).mulVec := by
    filter_upwards [O114.hdim] with y hy
    exact ⟨Qfr_isotropic I.G n hy, Qfr_injective I.G n hy⟩
  have hd := (I.hullSetup hμ).frameDense_orb_ae2 (Qfr I.G n) (measurable_Qfr I.G n hΦm) hQ
    (E := {y | GoodPt I.G n ℓr y}) hP
    (fun h h01 y hy hhy => Qfr_equiv I.G n ℓr hq₁ hMg h h01 hy hhy)
  filter_upwards [hd] with x hx
  have hx' : FrameDense I.G.V.Jb volume
      (fun s => frameOf (fun k => pi0 I.G (PhiH I.G n x (SL2.uSL s) k))) := by
    simp only [orb_Qfr] at hx
    exact hx
  exact frameDense_cast (two_mul_half_dimB I) I.G.V.Jb volume
    (fun s k => pi0 I.G (PhiH I.G n x (SL2.uSL s) k)) hx'

end FrameDense

end Thm18

end RationalBilliards
