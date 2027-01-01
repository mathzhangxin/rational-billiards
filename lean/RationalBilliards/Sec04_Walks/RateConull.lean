/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.IsotropicPairing
import RationalBilliards.Sec04_Walks.FrameMapOnStratum

/-!
# Lemmas 4.1 and 4.2 with frames equivariant on a conull set

The Oseledets frames are equivariant under the lower triangular group only between points of a
conull set. By Fubini along `U` (`HullSetup.ae_ae_uSL_mem`) this is enough for the orbit families
of Lemma 4.1, and gives the rate hypothesis of Lemma 4.2 on the stratum
(`FlatBundle.hrate_of_oseledets_ae`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards

namespace HullSetup

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {N m k : ℕ} (H : HullSetup Ω N)

/-- **Fubini along `U`.**  If `E` is `μ`-conull, then for `μ`-almost every `x`, `u_ξ x ∈ E` for
Lebesgue-almost every `ξ`.  Neither measurability nor any invariance of `E` is needed: `E`
contains a measurable conull set, and `μ` is `U`-invariant. -/
theorem ae_ae_uSL_mem {E : Set Ω} (hE : ∀ᵐ x ∂H.μ, x ∈ E) :
    ∀ᵐ x ∂H.μ, ∀ᵐ ξ ∂(volume : Measure ℝ), SL2.uSL ξ • x ∈ E := by
  obtain ⟨S, hES, hSm, hS0⟩ := exists_measurable_superset_of_null (ae_iff.1 hE)
  have hset : MeasurableSet {p : ℝ × Ω | SL2.uSL p.1 • p.2 ∉ S} := (H.meas_u hSm).compl
  have hslice : ∀ ξ : ℝ, H.μ (Prod.mk ξ ⁻¹' {p : ℝ × Ω | SL2.uSL p.1 • p.2 ∈ S}) = 0 := by
    intro ξ
    have h := (H.pres (SL2.uSL ξ)).measure_preimage hSm.nullMeasurableSet
    change H.μ ((fun x => SL2.uSL ξ • x) ⁻¹' S) = 0
    rw [h, hS0]
  have hprod : ∀ᵐ p ∂((volume : Measure ℝ).prod H.μ), SL2.uSL p.1 • p.2 ∉ S := by
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.prod_apply (s := {p : ℝ × Ω | SL2.uSL p.1 • p.2 ∈ S}) (H.meas_u hSm)]
    exact (lintegral_congr fun ξ => hslice ξ).trans lintegral_zero
  have h1 := Measure.ae_ae_of_ae_prod hprod
  have h2 := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := H.μ)
    (p := fun ξ x => SL2.uSL ξ • x ∉ S) hset).1 h1
  filter_upwards [h2] with x hx
  filter_upwards [hx] with ξ hξ
  by_contra hc
  exact hξ (hES hc)

end HullSetup

/-! ### Copies of private auxiliaries of `Sec04_Walks/HullOrbit.lean` -/

/-- (copy of the private lemma of `Sec04_Walks/HullOrbit.lean`) Möbius maps: the pole is null and
preimages
of null sets are null. -/
private lemma mobius_null' {α β γ δ : ℝ} (hdet : α * δ - β * γ = 1) :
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

/-- (copy) `h u_{-η'}` is lower triangular for `η' = h₀₁ / h₀₀`. -/
private lemma mul_uSL_val_01' (h : SL(2, ℝ)) (h00 : h.1 0 0 ≠ 0) :
    (h * SL2.uSL (-(h.1 0 1 / h.1 0 0))).1 0 1 = 0 := by
  change (h.1 * SL2.u (-(h.1 0 1 / h.1 0 0))) 0 1 = 0
  simp [SL2.u, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp
  ring

/-- (copy) The polynomial `Ψ ↦ det (M * Ψ)` on frames. -/
private noncomputable def pairPoly' {N m k : ℕ} (M : Matrix (Fin m ⊕ Fin k) (Fin N) ℝ) :
    MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ :=
  Matrix.det (Matrix.of fun i j => ∑ b : Fin N, MvPolynomial.C (M i b) * MvPolynomial.X (b, j))

private lemma frameEval_pairPoly' {N m k : ℕ} (M : Matrix (Fin m ⊕ Fin k) (Fin N) ℝ)
    (Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) : frameEval Ψ (pairPoly' M) = (M * Ψ).det := by
  unfold frameEval pairPoly'
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.mul_apply]

namespace HullSetup

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {N m k : ℕ} (H : HullSetup Ω N)

/-- (copy of the private `orb_smul_aux` of `Sec04_Walks/HullOrbit.lean`) If `u g = p q` and `Ψ` is
equivariant under `p` at the single point `q x`, then the transported frames correspond. -/
private lemma orb_smul_aux' (Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) {u g p q : SL(2, ℝ)}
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

/-- **The orbit family at `g x` versus `x`, with equivariance only on `E`.**  If `Ψ` is
equivariant under the lower triangular group at the points of `E`, and `u_ξ x ∈ E` for almost
every `ξ`, then a polynomial `f` with `f ∘ A(g, x)` vanishing along the orbit family at `x`
vanishes along the orbit family at `g x`.  (The proof uses equivariance only at the points
`u_{η'} x`, `η'` a Möbius function of `η`, for almost every `η`.) -/
theorem mem_vanishSet_orb_smul_ae (Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) {E : Set Ω}
    (hequiv : ∀ g : SL(2, ℝ), g.1 0 1 = 0 → ∀ x ∈ E, ∃ gh y gl,
      IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧ IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      H.A g x * Ψ x = Ψ (g • x) * frameChange gh y gl)
    (g : SL(2, ℝ)) (x : Ω) (hx : ∀ᵐ ξ ∂(volume : Measure ℝ), SL2.uSL ξ • x ∈ E)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ)
    (hf : frameSubst (H.A g x) f ∈ vanishSet (volume : Measure ℝ) (fun η => H.orb Ψ η x)) :
    f ∈ vanishSet (volume : Measure ℝ) (fun η => H.orb Ψ η (g • x)) := by
  have hdet : g.1 1 1 * g.1 0 0 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2
    rw [Matrix.det_fin_two] at h
    linarith
  obtain ⟨h0, hρ⟩ := mobius_null' hdet
  refine mem_vanishSet_of_reparam volume _ _ (H.A g x)
    (fun η => (g.1 1 1 * η + g.1 0 1) / (g.1 1 0 * η + g.1 0 0)) hρ ?_ hf
  have hae : ∀ᵐ η : ℝ, g.1 1 0 * η + g.1 0 0 ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using h0
  have hxρ : ∀ᵐ η : ℝ,
      SL2.uSL ((g.1 1 1 * η + g.1 0 1) / (g.1 1 0 * η + g.1 0 0)) • x ∈ E := by
    rw [ae_iff] at hx ⊢
    exact hρ _ hx
  filter_upwards [hae, hxρ] with η hη hηE
  have hη' : (SL2.uSL η * g).1 0 0 ≠ 0 := by rwa [SL2.uSL_mul_val_00]
  have hfac : SL2.uSL η * g =
      (SL2.uSL η * g * SL2.uSL (-((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0))) *
      SL2.uSL ((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0) := by
    rw [mul_assoc (SL2.uSL η * g), SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, mul_one]
  have hmem : SL2.uSL ((SL2.uSL η * g).1 0 1 / (SL2.uSL η * g).1 0 0) • x ∈ E := by
    rw [SL2.uSL_mul_val_01, SL2.uSL_mul_val_00]
    exact hηE
  have h := H.orb_smul_aux' Ψ hfac x (hequiv _ (mul_uSL_val_01' _ hη') _ hmem)
  rwa [SL2.uSL_mul_val_01, SL2.uSL_mul_val_00] at h

/-- Density from equivariance of the vanishing sets at the points of a conull set `G`
(the hull property only asks for almost every base point). -/
private theorem frameDense_of_vanishSet_equivariant_ae
    (Ψ : ℝ → Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (hΨ : Measurable fun p : ℝ × Ω => Ψ p.1 p.2)
    (hiso : ∀ ξ x, Isotropic H.J (Ψ ξ x)) (hinj : ∀ ξ x, Function.Injective (Ψ ξ x).mulVec)
    {G : Set Ω} (hG : ∀ᵐ x ∂H.μ, x ∈ G)
    (hequiv : ∀ (g : SL(2, ℝ)) (x : Ω), x ∈ G →
      ∀ f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ,
      frameSubst (H.A g x) f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ x) →
        f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ (g • x))) :
    ∀ᵐ x ∂H.μ, FrameDense H.J (volume : Measure ℝ) (fun ξ => Ψ ξ x) := by
  have hiff : ∀ (g : SL(2, ℝ)) (x : Ω), x ∈ G → g • x ∈ G →
      ∀ f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ,
      f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ (g • x)) ↔
        frameSubst (H.A g x) f ∈ vanishSet (volume : Measure ℝ) (fun ξ => Ψ ξ x) := by
    intro g x hx hgx f
    refine ⟨fun hf => ?_, hequiv g x hx f⟩
    have h := hequiv g⁻¹ (g • x) hgx (frameSubst (H.A g x) f)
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
  filter_upwards [ae_all_iff.2 hall] with x hx
  refine frameDense_of_symplectic_invariant H.J_anti H.J_det volume (NeZero.ne _)
    (fun ξ => Ψ ξ x) (ae_of_all _ fun ξ => hiso ξ x) (ae_of_all _ fun ξ => hinj ξ x) ?_
  intro σ hσ f hf
  rw [← frameForm_self_eq_zero_iff hΨ] at hf ⊢
  exact hx f.totalDegree σ hσ f le_rfl hf

/-- **Lemma 3.4 / Lemma 4.1, density part, with equivariance on a conull set.**  A measurable
family of isotropic flags (frames `Ψ`) that is equivariant under the lower triangular group at the
points of a `μ`-conull set `E` (no measurability or invariance of `E` is required) is Zariski
dense along almost every `u`-orbit. -/
theorem frameDense_orb_ae (Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (hΨ : Measurable Ψ)
    (hiso : ∀ x, Isotropic H.J (Ψ x)) (hinj : ∀ x, Function.Injective (Ψ x).mulVec)
    {E : Set Ω} (hE : ∀ᵐ x ∂H.μ, x ∈ E)
    (hequiv : ∀ g : SL(2, ℝ), g.1 0 1 = 0 → ∀ x ∈ E, ∃ gh y gl,
      IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧ IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      H.A g x * Ψ x = Ψ (g • x) * frameChange gh y gl) :
    ∀ᵐ x ∂H.μ, FrameDense H.J (volume : Measure ℝ) (fun η => H.orb Ψ η x) :=
  H.frameDense_of_vanishSet_equivariant_ae (fun η x => H.orb Ψ η x) (H.measurable_orb hΨ)
    (H.orb_iso hiso) (H.orb_inj hinj)
    (G := {x | ∀ᵐ ξ ∂(volume : Measure ℝ), SL2.uSL ξ • x ∈ E}) (H.ae_ae_uSL_mem hE)
    (fun g x hx f hf => H.mem_vanishSet_orb_smul_ae Ψ hequiv g x hx f hf)

/-- **Lemma 4.1, conclusion ("no bad plane"), with equivariance on a conull set.**  the bottom
isotropic frames `Q` need only be equivariant under the lower triangular group at the points of a
`μ`-conull set `E`. -/
theorem no_bad_plane_ae {l : ℕ} (hl : 2 * l ≤ N) (Q : Ω → Matrix (Fin N) (Fin 0 ⊕ Fin l) ℝ)
    (hQ : Measurable Q) (hiso : ∀ x, Isotropic H.J (Q x))
    (hinj : ∀ x, Function.Injective (Q x).mulVec)
    {E : Set Ω} (hE : ∀ᵐ x ∂H.μ, x ∈ E)
    (hequiv : ∀ g : SL(2, ℝ), g.1 0 1 = 0 → ∀ x ∈ E, ∃ gh y gl,
      IsUnit (gh : Matrix (Fin 0) (Fin 0) ℝ).det ∧ IsUnit (gl : Matrix (Fin l) (Fin l) ℝ).det ∧
      H.A g x * Q x = Q (g • x) * frameChange gh y gl) :
    ∀ᵐ x ∂H.μ, ∀ F : Matrix (Fin N) (Fin 0 ⊕ Fin l) ℝ, Function.Injective F.mulVec →
      ¬ ∀ᵐ η ∂(volume : Measure ℝ), (F.transpose * H.J * H.orb Q η x).det = 0 := by
  filter_upwards [H.frameDense_orb_ae Q hQ hiso hinj hE hequiv] with x hx F hF hbad
  obtain ⟨e⟩ : Nonempty (Fin 0 ⊕ Fin l ≃ Fin l) := ⟨Equiv.emptySum (Fin 0) (Fin l)⟩
  have key : ∀ P R : Matrix (Fin N) (Fin l) ℝ,
      (P.submatrix id e).transpose * H.J * R.submatrix id e =
        (P.transpose * H.J * R).submatrix e e := by
    intro P R
    ext i j
    simp [Matrix.mul_apply]
  have hFe : (F.submatrix id e.symm).submatrix id e = F := by
    ext i j
    simp
  have hF' : Function.Injective (F.submatrix id e.symm).mulVec := by
    intro v w hvw
    have h1 : F.mulVec (v ∘ e) = F.mulVec (w ∘ e) := by
      have h2 := Matrix.submatrix_mulVec_equiv F v (id : Fin N → Fin N) e.symm
      have h3 := Matrix.submatrix_mulVec_equiv F w (id : Fin N → Fin N) e.symm
      simp only [Equiv.symm_symm, Function.comp_id] at h2 h3
      rw [← h2, ← h3, hvw]
    funext i
    have h4 := congrFun (hF h1) (e.symm i)
    simpa using h4
  obtain ⟨Q', hQ'iso, hQ'det⟩ := exists_isotropic_pairing H.J_anti H.J_det _ hF' hl
  have hdet : (F.transpose * H.J * Q'.submatrix id e).det ≠ 0 := by
    have h := key (F.submatrix id e.symm) Q'
    rw [hFe] at h
    rw [h, Matrix.det_submatrix_equiv_self]
    exact hQ'det.ne_zero
  have hΨiso : Isotropic H.J (Q'.submatrix id e) := by
    unfold Isotropic
    rw [key, hQ'iso]
    rfl
  have hΨinj : Function.Injective (Q'.submatrix id e).mulVec := by
    intro v w hvw
    have hu : IsUnit (F.transpose * H.J * Q'.submatrix id e) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    apply Matrix.mulVec_injective_iff_isUnit.2 hu
    rw [← Matrix.mulVec_mulVec, hvw, Matrix.mulVec_mulVec]
  have hvan := hx (pairPoly' (F.transpose * H.J)) ?_ _ hΨiso hΨinj
  · rw [frameEval_pairPoly'] at hvan
    exact hdet hvan
  · filter_upwards [hbad] with η hη gh y gl _ _
    rw [frameEval_pairPoly', ← Matrix.mul_assoc, Matrix.det_mul, hη, zero_mul]

end HullSetup

/-! ### Step 0: the rate is invariant under bounded commuting elements -/

section Rate

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z]

/-- If the cocycle is bounded on `a_t`, the growth rates at `z` and at `a_t z` coincide. -/
private lemma tendsto_rate_of_smul' (G : GrowthSetup Z ι) {t b : ℝ}
    (hb : ∀ z, |G.c (SL2.aSL t) z| ≤ b) {Λ : ℝ} {z : Z}
    (h : Tendsto (fun n : ℕ => G.c (SL2.aSL n) (SL2.aSL t • z) / n) atTop (𝓝 Λ)) :
    Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ) := by
  have key : ∀ n : ℕ, G.c (SL2.aSL n) (SL2.aSL t • z) - G.c (SL2.aSL n) z =
      G.c (SL2.aSL t) (SL2.aSL n • z) - G.c (SL2.aSL t) z := by
    intro n
    have h1 := G.c_mul (SL2.aSL n) (SL2.aSL t) z
    have h2 := G.c_mul (SL2.aSL t) (SL2.aSL n) z
    rw [SL2.aSL_mul] at h1 h2
    rw [add_comm (n : ℝ) t] at h1
    linarith
  refine h.congr_dist ?_
  refine squeeze_zero (fun n => dist_nonneg) (g := fun n : ℕ => (2 * b) / n) ?_
    (tendsto_const_div_atTop_nhds_zero_nat _)
  intro n
  rw [Real.dist_eq, ← sub_div, key, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  calc |G.c (SL2.aSL t) (SL2.aSL n • z) - G.c (SL2.aSL t) z|
      ≤ |G.c (SL2.aSL t) (SL2.aSL n • z)| + |G.c (SL2.aSL t) z| := abs_sub _ _
    _ ≤ 2 * b := by linarith [hb (SL2.aSL n • z), hb z]

end Rate

/-! ### Step 1: averaging over the diagonal and the centre -/

section Average

variable {Z : Type*} [MeasurableSpace Z] [MulAction SL(2, ℝ) Z]

/-- the average `∫₀¹ (a_t)_* ν dt` -/
private noncomputable def avgA' (ν : Measure Z) : Measure Z :=
  ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod ν).map (fun p : ℝ × Z => SL2.aSL p.1 • p.2)

private lemma isProbabilityMeasure_Ioc' :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

private lemma avgA_apply' (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (ν : Measure Z) [SFinite ν] {B : Set Z} (hB : MeasurableSet B) :
    avgA' ν B = ∫⁻ t in Set.Ioc (0 : ℝ) 1, ν ((fun z => SL2.aSL t • z) ⁻¹' B) := by
  rw [avgA', Measure.map_apply hact hB, Measure.prod_apply (hact hB)]
  rfl

private lemma isProbabilityMeasure_avgA' (ν : Measure Z) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (avgA' ν) := by
  have := isProbabilityMeasure_Ioc'
  unfold avgA'
  infer_instance

/-- `ν₁` is `U`-invariant -/
private lemma avgA_map_u' (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z) (ν : Measure Z) [SFinite ν]
    (hν_u : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) (s : ℝ) :
    (avgA' ν).map (fun z => SL2.uSL s • z) = avgA' ν := by
  ext B hB
  rw [Measure.map_apply (hmeas _) hB, avgA_apply' hact ν (hmeas _ hB), avgA_apply' hact ν hB]
  refine lintegral_congr fun t => ?_
  have h : (fun z : Z => SL2.aSL t • z) ⁻¹' ((fun z => SL2.uSL s • z) ⁻¹' B) =
      (fun z : Z => SL2.uSL (Real.exp (-2 * t) * s) • z) ⁻¹'
        ((fun z => SL2.aSL t • z) ⁻¹' B) := by
    ext z
    simp only [Set.mem_preimage, ← mul_smul, SL2.uSL_mul_aSL]
  rw [h, ← Measure.map_apply (hmeas _) (hmeas _ hB), hν_u]

/-- `ν₁` is invariant under the whole diagonal group -/
private lemma avgA_map_a' (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z) (ν : Measure Z) [SFinite ν]
    (hν_a : ν.map (fun z => SL2.aSL 1 • z) = ν) (τ : ℝ) :
    (avgA' ν).map (fun z => SL2.aSL τ • z) = avgA' ν := by
  ext B hB
  rw [Measure.map_apply (hmeas _) hB, avgA_apply' hact ν (hmeas _ hB), avgA_apply' hact ν hB]
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ≥0∞, φ = fun t => ν ((fun z => SL2.aSL t • z) ⁻¹' B) := ⟨_, rfl⟩
  have hφm : Measurable φ := by
    rw [hφ]
    exact measurable_measure_prodMk_left (hact hB)
  have hper : Function.Periodic φ 1 := by
    intro t
    have h : (fun z : Z => SL2.aSL (t + 1) • z) ⁻¹' B =
        (fun z : Z => SL2.aSL 1 • z) ⁻¹' ((fun z => SL2.aSL t • z) ⁻¹' B) := by
      ext z
      simp only [Set.mem_preimage, ← mul_smul, SL2.aSL_mul]
    rw [hφ]
    change ν ((fun z : Z => SL2.aSL (t + 1) • z) ⁻¹' B) = ν ((fun z => SL2.aSL t • z) ⁻¹' B)
    rw [h, ← Measure.map_apply (hmeas _) (hmeas _ hB), hν_a]
  have h1 : ∀ t : ℝ, ν ((fun z : Z => SL2.aSL t • z) ⁻¹' ((fun z => SL2.aSL τ • z) ⁻¹' B)) =
      φ (t + τ) := by
    intro t
    rw [hφ]
    change _ = ν ((fun z : Z => SL2.aSL (t + τ) • z) ⁻¹' B)
    congr 1
    ext z
    simp only [Set.mem_preimage, ← mul_smul, SL2.aSL_mul, add_comm τ t]
  have h2 : ∫⁻ t in Set.Ioc (0 : ℝ) 1, φ (t + τ) = ∫⁻ t in Set.Ioc τ (τ + 1), φ t := by
    have h := (measurePreserving_add_right (volume : Measure ℝ) τ).setLIntegral_comp_preimage
      (measurableSet_Ioc (a := τ) (b := τ + 1)) hφm
    simpa [Set.preimage_add_const_Ioc] using h
  have h3 := (isAddFundamentalDomain_Ioc one_pos τ).setLIntegral_eq
    (isAddFundamentalDomain_Ioc one_pos 0) φ (by
      rintro ⟨g, n, rfl⟩ x
      change φ (n • (1 : ℝ) + x) = φ x
      rw [add_comm]
      exact hper.zsmul n x)
  simp only [h1, h2, ← hφ]
  simpa using h3

/-- the average of `ν₁` over the centre `{1, -1}` -/
private noncomputable def avgS' (ν : Measure Z) : Measure Z :=
  (2⁻¹ : ℝ≥0∞) • (avgA' ν + (avgA' ν).map (fun z => (-1 : SL(2, ℝ)) • z))

private lemma avgS_apply' (ν : Measure Z) (B : Set Z) :
    avgS' ν B = 2⁻¹ * (avgA' ν B + (avgA' ν).map (fun z => (-1 : SL(2, ℝ)) • z) B) := by
  rw [avgS', FunLike.coe_smul, Pi.smul_apply, add_apply, smul_eq_mul]

private lemma isProbabilityMeasure_avgS' (ν : Measure Z) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (avgS' ν) := by
  have := isProbabilityMeasure_avgA' ν
  refine ⟨?_⟩
  rw [avgS_apply', measure_univ, measure_univ, one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- an invariance of `ν₁` passes to `ν'`, the centre being central -/
private lemma avgS_map' (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z) (ν : Measure Z)
    (g : SL(2, ℝ)) (h : (avgA' ν).map (fun z => g • z) = avgA' ν) :
    (avgS' ν).map (fun z => g • z) = avgS' ν := by
  have hc : ((fun z : Z => g • z) ∘ fun z => (-1 : SL(2, ℝ)) • z) =
      (fun z : Z => (-1 : SL(2, ℝ)) • z) ∘ fun z => g • z := by
    funext z
    simp only [Function.comp_apply, ← mul_smul, SL2.neg_one_mul_comm]
  rw [avgS', Measure.map_smul _ (hmeas g).aemeasurable, Measure.map_add _ _ (hmeas g), h,
    Measure.map_map (hmeas g) (hmeas _), hc, ← Measure.map_map (hmeas _) (hmeas g), h]

/-- `ν'` is invariant under the centre -/
private lemma avgS_map_neg' (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    (ν : Measure Z) : (avgS' ν).map (fun z => (-1 : SL(2, ℝ)) • z) = avgS' ν := by
  have hc : ((fun z : Z => (-1 : SL(2, ℝ)) • z) ∘ fun z => (-1 : SL(2, ℝ)) • z) = id := by
    funext z
    simp only [Function.comp_apply, ← mul_smul, neg_mul_neg, one_mul, one_smul, id]
  rw [avgS', Measure.map_smul _ (hmeas _).aemeasurable, Measure.map_add _ _ (hmeas _),
    Measure.map_map (hmeas _) (hmeas _), hc, Measure.map_id, add_comm]

private lemma avgA_null_of_avgS_null' {ν : Measure Z} {B : Set Z} (h : avgS' ν B = 0) :
    avgA' ν B = 0 := by
  rw [avgS_apply', mul_eq_zero] at h
  rcases h with h | h
  · simp at h
  · exact (add_eq_zero.1 h).1

private lemma avgS_null' (hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z)
    {ν : Measure Z} {B : Set Z} (hB : MeasurableSet B) (h1 : avgA' ν B = 0)
    (h2 : avgA' ν ((fun z => (-1 : SL(2, ℝ)) • z) ⁻¹' B) = 0) : avgS' ν B = 0 := by
  rw [avgS_apply', Measure.map_apply (hmeas _) hB, h1, h2, add_zero, mul_zero]

/-- a `ν₁`-null set is null for some `(a_t)_* ν`, `t ∈ (0, 1]` -/
private lemma exists_null_of_avgA_null' (hact : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (ν : Measure Z) [SFinite ν] {B : Set Z} (hB : MeasurableSet B) (h : avgA' ν B = 0) :
    ∃ t ∈ Set.Ioc (0 : ℝ) 1, ν ((fun z => SL2.aSL t • z) ⁻¹' B) = 0 := by
  have := isProbabilityMeasure_Ioc'
  have hm : Measurable fun t : ℝ => ν ((fun z => SL2.aSL t • z) ⁻¹' B) :=
    measurable_measure_prodMk_left (hact hB)
  rw [avgA_apply' hact ν hB, lintegral_eq_zero_iff hm] at h
  have h' := (ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := 0) (b := 1))).and
    h
  obtain ⟨t, ht, ht'⟩ := h'.exists
  exact ⟨t, ht, ht'⟩

end Average

/-! ### Step 3: the pairing of a plane with the bottom space -/

section Pairing

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {N l : ℕ} (H : HullSetup Ω N)

/-- `Aᵀ J = J A⁻¹` for the symplectic cocycle -/
private lemma A_transpose_mul_J' (g : SL(2, ℝ)) (x : Ω) :
    (H.A g x).transpose * H.J = H.J * (H.A g x)⁻¹ := by
  calc (H.A g x).transpose * H.J
      = (H.A g x).transpose * H.J * (H.A g x * (H.A g x)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ (H.A_det g x), Matrix.mul_one]
    _ = (H.A g x).transpose * H.J * H.A g x * (H.A g x)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = H.J * (H.A g x)⁻¹ := by rw [H.A_symp]

/-- The pairing of the transported plane `F' = A F c` with a frame `Q'` is, up to the change of
frame `c`, the pairing of `F` with `A⁻¹ Q'`. -/
private lemma det_pair_of_frame' {F F' Q' : Matrix (Fin N) (Fin 0 ⊕ Fin l) ℝ}
    {c : Matrix (Fin 0 ⊕ Fin l) (Fin 0 ⊕ Fin l) ℝ} (g : SL(2, ℝ)) (x : Ω)
    (hF : F' = H.A g x * F * c) :
    (F'.transpose * H.J * Q').det =
      c.det * (F.transpose * H.J * ((H.A g x)⁻¹ * Q')).det := by
  have h : F'.transpose * H.J * Q' =
      c.transpose * (F.transpose * H.J * ((H.A g x)⁻¹ * Q')) := by
    rw [hF, Matrix.transpose_mul, Matrix.transpose_mul]
    calc c.transpose * (F.transpose * (H.A g x).transpose) * H.J * Q'
        = c.transpose * (F.transpose * ((H.A g x).transpose * H.J) * Q') := by
          simp only [Matrix.mul_assoc]
      _ = c.transpose * (F.transpose * H.J * ((H.A g x)⁻¹ * Q')) := by
          rw [A_transpose_mul_J' H]
          simp only [Matrix.mul_assoc]
  rw [h, Matrix.det_mul, Matrix.det_transpose]

/-- For lower triangular `g` and a point `x` at which the bottom frame is equivariant under `g`,
transversality of a plane to the bottom space is preserved by the cocycle. -/
private lemma det_pair_lower_at {Q : Ω → Matrix (Fin N) (Fin 0 ⊕ Fin l) ℝ} {g : SL(2, ℝ)}
    {x : Ω} (hQx : ∃ gh y gl,
      IsUnit (gh : Matrix (Fin 0) (Fin 0) ℝ).det ∧ IsUnit (gl : Matrix (Fin l) (Fin l) ℝ).det ∧
      H.A g x * Q x = Q (g • x) * frameChange gh y gl)
    {F F' : Matrix (Fin N) (Fin 0 ⊕ Fin l) ℝ}
    {c : Matrix (Fin 0 ⊕ Fin l) (Fin 0 ⊕ Fin l) ℝ} (hc : IsUnit c.det)
    (hF : F' = H.A g x * F * c) :
    (F'.transpose * H.J * Q (g • x)).det = 0 ↔ (F.transpose * H.J * Q x).det = 0 := by
  obtain ⟨gh, y, gl, hgh, hgl, hQ⟩ := hQx
  have h1 : (H.A g x)⁻¹ * Q (g • x) * frameChange gh y gl = Q x := by
    rw [Matrix.mul_assoc, ← hQ, Matrix.nonsing_inv_mul_cancel_left _ _ (H.A_det g x)]
  have h2 : (F.transpose * H.J * ((H.A g x)⁻¹ * Q (g • x))).det * (gh.det * gl.det) =
      (F.transpose * H.J * Q x).det := by
    conv_rhs => rw [← h1]
    rw [← Matrix.mul_assoc (F.transpose * H.J) ((H.A g x)⁻¹ * Q (g • x)) (frameChange gh y gl),
      Matrix.det_mul, frameChange, Matrix.det_fromBlocks_zero₂₁]
  have hu : IsUnit (gh.det * gl.det) := hgh.mul hgl
  rw [det_pair_of_frame' H g x hF, ← h2]
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · exact absurd h hc.ne_zero
    · rw [h, zero_mul]
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rw [h, mul_zero]
    · exact absurd h hu.ne_zero

end Pairing

/-! ### Steps 2–4 with equivariance on a conull set -/

section Main

variable {Z ι : Type*} [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z]

/-- Convergence of the averages with the bottom frames equivariant only on a `μ`-conull set `E`.
Equivariance is used at `π z` for `ν'`-almost every `z` (the `a_1`-invariance of the bad event,
needed only modulo `ν'`), which lies in `E` since `π_* ν' = μ`, and in `no_bad_plane_ae`. -/
private theorem ae_tendsto_of_invariant_ae (G : GrowthSetup Z ι)
    {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {N l : ℕ} (H : HullSetup Ω N)
    (hl : 2 * l ≤ N)
    (π : Z → Ω) (hπ : Measurable π) (hπ_eq : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (Fr : Z → Matrix (Fin N) (Fin 0 ⊕ Fin l) ℝ) (hFr : Measurable Fr)
    (hFr_eq : ∀ (g : SL(2, ℝ)) (z : Z), ∃ c : Matrix (Fin 0 ⊕ Fin l) (Fin 0 ⊕ Fin l) ℝ,
      IsUnit c.det ∧ Fr (g • z) = H.A g (π z) * Fr z * c)
    (Q : Ω → Matrix (Fin N) (Fin 0 ⊕ Fin l) ℝ) (hQ : Measurable Q)
    (hQ_iso : ∀ x, Isotropic H.J (Q x)) (hQ_inj : ∀ x, Function.Injective (Q x).mulVec)
    (E : Set Ω) (hE : ∀ᵐ x ∂H.μ, x ∈ E)
    (hQ_eq : ∀ g : SL(2, ℝ), g.1 0 1 = 0 → ∀ x ∈ E, ∃ gh y gl,
      IsUnit (gh : Matrix (Fin 0) (Fin 0) ℝ).det ∧ IsUnit (gl : Matrix (Fin l) (Fin l) ℝ).det ∧
      H.A g x * Q x = Q (g • x) * frameChange gh y gl)
    (hFr_inj : ∀ z, Function.Injective (Fr z).mulVec)
    (Λ : ℝ)
    (hosel : ∀ᵐ x ∂H.μ, ∀ z : Z, π z = x → ((Fr z).transpose * H.J * Q x).det ≠ 0 →
      Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ))
    (ν' : Measure Z) [IsProbabilityMeasure ν']
    (hu : ∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν')
    (ha : ν'.map (fun z => SL2.aSL 1 • z) = ν') (hproj : ν'.map π = H.μ) :
    ∀ᵐ z ∂ν', Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ) := by
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  obtain ⟨Bad, hBad⟩ :
      ∃ Bad : Set Z, Bad = {z | ((Fr z).transpose * H.J * Q (π z)).det = 0} := ⟨_, rfl⟩
  have hBad_mem : ∀ z, z ∈ Bad ↔ ((Fr z).transpose * H.J * Q (π z)).det = 0 := by
    intro z
    rw [hBad]
    rfl
  have hBadm : MeasurableSet Bad := by
    rw [hBad]
    exact measurableSet_eq_fun (measurable_matrix_det (measurable_matrix_mul
      (measurable_matrix_mul (measurable_matrix_transpose hFr) measurable_const)
      (hQ.comp hπ))) measurable_const
  -- `ν'`-almost every plane lies over a point of `E`
  have hπE : ∀ᵐ z ∂ν', π z ∈ E := by
    rw [← hproj] at hE
    exact ae_of_ae_map hπ.aemeasurable hE
  -- the bad event is invariant under `a_1` modulo `ν'`
  have ha01 : (SL2.aSL 1).1 0 1 = 0 := by simp [SL2.aSL, SL2.a]
  have hBad_a : ∀ᵐ z ∂ν', (SL2.aSL 1 • z ∈ Bad ↔ z ∈ Bad) := by
    filter_upwards [hπE] with z hz
    obtain ⟨c, hc, hF⟩ := hFr_eq (SL2.aSL 1) z
    rw [hBad_mem, hBad_mem, hπ_eq]
    exact det_pair_lower_at H (hQ_eq _ ha01 _ hz) hc hF
  -- hence invariant under `U` mod `ν'`, by the Mautner-type lemma
  have hcont : ∀ z : Z, ContinuousAt (fun s : ℝ => SL2.uSL s • z) 0 := by
    intro z
    have h := G.act_cont_u.comp (continuous_id.prodMk (continuous_const (y := z)))
    simp only [Function.comp_def] at h
    exact h.continuousAt
  have hMaut := ae_eq_comp_of_expanding ν' (fun s z => SL2.uSL s • z)
    (fun z => by rw [SL2.uSL_zero, one_smul]) hcont (fun s => hmeas _)
    (fun s => ⟨hmeas _, hu s⟩) (fun z => SL2.aSL 1 • z) ⟨hmeas _, ha⟩ (θ := Real.exp 2)
    (Real.one_lt_exp_iff.2 (by norm_num))
    (fun s z => by rw [← mul_smul, ← mul_smul, SL2.aSL_mul_uSL_comm, mul_one])
    (Bad.indicator fun _ => (1 : ℝ)) (measurable_const.indicator hBadm) (b := 1)
    (fun z => by by_cases h : z ∈ Bad <;> simp [Set.indicator, h])
    (by
      filter_upwards [hBad_a] with z hz
      by_cases h : z ∈ Bad
      · have h' := hz.2 h
        simp [Set.indicator, h, h']
      · have h' := mt hz.1 h
        simp [Set.indicator, h, h'])
  have hMaut' : ∀ s : ℝ, ∀ᵐ z ∂ν', (SL2.uSL s • z ∈ Bad ↔ z ∈ Bad) := by
    intro s
    filter_upwards [hMaut s] with z hz
    simp only [Function.comp_apply] at hz
    by_cases h1 : SL2.uSL s • z ∈ Bad <;> by_cases h2 : z ∈ Bad <;>
      simp [Set.indicator, h1, h2] at hz ⊢
  have hset : MeasurableSet {x : ℝ × Z | (SL2.uSL x.1 • x.2 ∈ Bad ↔ x.2 ∈ Bad)} :=
    MeasurableSet.iff (G.act_cont_u.measurable hBadm) (measurable_snd hBadm)
  have hfub : ∀ᵐ z ∂ν', ∀ᵐ s ∂(volume : Measure ℝ), (SL2.uSL s • z ∈ Bad ↔ z ∈ Bad) :=
    (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := ν')
      (p := fun s z => SL2.uSL s • z ∈ Bad ↔ z ∈ Bad) hset).1 (ae_of_all _ hMaut')
  have hgood : ∀ᵐ z ∂ν',
      (∀ z' : Z, π z' = π z → ((Fr z').transpose * H.J * Q (π z)).det ≠ 0 →
        Tendsto (fun n : ℕ => G.c (SL2.aSL n) z' / n) atTop (𝓝 Λ)) ∧
      ∀ F : Matrix (Fin N) (Fin 0 ⊕ Fin l) ℝ, Function.Injective F.mulVec →
        ¬ ∀ᵐ η ∂(volume : Measure ℝ), (F.transpose * H.J * H.orb Q η (π z)).det = 0 := by
    have h := hosel.and (H.no_bad_plane_ae hl Q hQ hQ_iso hQ_inj hE hQ_eq)
    rw [← hproj] at h
    exact ae_of_ae_map hπ.aemeasurable h
  filter_upwards [hfub, hgood] with z hz ⟨hz1, hz2⟩
  have hnb : z ∉ Bad := by
    intro hzB
    refine hz2 (Fr z) (hFr_inj z) ?_
    filter_upwards [hz] with s hs
    have h1 := (hBad_mem _).1 (hs.2 hzB)
    obtain ⟨c, hc, hF⟩ := hFr_eq (SL2.uSL s) z
    rw [hπ_eq, det_pair_of_frame' H (SL2.uSL s) (π z) hF] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · exact absurd h hc.ne_zero
    · exact h
  exact hz1 z rfl fun h => hnb ((hBad_mem z).2 h)

set_option linter.unusedVariables false in
/-- **Identification on the Grassmannian, with the Oseledets frames equivariant on a conull set.**
The bottom isotropic frames are equivariant under the lower triangular group at the points of a set
`E` with `μ Eᶜ = 0` (`hE`). Neither measurability nor invariance of `E` is required. Every
probability measure on the bundle of planes which is invariant under `U` and `a_1` and gives no
mass to the proper loci has almost sure diagonal growth rate `Λ`.

(`hc_neg` is unused.) -/
theorem GrowthSetup.tendsto_rate_ae (G : GrowthSetup Z ι)
    {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {N l : ℕ} (H : HullSetup Ω N)
    (hl : 2 * l ≤ N)
    (π : Z → Ω) (hπ : Measurable π) (hπ_eq : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z)
    (Fr : Z → Matrix (Fin N) (Fin 0 ⊕ Fin l) ℝ) (hFr : Measurable Fr)
    (hFr_eq : ∀ (g : SL(2, ℝ)) (z : Z), ∃ c : Matrix (Fin 0 ⊕ Fin l) (Fin 0 ⊕ Fin l) ℝ,
      IsUnit c.det ∧ Fr (g • z) = H.A g (π z) * Fr z * c)
    (Q : Ω → Matrix (Fin N) (Fin 0 ⊕ Fin l) ℝ) (hQ : Measurable Q)
    (hQ_iso : ∀ x, Isotropic H.J (Q x)) (hQ_inj : ∀ x, Function.Injective (Q x).mulVec)
    -- the bottom isotropic spaces are equivariant at the points of a conull set
    (E : Set Ω) (hE : ∀ᵐ x ∂H.μ, x ∈ E)
    (hQ_eq : ∀ g : SL(2, ℝ), g.1 0 1 = 0 → ∀ x ∈ E, ∃ gh y gl,
      IsUnit (gh : Matrix (Fin 0) (Fin 0) ℝ).det ∧ IsUnit (gl : Matrix (Fin l) (Fin l) ℝ).det ∧
      H.A g x * Q x = Q (g • x) * frameChange gh y gl)
    (hFr_inj : ∀ z, Function.Injective (Fr z).mulVec)
    (Λ : ℝ)
    (hosel : ∀ᵐ x ∂H.μ, ∀ z : Z, π z = x → ((Fr z).transpose * H.J * Q x).det ≠ 0 →
      Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ))
    (hc_diag : ∃ b : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z, |G.c (SL2.aSL t) z| ≤ b)
    (hc_neg : ∃ b : ℝ, ∀ z, |G.c (-1) z| ≤ b)
    (hact_a : Measurable fun p : ℝ × Z => SL2.aSL p.1 • p.2)
    (hf_inv : ∀ (a : ι) (g : SL(2, ℝ)) (z : Z), G.f a (g • z) = ∞ ↔ G.f a z = ∞)
    (hclass : ∀ ν' : Measure Z, IsProbabilityMeasure ν' →
      (∀ t : ℝ, ν'.map (fun z => SL2.uSL t • z) = ν') →
      (∀ t : ℝ, ν'.map (fun z => SL2.aSL t • z) = ν') →
      ν'.map (fun z => (-1 : SL(2, ℝ)) • z) = ν' →
      (∀ a, ν' {z | G.f a z = ∞} = 0) → ν'.map π = H.μ)
    (ν : Measure Z) (hν : IsProbabilityMeasure ν)
    (hν_u : ∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν)
    (hν_a : ν.map (fun z => SL2.aSL 1 • z) = ν)
    (hν_f : ∀ a, ν {z | G.f a z = ∞} = 0) :
    ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => G.c (SL2.aSL n) z / n) atTop (𝓝 Λ) := by
  have hmeas : ∀ g : SL(2, ℝ), Measurable fun z : Z => g • z := fun g =>
    (G.act_cont g).measurable
  have hprob : IsProbabilityMeasure (avgS' ν) := isProbabilityMeasure_avgS' ν
  have hu' : ∀ t : ℝ, (avgS' ν).map (fun z => SL2.uSL t • z) = avgS' ν := fun t =>
    avgS_map' hmeas ν _ (avgA_map_u' hact_a hmeas ν hν_u t)
  have ha' : ∀ t : ℝ, (avgS' ν).map (fun z => SL2.aSL t • z) = avgS' ν := fun t =>
    avgS_map' hmeas ν _ (avgA_map_a' hact_a hmeas ν hν_a t)
  have hneg' : (avgS' ν).map (fun z => (-1 : SL(2, ℝ)) • z) = avgS' ν := avgS_map_neg' hmeas ν
  have hf_meas : ∀ a, MeasurableSet {z | G.f a z = ∞} := by
    intro a
    have hfm : Measurable (G.f a) := measurable_of_Ioi fun L => (G.f_lsc a L).measurableSet
    exact hfm (measurableSet_singleton ∞)
  have hf' : ∀ a, avgS' ν {z | G.f a z = ∞} = 0 := by
    intro a
    have hpre : ∀ g : SL(2, ℝ),
        (fun z : Z => g • z) ⁻¹' {z | G.f a z = ∞} = {z | G.f a z = ∞} := by
      intro g
      ext z
      exact hf_inv a g z
    have hA : avgA' ν {z | G.f a z = ∞} = 0 := by
      rw [avgA_apply' hact_a ν (hf_meas a)]
      simp only [hpre, hν_f a, lintegral_zero]
    refine avgS_null' hmeas (hf_meas a) hA ?_
    rw [hpre]
    exact hA
  have hproj := hclass (avgS' ν) hprob hu' ha' hneg' hf'
  have hrate := ae_tendsto_of_invariant_ae G H hl π hπ hπ_eq Fr hFr hFr_eq Q hQ hQ_iso hQ_inj
    E hE hQ_eq hFr_inj Λ hosel (avgS' ν) hu' (ha' 1) hproj
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 hrate)
  obtain ⟨t, ht, ht0⟩ :=
    exists_null_of_avgA_null' hact_a ν hTm (avgA_null_of_avgS_null' hT0)
  obtain ⟨b, hb⟩ := hc_diag
  have hae : ∀ᵐ z ∂ν, SL2.aSL t • z ∉ T := by
    rw [ae_iff]
    simp only [not_not]
    exact ht0
  filter_upwards [hae] with z hz
  refine tendsto_rate_of_smul' G (hb t ⟨ht.1.le, ht.2⟩) ?_
  by_contra hcon
  exact hz (hT hcon)

end Main

/-! ### The stratum versions -/

namespace Thm18

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

variable [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

private lemma exp_two_le_nine'' : Real.exp 2 ≤ 9 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos 1]

namespace Cover.FlatBundle

/-- **The rate hypothesis of Lemma 4.2 on the stratum, equivariance on a conull set**: The bottom
frames are equivariant at the points of a `μ`-conull set `E` (`GrowthSetup.tendsto_rate_ae`). -/
theorem hrate_bGrowthSetup_ae (k : ℕ) {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ)
    [𝔐.CoverFacts]
    (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (hk : 2 * k ≤ SI.G.V.N - 2)
    (Fr : bSub FI k → Matrix (Fin (SI.G.V.N - 2)) (Fin 0 ⊕ Fin k) ℝ) (hFr : Measurable Fr)
    (hFr_eq : ∀ (h : SL(2, ℝ)) (z : bSub FI k), ∃ c : Matrix (Fin 0 ⊕ Fin k) (Fin 0 ⊕ Fin k) ℝ,
      IsUnit c.det ∧ Fr (h • z) = SI.G.balCocycle h (proj FI k z.1) * Fr z * c)
    (hFr_inj : ∀ z, Function.Injective (Fr z).mulVec)
    (Q : unitAreaLocus A → Matrix (Fin (SI.G.V.N - 2)) (Fin 0 ⊕ Fin k) ℝ) (hQ : Measurable Q)
    (hQ_iso : ∀ x, Isotropic SI.G.V.Jb (Q x)) (hQ_inj : ∀ x, Function.Injective (Q x).mulVec)
    (E : Set (unitAreaLocus A)) (hE : ∀ᵐ x ∂μ, x ∈ E)
    (hQ_eq : ∀ h : SL(2, ℝ), h.1 0 1 = 0 → ∀ x ∈ E, ∃ gh y gl,
      IsUnit (gh : Matrix (Fin 0) (Fin 0) ℝ).det ∧ IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      SI.G.balCocycle h x * Q x = Q (h • x) * frameChange gh y gl)
    (Λ : ℝ)
    (hosel : ∀ᵐ x ∂μ, ∀ z : bSub FI k, proj FI k z.1 = x →
      ((Fr z).transpose * SI.G.V.Jb * Q x).det ≠ 0 →
      Tendsto (fun n : ℕ => c FI k (SL2.aSL n) z.1 / n) atTop (𝓝 Λ)) :
    ∀ ν : Measure (bSub FI k), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup FI k (fun a => a.1) F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (bGrowthSetup FI k (fun a => a.1) F hF a₀).c (SL2.aSL n) z / n)
        atTop (𝓝 Λ) := by
  intro ν hν hν_u hν_a hν_f
  set GS := bGrowthSetup FI k (fun a => a.1) F hF a₀ with hGS
  have hπ : Measurable fun z : bSub FI k => proj FI k z.1 :=
    (continuous_proj FI k).measurable.comp measurable_subtypeVal
  have hact_a : Measurable fun p : ℝ × bSub FI k => SL2.aSL p.1 • p.2 := by
    have hc : Continuous fun p : ℝ × bSub FI k => SL2.aSL p.1 • p.2 :=
      (((SL2.continuous_aSL.comp continuous_fst).smul
        (continuous_subtypeVal.comp continuous_snd))).subtype_mk _
    exact hc.measurable
  refine GS.tendsto_rate_ae (SI.hullSetup hμ) hk (fun z => proj FI k z.1) hπ
    (fun h z => proj_smul FI k h z.1) Fr hFr hFr_eq Q hQ hQ_iso hQ_inj E hE hQ_eq hFr_inj Λ hosel
    ⟨Real.log SI.G.Sc, fun t ht z => abs_c_aSL_le FI k ?_ z.1⟩
    ⟨0, fun z => ?_⟩ hact_a (fun a h z => ?_)
    (hclass_bGrowthSetup FI k hg hκ 𝔐 x₀ hμ herg hsupp hdec hdich huniq F hF a₀)
    ν hν hν_u hν_a hν_f
  · rw [abs_of_nonneg ht.1]
    calc Real.exp (2 * t) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith [ht.2])
      _ ≤ 9 := exp_two_le_nine''
  · change |c FI k (-1) z.1| ≤ 0
    rw [negOne_eq_rSL_pi, c_rSL, abs_zero]
  · change F a (proj FI k (h • z.1)) = ∞ ↔ F a (proj FI k z.1) = ∞
    rw [proj_smul, (hF a).eq_top_iff, (hF a).eq_top_iff]
    exact excludedLoci_smul_iff a h _

/-- **The rate hypothesis of Lemma 4.2 on the stratum with the frame map supplied, equivariance on
a conull set**: The equivariance is asked on a conull set only. -/
theorem hrate_bGrowthSetup_frame_ae (k : ℕ) {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ)
    [𝔐.CoverFacts]
    (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (hk : 2 * k ≤ SI.G.V.N - 2)
    (Q : unitAreaLocus A → Matrix (Fin (SI.G.V.N - 2)) (Fin 0 ⊕ Fin k) ℝ) (hQ : Measurable Q)
    (hQ_iso : ∀ x, Isotropic SI.G.V.Jb (Q x)) (hQ_inj : ∀ x, Function.Injective (Q x).mulVec)
    (E : Set (unitAreaLocus A)) (hE : ∀ᵐ x ∂μ, x ∈ E)
    (hQ_eq : ∀ h : SL(2, ℝ), h.1 0 1 = 0 → ∀ x ∈ E, ∃ gh y gl,
      IsUnit (gh : Matrix (Fin 0) (Fin 0) ℝ).det ∧ IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      SI.G.balCocycle h x * Q x = Q (h • x) * frameChange gh y gl)
    (Λ : ℝ)
    (hosel : ∀ᵐ x ∂μ, ∀ z : bSub FI k, proj FI k z.1 = x →
      ((frame FI k z).transpose * SI.G.V.Jb * Q x).det ≠ 0 →
      Tendsto (fun n : ℕ => c FI k (SL2.aSL n) z.1 / n) atTop (𝓝 Λ)) :
    ∀ ν : Measure (bSub FI k), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup FI k (fun a => a.1) F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (bGrowthSetup FI k (fun a => a.1) F hF a₀).c (SL2.aSL n) z / n)
        atTop (𝓝 Λ) :=
  hrate_bGrowthSetup_ae k SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ hk (frame FI k)
    (measurable_frame FI k) (frame_smul FI k) (frame_injective FI k (by omega)) Q hQ hQ_iso
    hQ_inj E hE hQ_eq Λ hosel

/-- **The rate hypothesis of Lemma 4.2 on the stratum from the Oseledets input, with no
everywhere-equivariance** (tex 1500–1516): every probability measure on the `k`-planes of `B`
invariant under `U` and `a_1` and avoiding the loci of `𝒜_M` has almost sure forward growth rate
`Λ_k`. The equivariance of the bottom Oseledets frames is used only at the points of the conull
regular set `O.E` (`O.ae_E`, `O.equiv`), which is what the Oseledets theorem provides ("At an
affine-regular point …", tex 1508). The field `O.smul_E` (invariance of `E`) is not used. -/
theorem hrate_of_oseledets_ae {𝔐 : SurfaceModel g κ A} (k : ℕ) (SI : StratumInputs 𝔐 μ)
    [𝔐.CoverFacts]
    (FI : FlatInputs SI.G) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A) (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdec : BackwardMoments.HasErgodicDecomposition g κ A SL2.upperTriangular)
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞)
    (hF : ∀ a, IsRegularHeight a.1 (F a)) (a₀ : 𝔐.excludedLoci x₀)
    (hk : 2 * k ≤ SI.G.V.N - 2) (O : OseledetsInput SI k) :
    ∀ ν : Measure (bSub FI k), IsProbabilityMeasure ν →
      (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
      (∀ a, ν {z | (bGrowthSetup FI k (fun a => a.1) F hF a₀).f a z = ∞} = 0) →
      ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (bGrowthSetup FI k (fun a => a.1) F hF a₀).c (SL2.aSL n) z / n)
        atTop (𝓝 (SI.Λ k)) :=
  hrate_bGrowthSetup_frame_ae k SI FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F hF a₀ hk O.Q
    O.measurable_Q O.iso O.inj O.E O.ae_E O.equiv (SI.Λ k)
    (hosel_of_oseledets SI FI k (by omega) O)

end Cover.FlatBundle

end Thm18

end RationalBilliards
