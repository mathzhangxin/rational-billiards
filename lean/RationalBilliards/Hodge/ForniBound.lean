/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Hodge.ShearBound
import RationalBilliards.Hodge.DirichletAffine

/-!
# The Hodge norm along `a_t`: the bound of Forni and the strict inequality of fact (b)

For the Hodge norm of the marked cover, read on the surfaces (`Sat11Top.HarmData`):

* `HarmData.forni`: `‖a‖²` at `a_t p` is at most `e^{2|t|} ‖a‖²` at `p` ([Fo02]; tex 807–812).
* `HarmData.strict`: on the symplectic complement `B` of the tautological plane the inequality for
  `t = 1` is strict (tex 1039–1042): "equality in the one-step Hodge energy distortion on an
  absolute vector requires its harmonic form to have only one component in flat coordinates;
  closedness and co-closedness then make it tautological".

Proof.  Let `Re ϑ` be the harmonic form of the class at `p`, `ϑ = k ω`, and `Re ϑ'` that at `a_t p`.
Transported to the surface of `a_t p`, `Re ϑ = e^{-t} Re k dx - e^t Im k dy`.  It has the absolute
periods of `Re ϑ'`, so by Dirichlet's principle (`Sat17.dirichlet`) the energy of `ϑ'` is at most
`∫ e^{-2t} (Re k)² + e^{2t} (Im k)²`.  If this were `≥ e² ∫ |k|²` for `t = 1`, then `Re k = 0`, so
`k` is constant and the class is a multiple of `Im ω`; a multiple of `Im ω` in `B` is zero.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal MatrixGroups Manifold

namespace RationalBilliards
namespace Sat17

open Sat13

/-- the linear part of `a_t⁻¹` on the forms -/
lemma tw_aSL (t : ℝ) (k : ℂ) : tw ((SL2.aSL t)⁻¹).val k =
    ⟨Real.exp (-t) * k.re, Real.exp t * k.im⟩ := by
  have hM : ((SL2.aSL t)⁻¹).val = !![Real.exp (-t), 0; 0, Real.exp t] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    simp [SL2.aSL, SL2.a]
  have e : ∀ (v : ℂ), matC ((SL2.aSL t)⁻¹).val v = ⟨Real.exp (-t) * v.re, Real.exp t * v.im⟩ :=
    fun v => matC_apply _ (by
      rw [hM]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct])
  rw [tw, e, e]
  generalize Real.exp (-t) = a
  generalize Real.exp t = b
  apply Complex.ext
  · simp; ring
  · simp; ring

lemma norm_tw_aSL (t : ℝ) (k : ℂ) : ‖tw ((SL2.aSL t)⁻¹).val k‖ ^ 2 =
    Real.exp (-(2 * t)) * k.re ^ 2 + Real.exp (2 * t) * k.im ^ 2 := by
  rw [tw_aSL, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]
  have h1 : Real.exp (-(2 * t)) = Real.exp (-t) * Real.exp (-t) := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [← Real.exp_add]; ring_nf
  rw [h1, h2]; ring

end Sat17

namespace Sat11Top

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

namespace HarmData

variable {𝔐 : SurfaceModel g κ A} {V : VModel} {Mt : Type} [MulAction SL(2, ℝ) Mt]
  {pr : Mt → unitAreaLocus A} {dev : Mt → (Fin V.dV → ℝ) × (Fin V.dV → ℝ)}
  {hs : Mt → Matrix (Fin V.r) (Fin V.N) ℝ} {hodgeG : Mt → Matrix (Fin V.N) (Fin V.N) ℝ}
  (P : HarmData 𝔐 V pr dev hs hodgeG)

include P

/-- without zeros there is no class -/
lemma eq_zero_of_isEmpty [IsEmpty (Fin m)] (p : Mt) (a : Fin V.N → ℝ) : a = 0 :=
  (P.inc_K_iff a 0).1 ⟨0, by
    rw [P.ev_inj p (P.inc (V.vec a 0)) fun i => isEmptyElim i, P.ev_inj p (P.kap 0) fun i =>
        isEmptyElim i]⟩

/-- **The energies at `p` and at `h p` of one class**, on the surface of `h p` -/
theorem exists_dirichlet (hpos : ∀ p, (hodgeG p).PosDef) (i : Fin m) (h : SL(2, ℝ)) (p : Mt)
    (a : Fin V.N → ℝ) : ∃ (φ : 𝔐.S₀ ≃ₜ 𝔐.S₀)
      (ϑ : TauCeti.RiemannSurface.OneForm (Cx (𝔐.α (pr p))))
      (ν : Measure (Cx (𝔐.α (pr (h • p))))),
      IsAffineHomeo (𝔐.α (pr (h • p))) (𝔐.α (pr p)) (h⁻¹).val φ ∧
      (∀ x, ϑ.HolomorphicAt x) ∧
      (∀ i j γ, IsRelPath 𝔐.p₀ κ i j γ → P.ev p γ (P.harm p a) = (formPeriod (𝔐.α (pr p)) ϑ γ).re) ∧
      Sat13.IsEnergy (Cx.om (𝔐.α (pr (h • p)))) ν ∧
      Integrable (fun x => ‖Sat17.ratφ φ ϑ x‖ ^ 2) ν ∧
      Integrable (fun x => ‖Sat17.tw (h⁻¹).val (Sat17.ratφ φ ϑ x)‖ ^ 2) ν ∧
      ∫ x, ‖Sat17.ratφ φ ϑ x‖ ^ 2 ∂ν = a ⬝ᵥ (hodgeG p *ᵥ a) ∧
      a ⬝ᵥ (hodgeG (h • p) *ᵥ a) ≤ ∫ x, ‖Sat17.tw (h⁻¹).val (Sat17.ratφ φ ϑ x)‖ ^ 2 ∂ν := by
  obtain ⟨φ, hφ, hev⟩ := P.ev_smul h p
  obtain ⟨⟨f, hf⟩, ϑ, h1, h2⟩ := (P.harm_spec p a _).1 rfl
  obtain ⟨⟨f', hf'⟩, ϑ', h1', h2'⟩ := (P.harm_spec (h • p) a _).1 rfl
  have e1 := P.energy p a ϑ h1 h2
  have e2 := P.energy (h • p) a ϑ' h1' h2'
  have hnn : ∀ q, 0 ≤ a ⬝ᵥ (hodgeG q *ᵥ a) := fun q => by
    have := (hpos q).posSemidef.dotProduct_mulVec_nonneg a
    rwa [star_trivial] at this
  have hper : ∀ γ, IsRelPath 𝔐.p₀ κ i i γ → (formPeriod (𝔐.α (pr p)) ϑ (φ ∘ γ)).re -
      (formPeriod (𝔐.α (pr (h • p))) ϑ' γ).re = 0 := fun γ hγ => by
    rw [← h2 i i _ (hγ.map hφ), ← h2' i i γ hγ, ← hev i i γ hγ, ← map_sub]
    have : P.harm p a - P.harm (h • p) a = P.kap (f - f') := by
      rw [map_sub, ← hf, ← hf']; abel
    rw [this, P.ev_kap _ i i γ hγ, sub_self]
  have hν := Sat13.energyMeas_spec (𝔐.α (pr (h • p))) (𝔐.α (pr (h • p))).ω
  obtain ⟨i2, i3, l2, l3⟩ := Sat17.dirichlet hφ (ϑ := ϑ) (ϑ' := ϑ') h1 h1' i hper hν
    (by rw [e1]; exact ENNReal.ofReal_ne_top) (by rw [e2]; exact ENNReal.ofReal_ne_top)
  refine ⟨φ, ϑ, _, hφ, h1, h2, hν, i2, i3, ?_, ?_⟩
  · exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x => sq_nonneg _) (hnn p)).1
      (l2.trans e1)
  · exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun x => sq_nonneg _)).1
      (e2.symm.trans_le l3)

/-- **The one-step Hodge norm bound** of [Fo02] (tex 807–812): "`‖A_a(a_t, Z)|_B‖ ≤ e^{|t|}`", here
for all absolute classes and as squared norms. -/
theorem forni (hpos : ∀ p, (hodgeG p).PosDef) (t : ℝ) (p : Mt) (v : Fin V.dV → ℝ) :
    V.quad (hodgeG (SL2.aSL t • p)) v ≤ Real.exp (2 * |t|) * V.quad (hodgeG p) v := by
  unfold VModel.quad
  set a := V.absP v
  rcases isEmpty_or_nonempty (Fin m) with he | ⟨⟨i⟩⟩
  · rw [P.eq_zero_of_isEmpty p a]; simp
  obtain ⟨φ, ϑ, ν, -, -, -, -, i2, i3, l2, l3⟩ := P.exists_dirichlet hpos i (SL2.aSL t) p a
  refine l3.trans ?_
  rw [← l2, ← integral_const_mul]
  refine integral_mono i3 (i2.const_mul _) fun x => ?_
  beta_reduce
  rw [Sat17.norm_tw_aSL, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have h1 : Real.exp (-(2 * t)) ≤ Real.exp (2 * |t|) :=
    Real.exp_le_exp.2 (by have := neg_abs_le t; linarith)
  have h2 : Real.exp (2 * t) ≤ Real.exp (2 * |t|) :=
    Real.exp_le_exp.2 (by have := le_abs_self t; linarith)
  nlinarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (Sat17.ratφ φ ϑ x).re),
    mul_le_mul_of_nonneg_right h2 (sq_nonneg (Sat17.ratφ φ ϑ x).im)]

/-- **The strict Hodge inequality on `B`** (tex 1039–1042). -/
theorem strict (hpos : ∀ p, (hodgeG p).PosDef) (harea : ∀ p, V.Ωf (dev p).1 (dev p).2 = 1)
    (p : Mt) (a : Fin V.N → ℝ) (ha : a ≠ 0) (hB : V.absP (dev p).1 ⬝ᵥ (V.J *ᵥ a) = 0) :
    a ⬝ᵥ (hodgeG (SL2.aSL 1 • p) *ᵥ a) < Real.exp 2 * (a ⬝ᵥ (hodgeG p *ᵥ a)) := by
  rcases isEmpty_or_nonempty (Fin m) with he | ⟨⟨i⟩⟩
  · exact absurd (P.eq_zero_of_isEmpty p a) ha
  obtain ⟨φ, ϑ, ν, hφ, hϑ, hper, hν, i2, i3, l2, l3⟩ := P.exists_dirichlet hpos i (SL2.aSL 1) p a
  by_contra hcon
  have hcon := (not_lt.1 hcon).trans l3
  rw [← l2, ← integral_const_mul] at hcon
  -- the first component vanishes
  have hsq : ∀ x : Cx (𝔐.α (pr (SL2.aSL 1 • p))), ‖Sat17.ratφ φ ϑ x‖ ^ 2 =
      (Sat17.ratφ φ ϑ x).re ^ 2 + (Sat17.ratφ φ ϑ x).im ^ 2 :=
    fun x => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h2 : ∀ x : Cx (𝔐.α (pr (SL2.aSL 1 • p))), Real.exp 2 * ‖Sat17.ratφ φ ϑ x‖ ^ 2 -
      ‖Sat17.tw ((SL2.aSL 1)⁻¹).val (Sat17.ratφ φ ϑ x)‖ ^ 2 =
        (Real.exp 2 - Real.exp (-2)) * (Sat17.ratφ φ ϑ x).re ^ 2 := fun x => by
    rw [Sat17.norm_tw_aSL, hsq]; norm_num; ring
  have hpos' : 0 < Real.exp 2 - Real.exp (-2) := sub_pos.2 (Real.exp_lt_exp.2 (by norm_num))
  have i4 : Integrable (fun x : Cx (𝔐.α (pr (SL2.aSL 1 • p))) =>
      (Real.exp 2 - Real.exp (-2)) * (Sat17.ratφ φ ϑ x).re ^ 2) ν :=
    ((i2.const_mul (Real.exp 2)).sub i3).congr (Eventually.of_forall h2)
  have h3 : ∫ x, (Real.exp 2 - Real.exp (-2)) * (Sat17.ratφ φ ϑ x).re ^ 2 ∂ν = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun x => by positivity)
    have h5 := integral_sub (i2.const_mul (Real.exp 2)) i3
    have h6 := integral_congr_ae (μ := ν) (Eventually.of_forall h2)
    exact (h6.symm.trans h5).trans_le (sub_nonpos.2 hcon)
  rw [integral_eq_zero_iff_of_nonneg (fun x => by positivity) i4] at h3
  have hre : ∀ᵐ x ∂ν, (Sat17.ratφ φ ϑ x).re = 0 := h3.mono fun x hx => by
    have : (Real.exp 2 - Real.exp (-2)) * (Sat17.ratφ φ ϑ x).re ^ 2 = 0 := hx
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 this).resolve_left hpos'.ne')
  -- the class is a multiple of `Im ω`
  obtain ⟨c, hc⟩ := Sat17.eq_smul_of_re hφ hϑ hν hre (Sat17.nonempty_unmarked (𝔐.α (pr p)))
  have h4 : P.harm p a = -(c • P.inc (dev p).2) := by
    refine sub_eq_zero.1 (P.ev_inj p _ fun i j γ hγ => ?_)
    have e1 : (formPeriod (𝔐.α (pr p)) ϑ γ).re = -(c * ((𝔐.α (pr p)).pathPeriod γ).im) := by
      have : formPeriod (𝔐.α (pr p)) ϑ γ = ((c : ℂ) * Complex.I) * (𝔐.α (pr p)).pathPeriod γ := by
        rw [hc]; exact formPeriod_smul _ _ _
      rw [this]; simp [mul_assoc]
    rw [map_sub, map_neg, map_smul, hper i j γ hγ, e1, ← P.ev_dev p i j γ hγ, smul_eq_mul]
    ring
  obtain ⟨⟨f, hf⟩, -⟩ := (P.harm_spec p a _).1 rfl
  -- its absolute part
  set v : Fin V.dV → ℝ := c • (dev p).2 + V.vec a 0 with hv
  have h5 : P.inc v = P.kap (-f) := by
    rw [hv, map_add, map_smul, map_neg, ← hf, h4]; abel
  have h6 : v = V.vec (V.absP v) (V.adapt v).2 := by
    refine V.adapt.injective ?_
    rw [VModel.vec, LinearEquiv.apply_symm_apply]
    exact Prod.ext rfl rfl
  have h7 : V.absP v = 0 := (P.inc_K_iff _ (V.adapt v).2).1 ⟨-f, by rw [← h6, h5]⟩
  have h8 : a = -(c • V.absP (dev p).2) := by
    rw [hv, map_add, map_smul, VModel.absP_vec] at h7
    exact (neg_eq_of_add_eq_zero_right h7).symm
  have h9 : c = 0 := by
    have h10 := harea p
    rw [VModel.Ωf_apply] at h10
    rw [h8, Matrix.mulVec_neg, Matrix.mulVec_smul, dotProduct_neg, dotProduct_smul, h10,
      smul_eq_mul, mul_one, neg_eq_zero] at hB
    exact hB
  exact ha (by rw [h8, h9, zero_smul, neg_zero])

end HarmData

end Sat11Top
end RationalBilliards
