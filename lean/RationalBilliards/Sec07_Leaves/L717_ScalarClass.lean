/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_SheetAtlas
import RationalBilliards.Sec07_Leaves.L717_CentredCoordinates

/-!
# Lemma 7.17: the scalar class modulo the free directions

"the scalar class is transported as a class, and the norm of the inverse on a quotient is bounded
by that on the full space" (tex 2760–2761): the class of the scalar component modulo `W` is
equivariant when the frames are equivariant modulo `W` (`mem_eqvModW_of_scalar`); the structure of
the algebra follows from the sheets (`Stage717.mkIn717FW`).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sheets717ModW

open Dynamics Moduli Thm18 Sheets717 GeomIn717 Sheets717D

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-! ### 1. Equivariance modulo the free directions -/

section Algebra

variable (W : G.Mt → Submodule ℝ (Fin G.V.dV → ℝ)) (v : G.Mt → Fin G.V.dV → ℝ) (ξ0 : G.Mt → ℝ)

/-- the points over the good locus at which the field `ξ₀ v` is deck equivariant **as a class
modulo `W`** ("Each vector has a unique lift, hence its field is equivariant", tex 2741–2742;
"the scalar class is transported as a class", tex 2760) -/
def eqvModW : Set G.Mt :=
  {p | G.pr p ∈ G.good ∧
    ∀ γ : G.Γ, ξ0 (γ • p) • v (γ • p) - ξ0 p • G.ρ γ (v p) ∈ W (γ • p)}

variable {W v ξ0}

/-- **The class is equivariant where the frame is equivariant modulo `W` and the coefficient
follows the scalar rule**: if `ρ(γ) v(p) = a v(γp) + w` with `w ∈ W(γp)` and `ξ₀(γp) = a ξ₀(p)`,
then `p ∈ eqvModW`. -/
theorem mem_eqvModW_of_scalar {p : G.Mt} (hp : G.pr p ∈ G.good)
    (h : ∀ γ : G.Γ, ∃ a : ℝ, ∃ w ∈ W (γ • p), G.ρ γ (v p) = a • v (γ • p) + w ∧
      ξ0 (γ • p) = a * ξ0 p) : p ∈ eqvModW W v ξ0 := by
  refine ⟨hp, fun γ => ?_⟩
  obtain ⟨a, w, hw, h1, h2⟩ := h γ
  have : ξ0 (γ • p) • v (γ • p) - ξ0 p • G.ρ γ (v p) = (-ξ0 p) • w := by
    rw [h1, h2, smul_add, smul_smul, neg_smul, mul_comm]
    abel
  rw [this]
  exact (W (γ • p)).smul_mem _ hw

end Algebra

/-! ### 1b. The representative of least Hodge norm is exactly equivariant -/

section Minimal

open Matrix in
/-- the parallelogram identity of the ambient harmonic norm (a quadratic form) -/
lemma harmQ_parallelogram (q : G.Mt) (u v : Fin G.V.dV → ℝ) :
    G.harmQ q (u + v) + G.harmQ q (u - v) = 2 * G.harmQ q u + 2 * G.harmQ q v := by
  rw [G.harmQ_eq, G.harmQ_eq, G.harmQ_eq, G.harmQ_eq]
  have e1 : G.hL q *ᵥ G.V.absP (u + v) = G.hL q *ᵥ G.V.absP u + G.hL q *ᵥ G.V.absP v := by
    rw [map_add, Matrix.mulVec_add]
  have e2 : (G.V.adapt (u + v)).2 - G.hs q *ᵥ G.V.absP (u + v) =
      ((G.V.adapt u).2 - G.hs q *ᵥ G.V.absP u) + ((G.V.adapt v).2 - G.hs q *ᵥ G.V.absP v) := by
    rw [map_add, map_add, Prod.snd_add, Matrix.mulVec_add]
    abel
  have e3 : G.hL q *ᵥ G.V.absP (u - v) = G.hL q *ᵥ G.V.absP u - G.hL q *ᵥ G.V.absP v := by
    rw [map_sub, Matrix.mulVec_sub]
  have e4 : (G.V.adapt (u - v)).2 - G.hs q *ᵥ G.V.absP (u - v) =
      ((G.V.adapt u).2 - G.hs q *ᵥ G.V.absP u) - ((G.V.adapt v).2 - G.hs q *ᵥ G.V.absP v) := by
    rw [map_sub, map_sub, Prod.snd_sub, Matrix.mulVec_sub]
    abel
  rw [e1, e2, e3, e4]
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub]
  ring

/-- **Uniqueness of the representative of least Hodge norm** in a class modulo a subspace
("shortest representative", tex 2747). -/
theorem eq_of_harmQ_minimal (q : G.Mt) (W' : Submodule ℝ (Fin G.V.dV → ℝ))
    {a b : Fin G.V.dV → ℝ} (hab : a - b ∈ W')
    (ha : ∀ w ∈ W', G.harmQ q a ≤ G.harmQ q (a + w))
    (hb : ∀ w ∈ W', G.harmQ q b ≤ G.harmQ q (b + w)) : a = b := by
  have hm1 := ha ((-(1 / 2 : ℝ)) • (a - b)) (W'.smul_mem _ hab)
  have hm2 := hb ((1 / 2 : ℝ) • (a - b)) (W'.smul_mem _ hab)
  have hp := harmQ_parallelogram q ((1 / 2 : ℝ) • (a + b)) ((1 / 2 : ℝ) • (a - b))
  have e1 : (1 / 2 : ℝ) • (a + b) + (1 / 2 : ℝ) • (a - b) = a := by module
  have e2 : (1 / 2 : ℝ) • (a + b) - (1 / 2 : ℝ) • (a - b) = b := by module
  have e3 : a + (-(1 / 2 : ℝ)) • (a - b) = (1 / 2 : ℝ) • (a + b) := by module
  have e4 : b + (1 / 2 : ℝ) • (a - b) = (1 / 2 : ℝ) • (a + b) := by module
  rw [e1, e2] at hp
  rw [e3] at hm1
  rw [e4] at hm2
  by_contra hne
  have hpos := G.harmQ_pos q (v := (1 / 2 : ℝ) • (a - b))
    (smul_ne_zero (by norm_num) (sub_ne_zero.2 hne))
  linarith

variable {W : G.Mt → Submodule ℝ (Fin G.V.dV → ℝ)} {vc vh : G.Mt → Fin G.V.dV → ℝ}
  {ξ0 : G.Mt → ℝ}

/-- a multiple of a representative of least Hodge norm has least Hodge norm in its class -/
lemma harmQ_smul_minimal {q : G.Mt} {W' : Submodule ℝ (Fin G.V.dV → ℝ)} {a : Fin G.V.dV → ℝ}
    (ha : ∀ w ∈ W', G.harmQ q a ≤ G.harmQ q (a + w)) (c : ℝ) :
    ∀ w ∈ W', G.harmQ q (c • a) ≤ G.harmQ q (c • a + w) := by
  intro w hw
  by_cases hc : c = 0
  · rw [hc, zero_smul, harmQ_zero]
    exact G.harmQ_nonneg _ _
  · have := ha (c⁻¹ • w) (W'.smul_mem _ hw)
    have e : c • a + w = c • (a + c⁻¹ • w) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [e, G.harmQ_smul, G.harmQ_smul]
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

/-- **The Hodge generator is exactly equivariant where the chart field is equivariant modulo `W`.**
On a deck-invariant set `T` (the good points of the frames), if `v_h(q)` is the representative of
the class of `v_c(q)` modulo `W_q` of least Hodge norm at `q` (`hcls`, `hmin`: D, a choice by a
deck-invariant rule), and `W` is deck invariant, then at every point of `T ∩ eqvModW W v_c ξ₀` the
identity `ξ₀(γp) v_h(γp) = ξ₀(p) ρ(γ) v_h(p)` of `Sheets717D.eqvGood` holds: both sides are the
representative of least Hodge norm at `γp` of one class (the Hodge norm is deck invariant,
`Cover.harmQ_deck`).  Nothing is asked outside `T`. -/
theorem mem_eqvGood_of_minimal {T : Set G.Mt} (hT : ∀ (γ : G.Γ) p, p ∈ T → γ • p ∈ T)
    (hW : ∀ (γ : G.Γ), ∀ p ∈ T, ∀ w ∈ W p, G.ρ γ w ∈ W (γ • p))
    (hcls : ∀ q ∈ T, vh q - vc q ∈ W q)
    (hmin : ∀ q ∈ T, ∀ w ∈ W q, G.harmQ q (vh q) ≤ G.harmQ q (vh q + w))
    {p : G.Mt} (hpT : p ∈ T) (hp : p ∈ eqvModW W vc ξ0) : p ∈ eqvGood vh ξ0 := by
  refine ⟨hp.1, fun γ => ?_⟩
  have hγT := hT γ p hpT
  refine eq_of_harmQ_minimal (γ • p) (W (γ • p)) ?_ (harmQ_smul_minimal (hmin _ hγT) _) ?_
  · have h1 := (W (γ • p)).smul_mem (ξ0 (γ • p)) (hcls (γ • p) hγT)
    have h2 := hp.2 γ
    have h3 := (W (γ • p)).smul_mem (ξ0 p) (hW γ p hpT _ (hcls p hpT))
    have e : ξ0 (γ • p) • vh (γ • p) - ξ0 p • G.ρ γ (vh p) =
        ξ0 (γ • p) • (vh (γ • p) - vc (γ • p)) +
          (ξ0 (γ • p) • vc (γ • p) - ξ0 p • G.ρ γ (vc p)) - ξ0 p • G.ρ γ (vh p - vc p) := by
      rw [map_sub]
      module
    rw [e]
    exact (W _).sub_mem ((W _).add_mem h1 h2) h3
  · intro w hw
    have hw' : G.ρ γ⁻¹ w ∈ W p := by
      have := hW γ⁻¹ (γ • p) hγT w hw
      rwa [inv_smul_smul] at this
    have hρ : G.ρ γ (G.ρ γ⁻¹ w) = w := by
      rw [← rho_mul_apply, mul_inv_cancel, map_one]
      rfl
    have h := harmQ_smul_minimal (hmin p hpT) (ξ0 p) _ hw'
    have e0 : ξ0 p • G.ρ γ (vh p) = G.ρ γ (ξ0 p • vh p) := (map_smul _ _ _).symm
    have e : G.ρ γ (ξ0 p • vh p) + w = G.ρ γ (ξ0 p • vh p + G.ρ γ⁻¹ w) := by
      rw [map_add, hρ]
    rw [e0, e, G.harmQ_deck, G.harmQ_deck]
    exact h

/-- **The field `hξeq` of the consumer for the Hodge generator, from the equivariance modulo `W` of
the chart field at almost every point**. -/
theorem hξeq_of_modW {T : Set G.Mt} (hT : ∀ (γ : G.Γ) p, p ∈ T → γ • p ∈ T)
    (hW : ∀ (γ : G.Γ), ∀ p ∈ T, ∀ w ∈ W p, G.ρ γ w ∈ W (γ • p))
    (hcls : ∀ q ∈ T, vh q - vc q ∈ W q)
    (hmin : ∀ q ∈ T, ∀ w ∈ W q, G.harmQ q (vh q) ≤ G.harmQ q (vh q + w))
    {η : Measure (unitAreaLocus A)} (hTη : ∀ᵐ p ∂(G.lift η), p ∈ T)
    (h : ∀ᵐ p ∂(G.lift η), p ∈ eqvModW W vc ξ0) (γ : G.Γ) :
    ∀ᵐ p ∂(G.lift η), ξ0 (γ • p) • vh (γ • p) = ξ0 p • G.ρ γ (vh p) := by
  filter_upwards [hTη, h] with p hpT hp
  exact (mem_eqvGood_of_minimal hT hW hcls hmin hpT hp).2 γ

/-- **`hY` for the Hodge generator from the chart generator** (the second part of the field `hY`
of `Stage717.mkIn717FW`): a representative of the class of `a` modulo `W'` is `Ω`-orthogonal to
`y` if `a` and `W'` are ("`W⁺ ⊂ y^⊥`"). -/
lemma omega_eq_zero_of_class {W' : Submodule ℝ (Fin G.V.dV → ℝ)} {a b y : Fin G.V.dV → ℝ}
    (hab : b - a ∈ W') (ha : G.V.Ωf a y = 0) (hW' : ∀ w ∈ W', G.V.Ωf w y = 0) :
    G.V.Ωf b y = 0 := by
  have := hW' _ hab
  rwa [map_sub, LinearMap.sub_apply, ha, sub_zero] at this

end Minimal

/-! ### 1c. The angle bound from orthogonality in the chart -/

section Orth

open Matrix

private lemma norm_sq_le_dot' {n : ℕ} (φ : Fin n → ℝ) : ‖φ‖ ^ 2 ≤ φ ⬝ᵥ φ := by
  have h0 : 0 ≤ φ ⬝ᵥ φ := Finset.sum_nonneg fun i _ => mul_self_nonneg (φ i)
  have h : ‖φ‖ ≤ Real.sqrt (φ ⬝ᵥ φ) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => φ j * φ j) (fun j _ => mul_self_nonneg (φ j))
      (Finset.mem_univ i)
  calc ‖φ‖ ^ 2 ≤ Real.sqrt (φ ⬝ᵥ φ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = φ ⬝ᵥ φ := Real.sq_sqrt h0

private lemma dot_le_card_mul' {n : ℕ} (w : Fin n → ℝ) : w ⬝ᵥ w ≤ n * ‖w‖ ^ 2 := by
  calc w ⬝ᵥ w ≤ ∑ _i : Fin n, ‖w‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := norm_le_pi_norm w i
        rw [Real.norm_eq_abs] at h
        calc w i * w i = |w i| ^ 2 := by rw [sq_abs, sq]
          _ ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = n * ‖w‖ ^ 2 := by simp

/-- **A vector orthogonal to `w` for the Euclidean inner product of the chart is the shortest
representative up to `√n`** in the sup norm of `ℝⁿ`: `‖e‖ ≤ √n ‖e + w‖` ("shortest
representative", tex 2747–2748, read in the Euclidean chart norm). -/
theorem norm_le_sqrt_mul_of_orth {n : ℕ} {e w : Fin n → ℝ} (h : e ⬝ᵥ w = 0) :
    ‖e‖ ≤ Real.sqrt n * ‖e + w‖ := by
  have h1 : ‖e‖ ^ 2 ≤ e ⬝ᵥ e := norm_sq_le_dot' e
  have hw : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
  have h2 : e ⬝ᵥ e ≤ (e + w) ⬝ᵥ (e + w) := by
    have e1 : (e + w) ⬝ᵥ (e + w) = e ⬝ᵥ e + 2 * (e ⬝ᵥ w) + w ⬝ᵥ w := by
      simp only [add_dotProduct, dotProduct_add, dotProduct_comm w e]
      ring
    rw [e1, h]
    linarith
  have h3 := dot_le_card_mul' (e + w)
  have h4 : ‖e‖ ^ 2 ≤ (Real.sqrt n * ‖e + w‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    linarith
  have h5 := Real.sqrt_le_sqrt h4
  rwa [Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at h5

/-- **The angle bound from orthogonality in the chart**: on a set where the chart generator is
orthogonal to `W` for the Euclidean inner product of the chart, the bound holds with
`κ = √(dim V)`. -/
theorem hangle_of_orth {W : G.Mt → Submodule ℝ (Fin G.V.dV → ℝ)}
    {vc : G.Mt → Fin G.V.dV → ℝ} {S : Set G.Mt}
    (h : ∀ x ∈ S, ∀ w ∈ W x, vc x ⬝ᵥ w = 0) :
    ∃ κ' : ℝ, 0 ≤ κ' ∧ ∀ x ∈ S, ∀ w ∈ W x, ‖vc x‖ ≤ κ' * ‖vc x + w‖ :=
  ⟨Real.sqrt G.V.dV, Real.sqrt_nonneg _, fun x hx w hw =>
    norm_le_sqrt_mul_of_orth (h x hx w hw)⟩

end Orth

/-! ### 2. The chart-normalized `ξ_j` with a chart generator and a Hodge generator -/

section TwoGenerators

variable (hP : ProperModDeck G) (vc vh : G.Mt → Fin G.V.dV → ℝ) (ξ0 : G.Mt → ℝ)

/-- **The chart-normalized spatial component `ξ_j` for the chart direction `v_c`** (tex
2747–2753), with the coefficient `ξ₀` made equivariant through the Hodge generator `v_h`:
`ξ_j(x) = e^{-j} ξ₀(a_j x) ‖v_c(a_j x)‖`.  For `v_c = v_h` this is `Sheets717D.xiC`. -/
noncomputable def xiW (j : ℕ) (x : G.Mt) : ℝ :=
  Real.exp (-(j : ℝ)) * xi0Q vh ξ0 (SL2.aSL (j : ℝ) • x) * ‖vc (SL2.aSL (j : ℝ) • x)‖

variable {hP vc vh ξ0}

lemma measurable_xiW (hvc : Measurable vc) (hvh : Measurable vh) (hξ0 : Measurable ξ0) (j : ℕ) :
    Measurable (xiW vc vh ξ0 j) := by
  have ha : Measurable fun x : G.Mt => SL2.aSL (j : ℝ) • x := measurable_aSL_smul _
  exact (measurable_const.mul ((measurable_xi0Q hvh hξ0).comp ha)).mul
    (continuous_norm.measurable.comp (hvc.comp ha))

lemma abs_xiW (j : ℕ) (x : G.Mt) : |xiW vc vh ξ0 j x| =
    Real.exp (-(j : ℝ)) * |xi0Q vh ξ0 (SL2.aSL (j : ℝ) • x)| * ‖vc (SL2.aSL (j : ℝ) • x)‖ := by
  rw [xiW, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (norm_nonneg _)]

/-- `|ξ_j|` for the chart direction is at most `κ` times `|ξ_j|` for the Hodge generator where
`‖v_c‖ ≤ κ ‖v_h‖` -/
lemma abs_xiW_le {κ' : ℝ} {j : ℕ} {x : G.Mt}
    (h : ‖vc (SL2.aSL (j : ℝ) • x)‖ ≤ κ' * ‖vh (SL2.aSL (j : ℝ) • x)‖) :
    |xiW vc vh ξ0 j x| ≤ κ' * |xiC vh ξ0 j x| := by
  have e : |xiC vh ξ0 j x| = Real.exp (-(j : ℝ)) * |xi0Q vh ξ0 (SL2.aSL (j : ℝ) • x)| *
      ‖vh (SL2.aSL (j : ℝ) • x)‖ := abs_xiW (vc := vh) j x
  rw [abs_xiW, e]
  have h0 : 0 ≤ Real.exp (-(j : ℝ)) * |xi0Q vh ξ0 (SL2.aSL (j : ℝ) • x)| :=
    mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
  calc Real.exp (-(j : ℝ)) * |xi0Q vh ξ0 (SL2.aSL (j : ℝ) • x)| * ‖vc (SL2.aSL (j : ℝ) • x)‖
      ≤ Real.exp (-(j : ℝ)) * |xi0Q vh ξ0 (SL2.aSL (j : ℝ) • x)| *
          (κ' * ‖vh (SL2.aSL (j : ℝ) • x)‖) := mul_le_mul_of_nonneg_left h h0
    _ = _ := by ring

/-- **Sheet field `xi_le` for `xiW`**, with a constant depending on the compact set only and
the angle constant `κ` of the point: from `Sheets717D.xi_le_C`. -/
theorem xiW_le_C {L : Set G.Mt} (hL : IsCompact L) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ x ∈ L, ∀ κ' : ℝ, 0 ≤ κ' →
      ‖vc (SL2.aSL (j : ℝ) • x)‖ ≤ κ' * ‖vh (SL2.aSL (j : ℝ) • x)‖ →
      |xiW vc vh ξ0 j x| ≤ κ' * C * e0C vh ξ0 j (retBack hP j x) := by
  obtain ⟨C, hC, h⟩ := xi_le_C (hP := hP) (v := vh) (ξ0 := ξ0) hL
  refine ⟨C, hC, fun j x hx κ' hκ hang => (abs_xiW_le hang).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h j x hx) hκ

lemma xi0Q_ne_zero_of_xiW {j : ℕ} {x : G.Mt} (h : xiW vc vh ξ0 j x ≠ 0) :
    xi0Q vh ξ0 (SL2.aSL (j : ℝ) • x) ≠ 0 := fun h0 => h (by rw [xiW, h0, mul_zero, zero_mul])

/-- **Sheet field `ne_of` for `xiW`** (from `Sheets717D.xiC_ne_zero`). -/
theorem xiW_ne_zero (hvc0 : ∀ y, vc y ≠ 0) (hvh0 : ∀ y, vh y ≠ 0) (j : ℕ) (x : G.Mt)
    (h : xi0Q vh ξ0 (retBack hP j x) ≠ 0) : xiW vc vh ξ0 j x ≠ 0 := by
  have h1 := xiC_ne_zero (hP := hP) hvh0 j x h
  have h2 : xi0Q vh ξ0 (SL2.aSL (j : ℝ) • x) ≠ 0 := xi0Q_ne_zero_of_xiW (vc := vh) h1
  exact mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' h2) (norm_ne_zero_iff.2 (hvc0 _))

/-- **Sheet field `ne_d` for `xiW`** (from `Sheets717D.xi0dC_ne_zero`). -/
theorem xi0dC_ne_zero_of_xiW (hvh0 : ∀ y, vh y ≠ 0) (j : ℕ) (x : G.Mt)
    (h : xiW vc vh ξ0 j x ≠ 0) : xi0dC hP vh ξ0 (qdRet G j x) ≠ 0 := by
  refine xi0dC_ne_zero j x ?_
  exact mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (xi0Q_ne_zero_of_xiW h))
    (norm_ne_zero_iff.2 (hvh0 _))

/-- **Sheet field `xi0_d` = (7.9) for `xiW`** ("the scalar class is transported as a class, and
the norm of the inverse on a quotient is bounded by that on the full space", tex 2760–2761).
The Hodge generator is not longer than the chart direction in the Hodge norm at the point
(`hmin`: `v_h` is the representative of the class of `v_c` modulo `W` of least Hodge norm);
then `CocycleFloor` and the flat/Hodge comparison on the compact set are applied to the chart
representative `ξ₀ v_c`. -/
theorem xi0_dW (hcf : CocycleFloor G) {O L : Set G.Mt} (hL : IsCompact L) (hOL : O ⊆ L)
    (K : Set (unitAreaLocus A)) (hK : IsCompact K)
    (hmin : ∀ q, G.harmQ q (vh q) ≤ G.harmQ q (vc q)) :
    ∃ C : ℝ, ∀ j : ℕ, ∀ x ∈ O, qdRet G j x ∈ K →
      |xi0dC hP vh ξ0 (qdRet G j x)| ≤ C * Real.exp (2 * j) * |xiW vc vh ξ0 j x| := by
  obtain ⟨K₁, hK₁, hcmp⟩ := G.harmQ_comparable_on_compact L hL
  obtain ⟨c, hc, hf⟩ := hcf K (G.pr '' L) hK (hL.image G.pr_cont)
  refine ⟨Real.sqrt (K₁ / c), fun j x hxO hxK => ?_⟩
  by_cases hx : G.pr x ∈ G.good
  · obtain ⟨γ, hγ⟩ := exists_deck_lsec (hP := hP) (j := j) hx
    set q := SL2.aSL (j : ℝ) • x with hq
    set w := xi0Q vh ξ0 q • vc q with hw
    have hpq : G.pr q = qdRet G j x := by rw [hq, G.pr_smul]; rfl
    have hfl := hf j q (hpq ▸ hxK) (by
      rw [hq, G.pr_smul, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
      exact ⟨x, hOL hxO, rfl⟩) w
    rw [hq, aSL_neg_smul_aSL] at hfl
    have h2 := (hcmp x (hOL hxO) w).2
    have hnw : ‖w‖ = Real.exp (j : ℝ) * |xiW vc vh ξ0 j x| := by
      rw [abs_xiW, hw, norm_smul, Real.norm_eq_abs, ← mul_assoc, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    have hH : G.harmQ q w ≤ (K₁ / c) * Real.exp (2 * j) * ‖w‖ ^ 2 := by
      have h3 : c * Real.exp (-(2 * (j : ℝ))) * G.harmQ q w ≤ K₁ * ‖w‖ ^ 2 := hfl.trans h2
      have hpos : 0 < c * Real.exp (-(2 * (j : ℝ))) := mul_pos hc (Real.exp_pos _)
      rw [← le_div_iff₀' hpos] at h3
      calc G.harmQ q w ≤ K₁ * ‖w‖ ^ 2 / (c * Real.exp (-(2 * (j : ℝ)))) := h3
        _ = (K₁ / c) * Real.exp (2 * j) * ‖w‖ ^ 2 := by
          rw [Real.exp_neg]
          field_simp
    have hWw : G.harmQ q (W0 vh ξ0 q) ≤ G.harmQ q w := by
      rw [W0, hw, G.harmQ_smul, G.harmQ_smul]
      exact mul_le_mul_of_nonneg_left (hmin q) (sq_nonneg _)
    rw [xi0dC, ← hγ, W0_deck, G.harmQ_deck, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc Real.sqrt (G.harmQ q (W0 vh ξ0 q))
        ≤ Real.sqrt ((K₁ / c) * Real.exp (2 * j) * ‖w‖ ^ 2) :=
          Real.sqrt_le_sqrt (hWw.trans hH)
      _ = Real.sqrt (K₁ / c) * Real.exp (2 * j) * |xiW vc vh ξ0 j x| := by
        have hE : Real.exp (2 * (j : ℝ)) = Real.exp (j : ℝ) ^ 2 := by
          rw [← Real.exp_natCast_mul]; norm_num
        rw [hnw, hE, show (K₁ / c) * Real.exp (j : ℝ) ^ 2 *
            (Real.exp (j : ℝ) * |xiW vc vh ξ0 j x|) ^ 2 =
            (K₁ / c) * (Real.exp (j : ℝ) ^ 2 * |xiW vc vh ξ0 j x|) ^ 2 by ring,
          Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
        ring
  · have hy : G.pr (lsec hP (qdRet G j x)) ∉ G.good := by
      show G.pr (lsec hP (SL2.aSL (j : ℝ) • G.pr x)) ∉ G.good
      rw [pr_lsec hP (G.smul_mem_support _ (G.pr_mem x))]
      exact fun h => hx ((G.smul_mem_good_iff _ _).1 h)
    rw [xi0dC, W0_eq_zero_of_not_good hy, harmQ_zero, Real.sqrt_zero, abs_zero]
    positivity

end TwoGenerators

/-! ### 3. The sheets of the field `r = 0`, `α = 1` with the class modulo `W` -/

section SheetsW

/-- **One inner sheet of the field `r = 0`, `α = 1`, with `ξ_j = xiW v_c v_h ξ₀`** (the form of
`Sheets717D.ZeroOneSheetQ` for a chart direction `v_c` and a Hodge generator `v_h`).  Fields as
in `ZeroOneSheetQ` (same classes and quotes), and `angle` (D, "In compact endpoint frames", tex
2756): on the sheet the chart direction is at most `κ` times the Hodge generator, along the
forward orbit. -/
structure ZeroOneSheetW (hP : ProperModDeck G) (η : Measure (unitAreaLocus A))
    (P : ℤ → G.Mt → G.Mt) (vc vh : G.Mt → Fin G.V.dV → ℝ) (ξ0 ζ0n : G.Mt → ℝ)
    (χ χ0 : G.Mt → ℝ) where
  I : Set G.Mt
  O : Set G.Mt
  measurableSet_I : MeasurableSet I
  measurableSet_O : MeasurableSet O
  I_subset_O : I ⊆ O
  injOn_O : InjOn G.pr O
  O_cpt : ∃ L : Set G.Mt, IsCompact L ∧ O ⊆ L
  δ : ℝ
  δ_pos : 0 < δ
  κ : ℝ
  κ_nonneg : 0 ≤ κ
  angle : ∀ x ∈ I, ∀ j : ℕ,
    ‖vc (SL2.aSL (j : ℝ) • x)‖ ≤ κ * ‖vh (SL2.aSL (j : ℝ) • x)‖
  margin : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
    |fInt 1 L| * |xiW vc vh ξ0 j x| + |fInt 0 L| * zetaP hP ζ0n j x < δ → P L x ∈ O
  PLm : ∀ (L : ℤ) (j : ℕ) (E : Set G.Mt), MeasurableSet E → E ⊆ I →
    rhoLift G η j (P L '' E) = ∫⁻ x in E, ENNReal.ofReal (Real.exp (χ x * L)) ∂(rhoLift G η j)
  chi_eq : ∀ j : ℕ, ∀ x ∈ I, χ x = χ0 (retBack hP j x)
  PLξ : ∀ (L : ℤ) (j : ℕ), ∀ x ∈ I,
    xiW vc vh ξ0 j (P L x) = Real.exp L * xiW vc vh ξ0 j x

variable {hP : ProperModDeck G} {η : Measure (unitAreaLocus A)} {P : ℤ → G.Mt → G.Mt}
  {vc vh : G.Mt → Fin G.V.dV → ℝ} {ξ0 ζ0n : G.Mt → ℝ} {χ χ0 : G.Mt → ℝ}

/-- the sheets of `Sheets717D.ZeroOneSheetQ` are the case `v_c = v_h` (`κ = 1`) -/
def _root_.RationalBilliards.Sheets717D.ZeroOneSheetQ.toW
    (S : ZeroOneSheetQ hP η P vh ξ0 ζ0n χ χ0) : ZeroOneSheetW hP η P vh vh ξ0 ζ0n χ χ0 where
  I := S.I
  O := S.O
  measurableSet_I := S.measurableSet_I
  measurableSet_O := S.measurableSet_O
  I_subset_O := S.I_subset_O
  injOn_O := S.injOn_O
  O_cpt := S.O_cpt
  δ := S.δ
  δ_pos := S.δ_pos
  κ := 1
  κ_nonneg := zero_le_one
  angle := fun _ _ _ => by rw [one_mul]
  margin := S.margin
  PLm := S.PLm
  chi_eq := S.chi_eq
  PLξ := S.PLξ

/-- **`ZeroOneSheetF` from `ZeroOneSheetW`** (the consumer's sheet, as
`Sheets717D.ZeroOneSheetQ.toF`): `xi_le` with the constant `(κ + 1) C_L` (`xiW_le_C`), `ne_of`
(`xiW_ne_zero`), `ne_d` (`xi0dC_ne_zero_of_xiW`), `xi0_d` = (7.9) (`xi0_dW`). -/
noncomputable def ZeroOneSheetW.toF (S : ZeroOneSheetW hP η P vc vh ξ0 ζ0n χ χ0)
    (hvc0 : ∀ y, vc y ≠ 0) (hvh0 : ∀ y, vh y ≠ 0) (hζ0 : ∀ y, 0 ≤ ζ0n y)
    (hcf : CocycleFloor G) (hmin : ∀ q, G.harmQ q (vh q) ≤ G.harmQ q (vc q)) :
    ZeroOneSheetF hP η P (xiW vc vh ξ0) (zetaP hP ζ0n) (xi0Q vh ξ0) ζ0n (xi0dC hP vh ξ0)
      (e0C vh ξ0) χ χ0 where
  C := (S.κ + 1) *
    (xiW_le_C (hP := hP) (vc := vc) (vh := vh) (ξ0 := ξ0) S.O_cpt.choose_spec.1).choose
  C_pos := mul_pos (by linarith [S.κ_nonneg])
    (xiW_le_C (hP := hP) (vc := vc) (vh := vh) (ξ0 := ξ0) S.O_cpt.choose_spec.1).choose_spec.1
  sheet :=
    { I := S.I
      O := S.O
      measurableSet_I := S.measurableSet_I
      measurableSet_O := S.measurableSet_O
      I_subset_O := S.I_subset_O
      injOn_O := S.injOn_O
      δ := S.δ
      δ_pos := S.δ_pos
      margin := S.margin
      PLm := S.PLm
      chi_eq := S.chi_eq
      PLξ := S.PLξ
      ne_of := fun j x _ h => xiW_ne_zero hvc0 hvh0 j x h
      ne_d := fun j x _ h => xi0dC_ne_zero_of_xiW hvh0 j x h
      zeta_le := fun _ _ _ => le_rfl
      xi_le := fun j x hx => by
        have hspec := (xiW_le_C (hP := hP) (vc := vc) (vh := vh) (ξ0 := ξ0)
          S.O_cpt.choose_spec.1).choose_spec
        have h := hspec.2 j x (S.O_cpt.choose_spec.2 (S.I_subset_O hx)) S.κ S.κ_nonneg
          (S.angle x hx j)
        refine h.trans ?_
        have h0 : 0 ≤ (xiW_le_C (hP := hP) (vc := vc) (vh := vh) (ξ0 := ξ0)
            S.O_cpt.choose_spec.1).choose * e0C vh ξ0 j (retBack hP j x) :=
          mul_nonneg hspec.1.le (e0C_nonneg _ _)
        nlinarith [S.κ_nonneg]
      xi0_d := fun K hK =>
        xi0_dW hcf S.O_cpt.choose_spec.1 S.O_cpt.choose_spec.2 K hK hmin }
  zeta_nonneg _ _ _ := mul_nonneg (Real.exp_pos _).le (hζ0 _)

end SheetsW

/-! ### 4. The sheets `ZeroOneSheetW` of the pinned maps `P_L`, from the atlas -/

section Atlas

open Thm18.StratumInputs Thm18.GeomCoords Thm18.Sheets717Atlas SlicePL SheetInputs Meas77
open Matrix

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- `ξ_j = xiW` is the coordinate `ξ` at the point times the norm of the chart generator, where
the index-zero point lies in the equivariance locus of the Hodge generator and the coefficient
is the moving-origin component there (tex 2749–2751). -/
lemma xiW_eq_xiCoord (D : I.CoordData dw dq) {B : I.G.Mt → ℝ}
    (hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y) {vc vh : I.G.Mt → Fin I.G.V.dV → ℝ}
    {ξ0 : I.G.Mt → ℝ} (j : ℕ) {x : I.G.Mt}
    (hξ : ξ0 (SL2.aSL (j : ℝ) • x) = xiCoord D B 1 (SL2.aSL (j : ℝ) • x))
    (hxe : SL2.aSL (j : ℝ) • x ∈ eqvGood vh ξ0) :
    xiW vc vh ξ0 j x = xiCoord D B 1 x * ‖vc (SL2.aSL (j : ℝ) • x)‖ := by
  unfold xiW xi0Q
  rw [indicator_of_mem hxe, hξ, xiCoord_aSL D hBc, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul]

/-- **The `ξ`-fields of the sheet for `xiW`**: at a good point `x` such that `a_j x` and
`a_j P_L x` lie in the equivariance locus of the Hodge generator and the coefficient is the
moving-origin component at these points, with a chart generator constant on enlarged cosets (`hvc`,
D, tex 2748) and at least as long as the chart direction (`hvn`; `v_c = e` is allowed): the
`ξ`-part of the displacement is at most `|ξ_j|`, and the second formula of (7.10) holds (tex 2768,
by substitution: `SheetInputs.xiCoord_PLglob`). -/
theorem xiW_fields (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    {D : I.CoordData dw dq} {Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ)} {B : I.G.Mt → ℝ}
    (hF0 : ∀ x, (Fv x).1 = 0) (hFα : ∀ x, (Fv x).2.1 = 1) (hFB : ∀ x, (Fv x).2.2.1 = B x)
    (hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y)
    {vc vh : I.G.Mt → Fin I.G.V.dV → ℝ} (hvc : ∀ x y, qcP Pf x = qcP Pf y → vc x = vc y)
    {ξ0 : I.G.Mt → ℝ} (j : ℕ) {x : I.G.Mt} (hx : GoodF D Pf x)
    (hξx : ξ0 (SL2.aSL (j : ℝ) • x) = xiCoord D B 1 (SL2.aSL (j : ℝ) • x))
    (hxe : SL2.aSL (j : ℝ) • x ∈ eqvGood vh ξ0) (hvn : ‖D.e (Zs D x)‖ ≤ ‖vc x‖) :
    |xiCoord D B 1 x| * ‖D.e (Zs D x)‖ ≤ |xiW vc vh ξ0 j x| ∧
      ∀ L : ℤ,
        ξ0 (SL2.aSL (j : ℝ) • PLglob D Pf (fun y => GfFlow Fv L y) x) =
          xiCoord D B 1 (SL2.aSL (j : ℝ) • PLglob D Pf (fun y => GfFlow Fv L y) x) →
        SL2.aSL (j : ℝ) • PLglob D Pf (fun y => GfFlow Fv L y) x ∈ eqvGood vh ξ0 →
        xiW vc vh ξ0 j (PLglob D Pf (fun y => GfFlow Fv L y) x) =
          Real.exp L * xiW vc vh ξ0 j x := by
  refine ⟨?_, fun L hξL hLe => ?_⟩
  · rw [xiW_eq_xiCoord D hBc j hξx hxe, abs_mul, abs_norm, hvc _ _ (qcP_aSL (j : ℝ) x)]
    exact mul_le_mul_of_nonneg_left hvn (abs_nonneg _)
  · rw [xiW_eq_xiCoord D hBc j hξL hLe, xiW_eq_xiCoord D hBc j hξx hxe,
      xiCoord_PLglob hPc hF0 hFα hFB hBc L hx, hvc _ _ (qcP_aSL (j : ℝ) _),
      hvc _ _ (qcP_aSL (j : ℝ) x), hvc _ _ (qcP_PLglob (D := D) hPc _ x), one_mul]
    ring

/-- **The field `angle` of `ZeroOneSheetW` from the chart normalization at the point**: if the
chart generator is constant on enlarged cosets, `W` is invariant under the diagonal flow and
`v_h - v_c ∈ W` at `a_j x`, then `‖v_c x‖ ≤ κ ‖v_c x + w‖` for all `w ∈ W_x` gives
`‖v_c(a_j x)‖ ≤ κ ‖v_h(a_j x)‖`. -/
lemma angle_of_class {W : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hWa : ∀ (s : ℝ) q, W (SL2.aSL s • q) = W q)
    {vc vh : I.G.Mt → Fin I.G.V.dV → ℝ} (hvc : ∀ x y, qcP Pf x = qcP Pf y → vc x = vc y)
    {κ' : ℝ} {x : I.G.Mt} {j : ℕ}
    (hcls : vh (SL2.aSL (j : ℝ) • x) - vc (SL2.aSL (j : ℝ) • x) ∈ W (SL2.aSL (j : ℝ) • x))
    (h : ∀ w ∈ W x, ‖vc x‖ ≤ κ' * ‖vc x + w‖) :
    ‖vc (SL2.aSL (j : ℝ) • x)‖ ≤ κ' * ‖vh (SL2.aSL (j : ℝ) • x)‖ := by
  rw [hWa, hvc _ _ (qcP_aSL (j : ℝ) x)] at hcls
  have := h _ hcls
  rwa [add_sub_cancel, ← hvc _ _ (qcP_aSL (j : ℝ) x)] at this

/-- **For `ξ₀ = xiCoord`, the locus of equivariance modulo `W` is invariant under the diagonal
flow**, if `W` is (`hWa`, D: the free directions are read on the whole enlarged fiber) and the
chart generator is constant on enlarged cosets. -/
theorem aSL_mem_eqvModW_xiCoord (D : I.CoordData dw dq) {B : I.G.Mt → ℝ}
    (hBc : ∀ x y, qcP Pf x = qcP Pf y → B x = B y) (α : ℝ)
    {W : I.G.Mt → Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hWa : ∀ (s : ℝ) q, W (SL2.aSL s • q) = W q)
    {vc : I.G.Mt → Fin I.G.V.dV → ℝ} (hvc : ∀ x y, qcP Pf x = qcP Pf y → vc x = vc y)
    (s : ℝ) {p : I.G.Mt} (hp : p ∈ eqvModW W vc (xiCoord D B α)) :
    SL2.aSL s • p ∈ eqvModW W vc (xiCoord D B α) := by
  refine ⟨?_, fun γ => ?_⟩
  · rw [I.G.pr_smul]
    exact (I.G.smul_mem_good_iff _ _).2 hp.1
  · rw [I.G.deck_comm, xiCoord_aSL D hBc, xiCoord_aSL D hBc, hvc _ _ (qcP_aSL s (γ • p)),
      hvc _ _ (qcP_aSL s p), mul_smul, mul_smul, ← smul_sub, hWa]
    exact (W _).smul_mem _ (hp.2 γ)

/-! ### 4b. The two objects for the stage frames -/

open Classical in
/-- **The chart generator of the stage frames**: the scalar direction `e` read at the normalized
centre, replaced by a fixed nonzero vector on the components where it vanishes (degenerate
frames; so that it is nonzero at every point, `vcOf_ne_zero`).  It is constant on enlarged
cosets at every point (`vcOf_eq_of_qcP`) and equals the direction `e (Zs D x)` of the
displacement of `P_L` on complete components with `e ≠ 0` (`vcOf_eq_e_Zs`). -/
noncomputable def vcOf (D : I.CoordData dw dq) (x : I.G.Mt) : Fin I.G.V.dV → ℝ :=
  if D.e (Z0 I x) = 0 then fun _ => 1 else D.e (Z0 I x)

lemma vcOf_eq_of_qcP (D : I.CoordData dw dq) {x y : I.G.Mt} (h : qcP Pf x = qcP Pf y) :
    vcOf D x = vcOf D y := by
  unfold vcOf
  rw [D.const_e _ _ (congrArg Prod.fst h)]

lemma vcOf_eq_e_Zs (D : I.CoordData dw dq) {x : I.G.Mt}
    (hx : I.G.comp (Z0 I x) ∈ I.G.completeC) (hne : D.e (Z0 I x) ≠ 0) :
    vcOf D x = D.e (Zs D x) := by
  unfold vcOf
  split_ifs with h
  · exact absurd h hne
  · exact D.const_e _ _ (by rw [Zs, comp_shift hx])

/-- `hvc0` of `Stage717.mkIn717FW` for the chart generator of the stage frames -/
lemma vcOf_ne_zero (D : I.CoordData dw dq) (hV : 0 < I.G.V.dV) (x : I.G.Mt) : vcOf D x ≠ 0 := by
  unfold vcOf
  split_ifs with h
  · exact fun h0 => one_ne_zero (congrFun h0 ⟨0, hV⟩)
  · exact h

/-- the bound of the norm, for the chart generator of the stage frames -/
lemma norm_e_le_vcOf (D : I.CoordData dw dq) {x : I.G.Mt}
    (hx : I.G.comp (Z0 I x) ∈ I.G.completeC) : ‖D.e (Zs D x)‖ ≤ ‖vcOf D x‖ := by
  by_cases hne : D.e (Z0 I x) = 0
  · have : D.e (Zs D x) = D.e (Z0 I x) := D.const_e _ _ (by rw [Zs, comp_shift hx])
    rw [this, hne, norm_zero]
    exact norm_nonneg _
  · rw [vcOf_eq_e_Zs D hx hne]

/-- **The free directions `W = span(y, A)` of the stage frames** at the least-norm point of the
coset (tex 2683). -/
noncomputable def WOf (D : I.CoordData dw dq) (x : I.G.Mt) :
    Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  LinearMap.range (Mw D (Zs D x)).mulVecLin

lemma mem_WOf {D : I.CoordData dw dq} {x : I.G.Mt} {w : Fin I.G.V.dV → ℝ} :
    w ∈ WOf D x ↔ ∃ u, Mw D (Zs D x) *ᵥ u = w := by
  simp [WOf]

/-- the planes `W` almost everywhere, for the stage frames -/
lemma WOf_aSL (D : I.CoordData dw dq) (s : ℝ) (q : I.G.Mt) :
    WOf D (SL2.aSL s • q) = WOf D q := by
  simp only [WOf, Zs, Z0_aSL]

/-- the deck rule of the planes at a point -/
lemma rho_mem_WOf {D : I.CoordData dw dq} {γ : I.G.Γ} {p : I.G.Mt}
    (h : ∀ u, ∃ u', I.G.ρ γ (Mw D (Zs D p) *ᵥ u) = Mw D (Zs D (γ • p)) *ᵥ u') :
    ∀ w ∈ WOf D p, I.G.ρ γ w ∈ WOf D (γ • p) := by
  intro w hw
  obtain ⟨u, rfl⟩ := mem_WOf.1 hw
  obtain ⟨u', hu'⟩ := h u
  exact mem_WOf.2 ⟨u', hu'.symm⟩

/-- **`eqvModW` for the stage frames**: at a point over the good locus all of whose deck translates
have complete normalized components with `e ≠ 0`, the equivariance of the frames together with the
scalar rule `ξ₀(γp) = a ξ₀(p)` (tex 2741–2742: "Each
vector has a unique lift, hence its field is equivariant") gives the equivariance of `ξ₀ e` modulo
`W`. No condition `u_e = 0` on the free part of the frame change is needed. -/
theorem mem_eqvModW_stage {D : I.CoordData dw dq} {ξ0 : I.G.Mt → ℝ} {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) (hc : ∀ γ : I.G.Γ, I.G.comp (Z0 I (γ • p)) ∈ I.G.completeC)
    (hne : ∀ γ : I.G.Γ, D.e (Z0 I (γ • p)) ≠ 0)
    (h : ∀ γ : I.G.Γ, ∃ a : ℝ, ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ (D.e (Zs D p)) = a • D.e (Zs D (γ • p)) + Mw D (Zs D (γ • p)) *ᵥ ue ∧
        ξ0 (γ • p) = a * ξ0 p) :
    p ∈ eqvModW (WOf D) (vcOf D) ξ0 := by
  refine mem_eqvModW_of_scalar hp fun γ => ?_
  obtain ⟨a, ue, h1, h2⟩ := h γ
  refine ⟨a, _, mem_WOf.2 ⟨ue, rfl⟩, ?_, h2⟩
  have e1 : vcOf D p = D.e (Zs D p) :=
    vcOf_eq_e_Zs D (by simpa using hc 1) (by simpa using hne 1)
  rw [e1, vcOf_eq_e_Zs D (hc γ) (hne γ), h1]

/-- **The set `T` for the stage frames**: the points at all of whose deck translates the planes `W`
are carried by the deck matrices. -/
def TW (D : I.CoordData dw dq) : Set I.G.Mt :=
  {p | ∀ γ δ : I.G.Γ, ∀ u, ∃ u',
    I.G.ρ γ (Mw D (Zs D (δ • p)) *ᵥ u) = Mw D (Zs D (γ • δ • p)) *ᵥ u'}

/-- `TW` is measurable -/
lemma smul_mem_TW {D : I.CoordData dw dq} (δ₀ : I.G.Γ) (p : I.G.Mt) (hp : p ∈ TW D) :
    δ₀ • p ∈ TW D := fun γ δ u => by
  have := hp γ (δ * δ₀) u
  rwa [mul_smul] at this

/-- almost every point lies in `TW` -/
lemma aSL_mem_TW {D : I.CoordData dw dq} (s : ℝ) (p : I.G.Mt) (hp : p ∈ TW D) :
    SL2.aSL s • p ∈ TW D := fun γ δ u => by
  have := hp γ δ u
  simpa only [I.G.deck_comm, Zs, Z0_aSL] using this

/-- the planes `W` are carried by the deck matrices on `TW` -/
lemma rho_mem_WOf_of_TW {D : I.CoordData dw dq} (γ : I.G.Γ) (p : I.G.Mt) (hp : p ∈ TW D) :
    ∀ w ∈ WOf D p, I.G.ρ γ w ∈ WOf D (γ • p) :=
  rho_mem_WOf (by simpa using hp γ 1)

/-- almost every point lies in `TW` (the deck group is countable and the lift is deck invariant) -/
theorem ae_mem_TW {D : I.CoordData dw dq} {η : Measure (unitAreaLocus A)}
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw D (Zs D p) *ᵥ u) = Mw D (Zs D (γ • p)) *ᵥ u') :
    ∀ᵐ p ∂(I.G.lift η), p ∈ TW D := by
  have h := ae_all_iff.2 fun γ : I.G.Γ => ae_all_iff.2 fun δ : I.G.Γ =>
    I.ae_deck_of_ae η δ (hW γ)
  filter_upwards [h] with p hp γ δ using hp γ δ

/-! ### 4c. The trivial sheets, where the coefficient vanishes -/

/-- **The sheets where `ξ₀` vanishes along the forward orbit** (the
case in which the ray algebra has no field over `(0, 1)`, so that `xi0Ray = 0`): with `P_L = id`
and `χ = χ0 = 0` every field of `Sheets717D.ZeroOneSheetQ` holds on the atlas sheets (`margin`:
`x ∈ O`; `PLm`: the multiplier is `1`; `PLξ`: both sides vanish). No field of the ray algebra and
no hypothesis on a lift is needed in this case; this is the second branch of the conditional form
of the sheets. -/
theorem trivial_sheets {hP : ProperModDeck I.G} {η : Measure (unitAreaLocus A)}
    (𝒜 : SheetAtlas I.G) {v : I.G.Mt → Fin I.G.V.dV → ℝ} {ξ0 ζ0n : I.G.Mt → ℝ}
    {G₀ : Set I.G.Mt} (hG₀m : MeasurableSet G₀) (hgd : ∀ x ∈ G₀, I.G.pr x ∈ I.G.good)
    (h0 : ∀ x ∈ G₀, ∀ j : ℕ, xi0Q v ξ0 (SL2.aSL (j : ℝ) • x) = 0)
    {C : Set I.G.Mt} (hC : IsCompact C) :
    ∃ (N : ℕ) (S : Fin N → ZeroOneSheetQ hP η (fun _ => id) v ξ0 ζ0n (fun _ => 0)
        (fun _ => 0)), C ∩ G₀ ⊆ ⋃ k, (S k).I := by
  obtain ⟨F, hF⟩ := 𝒜.cover C hC
  have hx0 : ∀ x ∈ G₀, ∀ j : ℕ, xiC v ξ0 j x = 0 := fun x hx j => by
    rw [xiC, h0 x hx j, mul_zero, zero_mul]
  refine ⟨F.card, fun k =>
    { I := 𝒜.In (F.equivFin.symm k).1 ∩ G₀
      O := 𝒜.Out (F.equivFin.symm k).1
      measurableSet_I := (𝒜.mIn _).inter hG₀m
      measurableSet_O := 𝒜.mOut _
      I_subset_O := inter_subset_left.trans (𝒜.sub _)
      injOn_O := 𝒜.inj _
      O_cpt := 𝒜.cpt _
      δ := 𝒜.δ (F.equivFin.symm k).1
      δ_pos := 𝒜.hδ (F.equivFin.symm k).1
      margin := fun _ _ x hx _ => 𝒜.sub (F.equivFin.symm k).1 hx.1
      PLm := fun L j E _ _ => by
        simp only [image_id, zero_mul, Real.exp_zero, ENNReal.ofReal_one, lintegral_one,
          Measure.restrict_apply MeasurableSet.univ, univ_inter]
      chi_eq := fun _ _ _ => rfl
      PLξ := fun L j x hx => by
        rw [id, hx0 x hx.2 j, mul_zero] }, ?_⟩
  rintro x ⟨hxC, hxG⟩
  obtain ⟨i, hiF, hxi⟩ := mem_iUnion₂.1 (hF ⟨hxC, hgd x hxG⟩)
  refine mem_iUnion.2 ⟨F.equivFin ⟨i, hiF⟩, ?_⟩
  show x ∈ 𝒜.In (F.equivFin.symm (F.equivFin ⟨i, hiF⟩)).1 ∩ G₀
  rw [Equiv.symm_apply_apply]
  exact ⟨hxi, hxG⟩

end Atlas

end Sheets717ModW
end RationalBilliards

open scoped Matrix CompactlySupported BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18
namespace Stage717

/-! ### 5. The builder of `In717F` from the sheets `ZeroOneSheetW` -/

open Dynamics Moduli GeomCoords StratumInputs StageForecastV3 LabelMeas StratumExp ExperimentCore
open Centered Units2 SectionToBox Glue18 Meas77 RaysV3 BackwardMoments
open _root_.RationalBilliards.Ray717E Thm18.Ray717E SheetInputs
open Sheets717 In717Repair GeomIn717 Sheets717D Sheets717ModW

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

/-- **`In717F` from the sheets `ZeroOneSheetW`** (with a chart generator `v_c` and a Hodge
generator `v_h`; same field values except `ξ_j = xiW v_c v_h ξ₀` and the Hodge-side quantities
`xi0Q`, `xi0dC`, `e0C` taken for `v_h`). The exact equivariance `hξeq` is asked for the Hodge
generator only (`Sheets717ModW.hξeq_of_modW` proves it from the equivariance modulo `W` of the
chart field); `hY` ((5.4)) is asked for `v_h`; `hmin`: the Hodge generator is minimal. The other
inputs are the facts of the rays and of the charts. -/
noncomputable def mkIn717FW {hP : ProperModDeck I.G} {η : Measure (unitAreaLocus A)}
    [IsProbabilityMeasure η] [IsFiniteMeasure μ] [PolishSpace I.G.Mt]
    {B : Type} [MeasurableSpace B] {qc : I.G.Mt → B} {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    (hsupp : η (μ.support)ᶜ = 0) (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    (CF : ChartFacts717E I η qc φ Ψ) (QF : QFrame717 I η n)
    (RF : RayFacts717E I hP η qc φ Ψ QF.ιQ)
    (vc vh : I.G.Mt → Fin I.G.V.dV → ℝ) (hvc : Measurable vc) (hvh : Measurable vh)
    (hvc0 : ∀ y, vc y ≠ 0) (hvh0 : ∀ y, vh y ≠ 0)
    (hmin : ∀ q, I.G.harmQ q (vh q) ≤ I.G.harmQ q (vc q))
    (hξeq : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η),
      RF.ξ0 (γ • p) • vh (γ • p) = RF.ξ0 p • I.G.ρ γ (vh p))
    (hY : ∀ᵐ y ∂(I.G.lift η), I.G.YperpEventually y ∧ I.G.V.Ωf (vh y) (I.G.dev y).2 = 0)
    (hcf : CocycleFloor I.G) (ζ0n : I.G.Mt → ℝ) (hζ0 : Measurable ζ0n)
    (hζ0nn : ∀ y, 0 ≤ ζ0n y)
    (P0 : ℤ → I.G.Mt → I.G.Mt) (χ χ0 : I.G.Mt → ℝ) (hχ0 : Measurable χ0)
    (G₀ : Set I.G.Mt) (hG₀ : ∀ j, I.G.lift η (projRet hP j ⁻¹' G₀ᶜ) = 0)
    (hsheets : ∀ C : Set I.G.Mt, IsCompact C → ∃ (N : ℕ)
      (S : Fin N → ZeroOneSheetW hP η P0 vc vh RF.ξ0 ζ0n χ χ0), C ∩ G₀ ⊆ ⋃ i, (S i).I) :
    In717F I η qc φ Ψ where
  hm0 := lift_ne_zero_of_prob η hsupp
  hΘm := .of_measurable CF.hΘm
  hUfree := CF.hUfree
  τd := CF.τd
  hτd := CF.hτd
  hdeckN := CF.hdeckN
  hcen := CF.hcen
  hrec := CF.hrec
  hag1 := RF.hag1
  hdataPos α hα Fv hFv h := (RF.hdataPos α hα Fv hFv h).map fun E => E.toB hgood hgen
  hdataNeg α hα Fv hFv h := (RF.hdataNeg α hα Fv hFv h).map fun E => E.toB hgood hgen
  ιQ := QF.ιQ
  hιQ := QF.hιQ
  hιQK := QF.hιQK
  hQS := QF.hQS
  hag0 := RF.hag0
  ξ0 := xi0Q vh RF.ξ0
  hξ0 := measurable_xi0Q hvh RF.hξ0
  hB := by
    filter_upwards [RF.hB, ae_xi0Q_eq hgood hξeq] with p h1 h2 hk b d hbd
    rw [h2]
    exact h1 hk b d hbd
  Y0 := I.G.Mt
  Z0 := ℕ × I.G.Mt
  φ0 := projRet hP
  ρ0 k := copies (rhoLift I.G η k)
  q0 := onC (retBack hP)
  hq0 j := (measurable_retBack hP j).comp measurable_snd
  qd0 := onC (qdRet I.G)
  P0 := PC P0
  ξ := scl (xiW vc vh RF.ξ0)
  ζn := onC (zetaP hP ζ0n)
  hξm := measurable_scl (measurable_xiW hvc hvh RF.hξ0)
  hζnm := measurable_onC (measurable_zetaP hζ0)
  ζ0n := ζ0n
  hζ0 := hζ0
  ξ0d := xi0dC hP vh RF.ξ0
  hξ0d := measurable_xi0dC hvh RF.hξ0
  e0 := e0C vh RF.ξ0
  he0 := measurable_e0C hvh RF.hξ0
  hdec0 := hY.mono fun _ hy => tendsto_e0C hy.1 hy.2
  hret0 := returnsL_projRet hP η hgood hgen
  χ p := χ p.2
  χ0 := χ0
  hχ0 := hχ0
  G₀ := G₀
  hG₀ := hG₀
  hsheets0 C hC := by
    obtain ⟨N, S, hS⟩ := hsheets C hC
    exact ⟨N, fun i => (((S i).toF hvc0 hvh0 hζ0nn hcf hmin).toDC hgood).toCopy, hS⟩

end Stage717
end Thm18
end RationalBilliards
