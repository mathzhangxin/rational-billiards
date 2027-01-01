/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec05_Lemma55_56_FullKernel
import RationalBilliards.Statements.Sec02_AffineMeasure_Initial

/-!
# Lemma 5.5: compact endpoints in the original norms, and the growth rates under the affine measure

* `Setting.lemma_5_5_compact`: the last sentence of Lemma 5.5 (tex 1811-1812): the exterior estimate
  on `π⁻¹ B` in the ambient harmonic norms ("the original norms") when both endpoints lie in a
  compact set;
* `Setting.Mrate_eq`: "`M_i` is the sum of the largest `i` exponents on the preimage of `B`", the
  exponents being `λ_1, …, λ_n, 0, …, 0, λ_{n+1}, …, λ_{2n}` with `r` zeros (consequence (2), tex
  1839-1847);
* `Setting.growth_rates`: under the affine measure the exterior norms on `π⁻¹ B` grow with the rates
  `M_i`, in both time directions, in the `J` norm and in the ambient norm at the times of return to
  a compact set (consequence (2)).

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle

/-! ### Exterior norms for two norms -/

/-- (D) the logarithm of the norm of `⋀^i T` lies in `[lo, hi]`, when the norm of the source is
`v ↦ |E₀ v|` and the norm of the target is `v ↦ |E₁ v|` (`E₀`, `E₁` injective).  As for `extNormSq`
the norm of `⋀^i T` is the largest factor by which `T` changes the volume of an `i`-frame; the
volume of a frame `P` in the norm `|E ·|` is `√(gramDet (E P))`. -/
def ExtNormWithin {a b d : ℕ} (i : ℕ) (E₀ : Matrix (Fin a) (Fin d) ℝ)
    (E₁ : Matrix (Fin b) (Fin d) ℝ) (T : Matrix (Fin d) (Fin d) ℝ) (lo hi : ℝ) : Prop :=
  (∀ P : Matrix (Fin d) (Fin i) ℝ,
    √(gramDet (E₁ * (T * P))) ≤ Real.exp hi * √(gramDet (E₀ * P))) ∧
  ∃ P : Matrix (Fin d) (Fin i) ℝ, 0 < gramDet (E₀ * P) ∧
    Real.exp lo * √(gramDet (E₀ * P)) ≤ √(gramDet (E₁ * (T * P)))

/-- a bounded matrix changes the volumes of frames by a bounded factor -/
theorem exists_gramDet_mul_le (a d i : ℕ) (B : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ E : Matrix (Fin a) (Fin d) ℝ, (∀ k l, |E k l| ≤ B) → ∀ P : Matrix (Fin d) (Fin i) ℝ,
      gramDet (E * P) ≤ C * gramDet P := by
  set b : ℝ := d * |B| with hb
  have hb0 : 0 ≤ b := by positivity
  refine ⟨(i.factorial : ℝ) * (a * (b * b)) ^ i + 1, by positivity, fun E hE P => ?_⟩
  rcases (gramDet_nonneg P).eq_or_lt with h0 | hpos
  · -- a degenerate frame stays degenerate
    have h1 : ¬ Function.Injective P.mulVec := fun h =>
      absurd ((gramDet_pos_iff P).2 h) (by rw [← h0]; exact lt_irrefl _)
    have h2 : ¬ 0 < gramDet (E * P) := fun h => h1 fun u v huv =>
      (gramDet_pos_iff _).1 h (by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact congrArg _ huv)
    rw [← h0, mul_zero]; exact not_lt.1 h2
  · obtain ⟨X, hX⟩ := RelPrefix58.exists_onz hpos
    have h1 : X.det ^ 2 * gramDet P = 1 := by
      have := congrArg Matrix.det hX
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      rw [gramDet]; linarith
    have hQ : (P * X)ᵀ * (P * X) = 1 := by
      rw [Matrix.transpose_mul, ← hX]; simp only [Matrix.mul_assoc]
    have hQe : ∀ k l, |(P * X) k l| ≤ 1 := by
      intro k l
      have h2 := congrFun (congrFun hQ l) l
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
      have h3 : (P * X) k l * (P * X) k l ≤ 1 := by
        rw [← h2]
        exact Finset.single_le_sum (f := fun k => (P * X)ᵀ l k * (P * X) k l)
          (fun k _ => mul_self_nonneg _) (Finset.mem_univ k)
      exact abs_le_one_iff_mul_self_le_one.2 h3
    have hEQ : ∀ k l, |(E * (P * X)) k l| ≤ b := by
      intro k l
      rw [Matrix.mul_apply]
      calc |∑ s, E k s * (P * X) s l| ≤ ∑ s, |E k s * (P * X) s l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s : Fin d, |B| := Finset.sum_le_sum fun s _ => by
            rw [abs_mul]
            calc |E k s| * |(P * X) s l| ≤ |B| * 1 :=
                  mul_le_mul ((hE k s).trans (le_abs_self _)) (hQe s l) (abs_nonneg _)
                    (abs_nonneg _)
              _ = |B| := mul_one _
        _ = b := by simp [hb]
    have hG : ∀ k l, |((E * (P * X))ᵀ * (E * (P * X))) k l| ≤ a * (b * b) := by
      intro k l
      rw [Matrix.mul_apply]
      calc _ ≤ ∑ s, |(E * (P * X))ᵀ k s * (E * (P * X)) s l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s : Fin a, b * b := Finset.sum_le_sum fun s _ => by
            rw [abs_mul]
            exact mul_le_mul (hEQ s k) (hEQ s l) (abs_nonneg _) hb0
        _ = _ := by simp
    have h4 : gramDet (E * (P * X)) ≤ (i.factorial : ℝ) * (a * (b * b)) ^ i := by
      rw [gramDet, Matrix.det_apply]
      refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
      calc _ ≤ ∑ _σ : Equiv.Perm (Fin i), (a * (b * b)) ^ i := Finset.sum_le_sum fun σ _ => by
            have e : |Equiv.Perm.sign σ • ∏ t, ((E * (P * X))ᵀ * (E * (P * X))) (σ t) t| =
                ∏ t, |((E * (P * X))ᵀ * (E * (P * X))) (σ t) t| := by
              rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
                simp [h, Finset.abs_prod]
            rw [e]
            calc _ ≤ ∏ _t : Fin i, a * (b * b) := by gcongr with t; exact hG _ _
              _ = _ := by simp
        _ = _ := by simp [Fintype.card_perm]
    rw [← Matrix.mul_assoc, gramDet_mul_right] at h4
    calc gramDet (E * P) = (X.det ^ 2 * gramDet (E * P)) * gramDet P := by
          rw [mul_right_comm, h1, one_mul]
      _ ≤ ((i.factorial : ℝ) * (a * (b * b)) ^ i + 1) * gramDet P :=
          mul_le_mul_of_nonneg_right (h4.trans (le_add_of_nonneg_right zero_le_one)) hpos.le

/-- an invertible matrix has positive exterior norms -/
theorem extNormSq_pos {d i : ℕ} (hi : i ≤ d) {T : Matrix (Fin d) (Fin d) ℝ} (hT : IsUnit T.det) :
    0 < extNormSq i T := by
  set P : Matrix (Fin d) (Fin i) ℝ := (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (Fin.castLE hi)
  have hP : 0 < gramDet P := by
    have h1 : Pᵀ * P = 1 := by
      ext k l
      simp [P, Matrix.mul_apply, Matrix.one_apply, (Fin.castLE_injective hi).eq_iff]
    rw [gramDet, h1, Matrix.det_one]; exact one_pos
  have h1 := gramDet_mul_left_pos hT ((gramDet_pos_iff P).1 hP)
  have h2 := h1.trans_le (gramDet_mul_le_extNormSq T P)
  exact (extNormSq_nonneg T).lt_of_ne fun h => by
    rw [← h, zero_mul] at h2; exact lt_irrefl _ h2

/-- **comparable norms at both ends change the logarithm of an exterior norm by a bounded amount**
-/
theorem exists_extNormWithin (a b d i : ℕ) (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (E₀ : Matrix (Fin a) (Fin d) ℝ) (E₁ : Matrix (Fin b) (Fin d) ℝ)
      (F₀ : Matrix (Fin d) (Fin a) ℝ) (F₁ : Matrix (Fin d) (Fin b) ℝ)
      (T : Matrix (Fin d) (Fin d) ℝ) (lo hi : ℝ),
      (∀ k l, |E₀ k l| ≤ B) → (∀ k l, |E₁ k l| ≤ B) → (∀ k l, |F₀ k l| ≤ B) →
      (∀ k l, |F₁ k l| ≤ B) → F₀ * E₀ = 1 → F₁ * E₁ = 1 → 0 < extNormSq i T →
      lo ≤ Real.log (extNormSq i T) / 2 → Real.log (extNormSq i T) / 2 ≤ hi →
      ExtNormWithin i E₀ E₁ T (lo - C) (hi + C) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_gramDet_mul_le a d i B
  obtain ⟨C₂, hC₂, h₂⟩ := exists_gramDet_mul_le b d i B
  obtain ⟨C₃, hC₃, h₃⟩ := exists_gramDet_mul_le d a i B
  obtain ⟨C₄, hC₄, h₄⟩ := exists_gramDet_mul_le d b i B
  set M := max 1 (max (max C₁ C₂) (max C₃ C₄)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have m1 : C₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m2 : C₂ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m3 : C₃ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have m4 : C₄ ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM0 : 0 < M := one_pos.trans_le hM1
  refine ⟨Real.log (2 * M), Real.log_nonneg (by linarith), ?_⟩
  intro E₀ E₁ F₀ F₁ T lo hi hE₀ hE₁ hF₀ hF₁ hFE₀ hFE₁ hT hlo hhi
  set X := extNormSq i T with hX
  have hX' : √X = Real.exp (Real.log X / 2) := by
    rw [← Real.log_sqrt hT.le, Real.exp_log (Real.sqrt_pos.2 hT)]
  have hMe : Real.exp (Real.log (2 * M)) = 2 * M := Real.exp_log (by positivity)
  have back₀ : ∀ P : Matrix (Fin d) (Fin i) ℝ, gramDet P ≤ M * gramDet (E₀ * P) := fun P => by
    have := h₃ F₀ hF₀ (E₀ * P)
    rw [← Matrix.mul_assoc, hFE₀, Matrix.one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right m3 (gramDet_nonneg _))
  have back₁ : ∀ P : Matrix (Fin d) (Fin i) ℝ, gramDet P ≤ M * gramDet (E₁ * P) := fun P => by
    have := h₄ F₁ hF₁ (E₁ * P)
    rw [← Matrix.mul_assoc, hFE₁, Matrix.one_mul] at this
    exact this.trans (mul_le_mul_of_nonneg_right m4 (gramDet_nonneg _))
  constructor
  · intro P
    have e1 : gramDet (E₁ * (T * P)) ≤ M * (X * (M * gramDet (E₀ * P))) := by
      refine ((h₂ E₁ hE₁ (T * P)).trans (mul_le_mul_of_nonneg_right m2 (gramDet_nonneg _))).trans ?_
      refine mul_le_mul_of_nonneg_left ((gramDet_mul_le_extNormSq T P).trans ?_) hM0.le
      exact mul_le_mul_of_nonneg_left (back₀ P) hT.le
    calc √(gramDet (E₁ * (T * P))) ≤ √(M ^ 2 * (X * gramDet (E₀ * P))) :=
          Real.sqrt_le_sqrt (e1.trans (le_of_eq (by ring)))
      _ = M * (√X * √(gramDet (E₀ * P))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM0.le, Real.sqrt_mul hT.le]
      _ ≤ (2 * M) * (Real.exp hi * √(gramDet (E₀ * P))) := by
          have h5 : √X ≤ Real.exp hi := by rw [hX']; exact Real.exp_le_exp.2 hhi
          have := Real.sqrt_nonneg (gramDet (E₀ * P))
          have h6 := mul_le_mul_of_nonneg_right h5 this
          have h7 : 0 ≤ Real.exp hi * √(gramDet (E₀ * P)) := by positivity
          nlinarith
      _ = _ := by rw [Real.exp_add, hMe]; ring
  · -- a frame that almost attains the norm
    obtain ⟨P, hP, hPX⟩ : ∃ P : Matrix (Fin d) (Fin i) ℝ, 0 < gramDet P ∧
        X / 4 * gramDet P ≤ gramDet (T * P) := by
      by_contra hno
      push Not at hno
      have h5 : X ≤ X / 4 := extNormSq_le_of_forall (by positivity) fun P => by
        rcases (gramDet_nonneg P).eq_or_lt with h0 | hpos
        · have := gramDet_mul_le_extNormSq T P
          rw [← h0, mul_zero] at this ⊢
          exact this
        · exact (hno P hpos).le
      linarith
    have hE₀P : 0 < gramDet (E₀ * P) :=
      (mul_pos_iff_of_pos_left hM0).1 (hP.trans_le (back₀ P))
    refine ⟨P, hE₀P, ?_⟩
    have e1 : X / 4 * gramDet (E₀ * P) ≤ M ^ 2 * gramDet (E₁ * (T * P)) := by
      have e2 : gramDet (E₀ * P) ≤ M * gramDet P :=
        (h₁ E₀ hE₀ P).trans (mul_le_mul_of_nonneg_right m1 hP.le)
      calc X / 4 * gramDet (E₀ * P) ≤ X / 4 * (M * gramDet P) :=
            mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = M * (X / 4 * gramDet P) := by ring
        _ ≤ M * (M * gramDet (E₁ * (T * P))) :=
            mul_le_mul_of_nonneg_left (hPX.trans (back₁ _)) hM0.le
        _ = _ := by ring
    have e3 : √X / 2 * √(gramDet (E₀ * P)) ≤ M * √(gramDet (E₁ * (T * P))) := by
      have h6 := Real.sqrt_le_sqrt e1
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM0.le,
        Real.sqrt_div hT.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at h6
      exact h6
    have h5 : Real.exp lo ≤ √X := by rw [hX']; exact Real.exp_le_exp.2 hlo
    rw [Real.exp_sub, hMe, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h6 := mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg (gramDet (E₀ * P)))
    linarith

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {R : ℕ} (c : S.KallCoord R)

/-! ### The ambient norm on `π⁻¹ B` in the `J` coordinates -/

/-- (D) `π⁻¹ B ⊂ V` with its ambient harmonic norm: `(α, z)` are the `J` coordinates of a vector
`w ∈ π⁻¹ B` at `s(Z)`, and `ambM c Z (α, z) = (α, z_all)` are its coordinates in the entire relative
bundle, `z_all ∈ K_all`; so `|ambM c Z (α, z)|` is the ambient harmonic norm of `w` (`ambM_norm`) -/
noncomputable def ambM (Z : unitAreaLocus S.P.A) :
    Matrix (Fin (S.I.G.V.N - 2 + R)) (Fin (S.I.G.V.N - 2 + S.I.G.V.r)) ℝ :=
  LinearMap.toMatrix'
    { toFun := fun v => Fin.append (fun i => v (Fin.castAdd _ i)) (ambRes c (S.I.G.sec Z)
        (S.I.harmVec Z (fun i => v (Fin.castAdd _ i)) (fun i => v (Fin.natAdd _ i))))
      map_add' := fun v w => by
        have h1 : S.I.harmVec Z (fun i => (v + w) (Fin.castAdd _ i))
            (fun i => (v + w) (Fin.natAdd _ i)) =
            S.I.harmVec Z (fun i => v (Fin.castAdd _ i)) (fun i => v (Fin.natAdd _ i)) +
            S.I.harmVec Z (fun i => w (Fin.castAdd _ i)) (fun i => w (Fin.natAdd _ i)) := by
          have e1 : (fun i : Fin (S.I.G.V.N - 2) => (v + w) (Fin.castAdd S.I.G.V.r i)) =
              (fun i => v (Fin.castAdd _ i)) + fun i => w (Fin.castAdd _ i) := rfl
          have e2 : (fun i : Fin S.I.G.V.r => (v + w) (Fin.natAdd (S.I.G.V.N - 2) i)) =
              (fun i => v (Fin.natAdd _ i)) + fun i => w (Fin.natAdd _ i) := rfl
          rw [StratumInputs.harmVec, StratumInputs.harmVec, StratumInputs.harmVec,
            Cover.vec_add_vec, e1, e2, Matrix.mulVec_add, Matrix.mulVec_add]
          congr 1; abel
        rw [h1, map_add]
        funext i
        refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
      map_smul' := fun t v => by
        have h1 : S.I.harmVec Z (fun i => (t • v) (Fin.castAdd _ i))
            (fun i => (t • v) (Fin.natAdd _ i)) =
            t • S.I.harmVec Z (fun i => v (Fin.castAdd _ i)) (fun i => v (Fin.natAdd _ i)) := by
          have e1 : (fun i : Fin (S.I.G.V.N - 2) => (t • v) (Fin.castAdd S.I.G.V.r i)) =
              t • fun i => v (Fin.castAdd _ i) := rfl
          have e2 : (fun i : Fin S.I.G.V.r => (t • v) (Fin.natAdd (S.I.G.V.N - 2) i)) =
              t • fun i => v (Fin.natAdd _ i) := rfl
          rw [StratumInputs.harmVec, StratumInputs.harmVec, VModel.vec, VModel.vec, ← map_smul,
            Prod.smul_mk, e1, e2, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_add]
        rw [h1, map_smul]
        funext i
        refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp }

theorem ambM_mulVec (Z : unitAreaLocus S.P.A) (α : Fin (S.I.G.V.N - 2) → ℝ)
    (z : Fin S.I.G.V.r → ℝ) : ambM c Z *ᵥ Fin.append α z =
      Fin.append α (ambRes c (S.I.G.sec Z) (S.I.harmVec Z α z)) := by
  rw [ambM, LinearMap.toMatrix'_mulVec]
  rw [LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  · funext i; simp
  · congr 2 <;> · funext i; simp

/-- `|ambM c Z (α, z)|` is the ambient harmonic norm of the vector with `J` coordinates `(α, z)` -/
theorem ambM_norm (Z : unitAreaLocus S.P.A) (α : Fin (S.I.G.V.N - 2) → ℝ)
    (z : Fin S.I.G.V.r → ℝ) :
    (ambM c Z *ᵥ Fin.append α z) ⬝ᵥ (ambM c Z *ᵥ Fin.append α z) =
      ambQ c (S.I.G.sec Z) (S.I.harmVec Z α z) := by
  have h1 := S.I.G.harmQ_harmonic (S.I.G.sec Z) α 0
  rw [ambM_mulVec, RelPlanes.append_dot_append, ambQ]
  congr 1
  rw [dotProduct_zero, add_zero, add_zero] at h1
  rw [← h1, Cover.harmQ, VModel.quad, VModel.quad, StratumInputs.harmVec, S.I.G.V.absP_vec,
    S.I.G.V.absP_vec, Cover.adapt_vec, sub_self, dotProduct_zero, add_zero]

/-- the `J` coordinates are recovered from the ambient ones by a constant matrix -/
theorem exists_ambM_leftInverse :
    ∃ F : Matrix (Fin (S.I.G.V.N - 2 + S.I.G.V.r)) (Fin (S.I.G.V.N - 2 + R)) ℝ,
      ∀ Z : unitAreaLocus S.P.A, F * ambM c Z = 1 := by
  -- a linear inverse of `pA` on `K_all`
  obtain ⟨s, hs⟩ : ∃ s : (Fin R → ℝ) →ₗ[ℝ] (Fin (abelianPeriodDim g m) → ℝ),
      ∀ k ∈ S.Kall, s (c.pA k) = k := by
    have hinj : LinearMap.ker (c.pA ∘ₗ S.Kall.subtype) = ⊥ := by
      refine LinearMap.ker_eq_bot'.2 fun k hk => Subtype.ext (c.inj k k.2 hk)
    obtain ⟨t, ht⟩ := (c.pA ∘ₗ S.Kall.subtype).exists_leftInverse_of_injective hinj
    exact ⟨S.Kall.subtype ∘ₗ t, fun k hk => congrArg Subtype.val (LinearMap.congr_fun ht ⟨k, hk⟩)⟩
  refine ⟨LinearMap.toMatrix'
    { toFun := fun v => Fin.append (fun i => v (Fin.castAdd _ i))
        (S.per.prK (s fun i => v (Fin.natAdd _ i)))
      map_add' := fun v w => by
        have e2 : (fun i : Fin R => (v + w) (Fin.natAdd (S.I.G.V.N - 2) i)) =
            (fun i => v (Fin.natAdd _ i)) + fun i => w (Fin.natAdd _ i) := rfl
        rw [e2, map_add, map_add]
        funext i
        refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
      map_smul' := fun t v => by
        have e2 : (fun i : Fin R => (t • v) (Fin.natAdd (S.I.G.V.N - 2) i)) =
            t • fun i => v (Fin.natAdd _ i) := rfl
        rw [e2, map_smul, map_smul]
        funext i
        refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp }, fun Z => ?_⟩
  refine Matrix.ext_of_mulVec_single fun j => ?_
  obtain ⟨α, z, hv⟩ : ∃ α z, (Pi.single j 1 : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) =
      Fin.append α z :=
    ⟨fun i => (Pi.single j 1 : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) (Fin.castAdd _ i),
      fun i => (Pi.single j 1 : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) (Fin.natAdd _ i), by
      funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
  rw [hv, ← Matrix.mulVec_mulVec, ambM_mulVec, Matrix.one_mulVec, LinearMap.toMatrix'_mulVec]
  rw [LinearMap.coe_mk, AddHom.coe_mk]
  have e1 : (fun i : Fin R => Fin.append α (ambRes c (S.I.G.sec Z) (S.I.harmVec Z α z))
      (Fin.natAdd (S.I.G.V.N - 2) i)) = ambRes c (S.I.G.sec Z) (S.I.harmVec Z α z) := by
    funext i; simp
  rw [e1]
  have e2 : S.per.prK (s (ambRes c (S.I.G.sec Z) (S.I.harmVec Z α z))) = z := by
    change S.per.prK (s (c.pA (S.per.inc (S.I.harmVec Z α z) - S.harmR (S.I.G.sec Z)
      (S.I.G.V.absP (S.I.harmVec Z α z))))) = z
    rw [hs _ (S.inc_sub_harmR_mem _ _), map_sub, StratumInputs.harmVec, S.I.G.V.absP_vec,
      S.per.prK_inc, S.harmR_eq, ← S.per.hs_eq, add_sub_cancel_left]
  rw [e2]
  congr 1
  funext i; simp

/-- `ambQ` is jointly continuous -/
theorem continuous_ambQ :
    Continuous fun q : S.I.G.Mt × (Fin S.I.G.V.dV → ℝ) => ambQ c q.1 q.2 := by
  have hA' : Continuous fun q : S.I.G.Mt × (Fin S.I.G.V.dV → ℝ) => S.I.G.V.absP q.2 :=
    (LinearMap.continuous_of_finiteDimensional S.I.G.V.absP).comp continuous_snd
  have hq : Continuous fun q : S.I.G.Mt × (Fin S.I.G.V.dV → ℝ) =>
      S.I.G.V.absP q.2 ⬝ᵥ (S.I.G.hodgeG q.1 *ᵥ S.I.G.V.absP q.2) :=
    hA'.dotProduct ((S.I.G.hodgeG_cont.comp continuous_fst).matrix_mulVec hA')
  have hh : Continuous (FullKernel.hAll c.pA S.harmR) := by
    refine continuous_matrix fun i j => ?_
    have h1 : Continuous fun p => c.pA (S.harmR p (Pi.single j 1)) :=
      c.pA.continuous_of_finiteDimensional.comp (S.harmR_cont _)
    exact ((continuous_apply i).comp h1).congr fun p => by
      simp [FullKernel.hAll, LinearMap.toMatrix'_apply]
  have hres : Continuous fun q : S.I.G.Mt × (Fin S.I.G.V.dV → ℝ) => ambRes c q.1 q.2 := by
    have h1 : (fun q : S.I.G.Mt × (Fin S.I.G.V.dV → ℝ) => ambRes c q.1 q.2) = fun q =>
        c.pA (S.per.inc q.2) - FullKernel.hAll c.pA S.harmR q.1 *ᵥ S.I.G.V.absP q.2 := by
      funext q
      rw [FullKernel.hAll_mulVec, ← map_sub]; rfl
    rw [h1]
    exact ((LinearMap.continuous_of_finiteDimensional (c.pA ∘ₗ S.per.inc)).comp
      continuous_snd).sub ((hh.comp continuous_fst).matrix_mulVec hA')
  exact hq.add (hres.dotProduct hres)

/-- **on a compact set of `M` the ambient norm is bounded by the `J` norm** (tex 1789-1790) -/
theorem exists_ambM_bound {K : Set (unitAreaLocus S.P.A)} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ Z ∈ K, Z ∈ S.I.G.good → ∀ k l, |ambM c Z k l| ≤ B := by
  obtain ⟨L, hL, hLK⟩ := S.FI.proper K hK
  obtain ⟨C₁, hC₁, h₁⟩ := S.I.G.harmQ_comparable_on_compact L hL
  obtain ⟨C₂, h₂⟩ :=
    (hL.prod (isCompact_sphere (0 : Fin S.I.G.V.dV → ℝ) 1)).exists_bound_of_continuousOn
    (continuous_ambQ c).continuousOn
  have hC2 : ∀ q ∈ L, ∀ w, ambQ c q w ≤ |C₂| * ‖w‖ ^ 2 := by
    intro q hq w
    by_cases hw : w = 0
    · subst hw
      have := ambQ_smul c q 0 0
      rw [zero_smul] at this
      rw [this]; simp
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have hu : (q, ‖w‖⁻¹ • w) ∈ L ×ˢ Metric.sphere (0 : Fin S.I.G.V.dV → ℝ) 1 :=
      ⟨hq, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw)⟩
    have h3 := (Real.norm_eq_abs _ ▸ h₂ _ hu)
    have h4 : w = ‖w‖ • (‖w‖⁻¹ • w) := by rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    conv_lhs => rw [h4]
    rw [ambQ_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (h3.trans (le_abs_self _)))
      (sq_nonneg _)
  refine ⟨√(|C₂| * C₁), fun Z hZK hZ k l => ?_⟩
  -- the bound at every centre over `K`
  have hall : ∀ w, ambQ c (S.I.G.sec Z) w ≤ |C₂| * C₁ * S.I.G.harmQ (S.I.G.sec Z) w := by
    intro w
    obtain ⟨γ, hγ⟩ := hLK (S.I.G.sec Z) (by
      rw [S.I.G.pr_sec Z hZ.2]; exact hZK)
    rw [← ambQ_deck c γ, ← S.I.G.harmQ_deck γ]
    refine (hC2 _ hγ _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h₁ _ hγ _).1 (abs_nonneg _)
  obtain ⟨α, z, hv⟩ : ∃ α z, (Pi.single l 1 : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) =
      Fin.append α z :=
    ⟨fun i => (Pi.single l 1 : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) (Fin.castAdd _ i),
      fun i => (Pi.single l 1 : Fin (S.I.G.V.N - 2 + S.I.G.V.r) → ℝ) (Fin.natAdd _ i), by
      funext i; refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp⟩
  have h5 : ambM c Z k l = (ambM c Z *ᵥ Fin.append α z) k := by
    rw [← hv, Matrix.mulVec_single_one]; rfl
  have h6 : α ⬝ᵥ α + z ⬝ᵥ z = 1 := by
    rw [← RelPlanes.append_dot_append, ← hv]; simp
  have h7 := hall (S.I.harmVec Z α z)
  rw [← ambM_norm, StratumInputs.harmVec, S.I.G.harmQ_harmonic, h6, mul_one] at h7
  rw [h5]
  refine Real.abs_le_sqrt (le_trans ?_ h7)
  rw [dotProduct, sq]
  exact Finset.single_le_sum (f := fun k => (ambM c Z *ᵥ Fin.append α z) k *
    (ambM c Z *ᵥ Fin.append α z) k) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ k)

end Setting

theorem ExtNormWithin.mono {a b d i : ℕ} {E₀ : Matrix (Fin a) (Fin d) ℝ}
    {E₁ : Matrix (Fin b) (Fin d) ℝ} {T : Matrix (Fin d) (Fin d) ℝ} {lo hi lo' hi' : ℝ}
    (h : ExtNormWithin i E₀ E₁ T lo hi) (h1 : lo' ≤ lo) (h2 : hi ≤ hi') :
    ExtNormWithin i E₀ E₁ T lo' hi' := by
  obtain ⟨h3, P, hP, h4⟩ := h
  exact ⟨fun P => (h3 P).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h2)
    (Real.sqrt_nonneg _)), P, hP, (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h1)
    (Real.sqrt_nonneg _)).trans h4⟩

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {R : ℕ} (c : S.KallCoord R)

/-- the transport of `π⁻¹ B` is invertible -/
theorem extNormSq_relM_pos (h : SL(2, ℝ)) (Z : unitAreaLocus S.P.A) {i : ℕ}
    (hi : i ≤ S.dimB + S.I.G.V.r) : 0 < extNormSq i (S.I.G.relCocycle.M h Z) := by
  refine extNormSq_pos hi ?_
  rw [RelCocycle.M, RelPlanes.det_extMat]
  exact isUnit_det_of_symp S.I.G.relCocycle.J_orth (S.I.G.relCocycle.A_symp _ _)

/-- the comparison of the exterior norms of the transport in the `J` norms and in the ambient norms,
for endpoints in a compact set -/
theorem exists_ambient_comparison {K : Set (unitAreaLocus S.P.A)} (hK : IsCompact K) (i : ℕ)
    (hi : i ≤ S.dimB + S.I.G.V.r) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (Z : unitAreaLocus S.P.A) (h : SL(2, ℝ)), Z ∈ S.I.G.good → Z ∈ K → h • Z ∈ K →
      ∀ lo hi : ℝ, lo ≤ Real.log (extNormSq i (S.I.G.relCocycle.M h Z)) / 2 →
        Real.log (extNormSq i (S.I.G.relCocycle.M h Z)) / 2 ≤ hi →
        ExtNormWithin i (ambM c Z) (ambM c (h • Z)) (S.I.G.relCocycle.M h Z) (lo - C) (hi + C) := by
  obtain ⟨B, hB⟩ := exists_ambM_bound c hK
  obtain ⟨F, hF⟩ := exists_ambM_leftInverse c
  set B' := max B (entrySum F) with hB'
  have hFe : ∀ k l, |F k l| ≤ entrySum F := fun k l =>
    (Finset.single_le_sum (f := fun l => |F k l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l)).trans (Finset.single_le_sum (f := fun k => ∑ l, |F k l|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  obtain ⟨C, hC, h⟩ := exists_extNormWithin (S.I.G.V.N - 2 + R) (S.I.G.V.N - 2 + R)
    (S.I.G.V.N - 2 + S.I.G.V.r) i B'
  refine ⟨C, hC, fun Z h' hZ hZK hhK lo hi' h1 h2 => ?_⟩
  exact h _ _ F F _ lo hi' (fun k l => (hB Z hZK hZ k l).trans (le_max_left _ _))
    (fun k l => (hB _ hhK ((S.I.G.smul_mem_good_iff h' Z).2 hZ) k l).trans (le_max_left _ _))
    (fun k l => (hFe k l).trans (le_max_right _ _)) (fun k l => (hFe k l).trans (le_max_right _ _))
    (hF Z) (hF _) (extNormSq_relM_pos h' Z hi) h1 h2

/-- **Lemma 5.5, last sentence** (tex 1811-1812): "The same estimate holds, with changed constants
and arbitrarily small extra slack, on compact endpoint restrictions in the original norms."

`ν` satisfies the hypotheses of Theorem 1.10, `Z_p = a_{-p} Y`, `Y ∼ ν`, `K` is a compact set of
`M`. For `ε > 0` there are `C`, `c' > 0` such that for all `p`, `j`, outside probability `C e^{-c'
j}`, if both endpoints of the segment lie in `K`, then the logarithm of the norm of the `i`-th
exterior power of the transport on `π⁻¹ B` differs from `j M_i` by at most `ε j`.  The norms at both
ends are the ambient harmonic norms (`ambM`), and both directions of the segment are included. -/
theorem lemma_5_5_compact {ν : Measure (unitAreaLocus S.P.A)} (h : S.Initial ν)
    {K : Set (unitAreaLocus S.P.A)} (hK : IsCompact K) {i : ℕ} (hi : i ≤ S.dimB + S.I.G.V.r) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ C c' : ℝ, 0 < c' ∧ ∀ p j : ℕ,
      S.lawAt ν p {Z | Z ∈ K ∧ SL2.aSL (-(j : ℝ)) • Z ∈ K ∧
        ¬ ExtNormWithin i (ambM c (SL2.aSL (-(j : ℝ)) • Z)) (ambM c Z)
          (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) (SL2.aSL (-(j : ℝ)) • Z))
          (j * S.Mrate i - ε * j) (j * S.Mrate i + ε * j)} ≤
        ENNReal.ofReal (C * Real.exp (-c' * j)) ∧
      S.lawAt ν p {Z | Z ∈ K ∧ SL2.aSL (-(j : ℝ)) • Z ∈ K ∧
        ¬ ExtNormWithin i (ambM c Z) (ambM c (SL2.aSL (-(j : ℝ)) • Z))
          (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Z)
          (j * S.Mrate i - ε * j) (j * S.Mrate i + ε * j)} ≤
        ENNReal.ofReal (C * Real.exp (-c' * j)) := by
  obtain ⟨C₀, hC₀, hcomp⟩ := exists_ambient_comparison c hK i hi
  obtain ⟨C, c', hc', hb⟩ := S.lemma_5_5 h hi (half_pos hε)
  set j₀ := 2 / ε * C₀ with hj₀
  refine ⟨max C 0 + Real.exp (c' * j₀), c', hc', fun p j => ?_⟩
  have := (h.earlier p).prob
  have hback : SL2.aSL (j : ℝ) * SL2.aSL (-(j : ℝ)) = 1 := by
    rw [SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero]
  have hle : C * Real.exp (-c' * j) ≤ (max C 0 + Real.exp (c' * j₀)) * Real.exp (-c' * j) :=
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans
      (le_add_of_nonneg_right (Real.exp_pos _).le)) (Real.exp_pos _).le
  rcases lt_or_ge (j : ℝ) j₀ with hj | hj
  · have h1 : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal ((max C 0 + Real.exp (c' * j₀)) * Real.exp (-c' * j)) := by
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [add_mul, ← Real.exp_add]
      have h2 : 1 ≤ Real.exp (c' * j₀ + -c' * j) := Real.one_le_exp (by nlinarith)
      have h3 : 0 ≤ max C 0 * Real.exp (-c' * j) :=
        mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
      linarith
    exact ⟨prob_le_one.trans h1, prob_le_one.trans h1⟩
  · have hC₀j : C₀ ≤ ε / 2 * j := by
      have := mul_le_mul_of_nonneg_left hj (half_pos hε).le
      rw [hj₀] at this
      calc C₀ = ε / 2 * (2 / ε * C₀) := by field_simp
        _ ≤ _ := this
    constructor
    · refine le_trans (measure_mono_ae ?_) ((hb p j).1.trans (ENNReal.ofReal_le_ofReal hle))
      filter_upwards [(h.earlier p).ae_good] with Z hZ ⟨hZK, hZK', hbad⟩
      by_contra hno
      have hno' := not_lt.1 (show ¬ (ε / 2 * j < _) from hno)
      rw [abs_le] at hno'
      refine hbad ?_
      have hg' : SL2.aSL (-(j : ℝ)) • Z ∈ S.I.G.good := (S.I.G.smul_mem_good_iff _ Z).2 hZ
      have e : SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • Z = Z := by
        rw [← mul_smul, hback, one_smul]
      have h1 := hcomp (SL2.aSL (-(j : ℝ)) • Z) (SL2.aSL (j : ℝ)) hg' hZK' (by rw [e]; exact hZK)
        (j * S.Mrate i - ε / 2 * j) (j * S.Mrate i + ε / 2 * j) (by linarith [hno'.1])
        (by linarith [hno'.2])
      rw [e] at h1
      exact h1.mono (by linarith) (by linarith)
    · refine le_trans (measure_mono_ae ?_) ((hb p j).2.trans (ENNReal.ofReal_le_ofReal hle))
      filter_upwards [(h.earlier p).ae_good] with Z hZ ⟨hZK, hZK', hbad⟩
      by_contra hno
      have hno' := not_lt.1 (show ¬ (ε / 2 * j < _) from hno)
      rw [abs_le] at hno'
      refine hbad ?_
      exact (hcomp Z (SL2.aSL (-(j : ℝ))) hZ hZK hZK'
        (j * S.Mrate i - ε / 2 * j) (j * S.Mrate i + ε / 2 * j) (by linarith [hno'.1])
        (by linarith [hno'.2])).mono (by linarith) (by linarith)

/-! ### Consequence (2): the exponents on `π⁻¹ B` -/

/-- **"In particular `M_i` is the sum of the largest `i` exponents on the preimage of `B`"** (tex
1845-1846), for the exponents `λ_1 > … > λ_n`, `r` zeros, `λ_{n+1} > … > λ_{2n}`: the sum of the
first `i` of them is `Λ_i` for `i ≤ n`, `Λ_n` for `n ≤ i ≤ n + r`, and `Λ_{i-r}` for
`n + r ≤ i ≤ 2n + r`. ("The triangular cocycle adds precisely `r` zero exponents.") -/
theorem Mrate_eq (S : Setting g κ) {i : ℕ} (hi : i ≤ S.dimB + S.I.G.V.r) :
    S.Mrate i = if i ≤ S.nB then S.Λ i else if i ≤ S.nB + S.I.G.V.r then S.Λ S.nB
      else S.Λ (i - S.I.G.V.r) := by
  have := S.isProb
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  have hnB : S.nB = S.dimB / 2 := rfl
  obtain ⟨n, hn⟩ : ∃ n, S.dimB = n + n := S.I.even_dimB
  have hn' : S.nB = n := by omega
  have hup : ∀ {a b : ℕ}, a ≤ b → b ≤ n → S.Λ a ≤ S.Λ b := fun hab hb =>
    L57R.Λ_mono S.I hab (by omega)
  have hdown : ∀ {a b : ℕ}, n ≤ a → a ≤ b → b ≤ S.dimB → S.Λ b ≤ S.Λ a := by
    intro a b ha hab hb
    have h1 := S.I.Λ_symm (l := a) (by omega)
    have h2 := S.I.Λ_symm (l := b) (by omega)
    change S.I.Λ b ≤ S.I.Λ a
    rw [← h1, ← h2]
    exact L57R.Λ_mono S.I (by omega) (by omega)
  obtain ⟨b, hb, hbi, hir, hrate⟩ := RelCocycle.exists_eq_relRate (Λ := S.Λ) hi
  have hle : ∀ {b : ℕ}, b ≤ S.dimB → b ≤ i → i - b ≤ S.I.G.V.r → S.Λ b ≤ S.Mrate i :=
    fun h1 h2 h3 => RelCocycle.le_relRate h1 h2 h3
  have hrate' : S.Mrate i = S.Λ b := hrate
  rw [hn']
  split_ifs with h1 h2
  · exact le_antisymm (hrate' ▸ hup hbi h1) (hle (by omega) le_rfl (by omega))
  · refine le_antisymm ?_ (hle (by omega) (by omega) (by omega))
    rw [hrate']
    rcases le_total b n with h3 | h3
    · exact hup h3 le_rfl
    · exact hdown le_rfl h3 hb
  · refine le_antisymm ?_ (hle (by omega) (by omega) (by omega))
    rw [hrate']
    exact hdown (by omega) (by omega) hb

/-- **Consequence (2) of Lemma 5.5** (tex 1839-1847): under the affine measure `μ`, for almost every
`Z` and every degree `i ≤ 2n + r`

1. the norm of `⋀^i A(a_{±j}, Z)` on `π⁻¹ B`, in the `J` norms, grows with the rate `M_i`, as
   `j → ∞`, in both directions of time;
2. in the ambient harmonic norms the growth rate is the same, along the times at which the orbit is
   in a compact set `K` ("Their growth rates agree at regular points, by recurrence to a compact set
   where the norms are uniformly equivalent").

With `Mrate_eq` the numbers `M_i` are the partial sums of the exponents on `π⁻¹ B`.  The first
sentence of (2), the multiplicative ergodic theorem in both relative norms, is
`Setting.ergodic_theorem_relative` (`Statements/Sec05_ErgodicTheorem_RelativeNorms.lean`).

The hypotheses of Lemma 5.5 for the measure `μ` itself are taken from `Setting.initial_μ`, whose
proof uses Theorem 1.10.  In the paper they are known before (tex 1312–1318).  This is not circular:
the proof of Theorem 1.10 does not use this statement. -/
theorem growth_rates : ∀ᵐ Z ∂S.μ, ∀ i ≤ S.dimB + S.I.G.V.r,
    (Tendsto (fun j : ℕ => Real.log (extNormSq i (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z)) / 2 / j)
      atTop (𝓝 (S.Mrate i)) ∧
    Tendsto
      (fun j : ℕ => Real.log (extNormSq i (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Z)) / 2 / j)
      atTop (𝓝 (S.Mrate i))) ∧
    ∀ K : Set (unitAreaLocus S.P.A), IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
      (SL2.aSL (j : ℝ) • Z ∈ K → ExtNormWithin i (ambM c Z) (ambM c (SL2.aSL (j : ℝ) • Z))
        (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z) (j * (S.Mrate i - ε)) (j * (S.Mrate i + ε))) ∧
      (SL2.aSL (-(j : ℝ)) • Z ∈ K → ExtNormWithin i (ambM c Z) (ambM c (SL2.aSL (-(j : ℝ)) • Z))
        (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Z) (j * (S.Mrate i - ε))
          (j * (S.Mrate i + ε))) := by
  have := S.isProb
  have := S.coverFacts
  have hinv : SMulInvariantMeasure SL(2, ℝ) (unitAreaLocus S.P.A) S.μ :=
    S.hμ.affine.smulInvariantMeasure_sl2
  have hI := S.initial_μ
  -- Borel-Cantelli in both directions
  have hae : ∀ᵐ Z ∂S.μ, ∀ i ≤ S.dimB + S.I.G.V.r, ∀ n : ℕ, ∀ᶠ j : ℕ in atTop,
      |Real.log (extNormSq i (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z)) / 2 - j * S.Mrate i| ≤
        1 / ((n : ℝ) + 1) * j ∧
      |Real.log (extNormSq i (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Z)) / 2 - j * S.Mrate i| ≤
        1 / ((n : ℝ) + 1) * j := by
    refine ae_all_iff.2 fun i => ?_
    by_cases hi : i ≤ S.dimB + S.I.G.V.r
    swap
    · exact ae_of_all _ fun _ h => absurd h hi
    have hn : ∀ n : ℕ, ∀ᵐ Z ∂S.μ, ∀ᶠ j : ℕ in atTop,
        |Real.log (extNormSq i (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z)) / 2 - j * S.Mrate i| ≤
          1 / ((n : ℝ) + 1) * j ∧
        |Real.log (extNormSq i (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Z)) / 2 - j * S.Mrate i| ≤
          1 / ((n : ℝ) + 1) * j := by
      intro n
      obtain ⟨C, c', hc', hb⟩ := S.lemma_5_5 hI hi (ε := 1 / ((n : ℝ) + 1)) (by positivity)
      have e0 : (fun y : unitAreaLocus S.P.A => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = id := by
        funext y; simp [SL2.aSL_zero]
      have hr : ∀ {s : Set (unitAreaLocus S.P.A)} {t : ℝ}, 0 ≤ t → S.μ s ≤ ENNReal.ofReal t →
          S.μ.real s ≤ t := fun ht hs => ENNReal.toReal_le_of_le_ofReal ht hs
      have hC : ∀ j : ℕ, C * Real.exp (-c' * j) ≤ max C 0 * Real.exp (-c' * j) := fun j =>
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      have h1 : ∀ j : ℕ, S.μ.real {Z | 1 / ((n : ℝ) + 1) * j <
          |Real.log (extNormSq i (S.I.G.relCocycle.M (SL2.aSL (j : ℝ)) Z)) / 2 - j * S.Mrate i|} ≤
            max C 0 * Real.exp (-c' * j) := by
        intro j
        refine hr (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) ?_
        have h2 := (hb 0 j).1
        rw [e0, Measure.map_id] at h2
        rw [← measure_preimage_smul S.μ (SL2.aSL (-(j : ℝ)))]
        exact h2.trans (ENNReal.ofReal_le_ofReal (hC j))
      have h2 : ∀ j : ℕ, S.μ.real {Z | 1 / ((n : ℝ) + 1) * j <
          |Real.log (extNormSq i (S.I.G.relCocycle.M (SL2.aSL (-(j : ℝ))) Z)) / 2 -
            j * S.Mrate i|} ≤ max C 0 * Real.exp (-c' * j) := by
        intro j
        refine hr (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le) ?_
        have h2 := (hb 0 j).2
        rw [e0, Measure.map_id] at h2
        exact h2.trans (ENNReal.ofReal_le_ofReal (hC j))
      filter_upwards [L57R.ae_eventually_notMem_of_exp _ hc' h1,
        L57R.ae_eventually_notMem_of_exp _ hc' h2] with Z k1 k2
      filter_upwards [k1, k2] with j l1 l2
      exact ⟨not_lt.1 l1, not_lt.1 l2⟩
    filter_upwards [ae_all_iff.2 hn] with Z hZ _ using hZ
  have hrate : ∀ {f : ℕ → ℝ} {M : ℝ},
      (∀ n : ℕ, ∀ᶠ j : ℕ in atTop, |f j - j * M| ≤ 1 / ((n : ℝ) + 1) * j) →
        Tendsto (fun j : ℕ => f j / j) atTop (𝓝 M) := by
    intro f M hf
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hf n).and (eventually_gt_atTop 0))
    refine ⟨N, fun j hj => ?_⟩
    obtain ⟨h1, h0⟩ := hN j hj
    have hj0 : (0 : ℝ) < j := by exact_mod_cast h0
    rw [Real.dist_eq, show f j / j - M = (f j - j * M) / j by field_simp, abs_div,
      abs_of_pos hj0]
    exact ((div_le_iff₀ hj0).2 h1).trans_lt hn
  filter_upwards [hae, hI.ae_good] with Z hZ hgood i hi
  refine ⟨⟨hrate fun n => (hZ i hi n).mono fun j h => h.1,
    hrate fun n => (hZ i hi n).mono fun j h => h.2⟩, fun K hK ε hε => ?_⟩
  obtain ⟨C₀, hC₀, hcomp⟩ := exists_ambient_comparison c (hK.insert Z) i hi
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  have hev := ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
    (half_pos hε)).eventually_ge_atTop C₀
  filter_upwards [hZ i hi n, hev] with j ⟨h1, h2⟩ hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h3 : 1 / ((n : ℝ) + 1) * j ≤ ε / 2 * j := mul_le_mul_of_nonneg_right hn.le hj0
  rw [abs_le] at h1 h2
  refine ⟨fun hK' => ?_, fun hK' => ?_⟩
  · exact (hcomp Z (SL2.aSL (j : ℝ)) hgood (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hK')
      (j * S.Mrate i - ε / 2 * j) (j * S.Mrate i + ε / 2 * j) (by linarith [h1.1])
      (by linarith [h1.2])).mono (by linarith) (by linarith)
  · exact (hcomp Z (SL2.aSL (-(j : ℝ))) hgood (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hK')
      (j * S.Mrate i - ε / 2 * j) (j * S.Mrate i + ε / 2 * j) (by linarith [h2.1])
      (by linarith [h2.2])).mono (by linarith) (by linarith)

end Setting

end Sat21
end RationalBilliards
