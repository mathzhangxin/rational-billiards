/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.FrameDensity
import RationalBilliards.Strata.SystoleCartan
import RationalBilliards.Strata.SystoleCompactBound
import RationalBilliards.Sec12_Closing.Equicontinuity

/-!
# The star norm of Lemma 11.4 and the operator bound of Lemma 5.2 on the stratum

From (5.2), Forni's bound and the lower bound of the systole on compact sets: `‖M(h, Z)‖` is
bounded by a power of `r_Z^{-1}` and of `‖h‖` (`relArel_le`, tex 4645–4646), and the star norm of
Lemma 11.4 has the properties used in its proof (`starSI`, tex 4640–4654).
-/

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Top

open Dynamics Moduli Thm18 FlatGr RelFlat FrameDensity

/-! ## 1. Volumes and quadratic forms -/

/-- a plane is spanned by a frame -/
lemma exists_frame_of_gr {N d : ℕ} (P : Gr N d) :
    ∃ F : Matrix (Fin N) (Fin d) ℝ, 0 < gramDet F ∧ P.1 = projOf F := by
  have h : 0 < gramDet (colFrame d P.1) :=
    (gramDet_pos_iff _).2 (colFrame_injective P.2.1 P.2.2)
  exact ⟨colFrame d P.1, h, orthProj_eq_of_range_eq P.2.1 (projOf_mem h).1
    ((range_colFrame P).symm.trans (range_projOf h).symm)⟩

open scoped MatrixOrder ComplexOrder in
/-- **The volume is monotone in the quadratic form**: `H₁ ≤ c H₂` on `ℝ^N` gives
`volSq H₁ P ≤ c^d volSq H₂ P` on `d`-planes. -/
theorem volSq_le_of_quad_le {N d : ℕ} {H₁ H₂ : Matrix (Fin N) (Fin N) ℝ} (h₁ : H₁ᵀ = H₁)
    (h₂ : H₂ᵀ = H₂) (p₁ : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (H₁ *ᵥ v)) (p₂ : ∀ v, v ≠ 0 → 0 < v ⬝ᵥ (H₂ *ᵥ v))
    {c : ℝ} (hle : ∀ v, v ⬝ᵥ (H₁ *ᵥ v) ≤ c * (v ⬝ᵥ (H₂ *ᵥ v))) (P : Gr N d) :
    volSq H₁ P.1 ≤ c ^ d * volSq H₂ P.1 := by
  have fac : ∀ {H : Matrix (Fin N) (Fin N) ℝ}, Hᵀ = H → (∀ v, v ≠ 0 → 0 < v ⬝ᵥ (H *ᵥ v)) →
      ∃ L : Matrix (Fin N) (Fin N) ℝ, H = Lᵀ * L ∧ IsUnit L.det := by
    intro H h p
    have hpd : H.PosDef := Matrix.PosDef.of_dotProduct_mulVec_pos
      (by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact h)
      fun x hx => by simpa using p x hx
    obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hpd.posSemidef.nonneg
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hL
    refine ⟨L, hL, isUnit_iff_ne_zero.2 fun h0 => ?_⟩
    have := hpd.det_pos
    rw [hL, Matrix.det_mul, h0, mul_zero] at this
    exact lt_irrefl _ this
  obtain ⟨L₁, e₁, -⟩ := fac h₁ p₁
  obtain ⟨L₂, e₂, u₂⟩ := fac h₂ p₂
  obtain ⟨F, hF, hP⟩ := exists_frame_of_gr P
  have hvol : ∀ L : Matrix (Fin N) (Fin N) ℝ,
      volSq (Lᵀ * L) P.1 * gramDet F = gramDet (L * F) := fun L => by
    rw [hP, volSq_projOf_mul _ hF, gramDet, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hA : ∀ v, ((L₁ * L₂⁻¹) *ᵥ v) ⬝ᵥ ((L₁ * L₂⁻¹) *ᵥ v) ≤ c * (v ⬝ᵥ v) := fun v => by
    have h := hle (L₂⁻¹ *ᵥ v)
    rw [e₁, e₂, dot_mulVec_gram, dot_mulVec_gram, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ u₂, Matrix.one_mulVec] at h
    exact h
  have h3 := gramDet_mul_le_pow hA (L₂ * F)
  rw [← Matrix.mul_assoc, Matrix.mul_assoc L₁, Matrix.nonsing_inv_mul _ u₂, Matrix.mul_one,
    ← hvol, ← hvol, ← mul_assoc, ← e₁, ← e₂] at h3
  exact le_of_mul_le_mul_right h3 hF

/-! ## 2. Lemma 5.2 for all elements: the growth of the `J` norm -/

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **Forni's bound for a general element**: `‖A_a(h, Z)‖ ≤ ‖h‖` (tex 809–810, 1045–1047) -/
theorem hodge_smul_le (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) (p : G.Mt)
    (v : Fin G.V.dV → ℝ) :
    G.V.quad (G.hodgeG (h • p)) v ≤ sz h ^ 2 * G.V.quad (G.hodgeG p) v := by
  obtain ⟨α, t, β, ht, e, hle⟩ := exists_kak h
  have h1 := G.forni t (SL2.rSL β • p) v
  rw [G.hodge_rot, abs_of_nonneg ht] at h1
  rw [e, mul_smul, mul_smul, G.hodge_rot, ← e]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (G.quad_hodgeG_nonneg p v))
  rw [show Real.exp (2 * t) = Real.exp t ^ 2 by rw [← Real.exp_natCast_mul]; norm_num]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hle 2

lemma entrySum_le_sz (h : SL(2, ℝ)) : entrySum h.val ≤ 2 * sz h := by
  have h1 : |h.val 0 0| + |h.val 0 1| ≤ sz h := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : |h.val 1 0| + |h.val 1 1| ≤ sz h := (le_max_right _ _).trans (le_max_left _ _)
  simp only [entrySum, Fin.sum_univ_two]
  linarith

/-- **(5.2) solved for the difference of the splittings** (tex 4645–4646): with
`r_{hZ} ≥ r_Z / ‖h‖`, `|(H(p) - H(h p)) a| ≤ 4 C_s r_Z^{-2} ‖h‖³ ‖a‖`. -/
theorem shear_le {G : Cover (g := g) (κ := κ) μ} {Cs : ℝ}
    (hCs : ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
      ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
          (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
        (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
          (a ⬝ᵥ (G.hodgeG p *ᵥ a))) (h : SL(2, ℝ)) (p : G.Mt) (hp : 0 < rsys 𝔐 (G.pr p))
    (a : Fin G.V.N → ℝ) :
    ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) ≤
      (4 * |Cs| * sz h ^ 3 / rsys 𝔐 (G.pr p) ^ 2) ^ 2 * (a ⬝ᵥ (G.hodgeG p *ᵥ a)) := by
  have h0 := hCs h p a
  have hr := rsys_le_smul 𝔐 h (G.pr p)
  rw [← G.pr_smul] at hr
  set r₁ := rsys 𝔐 (G.pr p)
  set r₂ := rsys 𝔐 (G.pr (h • p))
  set s := sz h
  have hs : 1 ≤ s := one_le_sz h
  have hr₂ : 0 < r₂ := pos_of_mul_pos_right (hp.trans_le hr) (zero_le_one.trans hs)
  set D := ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a)
  set q := a ⬝ᵥ (G.hodgeG p *ᵥ a)
  have hq : 0 ≤ q := by
    have := G.quad_hodgeG_nonneg p (G.V.incl a)
    rwa [G.quad_incl] at this
  have hE0 : 0 ≤ entrySum h.val := entrySum_nonneg _
  have k1 : (r₁ + r₂) * r₁ ^ 2 ≤ 2 * s ^ 2 * (r₁ * r₂ ^ 2) := by
    have a1 : r₁ ^ 2 ≤ (s * r₂) ^ 2 := pow_le_pow_left₀ hp.le hr 2
    have a2 : r₁ * r₁ ≤ r₁ * (s * r₂) := mul_le_mul_of_nonneg_left hr hp.le
    have a3 : r₁ * r₁ ^ 2 ≤ r₁ * (s * r₂) ^ 2 := mul_le_mul_of_nonneg_left a1 hp.le
    have a4 : r₂ * (r₁ * r₁) ≤ r₂ * (r₁ * (s * r₂)) := mul_le_mul_of_nonneg_left a2 hr₂.le
    have a5 : s * (r₁ * r₂ ^ 2) ≤ s ^ 2 * (r₁ * r₂ ^ 2) :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    nlinarith
  have k2 : |Cs| * entrySum h.val * ((r₁ + r₂) * r₁ ^ 2) ≤
      |Cs| * (2 * s) * (2 * s ^ 2 * (r₁ * r₂ ^ 2)) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left (entrySum_le_sz h) (abs_nonneg _)) k1
      (by positivity) (by positivity)
  have k3 : D * (r₁ * r₂ ^ 2) ^ 2 * r₁ ^ 4 ≤ (4 * |Cs| * s ^ 3) ^ 2 * q * (r₁ * r₂ ^ 2) ^ 2 := by
    calc _ ≤ (Cs * entrySum h.val * (r₁ + r₂)) ^ 2 * q * r₁ ^ 4 :=
          mul_le_mul_of_nonneg_right h0 (by positivity)
      _ = (|Cs| * entrySum h.val * ((r₁ + r₂) * r₁ ^ 2)) ^ 2 * q := by
          linear_combination -(entrySum h.val ^ 2 * (r₁ + r₂) ^ 2 * q * r₁ ^ 4) * sq_abs Cs
      _ ≤ (|Cs| * (2 * s) * (2 * s ^ 2 * (r₁ * r₂ ^ 2))) ^ 2 * q :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) k2 2) hq
      _ = _ := by ring
  have k4 : D * r₁ ^ 4 ≤ (4 * |Cs| * s ^ 3) ^ 2 * q :=
    le_of_mul_le_mul_right (by linarith [k3]) (show 0 < (r₁ * r₂ ^ 2) ^ 2 by positivity)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  calc _ = D * r₁ ^ 4 := by ring
    _ ≤ _ := k4

/-- **The `J`-operator norm of `A(h, Z)` is at most `C r_Z^{-2} ‖h‖³`** (Lemma 5.2, tex 1653,
4645–4646), squared, on the relative space of the marked cover. -/
theorem jq_smul_le {G : Cover (g := g) (κ := κ) μ} {Cs : ℝ}
    (hCs : ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
      ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
          (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
        (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
          (a ⬝ᵥ (G.hodgeG p *ᵥ a))) (h : SL(2, ℝ)) (p : G.Mt) (hp : 0 < rsys 𝔐 (G.pr p))
    (v : Fin G.V.dV → ℝ) :
    jq G (h • p) v ≤ ((2 + 6 * |Cs|) * sz h ^ 3 / rsys 𝔐 (G.pr p) ^ 2) ^ 2 * jq G p v := by
  have h1 := hodge_smul_le G h p v
  have h2 := shear_le hCs h p hp (G.V.absP v)
  set r := rsys 𝔐 (G.pr p)
  have hr1 : r ≤ 1 / 100 := rsys_le 𝔐 _
  set s := sz h
  have hs : 1 ≤ s := one_le_sz h
  set a := G.V.absP v
  set q := a ⬝ᵥ (G.hodgeG p *ᵥ a)
  have hq : 0 ≤ q := G.quad_hodgeG_nonneg p v
  set u := jres G p v
  set D := (G.hs p - G.hs (h • p)) *ᵥ a
  have e : jres G (h • p) v = u + D := by
    simp only [u, D, jres, Matrix.sub_mulVec]; abel
  have hu : 0 ≤ u ⬝ᵥ u := FlatGr.dot_self_nonneg' _
  have h3 : (u + D) ⬝ᵥ (u + D) ≤ 2 * (u ⬝ᵥ u) + 2 * (D ⬝ᵥ D) := Sat9Box.sq_add_dot u D
  have h1' : a ⬝ᵥ (G.hodgeG (h • p) *ᵥ a) ≤ s ^ 2 * q := h1
  set T := s ^ 3 / r ^ 2 with hT
  have hT1 : s ≤ T := by
    rw [hT, le_div_iff₀ (by positivity)]
    have : r ^ 2 ≤ 1 := by nlinarith
    have : s * r ^ 2 ≤ s * 1 := mul_le_mul_of_nonneg_left this (by linarith)
    have : s ≤ s ^ 3 := le_self_pow₀ hs (by norm_num)
    linarith
  have hT2 : s ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) hT1 2
  have hT3 : 1 ≤ T ^ 2 := by nlinarith
  have e1 : 4 * |Cs| * s ^ 3 / r ^ 2 = 4 * |Cs| * T := by rw [hT]; ring
  have e2 : (2 + 6 * |Cs|) * s ^ 3 / r ^ 2 = (2 + 6 * |Cs|) * T := by rw [hT]; ring
  rw [e1] at h2
  rw [e2, jq, jq, e]
  have hc := abs_nonneg Cs
  have f1 : s ^ 2 * q ≤ T ^ 2 * q := mul_le_mul_of_nonneg_right hT2 hq
  have f2 : u ⬝ᵥ u ≤ T ^ 2 * (u ⬝ᵥ u) := le_mul_of_one_le_left hu hT3
  have f3 : (4 * |Cs| * T) ^ 2 * q = 16 * |Cs| ^ 2 * (T ^ 2 * q) := by ring
  have f4 : ((2 + 6 * |Cs|) * T) ^ 2 * (q + u ⬝ᵥ u) =
      (4 + 24 * |Cs| + 36 * |Cs| ^ 2) * (T ^ 2 * q) +
        (4 + 24 * |Cs| + 36 * |Cs| ^ 2) * (T ^ 2 * (u ⬝ᵥ u)) := by ring
  rw [f4]
  rw [f3] at h2
  have g1 : 0 ≤ T ^ 2 * q := by positivity
  have g2 : 0 ≤ T ^ 2 * (u ⬝ᵥ u) := by positivity
  have g3 : 0 ≤ |Cs| * (T ^ 2 * q) := by positivity
  have g4 : 0 ≤ |Cs| * (T ^ 2 * (u ⬝ᵥ u)) := by positivity
  have g5 : 0 ≤ |Cs| ^ 2 * (T ^ 2 * q) := by positivity
  have g6 : 0 ≤ |Cs| ^ 2 * (T ^ 2 * (u ⬝ᵥ u)) := by positivity
  change a ⬝ᵥ (G.hodgeG (h • p) *ᵥ a) + (u + D) ⬝ᵥ (u + D) ≤ _
  nlinarith

/-- the constant of the growth bound, `C_Z = C^d r_Z^{-2d}` (tex 4643–4654) -/
noncomputable def czOf (𝔐 : SurfaceModel g κ A) (Cs : ℝ) (d : ℕ) (x : unitAreaLocus A) : ℝ :=
  ((2 + 6 * |Cs|) / rsys 𝔐 x ^ 2) ^ d

/-- **Growth of the `J`-volumes** with the exponent `3d` of the paper (tex 4645–4646) -/
theorem vJ_smul_le {G : Cover (g := g) (κ := κ) μ} {Cs : ℝ}
    (hCs : ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
      ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
          (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
        (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
          (a ⬝ᵥ (G.hodgeG p *ᵥ a))) {d : ℕ} (h : SL(2, ℝ)) (p : G.Mt)
    (hp : 0 < rsys 𝔐 (G.pr p)) (P : GrV G d) :
    vJ G (h • p) P ≤ czOf 𝔐 Cs d (G.pr p) * sz h ^ (3 * d) * vJ G p P := by
  have hs : 0 ≤ sz h := zero_le_one.trans (one_le_sz h)
  have h1 := volSq_le_of_quad_le (HJ_symm G (h • p)) (HJ_symm G p)
    (fun v hv => HJ_pos G _ hv) (fun v hv => HJ_pos G _ hv)
    (c := ((2 + 6 * |Cs|) * sz h ^ 3 / rsys 𝔐 (G.pr p) ^ 2) ^ 2)
    (fun v => by rw [quad_HJ, quad_HJ]; exact jq_smul_le hCs h p hp v) P
  have e : czOf 𝔐 Cs d (G.pr p) * sz h ^ (3 * d) =
      ((2 + 6 * |Cs|) * sz h ^ 3 / rsys 𝔐 (G.pr p) ^ 2) ^ d := by
    rw [czOf, pow_mul, ← mul_pow]; congr 1; ring
  rw [e]
  unfold vJ
  refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
  rw [← pow_mul, mul_comm 2 d, pow_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

lemma czOf_nonneg (𝔐 : SurfaceModel g κ A) (Cs : ℝ) (d : ℕ) (x : unitAreaLocus A) :
    0 ≤ czOf 𝔐 Cs d x := by unfold czOf; positivity

lemma continuous_sz : Continuous sz := by
  have h : ∀ i j, Continuous fun h : SL(2, ℝ) => |h.val i j| := fun i j =>
    (continuous_subtypeVal.matrix_elem i j).abs
  exact (((h 0 0).add (h 0 1)).max ((h 1 0).add (h 1 1))).max
    (((h 0 0).add (h 1 0)).max ((h 0 1).add (h 1 1)))

lemma isCompact_sz_le (R : ℝ) : IsCompact {h : SL(2, ℝ) | sz h ≤ R} := by
  have hcl : IsClosed {M : Matrix (Fin 2) (Fin 2) ℝ | M.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hemb : IsClosedEmbedding (Subtype.val : SL(2, ℝ) → Matrix (Fin 2) (Fin 2) ℝ) :=
    hcl.isClosedEmbedding_subtypeVal
  refine (hemb.isCompact_preimage (isCompact_box R)).of_isClosed_subset
    (isClosed_le continuous_sz continuous_const) fun h hh i j => ?_
  have h1 : |h.val 0 0| + |h.val 0 1| ≤ sz h := (le_max_left _ _).trans (le_max_left _ _)
  have h2 : |h.val 1 0| + |h.val 1 1| ≤ sz h := (le_max_right _ _).trans (le_max_left _ _)
  have h3 : sz h ≤ R := hh
  have a1 := abs_nonneg (h.val 0 0)
  have a2 := abs_nonneg (h.val 0 1)
  have a3 := abs_nonneg (h.val 1 0)
  have a4 := abs_nonneg (h.val 1 1)
  fin_cases i <;> fin_cases j <;> simp only [Fin.mk_zero, Fin.mk_one] <;> linarith

lemma continuous_starTerm (G : Cover (g := g) (κ := κ) μ) (d : ℕ) :
    Continuous fun z : (G.Mt × GrV G d) × SL(2, ℝ) =>
      vJ G (z.2 • z.1.1) z.1.2 / sz z.2 ^ (4 * d) := by
  have a0 : Continuous fun z : (G.Mt × GrV G d) × SL(2, ℝ) => (z.2, z.1.1) :=
    continuous_snd.prodMk (continuous_fst.comp continuous_fst)
  have a1 : Continuous fun z : (G.Mt × GrV G d) × SL(2, ℝ) => z.2 • z.1.1 := G.act_cont.comp a0
  have a2 : Continuous fun z : (G.Mt × GrV G d) × SL(2, ℝ) => vJ G (z.2 • z.1.1) z.1.2 := by
    have b1 : Continuous fun z : (G.Mt × GrV G d) × SL(2, ℝ) => HJ G (z.2 • z.1.1) :=
      (continuous_HJ G).comp a1
    have b2 : Continuous fun z : (G.Mt × GrV G d) × SL(2, ℝ) => z.1.2.1 :=
      continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)
    exact (continuous_volSq.comp (b1.prodMk b2)).sqrt
  have a3 : Continuous fun z : (G.Mt × GrV G d) × SL(2, ℝ) => sz z.2 ^ (4 * d) :=
    (continuous_sz.comp continuous_snd).pow _
  exact a2.div a3 fun z => (pow_pos (zero_lt_one.trans_le (one_le_sz _)) _).ne'

set_option maxHeartbeats 1000000 in
/-- **"Thus the supremum is continuous, by locally uniform decay at infinity"** (tex 4647–4648). -/
theorem continuous_starJ {G : Cover (g := g) (κ := κ) μ} {Cs : ℝ}
    (hCs : ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
      ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
          (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
        (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
          (a ⬝ᵥ (G.hodgeG p *ᵥ a)))
    (hlb : ∀ K : Set (unitAreaLocus A), IsCompact K → K ⊆ μ.support →
      ∃ c > 0, ∀ x ∈ K, c ≤ rsys 𝔐 x) (d : ℕ) :
    Continuous fun q : G.Mt × GrV G d => starJ G q.1 q.2 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- the zero plane has volume one
    have h1 : ∀ (p : G.Mt) (P : GrV G 0), vJ G p P = 1 := by
      intro p P
      obtain ⟨F, hF, hP⟩ := exists_frame_of_gr P
      have h2 := volSq_projOf_mul (HJ G p) hF
      rw [← hP, gramDet, Matrix.det_isEmpty, Matrix.det_isEmpty, mul_one] at h2
      rw [vJ, h2, Real.sqrt_one]
    have h2 : (fun q : G.Mt × GrV G 0 => starJ G q.1 q.2) = fun _ => 1 := by
      funext q; simp [starJ, RelFlat.star, h1]
    rw [h2]; exact continuous_const
  have := G.locallyCompactSpace_Mt
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨L, hL, hpL⟩ := exists_compact_mem_nhds q₀.1
  obtain ⟨c, hc, hcL⟩ := hlb _ (hL.image G.pr_cont) (by rintro _ ⟨p, -, rfl⟩; exact G.pr_mem p)
  set R : ℝ := max 1 ((2 + 6 * |Cs|) / c ^ 2) with hR
  set f : G.Mt × GrV G d → SL(2, ℝ) → ℝ := fun q h => vJ G (h • q.1) q.2 / sz h ^ (4 * d) with hf
  have hs0 : ∀ h, 0 < sz h := fun h => zero_lt_one.trans_le (one_le_sz h)
  have hfc : Continuous fun z : (G.Mt × GrV G d) × SL(2, ℝ) => f z.1 z.2 := by
    exact continuous_starTerm G d
  have hcont := (isCompact_sz_le R).continuous_sSup (f := f) hfc
  refine hcont.continuousAt.congr ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hpL] with q hq
  have hr : c ≤ rsys 𝔐 (G.pr q.1) := hcL _ ⟨_, hq, rfl⟩
  have hr0 := hc.trans_le hr
  have hv : 0 < vJ G q.1 q.2 := vJ_pos G _ _
  have h1K : (1 : SL(2, ℝ)) ∈ {h : SL(2, ℝ) | sz h ≤ R} := by
    show sz 1 ≤ R
    rw [sz_one]; exact le_max_left _ _
  have hf1 : f q 1 = vJ G q.1 q.2 := by simp [hf, sz_one]
  have hle : ∀ h, f q h ≤ czOf 𝔐 Cs d (G.pr q.1) * vJ G q.1 q.2 := fun h => by
    rw [hf]
    simp only
    rw [div_le_iff₀ (pow_pos (hs0 h) _)]
    refine (vJ_smul_le hCs h q.1 hr0 q.2).trans ?_
    have h2 : sz h ^ (3 * d) ≤ sz h ^ (4 * d) := pow_le_pow_right₀ (one_le_sz h) (by omega)
    calc _ ≤ czOf 𝔐 Cs d (G.pr q.1) * sz h ^ (4 * d) * vJ G q.1 q.2 := by
          gcongr; exact czOf_nonneg _ _ _ _
      _ = _ := by ring
  have hfar : ∀ h, R < sz h → f q h ≤ vJ G q.1 q.2 := fun h hh => by
    rw [hf]
    simp only
    rw [div_le_iff₀ (pow_pos (hs0 h) _)]
    refine (vJ_smul_le hCs h q.1 hr0 q.2).trans ?_
    have h2 : czOf 𝔐 Cs d (G.pr q.1) ≤ sz h ^ d := by
      refine pow_le_pow_left₀ (by positivity) ?_ d
      refine le_trans ?_ ((le_max_right _ _).trans hh.le)
      gcongr
    calc _ ≤ sz h ^ d * sz h ^ (3 * d) * vJ G q.1 q.2 := by
          have := pow_pos (hs0 h) (3 * d); gcongr
      _ = _ := by rw [← pow_add]; ring_nf
  have hbd : BddAbove (range (f q)) := ⟨_, by rintro _ ⟨h, rfl⟩; exact hle h⟩
  have hbd' : BddAbove (f q '' {h | sz h ≤ R}) := hbd.mono (image_subset_range _ _)
  refine le_antisymm (csSup_le ⟨_, 1, h1K, rfl⟩ ?_) (ciSup_le fun h => ?_)
  · rintro _ ⟨h, -, rfl⟩; exact le_ciSup hbd h
  · by_cases hh : sz h ≤ R
    · exact le_csSup hbd' ⟨h, hh, rfl⟩
    · exact (hfar h (not_le.1 hh)).trans (hf1 ▸ le_csSup hbd' ⟨1, h1K, rfl⟩)

/-- **The star-norm inputs of Lemma 11.4, constructed** (tex 4640–4654). -/
noncomputable def starInputs (G : Cover (g := g) (κ := κ) μ) {Cs : ℝ}
    (hCs : ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
      ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
          (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
        (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
          (a ⬝ᵥ (G.hodgeG p *ᵥ a)))
    (hlb : ∀ K : Set (unitAreaLocus A), IsCompact K → K ⊆ μ.support →
      ∃ c > 0, ∀ x ∈ K, c ≤ rsys 𝔐 x) (d : ℕ) : StarInputs G d where
  Cz := czOf 𝔐 Cs d
  growth := fun h p P => by
    obtain ⟨c, hc, hcp⟩ := hlb {G.pr p} isCompact_singleton (singleton_subset_iff.2 (G.pr_mem p))
    refine (vJ_smul_le hCs h p (hc.trans_le (hcp _ rfl)) P).trans ?_
    have h2 : sz h ^ (3 * d) ≤ sz h ^ (4 * d) := pow_le_pow_right₀ (one_le_sz h) (by omega)
    have h3 := vJ_pos G p P
    gcongr
    exact czOf_nonneg _ _ _ _
  cont := continuous_starJ hCs hlb d

/-- the positive part of the log-height, `ℓ⁺ = max(log sys⁻¹, 0)` -/
noncomputable def logSys (𝔐 : SurfaceModel g κ A) (x : unitAreaLocus A) : ℝ :=
  max (𝔐.logSysInv x) 0

/-- `r_Z^{-2} ≤ 10⁴ e^{2 ℓ⁺}` -/
lemma inv_rsys_sq_le (𝔐 : SurfaceModel g κ A) (x : unitAreaLocus A) :
    1 / rsys 𝔐 x ^ 2 ≤ 10 ^ 4 * Real.exp (2 * logSys 𝔐 x) := by
  have h0 := 𝔐.sys_nonneg (x : X)
  rcases h0.eq_or_lt with h | h
  · have : rsys 𝔐 x = 0 := by unfold rsys; rw [← h]; simp
    rw [this]; simp; positivity
  have h1 : min 1 (𝔐.sys (x : X)) = Real.exp (-logSys 𝔐 x) := by
    rw [logSys, SurfaceModel.logSysInv]
    rcases le_total 1 (𝔐.sys (x : X)) with h2 | h2
    · rw [min_eq_left h2, max_eq_right (neg_nonpos.2 (Real.log_nonneg h2)), neg_zero, Real.exp_zero]
    · rw [min_eq_right h2, max_eq_left (neg_nonneg.2 (Real.log_nonpos h.le h2)), neg_neg,
        Real.exp_log h]
  have h3 : rsys 𝔐 x = Real.exp (-logSys 𝔐 x) / 100 := by unfold rsys; rw [h1]
  rw [h3, div_pow, one_div_div, ← Real.exp_natCast_mul, div_eq_mul_inv, ← Real.exp_neg]
  norm_num

/-- **The star-norm constant** `C_Z = C^d r_Z^{-2d} ≤ C₀ e^{2d ℓ⁺}` (tex 4652–4654) -/
theorem czOf_le (𝔐 : SurfaceModel g κ A) (Cs : ℝ) (d : ℕ) (x : unitAreaLocus A) :
    czOf 𝔐 Cs d x ≤ ((2 + 6 * |Cs|) * 10 ^ 4) ^ d * Real.exp ((2 * d : ℕ) * logSys 𝔐 x) := by
  have h1 := inv_rsys_sq_le 𝔐 x
  have h2 : Real.exp ((2 * d : ℕ) * logSys 𝔐 x) = Real.exp (2 * logSys 𝔐 x) ^ d := by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [czOf, h2, ← mul_pow, div_eq_mul_one_div, mul_assoc]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  gcongr

/-! ## 3. The operator bound for the relative cocycle on `𝓑` (tex 4645–4646) -/

/-- the squared Euclidean norm of the absolute block is the Hodge norm at `h • sec x` -/
lemma balCocycle_sq (G : Cover (g := g) (κ := κ) μ) (h : SL(2, ℝ)) {x : unitAreaLocus A}
    (hx : x ∈ G.good) (c : Fin (G.V.N - 2) → ℝ) :
    (G.balCocycle h x *ᵥ c) ⬝ᵥ (G.balCocycle h x *ᵥ c) =
      (G.bframe (G.sec x) *ᵥ c) ⬝ᵥ (G.hodgeG (h • G.sec x) *ᵥ (G.bframe (G.sec x) *ᵥ c)) := by
  set b := G.balCocycle h x *ᵥ c
  set v := G.bframe (G.sec x) *ᵥ c
  set γ := G.deckElt h x
  have hsp : γ⁻¹ • (h • G.sec x) = G.sec (h • x) :=
    inv_smul_eq_iff.2 (G.deckElt_spec h hx).symm
  have h1 : b ⬝ᵥ b = (G.bframe (G.sec (h • x)) *ᵥ b) ⬝ᵥ
      (G.hodgeG (G.sec (h • x)) *ᵥ (G.bframe (G.sec (h • x)) *ᵥ b)) := by
    rw [← dot_conj, G.bframe_orth, Matrix.one_mulVec]
  have h2 : G.bframe (G.sec (h • x)) *ᵥ b = G.ρabs γ⁻¹ *ᵥ v := by
    simp only [b, v, γ, Matrix.mulVec_mulVec, G.bframe_mul_balCocycle h hx]
  have h3 := G.hodgeG_deck γ⁻¹ (h • G.sec x)
  rw [hsp] at h3
  rw [h1, h2, h3, dot_conj]

lemma dot_self_le_card {n : ℕ} (v : Fin n → ℝ) : v ⬝ᵥ v ≤ n * ‖v‖ ^ 2 := by
  have h : ∀ i, v i * v i ≤ ‖v‖ ^ 2 := fun i => by
    have := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at this
    nlinarith [abs_mul_abs_self (v i), abs_nonneg (v i)]
  calc _ ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma norm_sq_le_dot {n : ℕ} (v : Fin n → ℝ) : ‖v‖ ≤ Real.sqrt (v ⬝ᵥ v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine Real.abs_le_sqrt ?_
  rw [sq]
  exact Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- the constant `C₁` of the operator bound -/
noncomputable def opC (G : Cover (g := g) (κ := κ) μ) (Cs : ℝ) : ℝ :=
  (2 + 4 * |Cs|) * Real.sqrt (G.V.N + 1) * 10 ^ 4

/-- **Lemma 5.2 for the relative cocycle on `𝓑`** (tex 4645–4646):
`‖M(h, Z) w‖ ≤ C₁ e^{2 ℓ⁺_Z} ‖h‖³ ‖w‖` on the good locus. -/
theorem relArel_le {G : Cover (g := g) (κ := κ) μ} {Cs : ℝ}
    (hCs : ∀ (h : SL(2, ℝ)) (p : G.Mt) (a : Fin G.V.N → ℝ),
      ((G.hs p - G.hs (h • p)) *ᵥ a) ⬝ᵥ ((G.hs p - G.hs (h • p)) *ᵥ a) *
          (rsys 𝔐 (G.pr p) * rsys 𝔐 (G.pr (h • p)) ^ 2) ^ 2 ≤
        (Cs * entrySum h.val * (rsys 𝔐 (G.pr p) + rsys 𝔐 (G.pr (h • p)))) ^ 2 *
          (a ⬝ᵥ (G.hodgeG p *ᵥ a)))
    (hlb : ∀ K : Set (unitAreaLocus A), IsCompact K → K ⊆ μ.support →
      ∃ c > 0, ∀ x ∈ K, c ≤ rsys 𝔐 x) (h : SL(2, ℝ)) {z : unitAreaLocus A} (hz : z ∈ G.good)
    (w : StageRelV6.Vrel G) :
    ‖StageRelV6.relArel G h z w‖ ≤
      opC G Cs * Real.exp (2 * logSys 𝔐 z) * sz h ^ 3 * ‖w‖ := by
  have hzs : z ∈ μ.support := hz.2
  obtain ⟨c₀, hc₀, hcp⟩ := hlb {z} isCompact_singleton (singleton_subset_iff.2 hzs)
  have hr : 0 < rsys 𝔐 (G.pr (G.sec z)) := by
    rw [G.pr_sec z hzs]; exact hc₀.trans_le (hcp _ rfl)
  set c := pi0 G w with hc
  set a := G.bframe (G.sec z) *ᵥ c with ha
  have hq : a ⬝ᵥ (G.hodgeG (G.sec z) *ᵥ a) = c ⬝ᵥ c := by
    rw [ha, ← dot_conj, G.bframe_orth, Matrix.one_mulVec]
  have hs := one_le_sz h
  set s := sz h
  set E := Real.exp (2 * logSys 𝔐 z) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg zero_le_two (le_max_right _ _))
  set n := Real.sqrt (G.V.N + 1) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]; exact Real.one_le_sqrt.2 (by linarith [Nat.cast_nonneg (α := ℝ) G.V.N])
  -- the norm of the absolute part
  have hcw : Real.sqrt (c ⬝ᵥ c) ≤ n * ‖w‖ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, (dot_self_le_card c).trans ?_⟩
    rw [mul_pow, hn, Real.sq_sqrt (by positivity)]
    have h1 : ‖c‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_pi0_le G w) 2
    have h2 : ((G.V.N - 2 : ℕ) : ℝ) ≤ G.V.N + 1 := by
      have : ((G.V.N - 2 : ℕ) : ℝ) ≤ G.V.N := Nat.cast_le.2 (Nat.sub_le _ _)
      linarith
    exact mul_le_mul h2 h1 (by positivity) (by positivity)
  -- the absolute block
  have hb : ‖G.balCocycle h z *ᵥ c‖ ≤ s * (n * ‖w‖) := by
    refine (norm_sq_le_dot _).trans ?_
    have h1 := hodge_smul_le G h (G.sec z) (G.V.incl a)
    rw [G.quad_incl, G.quad_incl, hq, ← balCocycle_sq G h hz c] at h1
    calc _ ≤ Real.sqrt (s ^ 2 * (c ⬝ᵥ c)) := Real.sqrt_le_sqrt h1
      _ = s * Real.sqrt (c ⬝ᵥ c) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
      _ ≤ _ := by gcongr
  -- the shear block
  have hsh : ‖G.shearB h z *ᵥ c‖ ≤ 4 * |Cs| * s ^ 3 * (10 ^ 4 * E) * (n * ‖w‖) := by
    refine (norm_sq_le_dot _).trans ?_
    have h1 := shear_le hCs h (G.sec z) hr a
    rw [hq, G.pr_sec z hzs] at h1
    have e : G.shearB h z *ᵥ c = (G.hs (G.sec z) - G.hs (h • G.sec z)) *ᵥ a := by
      rw [Cover.shearB, ite_eq_left hz, ha, Matrix.mulVec_mulVec]
    rw [e]
    have h2 := inv_rsys_sq_le 𝔐 z
    calc _ ≤ Real.sqrt ((4 * |Cs| * s ^ 3 / rsys 𝔐 z ^ 2) ^ 2 * (c ⬝ᵥ c)) := Real.sqrt_le_sqrt h1
      _ = 4 * |Cs| * s ^ 3 / rsys 𝔐 z ^ 2 * Real.sqrt (c ⬝ᵥ c) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ = 4 * |Cs| * s ^ 3 * (1 / rsys 𝔐 z ^ 2) * Real.sqrt (c ⬝ᵥ c) := by ring
      _ ≤ _ := by gcongr
  have hw0 := norm_nonneg w
  have hsE : s ≤ s ^ 3 * (10 ^ 4 * E) := by
    have h1 : s ≤ s ^ 3 := le_self_pow₀ hs (by norm_num)
    nlinarith [pow_pos (zero_lt_one.trans_le hs) 3]
  have h1E : 1 ≤ s ^ 3 * (10 ^ 4 * E) := hs.trans hsE
  have hnw : 0 ≤ n * ‖w‖ := by positivity
  set T := s ^ 3 * (10 ^ 4 * E) * (n * ‖w‖) with hT
  have hT0 : 0 ≤ T := by positivity
  have t1 : s * (n * ‖w‖) ≤ T := mul_le_mul_of_nonneg_right hsE hnw
  have t2 : ‖w‖ ≤ T := by
    have : ‖w‖ ≤ n * ‖w‖ := le_mul_of_one_le_left hw0 hn1
    exact this.trans (le_mul_of_one_le_left hnw h1E)
  have e : opC G Cs * E * s ^ 3 * ‖w‖ = (2 + 4 * |Cs|) * T := by rw [opC, hT]; ring
  have t3 : 0 ≤ |Cs| * T := by positivity
  have hsh' : ‖G.shearB h z *ᵥ c‖ ≤ 4 * (|Cs| * T) := hsh.trans (le_of_eq (by rw [hT]; ring))
  rw [e, relArel_eq_append]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    refine (norm_le_pi_norm (G.balCocycle h z *ᵥ c) j).trans (hb.trans (t1.trans ?_))
    linarith
  · rw [Fin.append_right]
    refine (norm_add_le _ _).trans ?_
    have a1 := (norm_le_pi_norm (G.shearB h z *ᵥ c) j).trans hsh'
    have a2 := (norm_le_pi_norm w (Fin.natAdd (G.V.N - 2) j)).trans t2
    exact (add_le_add a1 a2).trans (by linarith)

/-! ## 4. The inputs of Theorem 1.10 -/

/-- **The star-norm inputs of Lemma 11.4 for the stratum inputs** (tex 4640–4654). -/
noncomputable def starSI (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (I : StratumInputs 𝔐 μ) :
    StarInputs I.G ((I.G.V.N - 2) / 2 + I.G.V.r) :=
  starInputs I.G I.shear.choose_spec (rsys_lb hg hκ 𝔐 hμ herg) _

/-- the star-norm constant (tex 4652–4654) -/
theorem starSI_Cz_le (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (I : StratumInputs 𝔐 μ) :
    ∃ C₀ qm : ℝ, 0 < C₀ ∧ 0 ≤ qm ∧
      ∀ x, (starSI hg hκ hμ herg I).Cz x ≤ C₀ * Real.exp (qm * logSys 𝔐 x) :=
  ⟨_, _, by positivity, Nat.cast_nonneg _, fun x => czOf_le 𝔐 I.shear.choose _ x⟩

/-- the operator bound (tex 4645–4646) -/
theorem relArel_bound (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ) (I : StratumInputs 𝔐 μ) :
    ∃ C₁ : ℝ, ∀ (h : SL(2, ℝ)), ∀ z ∈ I.G.good, ∀ w : StageRelV6.Vrel I.G,
      ‖StageRelV6.relArel I.G h z w‖ ≤
        C₁ * Real.exp (2 * logSys 𝔐 z) * sz h ^ 3 * ‖w‖ :=
  ⟨_, fun h _ hz w => relArel_le I.shear.choose_spec (rsys_lb hg hκ 𝔐 hμ herg) h hz w⟩

end Sat10Top
end RationalBilliards
