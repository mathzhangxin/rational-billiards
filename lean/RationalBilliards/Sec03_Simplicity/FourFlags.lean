/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.FlagPairing
import RationalBilliards.Sec03_Simplicity.SymmGenerate
import RationalBilliards.Sec03_Simplicity.ProjMeasureInvariant
import Mathlib.MeasureTheory.Measure.Prod

/-!
# The obstruction on four flags

Section 3.4 of the paper.  Frames `Φ = [h | l]`, `Φ' = [h' | l']` (`N × (m + k)` matrices)
describe isotropic flags `F = (H ⊂ L)`, `F' = (H' ⊂ L')`, and `schurAdj J Φ Φ'` is a nonzero
multiple of the matrix of the pairing `T(F, F')` between `L/H` and `L'/H'`
(`Sec03_Simplicity/FlagPairing.lean`).  A probability measure on `ℙ(L/H)` is represented, in the
coordinates given
by the `l`-columns, by a probability measure on `ℝ^k` which is used only on cones
(`Sec03_Simplicity/ProjMeasure.lean`).

Suppose that two families of isotropic flags `F_ξ`, `F'_η` carry such measures `ν_ξ`, `ν'_η`
which correspond under the pairings `T(F_ξ, F'_η)` for almost every pair `(ξ, η)`.  Then for a
base pair `(ξ₀, η₀)` the four-flag product

`ĝ(F, F') = T(F_ξ₀, F') ⁻¹ T(F, F') T(F, F'_η₀)⁻¹ T(F_ξ₀, F'_η₀)`

preserves `ν_ξ₀` for almost every `(F, F') = (F_ξ, F'_η)`.  Using adjugates in place of inverses,
`ĝ` is polynomial in the frames of `F` and of `F'`, and changes by a scalar under changes of
adapted frames.  If both families are Zariski dense, a homogeneous polynomial vanishing on the
stabiliser of `ν_ξ₀` therefore vanishes at `ĝ(F, F')` for *all* pairs of isotropic flags; at the
special flags of `Sec03_Simplicity/FlagPairing.lean` the product `ĝ` is a multiple of `1 - T`, `T`
an arbitrary
symmetric matrix.  So the stabiliser is projectively Zariski dense (`projZariskiDense_of_symm`),
which contradicts Lemma 3.5 (`not_projInvariant_of_projZariskiDense`) when `k ≥ 2`.

## Main definitions and results

* `ProjMap M ν ν'`: the matrix `M` maps the measure on projective space represented by `ν` to the
  one represented by `ν'`.
* `projStab ν₀`: the subgroup of `GL_k(ℝ)` of the matrices preserving `ν₀` projectively.
* `frameEval`, `FrameDense`: Zariski density of a family of flags, in terms of frames.
* `gHat`: the four-flag product, over any commutative ring.
* `four_flags`: the obstruction.
-/

open MeasureTheory Matrix

namespace RationalBilliards

variable {N m k : ℕ}

/-! ### Maps between measures on projective space -/

/-- The matrix `M` maps the measure on projective space represented by `ν` to the one
represented by `ν'`. -/
def ProjMap (M : Matrix (Fin k) (Fin k) ℝ) (ν ν' : Measure (Fin k → ℝ)) : Prop :=
  ∀ C : Set (Fin k → ℝ), MeasurableSet C → IsCone C →
    ν ((fun v => M.mulVec v) ⁻¹' C) = ν' C

private lemma measurable_mulVec (M : Matrix (Fin k) (Fin k) ℝ) :
    Measurable fun v : Fin k → ℝ => M.mulVec v :=
  (continuous_const.matrix_mulVec continuous_id).measurable

private lemma isCone_preimage_mulVec (M : Matrix (Fin k) (Fin k) ℝ) {C : Set (Fin k → ℝ)}
    (hC : IsCone C) : IsCone ((fun v => M.mulVec v) ⁻¹' C) := by
  intro c hc v hv
  simp only [Set.mem_preimage] at hv ⊢
  rw [Matrix.mulVec_smul]
  exact hC c hc _ hv

private lemma smul_mem_cone_iff {C : Set (Fin k → ℝ)} (hC : IsCone C) {c : ℝ} (hc : c ≠ 0)
    (v : Fin k → ℝ) : c • v ∈ C ↔ v ∈ C := by
  refine ⟨fun hv => ?_, hC c hc v⟩
  have := hC c⁻¹ (inv_ne_zero hc) _ hv
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- Composition of projective maps of measures. -/
lemma ProjMap.comp {M M' : Matrix (Fin k) (Fin k) ℝ} {ν ν' ν'' : Measure (Fin k → ℝ)}
    (h : ProjMap M ν ν') (h' : ProjMap M' ν' ν'') : ProjMap (M' * M) ν ν'' := by
  intro C hC hcone
  rw [← h' C hC hcone, ← h _ (measurable_mulVec M' hC) (isCone_preimage_mulVec M' hcone)]
  simp only [Set.preimage, Set.mem_ofPred_eq, Matrix.mulVec_mulVec]

/-- A left inverse up to a nonzero scalar maps the measures backwards. -/
lemma ProjMap.of_mul_eq_smul_one {M M' : Matrix (Fin k) (Fin k) ℝ} {ν ν' : Measure (Fin k → ℝ)}
    {c : ℝ} (hc : c ≠ 0) (h : ProjMap M ν ν') (hM : M' * M = c • (1 : Matrix (Fin k) (Fin k) ℝ)) :
    ProjMap M' ν' ν := by
  intro C hC hcone
  rw [← h _ (measurable_mulVec M' hC) (isCone_preimage_mulVec M' hcone)]
  congr 1
  ext v
  simp only [Set.mem_preimage, Matrix.mulVec_mulVec, hM, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact smul_mem_cone_iff hcone hc v

/-- The adjugate of an invertible matrix maps the measures backwards. -/
lemma ProjMap.adjugate {M : Matrix (Fin k) (Fin k) ℝ} {ν ν' : Measure (Fin k → ℝ)}
    (hM : IsUnit M.det) (h : ProjMap M ν ν') : ProjMap M.adjugate ν' ν :=
  ProjMap.of_mul_eq_smul_one hM.ne_zero h (adjugate_mul M)

lemma projMap_one (ν : Measure (Fin k → ℝ)) : ProjMap 1 ν ν := by
  intro C _ _
  simp only [Matrix.one_mulVec, Set.preimage_id']

/-- The subgroup of `GL_k(ℝ)` of the matrices which preserve the measure on projective space
represented by `ν₀`. -/
def projStab (ν₀ : Measure (Fin k → ℝ)) : Subgroup (GL (Fin k) ℝ) where
  carrier := {g | ProjMap (g : Matrix (Fin k) (Fin k) ℝ) ν₀ ν₀}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Units.val_mul] at ha hb ⊢
    exact hb.comp ha
  one_mem' := projMap_one ν₀
  inv_mem' := by
    intro g hg
    refine ProjMap.of_mul_eq_smul_one one_ne_zero hg ?_
    rw [one_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]

lemma projInvariant_projStab (ν₀ : Measure (Fin k → ℝ)) :
    ProjInvariant ν₀ (projStab ν₀ : Set (GL (Fin k) ℝ)) :=
  fun _ hg => hg

/-- The stabiliser of a probability measure on projective space is not projectively Zariski
dense, for `k ≥ 2`. -/
lemma not_projZariskiDense_projStab (hk : 2 ≤ k) (ν₀ : Measure (Fin k → ℝ))
    [IsProbabilityMeasure ν₀] (h0 : ν₀ {0} = 0) :
    ¬ ProjZariskiDense (projStab ν₀ : Set (GL (Fin k) ℝ)) :=
  fun h => not_projInvariant_of_projZariskiDense hk (projStab ν₀) h ν₀ h0
    (projInvariant_projStab ν₀)

/-- A homogeneous polynomial in the matrix entries scales under scalar multiples. -/
lemma matEval_smul {p : MvPolynomial (Fin k × Fin k) ℝ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℝ)
    (M : Matrix (Fin k) (Fin k) ℝ) : matEval (c • M) p = c ^ d * matEval M p :=
  hp.eval_smul c (fun ij : Fin k × Fin k => M ij.1 ij.2)

/-! ### Zariski dense families of flags -/

/-- The value of a polynomial in the entries of a frame. -/
noncomputable def frameEval (Φ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) : ℝ :=
  MvPolynomial.eval (fun p : Fin N × (Fin m ⊕ Fin k) => Φ p.1 p.2) f

/-- Zariski density of a family of flags given by frames `Φ ξ`, `ξ ∈ (Ξ, lam)`: a polynomial in the
entries of a frame which vanishes at all adapted frames of almost every flag of the family
vanishes at every isotropic frame with independent columns. -/
def FrameDense {Ξ : Type*} [MeasurableSpace Ξ] (J : Matrix (Fin N) (Fin N) ℝ) (lam : Measure Ξ)
    (Φ : Ξ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) : Prop :=
  ∀ f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ,
    (∀ᵐ ξ ∂lam, ∀ (gh : Matrix (Fin m) (Fin m) ℝ) (x : Matrix (Fin m) (Fin k) ℝ)
      (gl : Matrix (Fin k) (Fin k) ℝ), IsUnit gh.det → IsUnit gl.det →
        frameEval (Φ ξ * frameChange gh x gl) f = 0) →
    ∀ Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ, Isotropic J Ψ → Function.Injective Ψ.mulVec →
      frameEval Ψ f = 0

/-! ### The four-flag product -/

section Generic

variable {R : Type*} [CommRing R]

/-- The four-flag product, in its polynomial form: with `τ = schurAdj J`, the transpose of
`τ(Φ₀, Φ₀') adj τ(Ψ, Φ₀') τ(Ψ, Ψ') adj τ(Φ₀, Ψ')`. -/
def gHat (J : Matrix (Fin N) (Fin N) R) (Φ₀ Φ₀' Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) :
    Matrix (Fin k) (Fin k) R :=
  (schurAdj J Φ₀ Φ₀' * (schurAdj J Ψ Φ₀').adjugate * schurAdj J Ψ Ψ'
    * (schurAdj J Φ₀ Ψ').adjugate).transpose

/-- Base change. -/
lemma gHat_map {S : Type*} [CommRing S] (f : R →+* S) (J : Matrix (Fin N) (Fin N) R)
    (Φ₀ Φ₀' Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) :
    (gHat J Φ₀ Φ₀' Ψ Ψ').map f =
      gHat (J.map f) (Φ₀.map f) (Φ₀'.map f) (Ψ.map f) (Ψ'.map f) := by
  have hadj : ∀ A : Matrix (Fin k) (Fin k) R, A.adjugate.map f = (A.map f).adjugate := by
    intro A
    rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
  simp only [gHat, Matrix.transpose_map, Matrix.map_mul, hadj, schurAdj_map]

/-- The four-flag product scales under a change of adapted frame of the left flag. -/
lemma gHat_frameChange_left (J : Matrix (Fin N) (Fin N) R)
    (Φ₀ Φ₀' Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) (gh : Matrix (Fin m) (Fin m) R)
    (x : Matrix (Fin m) (Fin k) R) (gl : Matrix (Fin k) (Fin k) R) :
    gHat J Φ₀ Φ₀' (Ψ * frameChange gh x gl) Ψ' =
      (gh.det ^ (k - 1) * gh.det * gl.det) • gHat J Φ₀ Φ₀' Ψ Ψ' := by
  have h : (schurAdj J (Ψ * frameChange gh x gl) Φ₀').adjugate
        * schurAdj J (Ψ * frameChange gh x gl) Ψ' =
      (gh.det ^ (k - 1) * gh.det * gl.det) • ((schurAdj J Ψ Φ₀').adjugate * schurAdj J Ψ Ψ') := by
    rw [schurAdj_frameChange_left, schurAdj_frameChange_left, adjugate_smul,
      adjugate_mul_distrib, Fintype.card_fin, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc (adjugate gl.transpose), adjugate_mul, det_transpose,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
  rw [gHat, gHat, Matrix.mul_assoc (schurAdj J Φ₀ Φ₀'), h]
  simp only [Matrix.mul_smul, Matrix.smul_mul, transpose_smul, Matrix.mul_assoc]

/-- The four-flag product scales under a change of adapted frame of the right flag. -/
lemma gHat_frameChange_right (J : Matrix (Fin N) (Fin N) R)
    (Φ₀ Φ₀' Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) (gh : Matrix (Fin m) (Fin m) R)
    (x : Matrix (Fin m) (Fin k) R) (gl : Matrix (Fin k) (Fin k) R) :
    gHat J Φ₀ Φ₀' Ψ (Ψ' * frameChange gh x gl) =
      (gh.det * gh.det ^ (k - 1) * gl.det) • gHat J Φ₀ Φ₀' Ψ Ψ' := by
  have h : schurAdj J Ψ (Ψ' * frameChange gh x gl)
        * (schurAdj J Φ₀ (Ψ' * frameChange gh x gl)).adjugate =
      (gh.det * gh.det ^ (k - 1) * gl.det) • (schurAdj J Ψ Ψ' * (schurAdj J Φ₀ Ψ').adjugate) := by
    rw [schurAdj_frameChange_right, schurAdj_frameChange_right, adjugate_smul,
      adjugate_mul_distrib, Fintype.card_fin, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc gl, mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
  rw [gHat, gHat, Matrix.mul_assoc, h]
  simp only [Matrix.mul_smul, Matrix.mul_assoc]
  rw [transpose_smul]

/-- The four-flag product does not depend on the `x`-part of the left base frame. -/
lemma gHat_baseChange_left (J : Matrix (Fin N) (Fin N) R)
    (Φ₀ Φ₀' Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) (x : Matrix (Fin m) (Fin k) R) :
    gHat J (Φ₀ * frameChange 1 x 1) Φ₀' Ψ Ψ' = gHat J Φ₀ Φ₀' Ψ Ψ' := by
  simp only [gHat, schurAdj_frameChange_left, det_one, one_smul, transpose_one, Matrix.one_mul]

/-- The four-flag product scales under a change of the right base frame. -/
lemma gHat_baseChange_right (J : Matrix (Fin N) (Fin N) R)
    (Φ₀ Φ₀' Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) R) (x : Matrix (Fin m) (Fin k) R)
    (gl : Matrix (Fin k) (Fin k) R) :
    gHat J Φ₀ (Φ₀' * frameChange 1 x gl) Ψ Ψ' = gl.det • gHat J Φ₀ Φ₀' Ψ Ψ' := by
  have h : schurAdj J Φ₀ (Φ₀' * frameChange 1 x gl)
        * (schurAdj J Ψ (Φ₀' * frameChange 1 x gl)).adjugate =
      gl.det • (schurAdj J Φ₀ Φ₀' * (schurAdj J Ψ Φ₀').adjugate) := by
    rw [schurAdj_frameChange_right, schurAdj_frameChange_right, det_one, one_smul, one_smul,
      adjugate_mul_distrib, Matrix.mul_assoc, ← Matrix.mul_assoc gl, mul_adjugate,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
  rw [gHat, gHat, h]
  simp only [Matrix.smul_mul, transpose_smul]

/-- The four-flag product at the special frames. -/
lemma gHat_special {J : Matrix (Fin N) (Fin N) R} {B B' : Matrix (Fin N) (Fin m ⊕ Fin k) R}
    (hJ : J.transpose = -J) (hB : Isotropic J B) (hB' : Isotropic J B')
    {a : Matrix (Fin m) (Fin m) R} (hG : gram J B B' = Matrix.fromBlocks a 0 0 1)
    {T : Matrix (Fin k) (Fin k) R} (hT : T.transpose = T) :
    gHat J B B' (specL B B' 1) (specR B B' T) =
      (a.det * a.det ^ (k - 1) * a.det * a.det ^ (k - 1)) • (1 - T) := by
  have t1 : schurAdj J B B' = a.det • (1 : Matrix (Fin k) (Fin k) R) := schurAdj_of_gram hG
  have t2 : schurAdj J (specL B B' 1) B' = a.det • (1 : Matrix (Fin k) (Fin k) R) :=
    schurAdj_of_gram ((gram_specL_base hB' 1).trans hG)
  have t3 : schurAdj J (specL B B' 1) (specR B B' T) = a.det • (1 - T) := by
    rw [schurAdj_specL_specR hJ hB hB' hG, transpose_one, Matrix.one_mul]
  have t4 : schurAdj J B (specR B B' T) = a.det • (1 : Matrix (Fin k) (Fin k) R) :=
    schurAdj_of_gram ((gram_base_specR hB T).trans hG)
  rw [gHat, t1, t2, t3, t4, adjugate_smul, adjugate_one, Fintype.card_fin]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
    transpose_smul, transpose_sub, transpose_one, hT]
  congr 1
  ring

end Generic

/-! ### The four-flag product preserves the measure -/

private lemma isUnit_det_gHat {J : Matrix (Fin N) (Fin N) ℝ}
    {Φ₀ Φ₀' Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (d1 : IsUnit (schurAdj J Φ₀ Φ₀').det) (d2 : IsUnit (schurAdj J Ψ Φ₀').det)
    (d3 : IsUnit (schurAdj J Ψ Ψ').det) (d4 : IsUnit (schurAdj J Φ₀ Ψ').det) :
    IsUnit (gHat J Φ₀ Φ₀' Ψ Ψ').det := by
  rw [gHat, det_transpose, det_mul, det_mul, det_mul, det_adjugate, det_adjugate]
  exact ((d1.mul (d2.pow _)).mul d3).mul (d4.pow _)

private lemma projMap_gHat {J : Matrix (Fin N) (Fin N) ℝ}
    {Φ₀ Φ₀' Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} {ν₀ ν₁ ν₀' ν₁' : Measure (Fin k → ℝ)}
    (h1 : ProjMap (schurAdj J Φ₀ Φ₀').transpose ν₀ ν₀')
    (d2 : IsUnit (schurAdj J Ψ Φ₀').det) (h2 : ProjMap (schurAdj J Ψ Φ₀').transpose ν₁ ν₀')
    (h3 : ProjMap (schurAdj J Ψ Ψ').transpose ν₁ ν₁')
    (d4 : IsUnit (schurAdj J Φ₀ Ψ').det) (h4 : ProjMap (schurAdj J Φ₀ Ψ').transpose ν₀ ν₁') :
    ProjMap (gHat J Φ₀ Φ₀' Ψ Ψ') ν₀ ν₀ := by
  have h2' : ProjMap (schurAdj J Ψ Φ₀').transpose.adjugate ν₀' ν₁ :=
    ProjMap.adjugate (by rwa [det_transpose]) h2
  have h4' : ProjMap (schurAdj J Φ₀ Ψ').transpose.adjugate ν₁' ν₀ :=
    ProjMap.adjugate (by rwa [det_transpose]) h4
  have := ((h1.comp h2').comp h3).comp h4'
  rw [gHat]
  simp only [transpose_mul, adjugate_transpose, Matrix.mul_assoc]
  exact this

/-- A polynomial vanishing on the stabiliser of `ν₀` vanishes at the four-flag products of the
flags whose measures correspond. -/
private lemma matEval_gHat_eq_zero {J : Matrix (Fin N) (Fin N) ℝ}
    {Φ₀ Φ₀' Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ} {ν₀ ν₁ ν₀' ν₁' : Measure (Fin k → ℝ)}
    {p : MvPolynomial (Fin k × Fin k) ℝ}
    (hp : ∀ g ∈ projStab ν₀, matEval (g : Matrix (Fin k) (Fin k) ℝ) p = 0)
    (d1 : IsUnit (schurAdj J Φ₀ Φ₀').det) (h1 : ProjMap (schurAdj J Φ₀ Φ₀').transpose ν₀ ν₀')
    (d2 : IsUnit (schurAdj J Ψ Φ₀').det) (h2 : ProjMap (schurAdj J Ψ Φ₀').transpose ν₁ ν₀')
    (d3 : IsUnit (schurAdj J Ψ Ψ').det) (h3 : ProjMap (schurAdj J Ψ Ψ').transpose ν₁ ν₁')
    (d4 : IsUnit (schurAdj J Φ₀ Ψ').det) (h4 : ProjMap (schurAdj J Φ₀ Ψ').transpose ν₀ ν₁') :
    matEval (gHat J Φ₀ Φ₀' Ψ Ψ') p = 0 := by
  have hu : IsUnit (gHat J Φ₀ Φ₀' Ψ Ψ') :=
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_det_gHat d1 d2 d3 d4)
  exact hp hu.unit (projMap_gHat h1 d2 h2 h3 d4 h4)

/-! ### The four-flag product is polynomial in each frame -/

/-- The generic frame, with polynomial entries. -/
private noncomputable def genFrame :
    Matrix (Fin N) (Fin m ⊕ Fin k) (MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :=
  Matrix.of fun i c => MvPolynomial.X (i, c)

/-- The constant polynomial matrix of a real matrix. -/
private noncomputable def constMat {α β : Type*} (A : Matrix α β ℝ) :
    Matrix α β (MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ) :=
  A.map (MvPolynomial.C : ℝ →+* MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ)

/-- Evaluation of polynomials in the entries of a frame, as a ring homomorphism. -/
private noncomputable def frameEvalHom (Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ →+* ℝ :=
  MvPolynomial.eval (fun p : Fin N × (Fin m ⊕ Fin k) => Ψ p.1 p.2)

private lemma genFrame_map (Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    (genFrame (N := N) (m := m) (k := k)).map (frameEvalHom Ψ) = Ψ := by
  ext i c
  simp [genFrame, frameEvalHom]

private lemma constMat_map {α β : Type*} (A : Matrix α β ℝ)
    (Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    (constMat (N := N) (m := m) (k := k) A).map (frameEvalHom Ψ) = A := by
  ext i c
  simp [constMat, frameEvalHom]

private lemma frameEval_aeval (Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (g : Fin k × Fin k → MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ)
    (p : MvPolynomial (Fin k × Fin k) ℝ) :
    frameEval Ψ (MvPolynomial.aeval g p) =
      MvPolynomial.eval (fun ij => frameEvalHom Ψ (g ij)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [frameEval]
  | add p q hp hq => simp only [map_add, frameEval] at *; rw [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, frameEval] at *
    rw [hp]
    rfl

/-- The four-flag product as a polynomial in the left frame. -/
private noncomputable def fL (J : Matrix (Fin N) (Fin N) ℝ)
    (Φ₀ Φ₀' Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (p : MvPolynomial (Fin k × Fin k) ℝ) :
    MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ :=
  MvPolynomial.aeval (fun ij : Fin k × Fin k =>
    gHat (constMat J) (constMat Φ₀) (constMat Φ₀') genFrame (constMat Ψ') ij.1 ij.2) p

/-- The four-flag product as a polynomial in the right frame. -/
private noncomputable def fR (J : Matrix (Fin N) (Fin N) ℝ)
    (Φ₀ Φ₀' Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (p : MvPolynomial (Fin k × Fin k) ℝ) :
    MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ :=
  MvPolynomial.aeval (fun ij : Fin k × Fin k =>
    gHat (constMat J) (constMat Φ₀) (constMat Φ₀') (constMat Ψ) genFrame ij.1 ij.2) p

private lemma frameEval_fL (J : Matrix (Fin N) (Fin N) ℝ)
    (Φ₀ Φ₀' Ψ' Ψ : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (p : MvPolynomial (Fin k × Fin k) ℝ) :
    frameEval Ψ (fL J Φ₀ Φ₀' Ψ' p) = matEval (gHat J Φ₀ Φ₀' Ψ Ψ') p := by
  rw [fL, frameEval_aeval, matEval]
  refine congrArg (fun f => MvPolynomial.eval f p) (funext fun ij => ?_)
  have := gHat_map (frameEvalHom Ψ) (constMat J) (constMat Φ₀) (constMat Φ₀')
    (genFrame (N := N) (m := m) (k := k)) (constMat Ψ')
  rw [constMat_map, constMat_map, constMat_map, constMat_map, genFrame_map] at this
  exact congrFun (congrFun this ij.1) ij.2

private lemma frameEval_fR (J : Matrix (Fin N) (Fin N) ℝ)
    (Φ₀ Φ₀' Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (p : MvPolynomial (Fin k × Fin k) ℝ) :
    frameEval Ψ' (fR J Φ₀ Φ₀' Ψ p) = matEval (gHat J Φ₀ Φ₀' Ψ Ψ') p := by
  rw [fR, frameEval_aeval, matEval]
  refine congrArg (fun f => MvPolynomial.eval f p) (funext fun ij => ?_)
  have := gHat_map (frameEvalHom Ψ') (constMat J) (constMat Φ₀) (constMat Φ₀')
    (constMat Ψ) (genFrame (N := N) (m := m) (k := k))
  rw [constMat_map, constMat_map, constMat_map, constMat_map, genFrame_map] at this
  exact congrFun (congrFun this ij.1) ij.2

/-! ### Normalisation of the base pair -/

/-- Normalisation of a transverse pair of frames, with the change of the `l`-columns on the right
frame: after changes of adapted frames the Gram matrix is `[[a, 0], [0, 1]]`. -/
lemma exists_frameChange_normal_right {J : Matrix (Fin N) (Fin N) ℝ}
    {Φ Φ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ}
    (ha : IsUnit (gram J Φ Φ').toBlocks₁₁.det) (hτ : IsUnit (schurAdj J Φ Φ').det) :
    ∃ (x x' : Matrix (Fin m) (Fin k) ℝ) (gl' : Matrix (Fin k) (Fin k) ℝ), IsUnit gl'.det ∧
      gram J (Φ * frameChange 1 x 1) (Φ' * frameChange 1 x' gl') =
        Matrix.fromBlocks (gram J Φ Φ').toBlocks₁₁ 0 0 1 := by
  have hG : gram J Φ Φ' = Matrix.fromBlocks (gram J Φ Φ').toBlocks₁₁ (gram J Φ Φ').toBlocks₁₂
      (gram J Φ Φ').toBlocks₂₁ (gram J Φ Φ').toBlocks₂₂ := (fromBlocks_toBlocks _).symm
  set a := (gram J Φ Φ').toBlocks₁₁ with ha_def
  set c := (gram J Φ Φ').toBlocks₁₂
  set b := (gram J Φ Φ').toBlocks₂₁
  set e := (gram J Φ Φ').toBlocks₂₂
  set τ : Matrix (Fin k) (Fin k) ℝ := e - b * a⁻¹ * c with hτ_def
  have hs : schurAdj J Φ Φ' = a.det • τ := by
    rw [schurAdj_of_gram_eq hG, hτ_def, inv_def, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      smul_smul, Ring.mul_inverse_cancel _ ha, one_smul]
  have hτ' : IsUnit τ.det := by
    rw [hs, det_smul] at hτ
    exact isUnit_of_mul_isUnit_right hτ
  refine ⟨-(b * a⁻¹).transpose, -(a⁻¹ * c * τ⁻¹), τ⁻¹, isUnit_nonsing_inv_det _ hτ', ?_⟩
  rw [gram_frameChange_right, gram_frameChange_left, hG, frameChange, frameChange,
    fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  have e1 : a * -(a⁻¹ * c * τ⁻¹) + c * τ⁻¹ = 0 := by
    rw [Matrix.mul_neg, Matrix.mul_assoc a⁻¹, mul_nonsing_inv_cancel_left _ _ ha, neg_add_cancel]
  have e2 : (-(b * a⁻¹).transpose).transpose * a + b = 0 := by
    rw [transpose_neg, transpose_transpose, Matrix.neg_mul,
      nonsing_inv_mul_cancel_right _ _ ha, neg_add_cancel]
  have e3 : ((-(b * a⁻¹).transpose).transpose * c + e) * τ⁻¹ = 1 := by
    rw [transpose_neg, transpose_transpose, Matrix.neg_mul, neg_add_eq_sub, ← hτ_def,
      mul_nonsing_inv _ hτ']
  simp only [transpose_one, transpose_zero, Matrix.one_mul, Matrix.zero_mul, add_zero,
    Matrix.mul_one, Matrix.mul_zero, e1, e2, e3, zero_add]

/-! ### The obstruction -/

/-- **The obstruction on four flags** (Section 3.4).  Two Zariski dense families of isotropic
flags, decorated with probability measures on the projectivized quotients that correspond under
the pairings `T(F_ξ, F'_η)` for almost every pair, cannot exist when `k ≥ 2`. -/
theorem four_flags {N m k : ℕ} (hk : 2 ≤ k) {J : Matrix (Fin N) (Fin N) ℝ}
    (hJ : J.transpose = -J)
    {Ξ Ξ' : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ξ'] (lam : Measure Ξ) (lam' : Measure Ξ')
    [SFinite lam] [SFinite lam'] (hne : lam ≠ 0) (hne' : lam' ≠ 0)
    (Φ : Ξ → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) (Φ' : Ξ' → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ)
    (hiso : ∀ᵐ ξ ∂lam, Isotropic J (Φ ξ)) (hiso' : ∀ᵐ η ∂lam', Isotropic J (Φ' η))
    (ν : Ξ → Measure (Fin k → ℝ)) (ν' : Ξ' → Measure (Fin k → ℝ))
    (hprob : ∀ᵐ ξ ∂lam, IsProbabilityMeasure (ν ξ) ∧ ν ξ {0} = 0)
    (hstar : ∀ᵐ p ∂(lam.prod lam'),
      IsUnit (gram J (Φ p.1) (Φ' p.2)).toBlocks₁₁.det ∧
      IsUnit (schurAdj J (Φ p.1) (Φ' p.2)).det ∧
      ProjMap (schurAdj J (Φ p.1) (Φ' p.2)).transpose (ν p.1) (ν' p.2))
    (hdense : FrameDense J lam Φ) (hdense' : FrameDense J lam' Φ') : False := by
  -- Fubini in both orders
  have hA : ∀ᵐ ξ ∂lam, ∀ᵐ η ∂lam',
      IsUnit (gram J (Φ ξ) (Φ' η)).toBlocks₁₁.det ∧ IsUnit (schurAdj J (Φ ξ) (Φ' η)).det ∧
      ProjMap (schurAdj J (Φ ξ) (Φ' η)).transpose (ν ξ) (ν' η) :=
    Measure.ae_ae_of_ae_prod hstar
  have hB : ∀ᵐ η ∂lam', ∀ᵐ ξ ∂lam,
      IsUnit (gram J (Φ ξ) (Φ' η)).toBlocks₁₁.det ∧ IsUnit (schurAdj J (Φ ξ) (Φ' η)).det ∧
      ProjMap (schurAdj J (Φ ξ) (Φ' η)).transpose (ν ξ) (ν' η) :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := lam') (ν := lam)).quasiMeasurePreserving.ae hstar)
  -- the base points
  have : (ae lam).NeBot := ae_neBot.2 hne
  have : (ae lam').NeBot := ae_neBot.2 hne'
  obtain ⟨ξ₀, hξ₀, hisoξ₀, hprobξ₀, h0ξ₀⟩ := (hA.and (hiso.and hprob)).exists
  obtain ⟨η₀, hP₀, hη₀, hisoη₀⟩ := (hξ₀.and (hB.and hiso')).exists
  have := hprobξ₀
  refine not_projZariskiDense_projStab hk (ν ξ₀) h0ξ₀ ?_
  refine projZariskiDense_of_symm _ fun d p hp hvan s hs => ?_
  -- the polynomial vanishes at the four-flag products of all pairs of isotropic flags
  have key : ∀ Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ, Isotropic J Ψ →
      Function.Injective Ψ.mulVec → Isotropic J Ψ' → Function.Injective Ψ'.mulVec →
      matEval (gHat J (Φ ξ₀) (Φ' η₀) Ψ Ψ') p = 0 := by
    have step1 : ∀ᵐ ξ ∂lam, ∀ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ, Isotropic J Ψ' →
        Function.Injective Ψ'.mulVec → matEval (gHat J (Φ ξ₀) (Φ' η₀) (Φ ξ) Ψ') p = 0 := by
      filter_upwards [hη₀, hA] with ξ hξη₀ hξ Ψ' hΨ' hinj
      have hvanish : ∀ᵐ η ∂lam', ∀ (gh : Matrix (Fin m) (Fin m) ℝ)
          (x : Matrix (Fin m) (Fin k) ℝ) (gl : Matrix (Fin k) (Fin k) ℝ), IsUnit gh.det →
          IsUnit gl.det →
          frameEval (Φ' η * frameChange gh x gl) (fR J (Φ ξ₀) (Φ' η₀) (Φ ξ) p) = 0 := by
        filter_upwards [hξ, hξ₀] with η h3 h4 gh x gl _ _
        rw [frameEval_fR, gHat_frameChange_right, matEval_smul hp,
          matEval_gHat_eq_zero hvan hP₀.2.1 hP₀.2.2 hξη₀.2.1 hξη₀.2.2 h3.2.1 h3.2.2
            h4.2.1 h4.2.2, mul_zero]
      have := hdense' (fR J (Φ ξ₀) (Φ' η₀) (Φ ξ) p) hvanish Ψ' hΨ' hinj
      rwa [frameEval_fR] at this
    intro Ψ Ψ' hΨ hinj hΨ' hinj'
    have hvanish : ∀ᵐ ξ ∂lam, ∀ (gh : Matrix (Fin m) (Fin m) ℝ)
        (x : Matrix (Fin m) (Fin k) ℝ) (gl : Matrix (Fin k) (Fin k) ℝ), IsUnit gh.det →
        IsUnit gl.det →
        frameEval (Φ ξ * frameChange gh x gl) (fL J (Φ ξ₀) (Φ' η₀) Ψ' p) = 0 := by
      filter_upwards [step1] with ξ hξ gh x gl _ _
      rw [frameEval_fL, gHat_frameChange_left, matEval_smul hp, hξ Ψ' hΨ' hinj', mul_zero]
    have := hdense (fL J (Φ ξ₀) (Φ' η₀) Ψ' p) hvanish Ψ hΨ hinj
    rwa [frameEval_fL] at this
  -- the special frames
  obtain ⟨x, x', gl', -, hG⟩ := exists_frameChange_normal_right hP₀.1 hP₀.2.1
  have hBiso : Isotropic J (Φ ξ₀ * frameChange 1 x 1) := hisoξ₀.frameChange _
  have hB'iso : Isotropic J (Φ' η₀ * frameChange 1 x' gl') := hisoη₀.frameChange _
  have hsT : (s : Matrix (Fin k) (Fin k) ℝ).transpose = s := hs
  have hT : (1 - (s : Matrix (Fin k) (Fin k) ℝ)).transpose =
      1 - (s : Matrix (Fin k) (Fin k) ℝ) := by
    rw [transpose_sub, transpose_one, hsT]
  have hdetG : IsUnit
      (gram J (Φ ξ₀ * frameChange 1 x 1) (Φ' η₀ * frameChange 1 x' gl')).det := by
    rw [hG, det_fromBlocks_zero₂₁, det_one, mul_one]
    exact hP₀.1
  have h1 := key _ _ (isotropic_specL hJ hBiso hB'iso hG (transpose_one (n := Fin k) (α := ℝ)))
    (mulVec_injective_of_gram (Φ' := Φ' η₀ * frameChange 1 x' gl')
      (by rw [gram_specL_base hB'iso]; exact hdetG))
    (isotropic_specR hJ hBiso hB'iso hG hT)
    (mulVec_injective_of_gram' (Φ := Φ ξ₀ * frameChange 1 x 1)
      (by rw [gram_base_specR hBiso]; exact hdetG))
  have h2 := gHat_special hJ hBiso hB'iso hG hT
  rw [gHat_baseChange_left, gHat_baseChange_right, sub_sub_cancel] at h2
  have h3 := congrArg (fun M => matEval M p) h2
  simp only [matEval_smul hp, h1, mul_zero] at h3
  have hc : (gram J (Φ ξ₀) (Φ' η₀)).toBlocks₁₁.det ≠ 0 := hP₀.1.ne_zero
  exact (mul_eq_zero.1 h3.symm).resolve_left (pow_ne_zero _ (by positivity))

end RationalBilliards
