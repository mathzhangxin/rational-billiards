/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec03_Simplicity.Kappa

/-!
# Lemma 3.3 for a setting that has examples of every multiplicity

In Section 3 of the paper an exponent `λ > 0` of multiplicity `k > 1` is assumed, and at the end
this is refuted.  The structure `SimplicitySetup` collects all data of that argument, among them the
hull property (`SimplicitySetup.hull`), and with it `k ≤ 1` is a theorem.  So a statement about a
`SimplicitySetup` says something for `k ≤ 1` only, where the projective space is a point.

But (3.1) and Lemma 3.3 (tex 1146–1198) do not use the hull property; it enters in Lemma 3.4.  Here
they are proved without it:

* `FlagPairSetup`: the data of `SimplicitySetup` without the hull property;
* `FlagPairSetup.κ_tri`, `FlagPairSetup.β_tri`: Lemma 3.3;
* `FlagPairSetup.tensor`: **an example for every `k ≥ 1`**: the standard representation on
  `ℝ² ⊗ ℝ^k`, with the exponents `1`, `-1`, each of multiplicity `k`.

(3.1) for a `FlagPairSetup` is `Sat21.eq_3_1_flagPair` in `Statements/Sec03_Display31_Lemma33.lean`.
The proofs are those of `Basic.lean`, `Kappa.lean` and `Beta.lean`, which do not use `hull`.

No `sorry`, no axiom.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixGroups Matrix

namespace RationalBilliards
/-! ### The sphere action and scalars -/

section Sphere

variable {q : ℕ}

private lemma measurable_sphAct_fixed (M : Matrix (Fin q) (Fin q) ℝ) : Measurable (sphAct M) :=
  measurable_sphAct.comp measurable_prodMk_left

/-- Positive scalars act trivially on the sphere. -/
private lemma sphAct_smul_pos {c : ℝ} (hc : 0 < c) (M : Matrix (Fin q) (Fin q) ℝ) (u : Sph q) :
    sphAct (c • M) u = sphAct M u := by
  by_cases h : M.mulVec (u : Fin q → ℝ) = 0
  · simp [sphAct, Matrix.smul_mulVec, h]
  · have h' : (c • M).mulVec (u : Fin q → ℝ) ≠ 0 := by
      rw [Matrix.smul_mulVec]
      exact smul_ne_zero hc.ne' h
    apply Subtype.ext
    rw [sphAct_coe_of_ne h', sphAct_coe_of_ne h, Matrix.smul_mulVec, norm_smul,
      Real.norm_of_nonneg hc.le, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne',
      one_mul]

private lemma isUnit_det_neg_one : IsUnit (-1 : Matrix (Fin q) (Fin q) ℝ).det :=
  Matrix.isUnit_det_of_left_inverse (B := -1) (by simp)

/-- Composition of the push-forwards under the actions of invertible matrices. -/
private lemma map_sphAct_map {M N : Matrix (Fin q) (Fin q) ℝ} (hM : IsUnit M.det)
    (hN : IsUnit N.det) (ν : Measure (Sph q)) :
    (ν.map (sphAct N)).map (sphAct M) = ν.map (sphAct (M * N)) := by
  rw [Measure.map_map (measurable_sphAct_fixed M) (measurable_sphAct_fixed N)]
  congr 1
  funext u
  exact (sphAct_mul hM hN u).symm

/-- On antipodally symmetric measures, `-M` acts as `M`. -/
private lemma map_sphAct_neg {M : Matrix (Fin q) (Fin q) ℝ} (hM : IsUnit M.det)
    {ν : Measure (Sph q)} (hν : ν.map (sphAct (-1 : Matrix (Fin q) (Fin q) ℝ)) = ν) :
    ν.map (sphAct (-M)) = ν.map (sphAct M) := by
  have e : -M = M * (-1) := by rw [Matrix.mul_neg, Matrix.mul_one]
  rw [e, ← map_sphAct_map hM isUnit_det_neg_one, hν]

/-- On antipodally symmetric measures, nonzero scalars act trivially. -/
private lemma map_sphAct_smul {c : ℝ} (hc : c ≠ 0) {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : IsUnit M.det) {ν : Measure (Sph q)}
    (hν : ν.map (sphAct (-1 : Matrix (Fin q) (Fin q) ℝ)) = ν) :
    ν.map (sphAct (c • M)) = ν.map (sphAct M) := by
  rcases lt_or_gt_of_ne hc with h | h
  · have e : c • M = (-c) • (-M) := by rw [smul_neg, neg_smul, neg_neg]
    have e' : sphAct ((-c) • (-M)) = sphAct (-M) := funext (sphAct_smul_pos (neg_pos.2 h) _)
    rw [e, e', map_sphAct_neg hM hν]
  · have e' : sphAct (c • M) = sphAct M := funext (sphAct_smul_pos h _)
    rw [e']

private lemma absSum_transpose (M : Matrix (Fin q) (Fin q) ℝ) :
    absSum M.transpose = absSum M := by
  unfold absSum
  simp only [Matrix.transpose_apply]
  exact Finset.sum_comm

end Sphere

/-! ### Entries of the generators -/

namespace SL2

private lemma aSL_apply_one_zero (t : ℝ) : (aSL t).1 1 0 = 0 := by simp [aSL, a]

private lemma aSL_apply_zero_one (t : ℝ) : (aSL t).1 0 1 = 0 := by simp [aSL, a]

private lemma ubarSL_apply_zero_one (s : ℝ) : (ubarSL s).1 0 1 = 0 := by simp [ubarSL, ubar]

private lemma neg_one_apply_one_zero : (-1 : SL(2, ℝ)).1 1 0 = 0 := by simp

private lemma neg_one_apply_zero_one : (-1 : SL(2, ℝ)).1 0 1 = 0 := by simp

private lemma aSL_mul_ubarSL_apply_zero_one (t s : ℝ) : (aSL t * ubarSL s).1 0 1 = 0 := by
  rw [aSL_mul_ubarSL_val]
  simp

end SL2


variable {N m k : ℕ}

/-- (D) The data used by the simplicity argument of Sections 3.2–3.4, **without the hull
property**: see `SimplicitySetup`. -/
structure FlagPairSetup (Ω : Type*) [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (N m k : ℕ)
    where
  /-- the invariant probability measure -/
  μ : Measure Ω
  prob : IsProbabilityMeasure μ
  pres : ∀ g : SL(2, ℝ), MeasurePreserving (fun x : Ω => g • x) μ μ
  meas_a : Measurable fun p : ℝ × Ω => SL2.aSL p.1 • p.2
  meas_u : Measurable fun p : ℝ × Ω => SL2.uSL p.1 • p.2
  meas_ubar : Measurable fun p : ℝ × Ω => SL2.ubarSL p.1 • p.2
  /-- the alternating form -/
  J : Matrix (Fin N) (Fin N) ℝ
  J_anti : J.transpose = -J
  J_det : IsUnit J.det
  /-- the cocycle -/
  A : SL(2, ℝ) → Ω → Matrix (Fin N) (Fin N) ℝ
  A_one : ∀ x, A 1 x = 1
  A_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x
  A_symp : ∀ g x, (A g x).transpose * J * A g x = J
  A_meas_a : Measurable fun p : ℝ × Ω => A (SL2.aSL p.1) p.2
  A_meas_u : Measurable fun p : ℝ × Ω => A (SL2.uSL p.1) p.2
  A_meas_ubar : Measurable fun p : ℝ × Ω => A (SL2.ubarSL p.1) p.2
  A_meas_neg : Measurable (A (-1))
  /-- frames of the backward flag `H ⊂ L` (on `reg`; arbitrary isotropic frames elsewhere) -/
  Φ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ
  /-- frames of the forward flag `H' ⊂ L'` (on `reg'`; arbitrary isotropic frames elsewhere) -/
  Φ' : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ
  Φ_meas : Measurable Φ
  Φ'_meas : Measurable Φ'
  Φ_iso : ∀ x, Isotropic J (Φ x)
  Φ'_iso : ∀ x, Isotropic J (Φ' x)
  Φ_inj : ∀ x, Function.Injective (Φ x).mulVec
  Φ'_inj : ∀ x, Function.Injective (Φ' x).mulVec
  /-- the set of points where the backward flag `H ⊂ L` is defined by the multiplicative ergodic
  theorem (Oseledets regular points in backward time): measurable, conull and invariant under the
  upper triangular group (tex 1148–1156: "Let `E^α` denote the Oseledets summand of exponent
  `α` on `B`"; the summands, hence the flags, exist only almost everywhere) -/
  reg : Set Ω
  reg_meas : MeasurableSet reg
  reg_ae : ∀ᵐ x ∂μ, x ∈ reg
  reg_a : ∀ t : ℝ, ∀ x ∈ reg, SL2.aSL t • x ∈ reg
  reg_u : ∀ s : ℝ, ∀ x ∈ reg, SL2.uSL s • x ∈ reg
  reg_neg : ∀ x ∈ reg, (-1 : SL(2, ℝ)) • x ∈ reg
  /-- the set of points where the forward flag `H' ⊂ L'` is defined: measurable, conull and
  invariant under the lower triangular group -/
  reg' : Set Ω
  reg'_meas : MeasurableSet reg'
  reg'_ae : ∀ᵐ x ∂μ, x ∈ reg'
  reg'_a : ∀ t : ℝ, ∀ x ∈ reg', SL2.aSL t • x ∈ reg'
  reg'_ubar : ∀ s : ℝ, ∀ x ∈ reg', SL2.ubarSL s • x ∈ reg'
  reg'_neg : ∀ x ∈ reg', (-1 : SL(2, ℝ)) • x ∈ reg'
  /-- the backward flag is equivariant under the upper triangular group, on `reg` (tex 1183) -/
  Φ_a : ∀ t, ∀ x ∈ reg, ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
    IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
    A (SL2.aSL t) x * Φ x = Φ (SL2.aSL t • x) * frameChange gh y gl
  Φ_u : ∀ s, ∀ x ∈ reg, ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
    IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
    A (SL2.uSL s) x * Φ x = Φ (SL2.uSL s • x) * frameChange gh y gl
  Φ_neg : ∀ x ∈ reg, ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
    IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
    A (-1) x * Φ x = Φ ((-1 : SL(2, ℝ)) • x) * frameChange gh y gl
  /-- the forward flag is equivariant under the lower triangular group, on `reg'` (tex 1186) -/
  Φ'_a : ∀ t, ∀ x ∈ reg', ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
    IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
    A (SL2.aSL t) x * Φ' x = Φ' (SL2.aSL t • x) * frameChange gh y gl
  Φ'_ubar : ∀ s, ∀ x ∈ reg', ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
    IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
    A (SL2.ubarSL s) x * Φ' x = Φ' (SL2.ubarSL s • x) * frameChange gh y gl
  Φ'_neg : ∀ x ∈ reg', ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
    IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
    A (-1) x * Φ' x = Φ' ((-1 : SL(2, ℝ)) • x) * frameChange gh y gl
  /-- the two flags are transverse almost everywhere -/
  transverse : ∀ᵐ x ∂μ, IsUnit (gram J (Φ x) (Φ' x)).toBlocks₁₁.det ∧
    IsUnit (schurAdj J (Φ x) (Φ' x)).det
  /-- the quotient cocycle on `L/H` is bounded along the upper unipotent group, on `reg`
  (tex 1188–1190) -/
  D_u_bdd : ∃ K : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ reg,
    absSum (qCoc (A (SL2.uSL s) x) (Φ x) (Φ (SL2.uSL s • x))) *
      absSum (qCoc (A (SL2.uSL (-s)) (SL2.uSL s • x)) (Φ (SL2.uSL s • x)) (Φ x)) ≤ K
  /-- the quotient cocycle on `L/H` has a single exponent along the diagonal flow -/
  D_a_sub : ∀ᵐ x ∂μ, Tendsto (fun j : ℕ =>
    Real.log (absSum (qCoc (A (SL2.aSL (tj j)) x) (Φ x) (Φ (SL2.aSL (tj j) • x))) *
      absSum (qCoc (A (SL2.aSL (tj j)) x) (Φ x) (Φ (SL2.aSL (tj j) • x)))⁻¹) / j)
    atTop (𝓝 0)
  /-- the quotient cocycle on `L'/H'` is bounded along the lower unipotent group, on `reg'` -/
  D'_ubar_bdd : ∃ K : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ reg',
    absSum (qCoc (A (SL2.ubarSL s) x) (Φ' x) (Φ' (SL2.ubarSL s • x))) *
      absSum (qCoc (A (SL2.ubarSL (-s)) (SL2.ubarSL s • x)) (Φ' (SL2.ubarSL s • x)) (Φ' x)) ≤ K
  /-- the quotient cocycle on `L'/H'` has a single exponent along the diagonal flow, in
  backward time -/
  D'_a_sub : ∀ᵐ x ∂μ, Tendsto (fun j : ℕ =>
    Real.log (absSum (qCoc (A (SL2.aSL (-tj j)) x) (Φ' x) (Φ' (SL2.aSL (-tj j) • x))) *
      absSum (qCoc (A (SL2.aSL (-tj j)) x) (Φ' x) (Φ' (SL2.aSL (-tj j) • x)))⁻¹) / j)
    atTop (𝓝 0)
  /-- a family of probability measures on `ℙ(L/H)` (on the unit sphere, in the frame) -/
  κ : Kernel Ω (Sph k)
  markov : IsMarkovKernel κ
  κ_a : ∀ t : ℝ, ∀ᵐ x ∂μ,
    (κ x).map (sphAct (qCoc (A (SL2.aSL t) x) (Φ x) (Φ (SL2.aSL t • x)))) = κ (SL2.aSL t • x)
  κ_neg : ∀ᵐ x ∂μ,
    (κ x).map (sphAct (qCoc (A (-1) x) (Φ x) (Φ ((-1 : SL(2, ℝ)) • x)))) =
      κ ((-1 : SL(2, ℝ)) • x)
  /-- the measures `κ x` come from projective space: they are invariant under the antipodal
  map of the sphere -/
  κ_symm : ∀ x, (κ x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)) = κ x

attribute [instance] FlagPairSetup.prob FlagPairSetup.markov

namespace FlagPairSetup

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (S : FlagPairSetup Ω N m k)

open Classical in
/-- The quotient cocycle on `L/H` in the frames `Φ`, on the regular set `reg` (and `1` off it,
where the flag is not defined; `reg` is conull and invariant under the upper triangular group,
so this changes nothing almost everywhere and keeps the cocycle identity everywhere). -/
noncomputable def D (g : SL(2, ℝ)) (x : Ω) : Matrix (Fin k) (Fin k) ℝ :=
  if x ∈ S.reg then qCoc (S.A g x) (S.Φ x) (S.Φ (g • x)) else 1

open Classical in
/-- The quotient cocycle on `L'/H'` in the frames `Φ'`, on the regular set `reg'` (and `1` off
it). -/
noncomputable def D' (g : SL(2, ℝ)) (x : Ω) : Matrix (Fin k) (Fin k) ℝ :=
  if x ∈ S.reg' then qCoc (S.A g x) (S.Φ' x) (S.Φ' (g • x)) else 1

/-- The matrix of the pairing `T(F_x, F'_x)` between `L/H` and `L'/H'` (up to the nonzero factor
`det (hᵀ J h')`). -/
noncomputable def τ (x : Ω) : Matrix (Fin k) (Fin k) ℝ := schurAdj S.J (S.Φ x) (S.Φ' x)

/-- The family `β = T(F, F')_* κ` of probability measures on `ℙ((L'/H')^*)`. -/
noncomputable def β (x : Ω) : Measure (Sph k) := (S.κ x).map (sphAct (S.τ x).transpose)



lemma A_inv_mul (g : SL(2, ℝ)) (x : Ω) : S.A g⁻¹ (g • x) * S.A g x = 1 := by
  rw [← S.A_mul, inv_mul_cancel, S.A_one]

lemma A_mul_inv (g : SL(2, ℝ)) (x : Ω) : S.A g x * S.A g⁻¹ (g • x) = 1 := by
  have h := S.A_inv_mul g⁻¹ (g • x)
  rwa [inv_inv, inv_smul_smul] at h

lemma A_det (g : SL(2, ℝ)) (x : Ω) : IsUnit (S.A g x).det := by
  have h := congrArg Matrix.det (S.A_mul_inv g x)
  rw [Matrix.det_mul, Matrix.det_one] at h
  exact IsUnit.of_mul_eq_one _ h

lemma gram_A (g : SL(2, ℝ)) (x : Ω) (Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    gram S.J (S.A g x * Ψ) (S.A g x * Ψ') = gram S.J Ψ Ψ' := by
  unfold gram
  rw [Matrix.transpose_mul]
  calc Ψ.transpose * (S.A g x).transpose * S.J * (S.A g x * Ψ')
      = Ψ.transpose * ((S.A g x).transpose * S.J * S.A g x) * Ψ' := by
        simp only [Matrix.mul_assoc]
    _ = Ψ.transpose * S.J * Ψ' := by rw [S.A_symp]

lemma schurAdj_A (g : SL(2, ℝ)) (x : Ω) (Ψ Ψ' : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    schurAdj S.J (S.A g x * Ψ) (S.A g x * Ψ') = schurAdj S.J Ψ Ψ' := by
  simp only [schurAdj, S.gram_A]

/-- The regular set `reg` of the backward flag is invariant under the whole upper triangular
group (`g = ± a_t u_s`). -/
lemma reg_tri (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) {x : Ω} (hx : x ∈ S.reg) : g • x ∈ S.reg := by
  have hau : (SL2.aSL (Real.log |g.1 0 0|) * SL2.uSL (g.1 0 1 / g.1 0 0)) • x ∈ S.reg := by
    rw [mul_smul]
    exact S.reg_a _ _ (S.reg_u _ _ hx)
  rcases SL2.upper_eq g hg with h | h
  · rw [h]; exact hau
  · rw [h, ← neg_one_mul, mul_smul]; exact S.reg_neg _ hau

/-- The regular set `reg'` of the forward flag is invariant under the whole lower triangular
group (`g = ± a_t ū_s`). -/
lemma reg'_tri (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) {x : Ω} (hx : x ∈ S.reg') :
    g • x ∈ S.reg' := by
  have hau : (SL2.aSL (Real.log |g.1 0 0|) * SL2.ubarSL (g.1 0 0 * g.1 1 0)) • x ∈ S.reg' := by
    rw [mul_smul]
    exact S.reg'_a _ _ (S.reg'_ubar _ _ hx)
  rcases SL2.lower_eq g hg with h | h
  · rw [h]; exact hau
  · rw [h, ← neg_one_mul, mul_smul]; exact S.reg'_neg _ hau

lemma reg_tri_iff (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) (x : Ω) : g • x ∈ S.reg ↔ x ∈ S.reg := by
  refine ⟨fun h => ?_, S.reg_tri g hg⟩
  have := S.reg_tri g⁻¹ (SL2.inv_val_10 g hg) h
  rwa [inv_smul_smul] at this

lemma reg'_tri_iff (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) :
    g • x ∈ S.reg' ↔ x ∈ S.reg' := by
  refine ⟨fun h => ?_, S.reg'_tri g hg⟩
  have := S.reg'_tri g⁻¹ (SL2.inv_val_01 g hg) h
  rwa [inv_smul_smul] at this

/-- Equivariance of a family of frames under `g` and under `h`, on a set `R` with `h R ⊆ R`,
gives equivariance under `g * h` on `R`. -/
lemma equivariant_mul (Ψ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) {R : Set Ω} {g h : SL(2, ℝ)}
    (hg : ∀ x ∈ R, ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A g x * Ψ x = Ψ (g • x) * frameChange gh y gl)
    (hh : ∀ x ∈ R, ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A h x * Ψ x = Ψ (h • x) * frameChange gh y gl)
    (hR : ∀ x ∈ R, h • x ∈ R) (x : Ω) (hx : x ∈ R) :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A (g * h) x * Ψ x = Ψ ((g * h) • x) * frameChange gh y gl := by
  obtain ⟨gh₁, y₁, gl₁, hgh₁, hgl₁, e₁⟩ := hh x hx
  obtain ⟨gh₂, y₂, gl₂, hgh₂, hgl₂, e₂⟩ := hg (h • x) (hR x hx)
  refine ⟨gh₂ * gh₁, gh₂ * y₁ + y₂ * gl₁, gl₂ * gl₁, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]; exact hgh₂.mul hgh₁
  · rw [Matrix.det_mul]; exact hgl₂.mul hgl₁
  · rw [S.A_mul, mul_smul, Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₂, Matrix.mul_assoc,
      frameChange_mul]

/-- The backward flag is equivariant under the whole upper triangular group, on `reg`. -/
lemma Φ_tri (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) (x : Ω) (hx : x ∈ S.reg) :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A g x * S.Φ x = S.Φ (g • x) * frameChange gh y gl := by
  have hau := S.equivariant_mul S.Φ (S.Φ_a (Real.log |g.1 0 0|)) (S.Φ_u (g.1 0 1 / g.1 0 0))
    (S.reg_u _)
  rcases SL2.upper_eq g hg with h | h
  · rw [h]
    exact hau x hx
  · rw [h, ← neg_one_mul]
    refine S.equivariant_mul S.Φ S.Φ_neg hau (fun y hy => ?_) x hx
    rw [mul_smul]
    exact S.reg_a _ _ (S.reg_u _ _ hy)

/-- The forward flag is equivariant under the whole lower triangular group, on `reg'`. -/
lemma Φ'_tri (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) (hx : x ∈ S.reg') :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      S.A g x * S.Φ' x = S.Φ' (g • x) * frameChange gh y gl := by
  have hau := S.equivariant_mul S.Φ' (S.Φ'_a (Real.log |g.1 0 0|))
    (S.Φ'_ubar (g.1 0 0 * g.1 1 0)) (S.reg'_ubar _)
  rcases SL2.lower_eq g hg with h | h
  · rw [h]
    exact hau x hx
  · rw [h, ← neg_one_mul]
    refine S.equivariant_mul S.Φ' S.Φ'_neg hau (fun y hy => ?_) x hx
    rw [mul_smul]
    exact S.reg'_a _ _ (S.reg'_ubar _ _ hy)

lemma D_of_mem {g : SL(2, ℝ)} {x : Ω} (hx : x ∈ S.reg) :
    S.D g x = qCoc (S.A g x) (S.Φ x) (S.Φ (g • x)) := by
  simp only [D, hx, ite_true]

lemma D_of_not_mem {g : SL(2, ℝ)} {x : Ω} (hx : x ∉ S.reg) : S.D g x = 1 := by
  simp only [D, hx, ite_false]

lemma D'_of_mem {g : SL(2, ℝ)} {x : Ω} (hx : x ∈ S.reg') :
    S.D' g x = qCoc (S.A g x) (S.Φ' x) (S.Φ' (g • x)) := by
  simp only [D', hx, ite_true]

lemma D'_of_not_mem {g : SL(2, ℝ)} {x : Ω} (hx : x ∉ S.reg') : S.D' g x = 1 := by
  simp only [D', hx, ite_false]

lemma D_eq {g : SL(2, ℝ)} {x : Ω} (hx : x ∈ S.reg) {gh : Matrix (Fin m) (Fin m) ℝ}
    {y : Matrix (Fin m) (Fin k) ℝ} {gl : Matrix (Fin k) (Fin k) ℝ}
    (h : S.A g x * S.Φ x = S.Φ (g • x) * frameChange gh y gl) : S.D g x = gl := by
  rw [S.D_of_mem hx]
  exact qCoc_eq_of_frameChange (S.Φ_inj _) h

lemma D'_eq {g : SL(2, ℝ)} {x : Ω} (hx : x ∈ S.reg') {gh : Matrix (Fin m) (Fin m) ℝ}
    {y : Matrix (Fin m) (Fin k) ℝ} {gl : Matrix (Fin k) (Fin k) ℝ}
    (h : S.A g x * S.Φ' x = S.Φ' (g • x) * frameChange gh y gl) : S.D' g x = gl := by
  rw [S.D'_of_mem hx]
  exact qCoc_eq_of_frameChange (S.Φ'_inj _) h

lemma A_mul_Φ (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) (x : Ω) (hx : x ∈ S.reg) :
    ∃ gh y, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      S.A g x * S.Φ x = S.Φ (g • x) * frameChange gh y (S.D g x) := by
  obtain ⟨gh, y, gl, hgh, -, e⟩ := S.Φ_tri g hg x hx
  exact ⟨gh, y, hgh, by rw [S.D_eq hx e]; exact e⟩

lemma A_mul_Φ' (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) (hx : x ∈ S.reg') :
    ∃ gh y, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      S.A g x * S.Φ' x = S.Φ' (g • x) * frameChange gh y (S.D' g x) := by
  obtain ⟨gh, y, gl, hgh, -, e⟩ := S.Φ'_tri g hg x hx
  exact ⟨gh, y, hgh, by rw [S.D'_eq hx e]; exact e⟩

lemma D_det (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) (x : Ω) : IsUnit (S.D g x).det := by
  by_cases hx : x ∈ S.reg
  · obtain ⟨gh, y, gl, -, hgl, e⟩ := S.Φ_tri g hg x hx
    rwa [S.D_eq hx e]
  · rw [S.D_of_not_mem hx, Matrix.det_one]
    exact isUnit_one

lemma D'_det (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) : IsUnit (S.D' g x).det := by
  by_cases hx : x ∈ S.reg'
  · obtain ⟨gh, y, gl, -, hgl, e⟩ := S.Φ'_tri g hg x hx
    rwa [S.D'_eq hx e]
  · rw [S.D'_of_not_mem hx, Matrix.det_one]
    exact isUnit_one

lemma D_one (x : Ω) : S.D 1 x = 1 := by
  by_cases hx : x ∈ S.reg
  · refine S.D_eq hx (gh := 1) (y := 0) ?_
    rw [S.A_one, one_smul, frameChange_one, Matrix.one_mul, Matrix.mul_one]
  · exact S.D_of_not_mem hx

lemma D'_one (x : Ω) : S.D' 1 x = 1 := by
  by_cases hx : x ∈ S.reg'
  · refine S.D'_eq hx (gh := 1) (y := 0) ?_
    rw [S.A_one, one_smul, frameChange_one, Matrix.one_mul, Matrix.mul_one]
  · exact S.D'_of_not_mem hx

lemma D_mul (g h : SL(2, ℝ)) (hg : g.1 1 0 = 0) (hh : h.1 1 0 = 0) (x : Ω) :
    S.D (g * h) x = S.D g (h • x) * S.D h x := by
  by_cases hx : x ∈ S.reg
  · have hhx : h • x ∈ S.reg := S.reg_tri h hh hx
    obtain ⟨gh₁, y₁, -, e₁⟩ := S.A_mul_Φ h hh x hx
    obtain ⟨gh₂, y₂, -, e₂⟩ := S.A_mul_Φ g hg (h • x) hhx
    refine S.D_eq hx (gh := gh₂ * gh₁) (y := gh₂ * y₁ + y₂ * S.D h x) ?_
    rw [S.A_mul, mul_smul, Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₂, Matrix.mul_assoc,
      frameChange_mul]
  · have hhx : h • x ∉ S.reg := fun h' => hx ((S.reg_tri_iff h hh x).1 h')
    rw [S.D_of_not_mem hx, S.D_of_not_mem hx, S.D_of_not_mem hhx, Matrix.mul_one]

lemma D'_mul (g h : SL(2, ℝ)) (hg : g.1 0 1 = 0) (hh : h.1 0 1 = 0) (x : Ω) :
    S.D' (g * h) x = S.D' g (h • x) * S.D' h x := by
  by_cases hx : x ∈ S.reg'
  · have hhx : h • x ∈ S.reg' := S.reg'_tri h hh hx
    obtain ⟨gh₁, y₁, -, e₁⟩ := S.A_mul_Φ' h hh x hx
    obtain ⟨gh₂, y₂, -, e₂⟩ := S.A_mul_Φ' g hg (h • x) hhx
    refine S.D'_eq hx (gh := gh₂ * gh₁) (y := gh₂ * y₁ + y₂ * S.D' h x) ?_
    rw [S.A_mul, mul_smul, Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₂, Matrix.mul_assoc,
      frameChange_mul]
  · have hhx : h • x ∉ S.reg' := fun h' => hx ((S.reg'_tri_iff h hh x).1 h')
    rw [S.D'_of_not_mem hx, S.D'_of_not_mem hx, S.D'_of_not_mem hhx, Matrix.mul_one]

/-- Transformation of the pairing under diagonal elements, at points where both flags are
defined. -/
lemma τ_diag (g : SL(2, ℝ)) (h10 : g.1 1 0 = 0) (h01 : g.1 0 1 = 0) (x : Ω) (hx : x ∈ S.reg)
    (hx' : x ∈ S.reg') :
    ∃ c : ℝ, c ≠ 0 ∧ S.τ x = c • ((S.D g x).transpose * S.τ (g • x) * S.D' g x) := by
  obtain ⟨gh, y, hgh, e⟩ := S.A_mul_Φ g h10 x hx
  obtain ⟨gh', y', hgh', e'⟩ := S.A_mul_Φ' g h01 x hx'
  refine ⟨gh.det * gh'.det, mul_ne_zero hgh.ne_zero hgh'.ne_zero, ?_⟩
  have h := S.schurAdj_A g x (S.Φ x) (S.Φ' x)
  rw [e, e', schurAdj_frameChange_left, schurAdj_frameChange_right] at h
  rw [τ, τ, ← h, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]

/-- `κ` is equivariant under `a_t` for the quotient cocycle `D` (which agrees with the
quotient cocycle in the frames on the conull set `reg`). -/
lemma κ_a' (t : ℝ) : ∀ᵐ x ∂S.μ,
    (S.κ x).map (sphAct (S.D (SL2.aSL t) x)) = S.κ (SL2.aSL t • x) := by
  filter_upwards [S.κ_a t, S.reg_ae] with x hx hr
  rw [S.D_of_mem hr]
  exact hx

/-- `κ` is equivariant under `-1` for the quotient cocycle `D`. -/
lemma κ_neg' : ∀ᵐ x ∂S.μ,
    (S.κ x).map (sphAct (S.D (-1) x)) = S.κ ((-1 : SL(2, ℝ)) • x) := by
  filter_upwards [S.κ_neg, S.reg_ae] with x hx hr
  rw [S.D_of_mem hr]
  exact hx

/-! ### Measurability -/

lemma measurable_D_a : Measurable fun p : ℝ × Ω => S.D (SL2.aSL p.1) p.2 := by
  classical
  exact Measurable.ite (S.reg_meas.preimage measurable_snd)
    (measurable_qCoc S.A_meas_a (S.Φ_meas.comp measurable_snd) (S.Φ_meas.comp S.meas_a))
    measurable_const

lemma measurable_D_u : Measurable fun p : ℝ × Ω => S.D (SL2.uSL p.1) p.2 := by
  classical
  exact Measurable.ite (S.reg_meas.preimage measurable_snd)
    (measurable_qCoc S.A_meas_u (S.Φ_meas.comp measurable_snd) (S.Φ_meas.comp S.meas_u))
    measurable_const

lemma measurable_D'_a : Measurable fun p : ℝ × Ω => S.D' (SL2.aSL p.1) p.2 := by
  classical
  exact Measurable.ite (S.reg'_meas.preimage measurable_snd)
    (measurable_qCoc S.A_meas_a (S.Φ'_meas.comp measurable_snd) (S.Φ'_meas.comp S.meas_a))
    measurable_const

lemma measurable_D'_ubar : Measurable fun p : ℝ × Ω => S.D' (SL2.ubarSL p.1) p.2 := by
  classical
  exact Measurable.ite (S.reg'_meas.preimage measurable_snd)
    (measurable_qCoc S.A_meas_ubar (S.Φ'_meas.comp measurable_snd) (S.Φ'_meas.comp S.meas_ubar))
    measurable_const

lemma measurable_τ : Measurable S.τ :=
  measurable_schurAdj S.J S.Φ_meas S.Φ'_meas



omit [MeasurableSpace Ω] in
/-- `u_{-s}` undoes `u_s`. -/
private lemma uSL_neg_smul (s : ℝ) (x : Ω) : SL2.uSL (-s) • SL2.uSL s • x = x := by
  rw [← mul_smul, SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, one_smul]

/-- The data of Lemma 3.2 for the quotient cocycle on `L/H`, the diagonal flow `a_t` and the
unipotent flow `u_s`. -/
noncomputable def linU : LinearInvarianceSetup Ω k where
  μ := S.μ
  prob := S.prob
  d t x := SL2.aSL t • x
  h s x := SL2.uSL s • x
  d_pres t := S.pres (SL2.aSL t)
  d_zero x := by rw [SL2.aSL_zero, one_smul]
  d_add t t' x := by rw [← SL2.aSL_mul, mul_smul]
  h_meas := S.meas_u
  h_pres s := S.pres (SL2.uSL s)
  h_zero x := by rw [SL2.uSL_zero, one_smul]
  h_add s s' x := by rw [← SL2.uSL_mul, mul_smul]
  comm t s x := by rw [← mul_smul, SL2.aSL_mul_uSL_comm, mul_smul]
  Dd t x := S.D (SL2.aSL t) x
  Dh s x := S.D (SL2.uSL s) x
  Dd_meas t := by
    have h := S.measurable_D_a.comp (measurable_const.prodMk measurable_id :
      Measurable fun x : Ω => (t, x))
    simp only [Function.comp_def] at h
    exact h
  Dh_meas := S.measurable_D_u
  Dd_det t x := S.D_det _ (SL2.aSL_lower t) x
  Dh_zero x := by rw [SL2.uSL_zero, S.D_one]
  Dh_add s s' x := by
    rw [← SL2.uSL_mul, S.D_mul _ _ (SL2.uSL_lower s) (SL2.uSL_lower s')]
  D_comm t s x := by
    rw [← S.D_mul _ _ (SL2.aSL_lower t) (SL2.uSL_lower s), SL2.aSL_mul_uSL_comm,
      S.D_mul _ _ (SL2.uSL_lower _) (SL2.aSL_lower t)]
  K := max (Classical.choose S.D_u_bdd) (absSum (1 : Matrix (Fin k) (Fin k) ℝ) *
    absSum (1 : Matrix (Fin k) (Fin k) ℝ))
  Dh_cond s hs x := by
    by_cases hx : x ∈ S.reg
    · have h := Classical.choose_spec S.D_u_bdd s hs x hx
      have hx' : SL2.uSL s • x ∈ S.reg := S.reg_u s x hx
      have e : S.D (SL2.uSL (-s)) (SL2.uSL s • x) =
          qCoc (S.A (SL2.uSL (-s)) (SL2.uSL s • x)) (S.Φ (SL2.uSL s • x)) (S.Φ x) := by
        rw [S.D_of_mem hx', uSL_neg_smul]
      change absSum (S.D (SL2.uSL s) x) * absSum (S.D (SL2.uSL (-s)) (SL2.uSL s • x)) ≤ _
      rw [e, S.D_of_mem hx]
      exact le_max_of_le_left h
    · have hx' : SL2.uSL s • x ∉ S.reg := fun h => hx (S.reg_tri_iff _ (SL2.uSL_lower s) x |>.1 h)
      change absSum (S.D (SL2.uSL s) x) * absSum (S.D (SL2.uSL (-s)) (SL2.uSL s • x)) ≤ _
      rw [S.D_of_not_mem hx, S.D_of_not_mem hx']
      exact le_max_right _ _
  Dd_sub := by
    filter_upwards [S.D_a_sub, S.reg_ae] with x hx hr
    refine hx.congr fun j => ?_
    rw [S.D_of_mem hr]
  ν := S.κ
  markov := S.markov
  ν_equiv j := S.κ_a' (tj j)

@[simp] lemma linU_μ : S.linU.μ = S.μ := rfl

@[simp] lemma linU_h (s : ℝ) (x : Ω) : S.linU.h s x = SL2.uSL s • x := rfl

@[simp] lemma linU_Dh (s : ℝ) (x : Ω) : S.linU.Dh s x = S.D (SL2.uSL s) x := rfl

@[simp] lemma linU_ν : S.linU.ν = S.κ := rfl

/-- **Lemma 3.2 for `κ`**: the family `κ` is equivariant under the unipotent flow `u_s`. -/
theorem κ_u (s : ℝ) : ∀ᵐ x ∂S.μ,
    (S.κ x).map (sphAct (S.D (SL2.uSL s) x)) = S.κ (SL2.uSL s • x) :=
  S.linU.invariance s

/-- The action of a fixed matrix on the sphere is measurable. -/
private lemma measurable_sphAct_left (M : Matrix (Fin k) (Fin k) ℝ) :
    Measurable (sphAct M) := by
  have h := (measurable_sphAct (q := k)).comp (measurable_const.prodMk measurable_id :
    Measurable fun u : Sph k => (M, u))
  simp only [Function.comp_def] at h
  exact h

/-- The equivariance of `κ` under two upper triangular elements gives the equivariance under
their product. -/
lemma κ_mul {g h : SL(2, ℝ)} (hg : g.1 1 0 = 0) (hh : h.1 1 0 = 0)
    (Hg : ∀ᵐ x ∂S.μ, (S.κ x).map (sphAct (S.D g x)) = S.κ (g • x))
    (Hh : ∀ᵐ x ∂S.μ, (S.κ x).map (sphAct (S.D h x)) = S.κ (h • x)) :
    ∀ᵐ x ∂S.μ, (S.κ x).map (sphAct (S.D (g * h) x)) = S.κ ((g * h) • x) := by
  have Hg' : ∀ᵐ x ∂S.μ, (S.κ (h • x)).map (sphAct (S.D g (h • x))) = S.κ (g • h • x) :=
    (S.pres h).quasiMeasurePreserving.tendsto_ae.eventually Hg
  filter_upwards [Hh, Hg'] with x hx hx'
  have e : sphAct (S.D (g * h) x) = sphAct (S.D g (h • x)) ∘ sphAct (S.D h x) := by
    funext u
    rw [S.D_mul g h hg hh, sphAct_mul (S.D_det g hg _) (S.D_det h hh _), Function.comp_apply]
  rw [e, ← Measure.map_map (measurable_sphAct_left _) (measurable_sphAct_left _), hx, hx',
    mul_smul]

/-- The family `κ` is equivariant under the whole upper triangular group. -/
theorem κ_tri (g : SL(2, ℝ)) (hg : g.1 1 0 = 0) : ∀ᵐ x ∂S.μ,
    (S.κ x).map (sphAct (S.D g x)) = S.κ (g • x) := by
  obtain ⟨t, s, h⟩ : ∃ t s : ℝ, g = SL2.aSL t * SL2.uSL s ∨ g = -(SL2.aSL t * SL2.uSL s) :=
    ⟨_, _, SL2.upper_eq g hg⟩
  have hau := S.κ_mul (SL2.aSL_lower t) (SL2.uSL_lower s) (S.κ_a' t) (S.κ_u s)
  rcases h with rfl | rfl
  · exact hau
  · rw [← SL2.neg_one_mul_eq]
    exact S.κ_mul SL2.neg_one_lower (SL2.mul_lower (SL2.aSL_lower t) (SL2.uSL_lower s))
      S.κ_neg' hau



/-! ### The cocycle on `(L'/H')^*` -/

/-- the inverse transpose of the quotient cocycle on `L'/H'`: the cocycle on `(L'/H')^*` -/
noncomputable def E' (g : SL(2, ℝ)) (x : Ω) : Matrix (Fin k) (Fin k) ℝ :=
  ((S.D' g x)⁻¹).transpose

lemma E'_det (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) : IsUnit (S.E' g x).det := by
  rw [E', Matrix.det_transpose]
  exact Matrix.isUnit_nonsing_inv_det _ (S.D'_det g hg x)

lemma E'_one (x : Ω) : S.E' 1 x = 1 := by
  rw [E', S.D'_one, inv_one, Matrix.transpose_one]

/-- `E'` is a cocycle over the lower triangular group. -/
lemma E'_mul (g h : SL(2, ℝ)) (hg : g.1 0 1 = 0) (hh : h.1 0 1 = 0) (x : Ω) :
    S.E' (g * h) x = S.E' g (h • x) * S.E' h x := by
  rw [E', E', E', S.D'_mul g h hg hh, Matrix.mul_inv_rev, Matrix.transpose_mul]

/-- The inverse of `E'` is the transpose of `D'`. -/
lemma E'_inv (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) :
    (S.E' g x)⁻¹ = (S.D' g x).transpose := by
  have h : IsUnit (S.D' g x).transpose.det := by
    rw [Matrix.det_transpose]
    exact S.D'_det g hg x
  rw [E', Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv _ h]

/-- `E'` and `D'` have the same condition numbers. -/
lemma absSum_E'_mul (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) (x : Ω) :
    absSum (S.E' g x) * absSum (S.E' g x)⁻¹ = absSum (S.D' g x) * absSum (S.D' g x)⁻¹ := by
  rw [S.E'_inv g hg, E', absSum_transpose, absSum_transpose, mul_comm]

private lemma D'_ubar_neg_mul (s : ℝ) (x : Ω) :
    S.D' (SL2.ubarSL (-s)) (SL2.ubarSL s • x) * S.D' (SL2.ubarSL s) x = 1 := by
  rw [← S.D'_mul _ _ (SL2.ubarSL_apply_zero_one _) (SL2.ubarSL_apply_zero_one _),
    SL2.ubarSL_mul, neg_add_cancel, SL2.ubarSL_zero, S.D'_one]

private lemma E'_ubar (s : ℝ) (x : Ω) :
    S.E' (SL2.ubarSL s) x = (S.D' (SL2.ubarSL (-s)) (SL2.ubarSL s • x)).transpose := by
  rw [E', Matrix.inv_eq_left_inv (S.D'_ubar_neg_mul s x)]

private lemma E'_ubar_neg (s : ℝ) (x : Ω) :
    S.E' (SL2.ubarSL (-s)) (SL2.ubarSL s • x) = (S.D' (SL2.ubarSL s) x).transpose := by
  rw [E', Matrix.inv_eq_right_inv (S.D'_ubar_neg_mul s x)]

private lemma D'_ubar_neg (s : ℝ) (x : Ω) (hr : x ∈ S.reg') :
    S.D' (SL2.ubarSL (-s)) (SL2.ubarSL s • x) =
      qCoc (S.A (SL2.ubarSL (-s)) (SL2.ubarSL s • x)) (S.Φ' (SL2.ubarSL s • x)) (S.Φ' x) := by
  have hx : SL2.ubarSL (-s) • SL2.ubarSL s • x = x := by
    rw [← mul_smul, SL2.ubarSL_mul, neg_add_cancel, SL2.ubarSL_zero, one_smul]
  rw [S.D'_of_mem (S.reg'_ubar s x hr), hx]

/-! ### The family `β` -/

private lemma measurable_βfun :
    Measurable fun p : Ω × Sph k => sphAct (S.τ p.1).transpose p.2 := by
  have h1 : Measurable fun p : Ω × Sph k => S.τ p.1 := S.measurable_τ.comp measurable_fst
  have h2 : Measurable fun p : Ω × Sph k => ((S.τ p.1).transpose, p.2) :=
    (measurable_matrix_transpose h1).prodMk measurable_snd
  have h := measurable_sphAct.comp h2
  simp only [Function.comp_def] at h
  exact h

/-- `β` as a kernel -/
noncomputable def βker : Kernel Ω (Sph k) :=
  (Kernel.id ×ₖ S.κ).map fun p : Ω × Sph k => sphAct (S.τ p.1).transpose p.2

lemma βker_apply (x : Ω) : S.βker x = S.β x := by
  unfold βker β
  rw [Kernel.map_apply _ S.measurable_βfun, Kernel.prod_apply, Kernel.id_apply,
    Measure.dirac_prod, Measure.map_map S.measurable_βfun measurable_prodMk_left]
  rfl

instance : IsMarkovKernel S.βker := by
  unfold βker
  exact Kernel.IsMarkovKernel.map _ S.measurable_βfun

/-- Equivariance of `β` under a diagonal element under which `κ` is equivariant. -/
private lemma β_diag (g : SL(2, ℝ)) (h10 : g.1 1 0 = 0) (h01 : g.1 0 1 = 0)
    (hκ : ∀ᵐ x ∂S.μ, (S.κ x).map (sphAct (S.D g x)) = S.κ (g • x)) :
    ∀ᵐ x ∂S.μ, (S.β x).map (sphAct (S.E' g x)) = S.β (g • x) := by
  filter_upwards [hκ, S.transverse, S.reg_ae, S.reg'_ae] with x hx htr hr hr'
  have hτ : IsUnit (S.τ x).det := htr.2
  obtain ⟨c, hc, e⟩ := S.τ_diag g h10 h01 x hr hr'
  have hD := S.D_det g h10 x
  have hD' := S.D'_det g h01 x
  have hτ' : IsUnit (S.τ (g • x)).det := by
    refine isUnit_iff_ne_zero.2 fun h0 => hτ.ne_zero ?_
    rw [e, Matrix.det_smul, Matrix.det_mul, Matrix.det_mul, h0, mul_zero, zero_mul, mul_zero]
  have hτt : IsUnit (S.τ x).transpose.det := by rwa [Matrix.det_transpose]
  have hτ't : IsUnit (S.τ (g • x)).transpose.det := by rwa [Matrix.det_transpose]
  have hprod : IsUnit ((S.τ (g • x)).transpose * S.D g x).det := by
    rw [Matrix.det_mul]
    exact hτ't.mul hD
  -- `E'(g, x) * (τ x)ᵀ = c • (τ (g x)ᵀ * D(g, x))`
  have key : S.E' g x * (S.τ x).transpose = c • ((S.τ (g • x)).transpose * S.D g x) := by
    have h1 : ((S.D' g x)⁻¹).transpose * (S.D' g x).transpose = 1 := by
      rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv _ hD', Matrix.transpose_one]
    rw [e, E', Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.mul_smul, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  unfold β
  rw [map_sphAct_map (S.E'_det g h01 x) hτt, key, map_sphAct_smul hc hprod (S.κ_symm x),
    ← map_sphAct_map hτ't hD, hx]

/-- `β` is equivariant under the diagonal flow. -/
theorem β_a (t : ℝ) : ∀ᵐ x ∂S.μ,
    (S.β x).map (sphAct (S.E' (SL2.aSL t) x)) = S.β (SL2.aSL t • x) :=
  S.β_diag (SL2.aSL t) (SL2.aSL_apply_one_zero t) (SL2.aSL_apply_zero_one t) (S.κ_a' t)

/-- `β` is equivariant under the centre `-1`. -/
theorem β_neg : ∀ᵐ x ∂S.μ,
    (S.β x).map (sphAct (S.E' (-1) x)) = S.β ((-1 : SL(2, ℝ)) • x) :=
  S.β_diag (-1) SL2.neg_one_apply_one_zero SL2.neg_one_apply_zero_one S.κ_neg'

/-! ### Lemma 3.2 for `β` -/

private lemma measurable_E'_a (t : ℝ) : Measurable fun x : Ω => S.E' (SL2.aSL (-t)) x := by
  have h1 : Measurable fun x : Ω => (-t, x) := measurable_const.prodMk measurable_id
  have h := S.measurable_D'_a.comp h1
  simp only [Function.comp_def] at h
  exact measurable_matrix_transpose (measurable_matrix_inv h)

private lemma measurable_E'_ubar : Measurable fun p : ℝ × Ω => S.E' (SL2.ubarSL p.1) p.2 :=
  measurable_matrix_transpose (measurable_matrix_inv S.measurable_D'_ubar)

/-- The condition numbers of `E'` are bounded along the unipotent flow (on `reg'` by the
hypothesis `D'_ubar_bdd`; off `reg'` the cocycle is `1`). -/
private lemma E'_ubar_cond (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : Ω) :
    absSum (S.E' (SL2.ubarSL s) x) * absSum (S.E' (SL2.ubarSL (-s)) (SL2.ubarSL s • x)) ≤
      max (Classical.choose S.D'_ubar_bdd)
        (absSum (1 : Matrix (Fin k) (Fin k) ℝ) * absSum (1 : Matrix (Fin k) (Fin k) ℝ)) := by
  rw [S.E'_ubar, S.E'_ubar_neg, absSum_transpose, absSum_transpose, mul_comm]
  by_cases hr : x ∈ S.reg'
  · rw [S.D'_ubar_neg s x hr, S.D'_of_mem hr]
    exact le_max_of_le_left (Classical.choose_spec S.D'_ubar_bdd s hs x hr)
  · have hr' : SL2.ubarSL s • x ∉ S.reg' := fun h =>
      hr ((S.reg'_tri_iff _ (SL2.ubarSL_apply_zero_one s) x).1 h)
    rw [S.D'_of_not_mem hr, S.D'_of_not_mem hr']
    exact le_max_right _ _

/-- The condition numbers of `E'` grow subexponentially along the flow `a_{-t}`. -/
private lemma E'_a_sub : ∀ᵐ x ∂S.μ, Tendsto (fun j : ℕ =>
    Real.log (absSum (S.E' (SL2.aSL (-tj j)) x) * absSum (S.E' (SL2.aSL (-tj j)) x)⁻¹) / j)
    atTop (𝓝 0) := by
  filter_upwards [S.D'_a_sub, S.reg'_ae] with x hx hr
  refine hx.congr fun j => ?_
  rw [S.absSum_E'_mul _ (SL2.aSL_apply_zero_one _) x, S.D'_of_mem hr]

private lemma βker_a (t : ℝ) : ∀ᵐ x ∂S.μ,
    (S.βker x).map (sphAct (S.E' (SL2.aSL t) x)) = S.βker (SL2.aSL t • x) := by
  simp only [βker_apply]
  exact S.β_a t

/-- The data of Lemma 3.2 for the cocycle on `(L'/H')^*`, the flow `a_{-t}` and the
unipotent flow `ū_s`. -/
noncomputable def linUbar : LinearInvarianceSetup Ω k where
  μ := S.μ
  prob := S.prob
  d t x := SL2.aSL (-t) • x
  h s x := SL2.ubarSL s • x
  d_pres t := S.pres (SL2.aSL (-t))
  d_zero x := by rw [neg_zero, SL2.aSL_zero, one_smul]
  d_add t t' x := by rw [neg_add, ← SL2.aSL_mul, mul_smul]
  h_meas := S.meas_ubar
  h_pres s := S.pres (SL2.ubarSL s)
  h_zero x := by rw [SL2.ubarSL_zero, one_smul]
  h_add s s' x := by rw [← SL2.ubarSL_mul, mul_smul]
  comm t s x := by rw [← mul_smul, SL2.aSL_neg_mul_ubarSL_comm, mul_smul]
  Dd t x := S.E' (SL2.aSL (-t)) x
  Dh s x := S.E' (SL2.ubarSL s) x
  Dd_meas t := S.measurable_E'_a t
  Dh_meas := S.measurable_E'_ubar
  Dd_det t x := S.E'_det _ (SL2.aSL_apply_zero_one _) x
  Dh_zero x := by rw [SL2.ubarSL_zero, S.E'_one]
  Dh_add s s' x := by
    rw [← SL2.ubarSL_mul,
      S.E'_mul _ _ (SL2.ubarSL_apply_zero_one s) (SL2.ubarSL_apply_zero_one s')]
  D_comm t s x := by
    rw [← S.E'_mul _ _ (SL2.aSL_apply_zero_one _) (SL2.ubarSL_apply_zero_one _),
      ← S.E'_mul _ _ (SL2.ubarSL_apply_zero_one _) (SL2.aSL_apply_zero_one _),
      SL2.aSL_neg_mul_ubarSL_comm]
  K := max (Classical.choose S.D'_ubar_bdd)
    (absSum (1 : Matrix (Fin k) (Fin k) ℝ) * absSum (1 : Matrix (Fin k) (Fin k) ℝ))
  Dh_cond := S.E'_ubar_cond
  Dd_sub := S.E'_a_sub
  ν := S.βker
  markov := inferInstance
  ν_equiv j := S.βker_a (-tj j)

/-- **Lemma 3.2 for `β`**: `β` is equivariant under the unipotent flow `ū_s`. -/
theorem β_ubar (s : ℝ) : ∀ᵐ x ∂S.μ,
    (S.β x).map (sphAct (S.E' (SL2.ubarSL s) x)) = S.β (SL2.ubarSL s • x) := by
  have h : ∀ᵐ x ∂S.μ, (S.βker x).map (sphAct (S.E' (SL2.ubarSL s) x)) =
      S.βker (SL2.ubarSL s • x) := S.linUbar.invariance s
  simpa only [βker_apply] using h

/-! ### The lower triangular group -/

/-- Equivariance of `β` under `g` and under `h` gives equivariance under `g * h`. -/
private lemma β_mul {g h : SL(2, ℝ)} (hg : g.1 0 1 = 0) (hh : h.1 0 1 = 0)
    (Hg : ∀ᵐ x ∂S.μ, (S.β x).map (sphAct (S.E' g x)) = S.β (g • x))
    (Hh : ∀ᵐ x ∂S.μ, (S.β x).map (sphAct (S.E' h x)) = S.β (h • x)) :
    ∀ᵐ x ∂S.μ, (S.β x).map (sphAct (S.E' (g * h) x)) = S.β ((g * h) • x) := by
  have Hg' : ∀ᵐ x ∂S.μ, (S.β (h • x)).map (sphAct (S.E' g (h • x))) = S.β (g • h • x) :=
    (S.pres h).quasiMeasurePreserving.ae Hg
  filter_upwards [Hg', Hh] with x h1 h2
  rw [S.E'_mul g h hg hh, ← map_sphAct_map (S.E'_det g hg _) (S.E'_det h hh x), h2, h1,
    mul_smul]

/-- `β` is equivariant under the whole lower triangular group -/
theorem β_tri (g : SL(2, ℝ)) (hg : g.1 0 1 = 0) : ∀ᵐ x ∂S.μ,
    (S.β x).map (sphAct (S.E' g x)) = S.β (g • x) := by
  have hau := S.β_mul (SL2.aSL_apply_zero_one (Real.log |g.1 0 0|))
    (SL2.ubarSL_apply_zero_one (g.1 0 0 * g.1 1 0)) (S.β_a _) (S.β_ubar _)
  rcases SL2.lower_eq g hg with h | h
  · rw [h]
    exact hau
  · rw [h, ← neg_one_mul]
    exact S.β_mul SL2.neg_one_apply_zero_one (SL2.aSL_mul_ubarSL_apply_zero_one _ _) S.β_neg hau

/-! ### An example for every multiplicity -/

section Tensor

/-- the block matrix of `g ⊗ 1` on `ℝ² ⊗ ℝ^k = ℝ^k ⊕ ℝ^k` -/
private def bl (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ :=
  Matrix.fromBlocks (g 0 0 • 1) (g 0 1 • 1) (g 1 0 • 1) (g 1 1 • 1)

private lemma bl_mul (g h : Matrix (Fin 2) (Fin 2) ℝ) : bl k (g * h) = bl k g * bl k h := by
  simp only [bl, Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_mul,
    Matrix.one_mul, smul_smul, add_smul]

private lemma bl_one : bl k 1 = 1 := by simp [bl]

private lemma bl_neg_one : bl k (-1) = -1 := by
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]; simp [bl]

/-- the form `ω ⊗ ⟨·, ·⟩` -/
private def bJ (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℝ := Matrix.fromBlocks 0 1 (-1) 0

private lemma bl_symp {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g.det = 1) :
    (bl k g).transpose * bJ k * bl k g = bJ k := by
  rw [Matrix.det_fin_two] at hg
  have h1 : g 0 0 * g 1 1 - g 1 0 * g 0 1 = 1 := by linarith
  have e : ∀ a b : ℝ, a = b → a • (1 : Matrix (Fin k) (Fin k) ℝ) = b • 1 := by rintro a _ rfl; rfl
  rw [show bJ k = Matrix.fromBlocks ((0 : ℝ) • 1) ((1 : ℝ) • 1) ((-1 : ℝ) • 1) ((0 : ℝ) • 1) by
    simp [bJ]]
  simp only [bl, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, ← add_smul]
  congr 1 <;> refine e _ _ ?_ <;> linarith

/-- the frame of `e₁ ⊗ ℝ^k` -/
private def f₁ (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin 0 ⊕ Fin k) ℝ := Matrix.fromBlocks 0 1 0 0

/-- the frame of `e₂ ⊗ ℝ^k` -/
private def f₂ (k : ℕ) : Matrix (Fin k ⊕ Fin k) (Fin 0 ⊕ Fin k) ℝ := Matrix.fromBlocks 0 0 0 1

private lemma bl_f₁ {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g 1 0 = 0) :
    bl k g * f₁ k = f₁ k * frameChange 1 0 (g 0 0 • 1) := by
  simp [bl, f₁, frameChange, Matrix.fromBlocks_multiply, hg]

private lemma bl_f₂ {g : Matrix (Fin 2) (Fin 2) ℝ} (hg : g 0 1 = 0) :
    bl k g * f₂ k = f₂ k * frameChange 1 0 (g 1 1 • 1) := by
  simp [bl, f₂, frameChange, Matrix.fromBlocks_multiply, hg]

private abbrev ix (k : ℕ) : Fin (k + k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm

private def tA (k : ℕ) (g : SL(2, ℝ)) : Matrix (Fin (k + k)) (Fin (k + k)) ℝ :=
  (bl k g.1).submatrix (ix k) (ix k)

private def tΦ (k : ℕ) (f : Matrix (Fin k ⊕ Fin k) (Fin 0 ⊕ Fin k) ℝ) :
    Matrix (Fin (k + k)) (Fin 0 ⊕ Fin k) ℝ := f.submatrix (ix k) id

private lemma tA_f₁ {g : SL(2, ℝ)} (hg : g.1 1 0 = 0) :
    tA k g * tΦ k (f₁ k) = tΦ k (f₁ k) * frameChange 1 0 (g.1 0 0 • 1) := by
  rw [tA, tΦ, Matrix.submatrix_mul_equiv, bl_f₁ hg]; rfl

private lemma tA_f₂ {g : SL(2, ℝ)} (hg : g.1 0 1 = 0) :
    tA k g * tΦ k (f₂ k) = tΦ k (f₂ k) * frameChange 1 0 (g.1 1 1 • 1) := by
  rw [tA, tΦ, Matrix.submatrix_mul_equiv, bl_f₂ hg]; rfl

private lemma tΦ_inj {f : Matrix (Fin k ⊕ Fin k) (Fin 0 ⊕ Fin k) ℝ}
    (h : f.transpose * f = 1) : Function.Injective (tΦ k f).mulVec := by
  have e : (tΦ k f).transpose * tΦ k f = 1 := by
    rw [tΦ, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_id_id]
  intro v w h
  have h1 := congrArg (fun z => (tΦ k f).transpose *ᵥ z) h
  simpa only [Matrix.mulVec_mulVec, e, Matrix.one_mulVec] using h1

private lemma f₁_inj : Function.Injective (tΦ k (f₁ k)).mulVec := tΦ_inj (by
  rw [f₁, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> simp; exact Subsingleton.elim _ _)

private lemma f₂_inj : Function.Injective (tΦ k (f₂ k)).mulVec := tΦ_inj (by
  rw [f₂, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> simp; exact Subsingleton.elim _ _)

private lemma qCoc_f₁ {g : SL(2, ℝ)} (hg : g.1 1 0 = 0) :
    qCoc (tA k g) (tΦ k (f₁ k)) (tΦ k (f₁ k)) = g.1 0 0 • 1 :=
  qCoc_eq_of_frameChange f₁_inj (tA_f₁ hg)

private lemma qCoc_f₂ {g : SL(2, ℝ)} (hg : g.1 0 1 = 0) :
    qCoc (tA k g) (tΦ k (f₂ k)) (tΦ k (f₂ k)) = g.1 1 1 • 1 :=
  qCoc_eq_of_frameChange f₂_inj (tA_f₂ hg)

private lemma tΦ_gram (f f' : Matrix (Fin k ⊕ Fin k) (Fin 0 ⊕ Fin k) ℝ) :
    gram ((bJ k).submatrix (ix k) (ix k)) (tΦ k f) (tΦ k f') = f.transpose * bJ k * f' := by
  rw [gram, tΦ, tΦ, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

private lemma isUnit_smul_one {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix (Fin k) (Fin k) ℝ)).det := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one]
  exact (pow_ne_zero _ hc).isUnit

private lemma cond_smul_one {c : ℝ} (hc : c ≠ 0) :
    absSum (c • (1 : Matrix (Fin k) (Fin k) ℝ)) * absSum (c • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ =
      absSum (1 : Matrix (Fin k) (Fin k) ℝ) * absSum (1 : Matrix (Fin k) (Fin k) ℝ) := by
  have h : ∀ (a : ℝ) (M : Matrix (Fin k) (Fin k) ℝ), absSum (a • M) = |a| * absSum M := by
    intro a M
    simp only [absSum, Matrix.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  have h1 : (c • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = c⁻¹ • 1 := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, Matrix.one_mul]
  rw [h1, h, h, abs_inv]
  have := abs_pos.2 hc
  field_simp

private lemma measurable_tA {α : Type*} [MeasurableSpace α] {G : α → SL(2, ℝ)}
    (hG : ∀ i j, Measurable fun x => (G x).1 i j) : Measurable fun x => tA k (G x) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [tA, bl, Matrix.submatrix_apply]
  rcases ix k i with i | i <;> rcases ix k j with j | j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul] <;>
    exact (hG _ _).mul_const _

/-- a symmetric probability measure on the sphere: half the sum of two antipodal point masses -/
private noncomputable def symDirac (u : Sph k) : Measure (Sph k) :=
  (2 : ENNReal)⁻¹ • (Measure.dirac u + Measure.dirac (sphAct (-1) u))

private lemma symDirac_prob (u : Sph k) : IsProbabilityMeasure (symDirac u) := ⟨by
  rw [symDirac, smul_apply, add_apply, measure_univ, measure_univ, smul_eq_mul,
    one_add_one_eq_two, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

private lemma symDirac_symm (u : Sph k) : (symDirac u).map (sphAct (-1)) = symDirac u := by
  have hm := measurable_sphAct_fixed (-1 : Matrix (Fin k) (Fin k) ℝ)
  have h2 : sphAct (-1) (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ) u) = u := by
    rw [← sphAct_mul isUnit_det_neg_one isUnit_det_neg_one, neg_one_mul, neg_neg, sphAct_one]
  rw [symDirac, Measure.map_smul _ hm.aemeasurable, Measure.map_add _ _ hm,
    Measure.map_dirac' hm, Measure.map_dirac' hm, h2, add_comm]

private lemma symDirac_smul (u : Sph k) {c : ℝ} (hc : c ≠ 0) :
    (symDirac u).map (sphAct (c • 1)) = symDirac u := by
  rw [map_sphAct_smul hc (by rw [Matrix.det_one]; exact isUnit_one) (symDirac_symm u)]
  have : sphAct (1 : Matrix (Fin k) (Fin k) ℝ) = id := funext sphAct_one
  rw [this, Measure.map_id]

private lemma frame_ex {g : SL(2, ℝ)} {c : ℝ} (hc : c ≠ 0)
    {Ψ : Matrix (Fin (k + k)) (Fin 0 ⊕ Fin k) ℝ}
    (h : tA k g * Ψ = Ψ * frameChange 1 0 (c • 1)) :
    ∃ gh y gl, IsUnit (gh : Matrix (Fin 0) (Fin 0) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧ tA k g * Ψ = Ψ * frameChange gh y gl :=
  ⟨1, 0, c • 1, by rw [Matrix.det_one]; exact isUnit_one, isUnit_smul_one hc, h⟩

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]

/-- (D) **An example with an exponent of any multiplicity `k ≥ 1`**, over any probability space with
a measure-preserving measurable action of `SL(2, ℝ)` (a point, or an orbit closure): the cocycle
is the constant one `A(g, x) = g ⊗ 1` on `ℝ² ⊗ ℝ^k` with the symplectic form `ω ⊗ ⟨·, ·⟩`.  Its
exponents are `1` and `-1`, each of multiplicity `k`.  The flags are `H = 0 ⊂ L = e₁ ⊗ ℝ^k` and
`H' = 0 ⊂ L' = e₂ ⊗ ℝ^k`, and `κ` is a constant measure on `ℙ(L/H)`. -/
noncomputable def tensor (μ : Measure Ω) (hμ : IsProbabilityMeasure μ)
    (pres : ∀ g : SL(2, ℝ), MeasurePreserving (fun x : Ω => g • x) μ μ)
    (meas_a : Measurable fun p : ℝ × Ω => SL2.aSL p.1 • p.2)
    (meas_u : Measurable fun p : ℝ × Ω => SL2.uSL p.1 • p.2)
    (meas_ubar : Measurable fun p : ℝ × Ω => SL2.ubarSL p.1 • p.2) (k : ℕ) (u : Sph k) :
    FlagPairSetup Ω (k + k) 0 k where
  μ := μ
  prob := hμ
  pres := pres
  meas_a := meas_a
  meas_u := meas_u
  meas_ubar := meas_ubar
  J := (bJ k).submatrix (ix k) (ix k)
  J_anti := by
    have h : (bJ k).transpose = -bJ k := by
      simp [bJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
    rw [Matrix.transpose_submatrix, h]
    rfl
  J_det := by
    rw [Matrix.det_submatrix_equiv_self]
    refine Matrix.isUnit_det_of_left_inverse (B := -bJ k) ?_
    simp [bJ, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]
  A g _ := tA k g
  A_one _ := by
    rw [tA, Matrix.SpecialLinearGroup.coe_one, bl_one, Matrix.submatrix_one_equiv]
  A_mul g h _ := by
    rw [tA, tA, tA, Matrix.SpecialLinearGroup.coe_mul, bl_mul, Matrix.submatrix_mul_equiv]
  A_symp g _ := by
    rw [tA, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      bl_symp g.2]
  A_meas_a := measurable_tA fun i j => by
    fin_cases i <;> fin_cases j <;> simp [SL2.aSL, SL2.a] <;> fun_prop
  A_meas_u := measurable_tA fun i j => by
    fin_cases i <;> fin_cases j <;> simp [SL2.uSL, SL2.u]; fun_prop
  A_meas_ubar := measurable_tA fun i j => by
    fin_cases i <;> fin_cases j <;> simp [SL2.ubarSL, SL2.ubar]; fun_prop
  A_meas_neg := measurable_const
  Φ _ := tΦ k (f₁ k)
  Φ' _ := tΦ k (f₂ k)
  Φ_meas := measurable_const
  Φ'_meas := measurable_const
  Φ_iso _ := by
    change gram _ _ _ = 0
    rw [tΦ_gram]
    simp [f₁, bJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  Φ'_iso _ := by
    change gram _ _ _ = 0
    rw [tΦ_gram]
    simp [f₂, bJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  Φ_inj _ := f₁_inj
  Φ'_inj _ := f₂_inj
  reg := Set.univ
  reg_meas := MeasurableSet.univ
  reg_ae := ae_of_all _ fun _ => Set.mem_univ _
  reg_a _ _ _ := Set.mem_univ _
  reg_u _ _ _ := Set.mem_univ _
  reg_neg _ _ := Set.mem_univ _
  reg' := Set.univ
  reg'_meas := MeasurableSet.univ
  reg'_ae := ae_of_all _ fun _ => Set.mem_univ _
  reg'_a _ _ _ := Set.mem_univ _
  reg'_ubar _ _ _ := Set.mem_univ _
  reg'_neg _ _ := Set.mem_univ _
  Φ_a t _ _ := frame_ex (by simp [SL2.aSL, SL2.a]) (tA_f₁ (SL2.aSL_lower t))
  Φ_u s _ _ := frame_ex (by simp [SL2.uSL, SL2.u]) (tA_f₁ (SL2.uSL_lower s))
  Φ_neg _ _ := frame_ex (by simp) (tA_f₁ SL2.neg_one_lower)
  Φ'_a t _ _ := frame_ex (by simp [SL2.aSL, SL2.a]) (tA_f₂ (SL2.aSL_apply_zero_one t))
  Φ'_ubar s _ _ := frame_ex (by simp [SL2.ubarSL, SL2.ubar]) (tA_f₂ (SL2.ubarSL_apply_zero_one s))
  Φ'_neg _ _ := frame_ex (by simp) (tA_f₂ SL2.neg_one_apply_zero_one)
  transverse := ae_of_all _ fun _ => by
    refine ⟨by rw [Matrix.det_fin_zero]; exact isUnit_one, ?_⟩
    have e : gram ((bJ k).submatrix (ix k) (ix k)) (tΦ k (f₁ k)) (tΦ k (f₂ k)) =
        Matrix.fromBlocks 0 0 0 1 := by
      rw [tΦ_gram]
      simp [f₁, f₂, bJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    rw [schurAdj, e]
    simp
  D_u_bdd := by
    refine ⟨absSum (1 : Matrix (Fin k) (Fin k) ℝ) * absSum (1 : Matrix (Fin k) (Fin k) ℝ),
      fun s _ x _ => le_of_eq ?_⟩
    rw [qCoc_f₁ (SL2.uSL_lower s), qCoc_f₁ (SL2.uSL_lower (-s))]
    simp [SL2.uSL, SL2.u]
  D_a_sub := ae_of_all _ fun _ => by
    have : ∀ j : ℕ, absSum (qCoc (tA k (SL2.aSL (tj j))) (tΦ k (f₁ k)) (tΦ k (f₁ k))) *
        absSum (qCoc (tA k (SL2.aSL (tj j))) (tΦ k (f₁ k)) (tΦ k (f₁ k)))⁻¹ =
        absSum (1 : Matrix (Fin k) (Fin k) ℝ) * absSum (1 : Matrix (Fin k) (Fin k) ℝ) := fun j => by
      rw [qCoc_f₁ (SL2.aSL_lower _), cond_smul_one (by simp [SL2.aSL, SL2.a])]
    simp only [this]
    exact tendsto_const_div_atTop_nhds_zero_nat _
  D'_ubar_bdd := by
    refine ⟨absSum (1 : Matrix (Fin k) (Fin k) ℝ) * absSum (1 : Matrix (Fin k) (Fin k) ℝ),
      fun s _ x _ => le_of_eq ?_⟩
    rw [qCoc_f₂ (SL2.ubarSL_apply_zero_one s), qCoc_f₂ (SL2.ubarSL_apply_zero_one (-s))]
    simp [SL2.ubarSL, SL2.ubar]
  D'_a_sub := ae_of_all _ fun _ => by
    have : ∀ j : ℕ, absSum (qCoc (tA k (SL2.aSL (-tj j))) (tΦ k (f₂ k)) (tΦ k (f₂ k))) *
        absSum (qCoc (tA k (SL2.aSL (-tj j))) (tΦ k (f₂ k)) (tΦ k (f₂ k)))⁻¹ =
        absSum (1 : Matrix (Fin k) (Fin k) ℝ) * absSum (1 : Matrix (Fin k) (Fin k) ℝ) := fun j => by
      rw [qCoc_f₂ (SL2.aSL_apply_zero_one _), cond_smul_one (by simp [SL2.aSL, SL2.a])]
    simp only [this]
    exact tendsto_const_div_atTop_nhds_zero_nat _
  κ := Kernel.const Ω (symDirac u)
  markov := ⟨fun _ => symDirac_prob u⟩
  κ_a t := ae_of_all _ fun x => by
    rw [Kernel.const_apply, Kernel.const_apply, qCoc_f₁ (SL2.aSL_lower t)]
    exact symDirac_smul u (by simp [SL2.aSL, SL2.a])
  κ_neg := ae_of_all _ fun x => by
    rw [Kernel.const_apply, Kernel.const_apply, qCoc_f₁ SL2.neg_one_lower]
    exact symDirac_smul u (by simp)
  κ_symm _ := symDirac_symm u

end Tensor

end FlagPairSetup

/-- (D) A `SimplicitySetup` is a `FlagPairSetup`: the hull property is forgotten.  `κ`, `β` and the
flags are the same. -/
def SimplicitySetup.toFlagPairSetup {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω]
    {N m k : ℕ} (S : SimplicitySetup Ω N m k) : FlagPairSetup Ω N m k :=
  { S with }

end RationalBilliards
