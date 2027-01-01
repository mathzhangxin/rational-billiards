/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec04_Walks.FrameSubst
import RationalBilliards.Sec03_Simplicity.InvarianceDefs
import RationalBilliards.Strata.Moduli
import RationalBilliards.Sec03_Simplicity.SphereAction

/-!
# Section 3: the abstract setting of the simplicity argument

Sections 3.2–3.4 of the paper show that a positive Lyapunov exponent `λ` of the cocycle on `B`
cannot have multiplicity `k > 1`.  The argument uses the Kontsevich–Zorich cocycle only through
the following data, which we collect in `SimplicitySetup`:

* a probability space `(Ω, μ)` with a measure-preserving action of `SL(2, ℝ)`;
* a cocycle `A g x` of matrices preserving a nondegenerate alternating form `J` (the cocycle on
  `B` in measurable symplectic frames);
* two measurable families of isotropic flags, given by frames `Φ x = [h | l]`, `Φ' x = [h' | l']`
  (`m + k` columns): the backward flag `F = (H ⊂ L)` and the forward flag `F' = (H' ⊂ L')` of the
  exponent `λ`, equivariant under the upper, resp. lower, triangular group **on a measurable
  conull set `reg`, resp. `reg'`, invariant under that group** (the Oseledets flags exist only
  almost everywhere; off these sets the frames are arbitrary isotropic frames), and transverse
  almost everywhere;
* the quotient cocycles on `L/H` and `L'/H'` in these frames (`qCoc`): bounded along the
  unipotent groups (on the regular sets) and of subexponential growth along the diagonal flow
  (the multiplicative ergodic theorem and the Hodge norm bounds);
* a measurable family `κ` of probability measures on `ℙ(L/H)` (antipodally symmetric measures
  on the unit sphere, in the frame), equivariant under the diagonal flow and under the centre
  `-1`;
* the consequence `HullSymplectic` of the computation of the algebraic hull
  ([EFW18, Theorem 1.2 (1)]): measurable equivariant families of subspaces of the space of
  polynomials on frames are invariant under the symplectic group.

The theorem to be proved from these data is `k ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixGroups

namespace RationalBilliards

variable {N m k : ℕ}

/-- The matrix, in the frames `Φx = [h | l]` at the source and `Φy` at the target, of the map
induced by `A` between the quotients `L/H`: the lower right block of the matrix `c` with
`A * Φx = Φy * c` (computed with the left inverse `(Φyᵀ Φy)⁻¹ Φyᵀ` of `Φy`). -/
noncomputable def qCoc (A : Matrix (Fin N) (Fin N) ℝ) (Φx Φy : Matrix (Fin N) (Fin m ⊕ Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  ((Φy.transpose * Φy)⁻¹ * Φy.transpose * A * Φx).toBlocks₂₂

/-- **The hull property** (the form in which [EFW18, Definition 2.2 and Theorem 1.2 (1)] enters
Lemma 3.4).  Let `B x` be a measurable family of positive semidefinite symmetric bilinear forms
on polynomials on frames, and `W x = {f | deg f ≤ d, B x f f = 0}` the corresponding measurable
family of subspaces.  If `W` is equivariant under the cocycle (`f ∈ W (g x) ↔ f ∘ A(g, x) ∈ W x`
for almost every `x`, for `g` in the generating one-parameter groups and `g = -1`), then
`W x` is invariant under every `σ` preserving `J`, for almost every `x`. -/
def HullSymplectic {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (μ : Measure Ω)
    (J : Matrix (Fin N) (Fin N) ℝ) (A : SL(2, ℝ) → Ω → Matrix (Fin N) (Fin N) ℝ) (m k : ℕ) :
    Prop :=
  ∀ (d : ℕ) (B : Ω → LinearMap.BilinForm ℝ (MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ)),
    (∀ f g, Measurable fun x => B x f g) → (∀ x f, 0 ≤ B x f f) →
    (∀ x f g, B x f g = B x g f) →
    (∀ g : SL(2, ℝ), (g = -1 ∨ ∃ t : ℝ, g = SL2.aSL t ∨ g = SL2.uSL t ∨ g = SL2.ubarSL t) →
      ∀ᵐ x ∂μ, ∀ f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ, f.totalDegree ≤ d →
        (B (g • x) f f = 0 ↔ B x (frameSubst (A g x) f) (frameSubst (A g x) f) = 0)) →
    ∀ᵐ x ∂μ, ∀ σ : Matrix (Fin N) (Fin N) ℝ, σ.transpose * J * σ = J →
      ∀ f : MvPolynomial (Fin N × (Fin m ⊕ Fin k)) ℝ, f.totalDegree ≤ d → B x f f = 0 →
        B x (frameSubst σ f) (frameSubst σ f) = 0

/-- The data used by the simplicity argument of Sections 3.2–3.4.  The field `hull` makes the data
contradictory for `k ≥ 2`: this is the contradiction that proves Theorem 3.1.  The data without that
field are `FlagPairSetup` (`Sec03_Simplicity/TwoFlagsWithoutHull.lean`). -/
structure SimplicitySetup (Ω : Type*) [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (N m k : ℕ)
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
  /-- the hull property -/
  hull : HullSymplectic μ J A m k

attribute [instance] SimplicitySetup.prob SimplicitySetup.markov

namespace SimplicitySetup

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (S : SimplicitySetup Ω N m k)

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

end SimplicitySetup

end RationalBilliards
