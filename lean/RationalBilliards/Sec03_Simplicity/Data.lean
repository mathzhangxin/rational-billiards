/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec03_Simplicity.MultiplicityOne
import RationalBilliards.Sec03_Simplicity.EquivariantKernel

/-!
# Section 3: the simplicity argument with the family `κ` constructed

The argument of Sections 3.2 to 3.4 uses a measurable equivariant family `κ` of antipodally
symmetric probability measures on the unit sphere of `L/H`. `SimplicityData.exists_setup`: the
family exists for `k > 0`, by averaging. `SimplicityData.multiplicity_one`: hence the abstract form
of Theorem 1.11.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped MatrixGroups

namespace RationalBilliards

variable {N m k : ℕ}

/-- The data used by the simplicity argument of Sections 3.2–3.4, without the family of
measures `κ` on `ℙ(L/H)`: the fields of `SimplicitySetup` other than `κ`, `markov`, `κ_a`,
`κ_neg`, `κ_symm`.  The family `κ` exists by `exists_equivariant_kernel`
(`SimplicityData.exists_setup`). -/
structure SimplicityData (Ω : Type*) [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (N m k : ℕ)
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
  /-- frames of the backward flag `H ⊂ L` -/
  Φ : Ω → Matrix (Fin N) (Fin m ⊕ Fin k) ℝ
  /-- frames of the forward flag `H' ⊂ L'` -/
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
  /-- the hull property -/
  hull : HullSymplectic μ J A m k

attribute [instance] SimplicityData.prob

namespace SimplicityData

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] (P : SimplicityData Ω N m k)

open Classical in
/-- The quotient cocycle on `L/H` in the frames `Φ`, on the regular set `reg` (and `1` off
it), as `SimplicitySetup.D`. -/
noncomputable def D (g : SL(2, ℝ)) (x : Ω) : Matrix (Fin k) (Fin k) ℝ :=
  if x ∈ P.reg then qCoc (P.A g x) (P.Φ x) (P.Φ (g • x)) else 1

/-- A `SimplicityData` together with an equivariant, antipodally symmetric family of
probability measures `κ` on the unit sphere of `L/H` is a `SimplicitySetup`. -/
def toSetup (κ : Kernel Ω (Sph k)) (markov : IsMarkovKernel κ)
    (κ_a : ∀ t : ℝ, ∀ᵐ x ∂P.μ,
      (κ x).map (sphAct (qCoc (P.A (SL2.aSL t) x) (P.Φ x) (P.Φ (SL2.aSL t • x)))) =
        κ (SL2.aSL t • x))
    (κ_neg : ∀ᵐ x ∂P.μ,
      (κ x).map (sphAct (qCoc (P.A (-1) x) (P.Φ x) (P.Φ ((-1 : SL(2, ℝ)) • x)))) =
        κ ((-1 : SL(2, ℝ)) • x))
    (κ_symm : ∀ x, (κ x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)) = κ x) :
    SimplicitySetup Ω N m k :=
  { P with
    κ := κ
    markov := markov
    κ_a := κ_a
    κ_neg := κ_neg
    κ_symm := κ_symm }

section toSetup

variable (κ : Kernel Ω (Sph k)) (markov : IsMarkovKernel κ)
  (κ_a : ∀ t : ℝ, ∀ᵐ x ∂P.μ,
    (κ x).map (sphAct (qCoc (P.A (SL2.aSL t) x) (P.Φ x) (P.Φ (SL2.aSL t • x)))) =
      κ (SL2.aSL t • x))
  (κ_neg : ∀ᵐ x ∂P.μ,
    (κ x).map (sphAct (qCoc (P.A (-1) x) (P.Φ x) (P.Φ ((-1 : SL(2, ℝ)) • x)))) =
      κ ((-1 : SL(2, ℝ)) • x))
  (κ_symm : ∀ x, (κ x).map (sphAct (-1 : Matrix (Fin k) (Fin k) ℝ)) = κ x)

@[simp] lemma toSetup_μ : (P.toSetup κ markov κ_a κ_neg κ_symm).μ = P.μ := rfl

@[simp] lemma toSetup_J : (P.toSetup κ markov κ_a κ_neg κ_symm).J = P.J := rfl

@[simp] lemma toSetup_A : (P.toSetup κ markov κ_a κ_neg κ_symm).A = P.A := rfl

@[simp] lemma toSetup_Φ : (P.toSetup κ markov κ_a κ_neg κ_symm).Φ = P.Φ := rfl

@[simp] lemma toSetup_Φ' : (P.toSetup κ markov κ_a κ_neg κ_symm).Φ' = P.Φ' := rfl

@[simp] lemma toSetup_κ : (P.toSetup κ markov κ_a κ_neg κ_symm).κ = κ := rfl

end toSetup

/-! ### The quotient cocycle on `a_t` and `-1` -/

lemma D_of_mem {g : SL(2, ℝ)} {x : Ω} (hx : x ∈ P.reg) :
    P.D g x = qCoc (P.A g x) (P.Φ x) (P.Φ (g • x)) := by
  simp only [D, hx, ite_true]

lemma D_of_not_mem {g : SL(2, ℝ)} {x : Ω} (hx : x ∉ P.reg) : P.D g x = 1 := by
  simp only [D, hx, ite_false]

lemma D_eq {g : SL(2, ℝ)} {x : Ω} (hx : x ∈ P.reg) {gh : Matrix (Fin m) (Fin m) ℝ}
    {y : Matrix (Fin m) (Fin k) ℝ} {gl : Matrix (Fin k) (Fin k) ℝ}
    (h : P.A g x * P.Φ x = P.Φ (g • x) * frameChange gh y gl) : P.D g x = gl := by
  rw [P.D_of_mem hx]
  exact qCoc_eq_of_frameChange (P.Φ_inj _) h

lemma D_one (x : Ω) : P.D 1 x = 1 := by
  by_cases hx : x ∈ P.reg
  · refine P.D_eq hx (gh := 1) (y := 0) ?_
    rw [P.A_one, one_smul, frameChange_one, Matrix.one_mul, Matrix.mul_one]
  · exact P.D_of_not_mem hx

omit [MeasurableSpace Ω] in
private lemma aSL_neg_smul (t : ℝ) (x : Ω) : SL2.aSL (-t) • SL2.aSL t • x = x := by
  rw [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]

omit [MeasurableSpace Ω] in
private lemma neg_one_smul_smul (x : Ω) : (-1 : SL(2, ℝ)) • (-1 : SL(2, ℝ)) • x = x := by
  rw [← mul_smul, neg_mul_neg, one_mul, one_smul]

lemma reg_a_iff (t : ℝ) (x : Ω) : SL2.aSL t • x ∈ P.reg ↔ x ∈ P.reg := by
  refine ⟨fun h => ?_, P.reg_a t x⟩
  have := P.reg_a (-t) _ h
  rwa [aSL_neg_smul] at this

lemma reg_neg_iff (x : Ω) : (-1 : SL(2, ℝ)) • x ∈ P.reg ↔ x ∈ P.reg := by
  refine ⟨fun h => ?_, P.reg_neg x⟩
  have := P.reg_neg _ h
  rwa [neg_one_smul_smul] at this

/-- The quotient cocycle is multiplicative on elements under which the frames `Φ` are
equivariant on `reg`, when `reg` is invariant under the second one. -/
lemma D_mul {g h : SL(2, ℝ)}
    (hg : ∀ x ∈ P.reg, ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      P.A g x * P.Φ x = P.Φ (g • x) * frameChange gh y gl)
    (hh : ∀ x ∈ P.reg, ∃ gh y gl, IsUnit (gh : Matrix (Fin m) (Fin m) ℝ).det ∧
      IsUnit (gl : Matrix (Fin k) (Fin k) ℝ).det ∧
      P.A h x * P.Φ x = P.Φ (h • x) * frameChange gh y gl)
    (hreg : ∀ x, h • x ∈ P.reg ↔ x ∈ P.reg) (x : Ω) :
    P.D (g * h) x = P.D g (h • x) * P.D h x := by
  by_cases hx : x ∈ P.reg
  · have hhx : h • x ∈ P.reg := (hreg x).2 hx
    obtain ⟨gh₁, y₁, gl₁, -, -, e₁⟩ := hh x hx
    obtain ⟨gh₂, y₂, gl₂, -, -, e₂⟩ := hg (h • x) hhx
    rw [P.D_eq hx e₁, P.D_eq hhx e₂]
    refine P.D_eq hx (gh := gh₂ * gh₁) (y := gh₂ * y₁ + y₂ * gl₁) ?_
    rw [P.A_mul, mul_smul, Matrix.mul_assoc, e₁, ← Matrix.mul_assoc, e₂, Matrix.mul_assoc,
      frameChange_mul]
  · have hhx : h • x ∉ P.reg := fun h' => hx ((hreg x).1 h')
    rw [P.D_of_not_mem hx, P.D_of_not_mem hx, P.D_of_not_mem hhx, Matrix.mul_one]

lemma D_a_det (t : ℝ) (x : Ω) : IsUnit (P.D (SL2.aSL t) x).det := by
  by_cases hx : x ∈ P.reg
  · obtain ⟨gh, y, gl, -, hgl, e⟩ := P.Φ_a t x hx
    rwa [P.D_eq hx e]
  · rw [P.D_of_not_mem hx, Matrix.det_one]
    exact isUnit_one

lemma D_neg_det (x : Ω) : IsUnit (P.D (-1) x).det := by
  by_cases hx : x ∈ P.reg
  · obtain ⟨gh, y, gl, -, hgl, e⟩ := P.Φ_neg x hx
    rwa [P.D_eq hx e]
  · rw [P.D_of_not_mem hx, Matrix.det_one]
    exact isUnit_one

lemma measurable_D_a : Measurable fun p : ℝ × Ω => P.D (SL2.aSL p.1) p.2 := by
  classical
  exact Measurable.ite (P.reg_meas.preimage measurable_snd)
    (measurable_qCoc P.A_meas_a (P.Φ_meas.comp measurable_snd) (P.Φ_meas.comp P.meas_a))
    measurable_const

lemma measurable_D_neg : Measurable (P.D (-1)) := by
  classical
  exact Measurable.ite P.reg_meas
    (measurable_qCoc P.A_meas_neg P.Φ_meas (P.Φ_meas.comp (P.pres (-1)).measurable))
    measurable_const

/-! ### Existence of `κ` -/

/-- **The family `κ` of Section 3.2 exists**: for `k > 0`, a `SimplicityData` extends to a
`SimplicitySetup` with the same measure, alternating form, cocycle and frames.  The family `κ`
is obtained from `exists_equivariant_kernel`, applied to the diagonal flow, the quotient
cocycle `D (a_t)` on `L/H`, the central involution `-1` and `D (-1)`. -/
theorem exists_setup (hk : 0 < k) :
    ∃ S : SimplicitySetup Ω N m k,
      S.μ = P.μ ∧ S.J = P.J ∧ S.A = P.A ∧ S.Φ = P.Φ ∧ S.Φ' = P.Φ' := by
  have hneg2 : ∀ x : Ω, (-1 : SL(2, ℝ)) • (-1 : SL(2, ℝ)) • x = x := fun x => by
    rw [← mul_smul, neg_mul_neg, one_mul, one_smul]
  obtain ⟨κ, hκM, hκa, hκneg, hκsymm⟩ := exists_equivariant_kernel P.μ hk
    (fun t x => SL2.aSL t • x) P.meas_a
    (fun x => by rw [SL2.aSL_zero, one_smul])
    (fun s t x => by rw [← SL2.aSL_mul, mul_smul])
    (fun t => P.pres (SL2.aSL t))
    (fun t x => P.D (SL2.aSL t) x) P.measurable_D_a P.D_a_det
    (fun s t x => by rw [← SL2.aSL_mul, P.D_mul (P.Φ_a s) (P.Φ_a t) (P.reg_a_iff t)])
    (fun x => (-1 : SL(2, ℝ)) • x) (P.pres (-1)).measurable hneg2 (P.pres (-1))
    (fun t x => by rw [← mul_smul, SL2.neg_one_mul_comm, mul_smul])
    (P.D (-1)) P.measurable_D_neg P.D_neg_det
    (fun x => by
      rw [← P.D_mul P.Φ_neg P.Φ_neg P.reg_neg_iff, neg_mul_neg, one_mul, P.D_one])
    (fun t x => by
      rw [← P.D_mul (P.Φ_a t) P.Φ_neg P.reg_neg_iff, ← P.D_mul P.Φ_neg (P.Φ_a t) (P.reg_a_iff t),
        SL2.neg_one_mul_comm])
  have hκa' : ∀ t : ℝ, ∀ᵐ x ∂P.μ,
      (κ x).map (sphAct (qCoc (P.A (SL2.aSL t) x) (P.Φ x) (P.Φ (SL2.aSL t • x)))) =
        κ (SL2.aSL t • x) := fun t => by
    filter_upwards [hκa t, P.reg_ae] with x hx hr
    rwa [P.D_of_mem hr] at hx
  have hκneg' : ∀ᵐ x ∂P.μ,
      (κ x).map (sphAct (qCoc (P.A (-1) x) (P.Φ x) (P.Φ ((-1 : SL(2, ℝ)) • x)))) =
        κ ((-1 : SL(2, ℝ)) • x) := by
    filter_upwards [hκneg, P.reg_ae] with x hx hr
    rwa [P.D_of_mem hr] at hx
  exact ⟨P.toSetup κ hκM hκa' hκneg' hκsymm, rfl, rfl, rfl, rfl, rfl⟩

include P in
/-- **Sections 3.2–3.4 (abstract form of Theorem 1.11), with the family `κ` proved to exist**:
in the setting `SimplicityData`, the quotient `L/H` has dimension at most one. -/
theorem multiplicity_one : k ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · omega
  · obtain ⟨S, -⟩ := P.exists_setup hk
    exact S.multiplicity_one

end SimplicityData

end RationalBilliards
