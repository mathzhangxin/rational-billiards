/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec01_Theorems.SimplicityStatement
import RationalBilliards.Sec03_Simplicity.MultiplicityOne
import RationalBilliards.Sec03_Simplicity.Data

/-!
# Theorem 1.11 from its inputs

`KZ.Spectrum`: the Lyapunov spectrum of the Kontsevich–Zorich cocycle on `𝒱_a`, with
multiplicities. `kz_simple`: Theorem 1.11 from the data `KZ.Inputs`, by the argument of Section 3
(`Sec03_Simplicity/MultiplicityOne.lean`); the equivariant family of measures of Section 3.2 is
constructed. The
multiplicative ergodic theorem, which gives the spectrum, is proved (`Sat19Met.met`); Theorem 1.11
without data is in `Main.lean`. Paper: tex 499–505, 1039–1043, 1146–1191, 1034–1036, 1045–1047.
-/

open MeasureTheory Filter Topology Set
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards

open Dynamics Moduli

namespace KZ

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **The Lyapunov spectrum of the Kontsevich–Zorich cocycle on `𝒱_a`, with multiplicities**
(the multiplicative ergodic theorem, in the chart formulation of
`Sec01_Theorems/SimplicityStatement.lean`).

Class (X)+(G). A value of this structure is more than the cited theorem [Ru79]: it also says that
`μ`-almost every point has one tangent space `V x e` in every chart (`KZ.IsTangentSpace`; (G), the
single branch of tex 1006–1012 in period coordinates, tex 766–769), that the exponents may be read
in flat chart norms at recurrent times (`KZ.HasForwardExponent`; (G), tex 812 with Poincaré
recurrence), and that exponents and multiplicities are constant (ergodicity).

`χ` lists the distinct exponents in decreasing order, `k i` is the multiplicity of `χ i`.  At
almost every `x`, in every period chart `e` at `x`, the affine manifold has the single tangent
space `V x e`, and `E x e` is the forward Oseledets filtration of `V x e`, starting from
`V ∩ W` (`W` the kernel of `H¹(S, Σ; ℝ) → H¹(S; ℝ)`): the step `E j ⊂ E (j+1)` has dimension
`k (rev j)` and consists, apart from `E j`, of vectors of forward exponent `χ (rev j)` — the
`(j+1)`-st smallest. -/
structure Spectrum (A : X → ℝ) [hS : IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A))
    where
  /-- the number of distinct exponents -/
  p : ℕ
  /-- the distinct exponents, in decreasing order -/
  χ : Fin p → ℝ
  /-- the multiplicities -/
  k : Fin p → ℕ
  /-- the tangent space of the affine manifold in a chart -/
  V : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
    Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)
  /-- the forward Oseledets filtration in a chart -/
  E : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
    Fin (p + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)
  χ_anti : StrictAnti χ
  k_pos : ∀ i, 1 ≤ k i
  filtration : ∀ᵐ (x : unitAreaLocus A) ∂μ,
    ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (x : X) ∈ e.source →
      KZ.IsTangentSpace A μ.support e (x : X) (V x e) ∧
      E x e 0 = V x e ⊓ KZ.relDirections A e (x : X) ∧ E x e (Fin.last p) = V x e ∧
      Monotone (E x e) ∧
      (∀ j : Fin p, Module.finrank ℝ (E x e j.succ) =
        Module.finrank ℝ (E x e j.castSucc) + k (Fin.rev j)) ∧
      ∀ (j : Fin p) (v : Fin (abelianPeriodDim g m) → ℝ),
        v ∈ E x e j.succ → v ∉ E x e j.castSucc →
          KZ.HasForwardExponent A e (x : X) v (χ (Fin.rev j))

/-- **The inputs of Theorem 1.11** (`kz_simple`).  Not all of them are facts from the literature or
from Hodge theory: `top` and `block` are steps of the paper's own proof, hypotheses of this
structure.  For the marked cover they are proved (`Sat7.kzInputsR`,
`Sec03_Simplicity/SimplicityWithCover.lean`), and the
top theorems ask only `spec`.  With these inputs `kz_simple` proves only the passage of Sections
3.3–3.4 (multiplicity one from the data of Section 3.2). -/
structure Inputs (A : X → ℝ) [hS : IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A)) where
  /-- The multiplicative ergodic theorem for the Kontsevich–Zorich cocycle, in chart form
  (hypothesis here; the theorem itself is proved, `Sat19Met.met`, and `Sat15.nonempty_spectrum`
  derives this form from it for the marked cover). -/
  spec : Spectrum (g := g) (m := m) (κ := κ) A μ
  /-- Hypothesis here: the largest exponent is `1`, with multiplicity one.  This is the clause
  `1 > λ₁` of Theorem 1.11 (tex 499–505).  The paper proves it in fact (b) of Section 3 (tex
  1039–1043): "The exponents on `B` lie strictly between `-1` and `1`", from equality in the
  one-step Hodge energy distortion ((G)) and symplecticity.  Proved for the marked cover:
  `Sat7.top_of_strictHodge`. -/
  top : ∃ h : 0 < spec.p, spec.χ ⟨0, h⟩ = 1 ∧ spec.k ⟨0, h⟩ = 1
  /-- The spectrum is symmetric (symplecticity of the cocycle on `𝒱_a`); derived from the
  multiplicative ergodic theorem and Hodge frames in `Lyapunov/SpectrumFromErgodicTheorem.lean`
  (`KZ.symm_of_met`). -/
  symm : ∀ i, spec.χ (Fin.rev i) = -spec.χ i ∧ spec.k (Fin.rev i) = spec.k i
  /-- [Fi17, Corollary 1.7] (fact (b), first sentence, tex 1038–1039): there is no zero exponent on
  `𝒱_a`.  An axiom in `Axioms/ExternalCited.lean` (`Fi17.no_zero_exponents`). -/
  nonzero : ∀ i, spec.χ i ≠ 0
  /-- Hypothesis here (constructed for the marked cover in `Sat7.exists_simplicityData`): the
  setup of Section 3.2 (tex 1146–1191) for every exponent on the balanced space `B`, with its
  actual multiplicity `k i`: isotropic flags `F`, `F'`, their equivariance under the triangular
  groups, bounded quotient cocycles along unipotents ((G), fact (c), tex 1045–1047), one exponent
  on each quotient, and the hull ([EFW18, Theorem 1.2 (1)], fact (a), tex 1034–1036); without the
  family of measures `κ`, which is proved to exist.  The paper makes this construction under the
  assumption `k > 1`; the fields of `SimplicityData` do not mention that assumption.  `kz_simple`
  uses only the existence of the data: by `SimplicityData.multiplicity_one` any `SimplicityData` of
  multiplicity `k i` gives `k i ≤ 1`, so this field is the whole of the simplicity of `χ i` up to
  Sections 3.3–3.4. -/
  block : ∀ i, 0 < spec.χ i → spec.χ i < 1 →
    ∃ N m' : ℕ, Nonempty (SimplicityData (unitAreaLocus A) N m' (spec.k i))

/-- A spectrum with all multiplicities one, largest exponent `1`, symmetric and without zero
exponent, is the simple spectrum of `KZ.SimpleSpectrum`: the number of exponents is even and
positive, and the filtration is a full flag. -/
private lemma simpleSpectrum_of_filtration {μ : Measure (unitAreaLocus A)} {p : ℕ}
    {χ : Fin p → ℝ}
    {V : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)}
    {E : unitAreaLocus A → OpenPartialHomeomorph X (PeriodSpace (abelianPeriodDim g m)) →
      Fin (p + 1) → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ)}
    (hχ : StrictAnti χ) (htop : ∃ h : 0 < p, χ ⟨0, h⟩ = 1)
    (hsymm : ∀ i, χ (Fin.rev i) = -χ i) (hnz : ∀ i, χ i ≠ 0)
    (hfil : ∀ᵐ (x : unitAreaLocus A) ∂μ,
      ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, (x : X) ∈ e.source →
        KZ.IsTangentSpace A μ.support e (x : X) (V x e) ∧
        E x e 0 = V x e ⊓ KZ.relDirections A e (x : X) ∧ E x e (Fin.last p) = V x e ∧
        Monotone (E x e) ∧
        (∀ j : Fin p, Module.finrank ℝ (E x e j.succ) =
          Module.finrank ℝ (E x e j.castSucc) + 1) ∧
        ∀ (j : Fin p) (v : Fin (abelianPeriodDim g m) → ℝ),
          v ∈ E x e j.succ → v ∉ E x e j.castSucc →
            KZ.HasForwardExponent A e (x : X) v (χ (Fin.rev j))) :
    KZ.SimpleSpectrum (g := g) (m := m) (κ := κ) A μ := by
  obtain ⟨hp0, htop1⟩ := htop
  -- no exponent is its own mirror image, so the number of exponents is even
  have hrev : ∀ i : Fin p, Fin.rev i ≠ i := by
    intro i hi
    have h := hsymm i
    rw [hi] at h
    exact hnz i (by linarith)
  obtain ⟨n, rfl⟩ : ∃ n, p = 2 * n + 2 := by
    obtain ⟨q, hq | hq⟩ := Nat.even_or_odd' p
    · exact ⟨q - 1, by omega⟩
    · exfalso
      exact hrev ⟨q, by omega⟩ (Fin.ext (by simp only [Fin.val_rev]; omega))
  refine ⟨n, χ, hχ, htop1, hsymm, ?_⟩
  filter_upwards [hfil] with x hx e he hxe
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx e he hxe
  refine ⟨V x e, E x e, h1, h2, h3, h4, ?_, h6⟩
  intro j
  induction j using Fin.induction with
  | zero => simp
  | succ j ih => rw [h5 j, ih, Fin.val_succ, Fin.val_castSucc, add_assoc]

end KZ

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **Theorem 1.11 (Simplicity)**, reduced to `KZ.Inputs`: the Lyapunov spectrum of the
Kontsevich–Zorich cocycle on `𝒱_a` is simple.  This is a reduction, not a proof of the paper's
theorem: the clause `1 > λ₁` is the input `top`, and the setup of Section 3.2 is the input `block`
(see `KZ.Inputs`).  What is proved here without axioms is Sections 3.3–3.4 (through
`SimplicityData.multiplicity_one`) and the bookkeeping from multiplicities to the chain of strict
inequalities. -/
theorem kz_simple (μ : Measure (unitAreaLocus A))
    (I : KZ.Inputs (g := g) (m := m) (κ := κ) A μ) :
    KZ.SimpleSpectrum (g := g) (m := m) (κ := κ) A μ := by
  obtain ⟨hp0, htop1, htopk⟩ := I.top
  -- an exponent in `(0, 1)` has multiplicity one by Sections 3.2–3.4; the only exponent `≥ 1`
  -- is the top one
  have key : ∀ i, 0 < I.spec.χ i → I.spec.k i = 1 := by
    intro i hi
    rcases lt_or_ge (I.spec.χ i) 1 with h1 | h1
    · obtain ⟨N, m', ⟨P⟩⟩ := I.block i hi h1
      exact le_antisymm P.multiplicity_one (I.spec.k_pos i)
    · have h2 : I.spec.χ i ≤ I.spec.χ ⟨0, hp0⟩ :=
        I.spec.χ_anti.antitone (Fin.mk_le_of_le_val (Nat.zero_le _))
      have h3 : i = ⟨0, hp0⟩ := I.spec.χ_anti.injective (le_antisymm h2 (htop1 ▸ h1))
      rw [h3]
      exact htopk
  -- all multiplicities are one, by the symmetry of the spectrum
  have hk : ∀ i, I.spec.k i = 1 := by
    intro i
    rcases lt_trichotomy (I.spec.χ i) 0 with h | h | h
    · have h' := key (Fin.rev i) (by rw [(I.symm i).1]; linarith)
      rwa [(I.symm i).2] at h'
    · exact absurd h (I.nonzero i)
    · exact key i h
  refine KZ.simpleSpectrum_of_filtration (V := I.spec.V) (E := I.spec.E) I.spec.χ_anti
    ⟨hp0, htop1⟩ (fun i => (I.symm i).1) I.nonzero ?_
  filter_upwards [I.spec.filtration] with x hx e he hxe
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx e he hxe
  exact ⟨h1, h2, h3, h4, fun j => by rw [h5 j, hk], h6⟩

end RationalBilliards
