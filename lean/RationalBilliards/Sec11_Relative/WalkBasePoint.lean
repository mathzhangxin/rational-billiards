/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec11_Relative.PencilParameters
import RationalBilliards.Sec07_Leaves.L717_ProjectAndReturn

/-!
# The base point of the walk of Lemma 11.5

For the family of centres of Section 11.4: the intermediate time of the walk stays within the
backward depth (`Exc115InPenB.hNMb'`), and the law of the base point of the walk read at the start
is the law of a translate of `ν` (`Exc115InPenB.base_law`), so that the growth estimates of Lemma
11.4 apply.
-/

open Matrix MeasureTheory Set Filter
open scoped MatrixGroups

namespace RationalBilliards

/-! ## §1 Lemma 11.5 at a visit with the walk space in the good locus and the base law pinned -/

section RBPenIn

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  MixedCase RelForecastTests RelFlat RelFlat.RelBundle RelCocyclePin CocyclePinS RelPins
  Pencils115
open scoped ENNReal

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **The inputs of Lemma 11.5 at one visit, with the walk space in the good locus and the base
law of the walk derived.** All fields of `Exc115InPenA` (same classification and quotes there): *
`hZg` (D): every state of the walk lies over the good (single-branch) locus. This is the choice of
the walk space `Z` inside `pz⁻¹(good)`: it is compatible with `hνpin` because `ρ` is a.e. good and
`good` is `SL(2,ℝ)`-invariant, and with `hpzact` for the same reason. The conjunct
`G.pr w.1 ∈ G.good` of `hread` is dropped: it follows from `hZg` and the invariance (`toA`);
* `Mb, hNMb, hbase` are **dropped**: the intermediate base point read by `hread` is
  `(a_m u_b)·pz z`, the law of `pz` is `ρ_{Jv} = (a_{-Jv})_* ρ` (`hνpin`) and `ρ` is `U`-invariant
  (`BL.hU`), so the law of the walk's base point is `ρ_{Jv-m}`: `Mb := Jv - m` and `hbase` is
  **proved** (`base_law`), `N ≤ Jv - m` from `hJv` and `hN` (`hNMb'`). `toA` rebuilds
  `Exc115InPenA`. -/

structure Exc115InPenB {G : Cover (g := g) (κ := κ) μ} (RW : RelWalk G) (BL : BaseLaw RW)
    (Λ Dl η' : ℝ) (L m d : ℕ) {nP : ℕ}
    (PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ) (hr : 1 ≤ G.V.r)
    (hnP : nP = (G.V.N - 2) / 2) (hPSm : Measurable PS)
    (hPSi : ∀ x, Function.Injective (PS x).mulVec) : Type 1 where
  ε : ℝ
  c₁ : ℝ
  C : ℝ
  c₄ : ℝ
  C₅ : ℝ
  hc₁ : 0 < c₁
  hC : 0 < C
  hc₄ : 0 < c₄
  hC₅ : 0 ≤ C₅
  hε : 0 < ε
  hε1 : ε * (L + 3) < (Dl - 1) / 2
  hε2 : ε * L < (2 - Dl) / 2
  hm : m0_115 (Λ := Λ) hc₁ hC hc₄ hC₅ hε hε1 hε2 ≤ m
  Z : Type
  [mZ : MeasurableSpace Z]
  ν : Measure Z
  [hν : IsProbabilityMeasure ν]
  T : Z → ℝ → Matrix (Fin d) (Fin d) ℝ
  T₁ : Z → ℝ → Matrix (Fin d) (Fin d) ℝ
  T₂ : Z → ℝ → ℝ → Matrix (Fin d) (Fin d) ℝ
  act : SL(2, ℝ) → Z → Z
  hact : ∀ g h z, act (g * h) z = act g (act h z)
  Tr : SL(2, ℝ) → Z → Matrix (Fin d) (Fin d) ℝ
  hTr : ∀ g h z, Tr (g * h) z = Tr g (act h z) * Tr h z
  hT : ∀ z s, T z s = Tr (SL2.aSL ((L : ℝ) * m) * SL2.uSL s) z
  qS : ℕ
  Sc : Z → Matrix (Fin d) (Fin qS) ℝ
  Cθ : ℝ
  thrA : ℝ
  thrU : ℝ
  hthrA : 0 ≤ thrA
  hthrU : 0 ≤ thrU
  pz : Z → unitAreaLocus A
  hpz : Measurable pz
  hpzact : ∀ g z, pz (act g z) = g • pz z
  /-- (D) **the walk space of the visit is chosen inside the good locus**: `pz z` is a single-branch
point for **every** state `z` (possible since `ρ` is a.e. good and `good` is `SL(2,ℝ)`-invariant;
the family of pencils is consistent); this replaces the conjunct `G.pr w.1 ∈ G.good` of `hread`,
now derived (`toA`) -/
  hZg : ∀ z, pz z ∈ G.good
  Jv : ℕ
  hJv : L * m ≤ Jv
  hνpin : ν.map pz = BL.ρ.map fun x => SL2.aSL (-(Jv : ℝ)) • x
  eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)
  hTrpin : ∀ g z, Tr g z = blk eV (G.relCocycle.M g (pz z))
  hTm : Measurable fun q : Z × ℝ => T q.1 q.2
  hT₁ : ∀ z b, T₁ z b = blk eV (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) (pz z))
  e₁ : ℝ
  e₄ : ℝ
  he₁ : 0 ≤ e₁
  he₄ : 0 ≤ e₄
  H1 : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    (∀ z, Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z)) →
    (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
    ¬ (c₁ * Real.exp (2 * ((Λ - 2 * ε) * m)) ≤
        gramDet (T₁ p.2.1 p.2.2 * augM eV (σ p.2.1).1) ∧
      ∀ x, eucl x ≤ C * Real.exp ((1 + ε) * m) * eucl (T₁ p.2.1 p.2.2 *ᵥ x))} ≤
      ENNReal.ofReal e₁
  N : ℕ
  hN : (N : ℝ) = (L - 1) * m
  hT₂ : ∀ z b t, T₂ z b t = blk eV (G.relCocycle.M (SL2.aSL N * SL2.uSL t)
    ((SL2.aSL (m : ℝ) * SL2.uSL b) • pz z))
  εg : ℝ
  hεg : 0 < εg
  ε' : ℝ
  Φ : (Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) → Z × ℝ → RW.Z
  hΦ : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    Measurable (Φ σ)
  hread : ∀ (σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) (z : Z) (b : ℝ),
    Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z) →
    ∃ w : G.Mt × GrV G ((G.V.N - 2) / 2 + G.V.r),
      RelBundle.mk RW.FI _ w = (Φ σ (z, b)).1 ∧ planeInBR G w ∧
      G.pr w.1 = (SL2.aSL (m : ℝ) * SL2.uSL b) • pz z ∧
      colSpan (G.relCocycle.M (SL2.aSL (m : ℝ) * SL2.uSL b) (pz z) *
        snocCol (σ z).1 ((σ z).2.1 + b • (σ z).2.2)) = readR G w
  ℓ : (Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) → ℝ × (Z × ℝ) → ℝ
  hℓ : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    Measurable (ℓ σ)
  C₀ : ℝ
  q : ℝ
  pm : ℝ
  hq : 0 < q
  hpm : 0 < pm
  Mm : ℝ≥0∞
  hmom : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    (∀ z, Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z)) →
    ∫⁻ ω, ENNReal.ofReal (Real.exp (pm * ℓ σ ω)) ∂(unifShear.prod (ν.prod unifStep)) ≤ Mm
  hCz : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r),
    (∀ z, Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z)) → ∀ ω : ℝ × (Z × ℝ),
    Real.log (RW.SI.Cz (proj RW.FI _ ((SL2.aSL N * SL2.uSL ω.1) • (Φ σ ω.2).1))) ≤
      Real.log C₀ + q * ℓ σ ω
  ee : ℝ
  hee : Mm / ENNReal.ofReal (Real.exp (pm * (ε' * N - Real.log C₀) / q)) ≤ ENNReal.ofReal ee
  hee0 : 0 ≤ ee
  hslack : Real.log c₄ + 2 * ((L - 1) * m * (Λ - ε)) ≤ 2 * ((L - 1) * m * (Λ - εg - ε'))
  H4 : ∀ σ : Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r), Measurable σ →
    (∀ z, Adm (hatFrame G.relCocycle (pz z) (PS (pz z))) (σ z)) →
    (unifShear.prod (ν.prod unifStep)) {p : ℝ × (Z × ℝ) |
    ¬ (Real.sqrt (gramDet (T₂ p.2.1 p.2.2 p.1 * T₁ p.2.1 p.2.2 *
        snocCol (augM eV (σ p.2.1).1) (embV eV (σ p.2.1).2.2)))
      ≤ C₅ * Real.exp ((Λ + ε) * (L * m)))} ≤ ENNReal.ofReal e₄
  hη' : 0 < η'

attribute [instance] Exc115InPenB.mZ Exc115InPenB.hν

end RBPenIn

section RBPenConv

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  MixedCase RelForecastTests RelFlat RelFlat.RelBundle RelCocyclePin CocyclePinS RelPins
  Pencils115
open scoped ENNReal

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl η' : ℝ}
  {L m d nP : ℕ} {PS : unitAreaLocus A → Matrix (Fin (G.V.N - 2)) (Fin nP) ℝ}
  {hr : 1 ≤ G.V.r} {hnP : nP = (G.V.N - 2) / 2} {hPSm : Measurable PS}
  {hPSi : ∀ x, Function.Injective (PS x).mulVec}

/-- `a_s a_t = a_{s+t}` -/
theorem rb_aSL_mul_aSL (s t : ℝ) : SL2.aSL s * SL2.aSL t = SL2.aSL (s + t) := by
  apply Subtype.ext
  change SL2.a s * SL2.a t = SL2.a (s + t)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [SL2.a, Matrix.mul_apply, Fin.sum_univ_two, Real.exp_add, mul_comm]

/-- `u_s a_t = a_t u_{e^{-2t} s}` -/
theorem rb_uSL_mul_aSL (s t : ℝ) :
    SL2.uSL s * SL2.aSL t = SL2.aSL t * SL2.uSL (Real.exp (-2 * t) * s) := by
  apply Subtype.ext
  change SL2.u s * SL2.a t = SL2.a t * SL2.u (Real.exp (-2 * t) * s)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [SL2.u, SL2.a, Matrix.mul_apply, Fin.sum_univ_two]
  rw [← mul_assoc, ← Real.exp_add]
  ring_nf

namespace Exc115InPenB

variable (E : Exc115InPenB RW BL Λ Dl η' L m d PS hr hnP hPSm hPSi)
include E

/-- `m ≤ Jv` (from `L m ≤ Jv` and `N = (L - 1) m ≥ 0`) -/
theorem m_le_Jv : m ≤ E.Jv := by
  have hJ := E.hJv
  have hN := E.hN
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    have h0 : (E.N : ℝ) = -(m : ℝ) := by rw [hN]; push_cast; ring
    have : (m : ℝ) ≤ 0 := by have := Nat.cast_nonneg (α := ℝ) E.N; linarith
    have hm0 : m = 0 := by exact_mod_cast le_antisymm this (Nat.cast_nonneg m)
    omega
  · calc m = 1 * m := (one_mul m).symm
      _ ≤ L * m := Nat.mul_le_mul_right m hL
      _ ≤ E.Jv := hJ

/-- **`N ≤ Jv - m`**: the intermediate time of the walk is within the backward depth of its base
law -/
theorem hNMb' : E.N ≤ E.Jv - m := by
  have hJ := E.hJv
  have hN := E.hN
  have hmJ := E.m_le_Jv
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL
    have h0 : (E.N : ℝ) ≤ 0 := by
      rw [hN]; push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have : E.N = 0 := by exact_mod_cast le_antisymm h0 (Nat.cast_nonneg _)
    omega
  · have hN' : E.N = (L - 1) * m := by
      have : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have h2 : (E.N : ℝ) = ((L - 1 : ℕ) : ℝ) * m := by rw [hN, this]
      exact_mod_cast h2
    have : (L - 1) * m + m = L * m := by
      obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
      simp [add_mul]
    omega

/-- **the base point of the walk** read by `hread`: `projW (Φ σ (z, b)) = (a_m u_b)·pz z` -/
theorem projW_Φ (σ : E.Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r))
    (hadm : ∀ z, Adm (hatFrame G.relCocycle (E.pz z) (PS (E.pz z))) (σ z)) (q : E.Z × ℝ) :
    projW RW.FI _ (E.Φ σ q) = (SL2.aSL (m : ℝ) * SL2.uSL q.2) • E.pz q.1 := by
  obtain ⟨w, hw, -, hpr, -⟩ := E.hread σ q.1 q.2 (hadm q.1)
  rw [← hpr]
  change proj RW.FI _ (E.Φ σ q).1 = _
  rw [← hw, proj_mk]

/-- **`hbase` derived**: the law of the base point of the walk is `ρ_{Jv - m} = (a_{-(Jv-m)})_* ρ`.
Proof: the base point is `(a_m u_b)·pz z` (`projW_Φ`); `pz_* ν = (a_{-Jv})_* ρ` (`hνpin`);
`u_b a_{-Jv} = a_{-Jv} u_{e^{2Jv} b}` and `ρ` is `U`-invariant (`BL.hU`); finally `unifStep` is a
probability measure. -/
theorem base_law (σ : E.Z → Trip (G.V.N - 2 + G.V.r) (qP (G.V.N - 2) G.V.r)) (hσ : Measurable σ)
    (hadm : ∀ z, Adm (hatFrame G.relCocycle (E.pz z) (PS (E.pz z))) (σ z)) :
    ((E.ν.prod unifStep).map (E.Φ σ)).map (projW RW.FI _) =
      BL.ρ.map fun x => SL2.aSL (-((E.Jv - m : ℕ) : ℝ)) • x := by
  classical
  have hπ : Measurable (projW RW.FI ((G.V.N - 2) / 2 + G.V.r)) :=
    (continuous_projW RW.FI _).measurable
  have hΦ := E.hΦ σ hσ
  rw [Measure.map_map hπ hΦ]
  have hcomp : projW RW.FI ((G.V.N - 2) / 2 + G.V.r) ∘ E.Φ σ =
      fun q : E.Z × ℝ => (SL2.aSL (m : ℝ) * SL2.uSL q.2) • E.pz q.1 :=
    funext fun q => E.projW_Φ σ hadm q
  have hFm : Measurable fun q : E.Z × ℝ => (SL2.aSL (m : ℝ) * SL2.uSL q.2) • E.pz q.1 :=
    hcomp ▸ hπ.comp hΦ
  rw [hcomp]
  have hgm : ∀ g : SL(2, ℝ), Measurable fun x : unitAreaLocus A => g • x :=
    fun g => (continuous_const_smul g).measurable
  have hmJ : (m : ℝ) + -(E.Jv : ℝ) = -((E.Jv - m : ℕ) : ℝ) := by
    rw [Nat.cast_sub E.m_le_Jv]; ring
  ext B hB
  rw [Measure.map_apply hFm hB, Measure.prod_apply_symm (hFm hB)]
  have key : ∀ b : ℝ, E.ν ((fun z => (z, b)) ⁻¹'
      ((fun q : E.Z × ℝ => (SL2.aSL (m : ℝ) * SL2.uSL q.2) • E.pz q.1) ⁻¹' B)) =
      (BL.ρ.map fun x => SL2.aSL (-((E.Jv - m : ℕ) : ℝ)) • x) B := by
    intro b
    have e1 : (fun z => (z, b)) ⁻¹'
        ((fun q : E.Z × ℝ => (SL2.aSL (m : ℝ) * SL2.uSL q.2) • E.pz q.1) ⁻¹' B) =
        E.pz ⁻¹' ((fun x => (SL2.aSL (m : ℝ) * SL2.uSL b) • x) ⁻¹' B) := rfl
    rw [e1, ← Measure.map_apply E.hpz (hgm _ hB), E.hνpin,
      Measure.map_apply (hgm _) (hgm _ hB), Measure.map_apply (hgm _) hB]
    have hc : ∀ x : unitAreaLocus A,
        (SL2.aSL (m : ℝ) * SL2.uSL b) • (SL2.aSL (-(E.Jv : ℝ)) • x) =
          SL2.aSL (-((E.Jv - m : ℕ) : ℝ)) •
            (SL2.uSL (Real.exp (-2 * -(E.Jv : ℝ)) * b) • x) := by
      intro x
      rw [smul_smul, smul_smul, mul_assoc, rb_uSL_mul_aSL, ← mul_assoc, rb_aSL_mul_aSL, hmJ]
    have e2 : (fun x : unitAreaLocus A => SL2.aSL (-(E.Jv : ℝ)) • x) ⁻¹'
        ((fun x => (SL2.aSL (m : ℝ) * SL2.uSL b) • x) ⁻¹' B) =
        (fun x : unitAreaLocus A => SL2.uSL (Real.exp (-2 * -(E.Jv : ℝ)) * b) • x) ⁻¹'
          ((fun x => SL2.aSL (-((E.Jv - m : ℕ) : ℝ)) • x) ⁻¹' B) := by
      ext x
      simp only [mem_preimage, hc]
    rw [e2, ← Measure.map_apply (hgm _) (hgm _ hB), BL.hU]
  simp_rw [key]
  rw [lintegral_const, measure_univ, mul_one]

/-- **`Exc115InPenA` from `Exc115InPenB`**: `Mb := Jv - m`, `hNMb` (`hNMb'`) and `hbase`
(`base_law`) proved; the conjunct `G.pr w.1 ∈ G.good` of `hread` from `hZg` and the
`SL(2,ℝ)`-invariance of the good locus. -/
noncomputable def toA : Exc115InPenA RW BL Λ Dl η' L m d PS hr hnP hPSm hPSi :=
  { E with
    Mb := E.Jv - m
    hNMb := E.hNMb'
    hbase := fun σ hσ hadm => E.base_law σ hσ hadm
    hread := fun σ z b hadm => by
      obtain ⟨w, h1, h2, h3, h4⟩ := E.hread σ z b hadm
      refine ⟨w, h1, h2, ?_, h3, h4⟩
      rw [h3]
      exact (G.smul_mem_good_iff _ _).2 (E.hZg z) }

end Exc115InPenB

end RBPenConv

end RationalBilliards
