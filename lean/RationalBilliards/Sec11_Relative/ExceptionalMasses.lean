/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.SecondRowOnStratum
import RationalBilliards.Sec11_Relative.ExceptionalCentres

/-!
# The masses of the exceptional centres of Lemma 11.6

"let `R = Lm ≤ j` … Outside mass `Ce^{-cm}` under `ρ_j`" (tex 4690–4691): the centres of a visit
have the law `(a_{-j})_* ρ`; the mass of the centres with a large start shear is bounded by the
tail in Lemma 5.2 (`measure_badU`), and Lemma 5.5 forward on `π⁻¹B` holds for all these laws
(`relTailsUp_stratum`).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported

namespace RationalBilliards
namespace CocyclePinS

open RelCocyclePin

/-! ## 1. Linear algebra: the block transport `M ⊕ 1₂` in adapted coordinates -/

section Lin

/-- the Gram determinant is invariant under a reordering of the coordinates -/
lemma gramDet_submatrix_equiv {a b l : ℕ} (e : Fin a ≃ Fin b) (Q : Matrix (Fin b) (Fin l) ℝ) :
    gramDet (Q.submatrix e id) = gramDet Q := by
  unfold gramDet
  rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id]

private lemma extNormSq_reindex_le {a b l : ℕ} (e : Fin a ≃ Fin b) (A : Matrix (Fin a) (Fin a) ℝ) :
    extNormSq l (Matrix.reindex e e A) ≤ extNormSq l A := by
  refine extNormSq_le_of_forall (extNormSq_nonneg _) fun P => ?_
  have h := gramDet_mul_le_extNormSq A (P.submatrix e id)
  rw [gramDet_submatrix_equiv] at h
  have e1 : Matrix.reindex e e A * P = (A * P.submatrix e id).submatrix e.symm id := by
    rw [Matrix.reindex_apply]
    conv_lhs => rw [show P = (P.submatrix e id).submatrix e.symm id by
      ext i j; simp]
    rw [Matrix.submatrix_mul_equiv]
  rw [e1, gramDet_submatrix_equiv]
  exact h

/-- **the exterior norms are invariant under a reordering of the coordinates** -/
lemma extNormSq_reindex {a b l : ℕ} (e : Fin a ≃ Fin b) (A : Matrix (Fin a) (Fin a) ℝ) :
    extNormSq l (Matrix.reindex e e A) = extNormSq l A := by
  refine le_antisymm (extNormSq_reindex_le e A) ?_
  have h := extNormSq_reindex_le (l := l) e.symm (Matrix.reindex e e A)
  rwa [← Matrix.reindex_symm, Equiv.symm_apply_apply] at h

/-- **the transport on `V` in adapted coordinates**: `M ⊕ 1₂`, the matrix `M` on `𝓑 = π⁻¹B`
(first `k` coordinates) and the identity on the two coordinates of the tautological plane,
read through the coordinate map `e` -/
def blk {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) (M : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.reindex e.symm e.symm (extMat M (0 : Matrix (Fin 2) (Fin k) ℝ))

lemma blk_mul {d k : ℕ} (e : Fin d ≃ Fin (k + 2)) (M M' : Matrix (Fin k) (Fin k) ℝ) :
    blk e (M * M') = blk e M * blk e M' := by
  unfold blk
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, extMat_mul, Matrix.zero_mul, zero_add]

lemma extNormSq_blk {d k l : ℕ} (e : Fin d ≃ Fin (k + 2)) (M : Matrix (Fin k) (Fin k) ℝ) :
    extNormSq l (blk e M) = extNormSq l (extMat M (0 : Matrix (Fin 2) (Fin k) ℝ)) :=
  extNormSq_reindex e.symm _

/-- **degree bound for `M ⊕ 1₂`**: if the exterior norms of `M` in the degrees `b ∈ [l - 2, l]`
are at most `B`, the exterior norm of degree `l` of `M ⊕ 1₂` is at most `C(k+2, l)² B`
(`L57R.sqrt_extNormSq_block_le` with `t = 0`) -/
lemma sqrt_extNormSq_blk_le {d k l : ℕ} (e : Fin d ≃ Fin (k + 2)) (M : Matrix (Fin k) (Fin k) ℝ)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ b ≤ k, b ≤ l → l - b ≤ 2 → Real.sqrt (extNormSq b M) ≤ B) :
    Real.sqrt (extNormSq l (blk e M)) ≤ ((k + 2).choose l : ℝ) ^ 2 * B := by
  have hw : Matrix.diagonal (Thm18.L57R.rowW k 0) = 1 := by
    ext i j
    rw [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [Thm18.L57R.rowW_eq]
      simp
    · rfl
  have h := Thm18.L57R.sqrt_extNormSq_block_le (l := l) M le_rfl hB0 fun b hb hbl hb2 => by
    simpa using hB b hb hbl hb2
  rwa [hw, Matrix.mul_one, ← extNormSq_blk e] at h

/-- **entry bound for `M ⊕ 1₂`**: if all entries of `M` are at most `T ≥ 1`, every exterior
norm of `M ⊕ 1₂` is at most `2^{k+2} (k+2)! T^{k+2}` (`extNormSq_le_uniform`) -/
lemma sqrt_extNormSq_blk_le_entry {d k l : ℕ} (e : Fin d ≃ Fin (k + 2))
    (M : Matrix (Fin k) (Fin k) ℝ) {T : ℝ} (hT : 1 ≤ T) (hM : ∀ p q, |M p q| ≤ T) :
    Real.sqrt (extNormSq l (blk e M)) ≤ 2 ^ (k + 2) * (((k + 2).factorial : ℝ) * T ^ (k + 2)) := by
  have hent : ∀ p q, |extMat M (0 : Matrix (Fin 2) (Fin k) ℝ) p q| ≤ T := by
    intro p q
    induction p using Fin.addCases with
    | left p =>
      induction q using Fin.addCases with
      | left q => rw [extMat_castAdd_castAdd]; exact hM p q
      | right q => rw [extMat_castAdd_natAdd, abs_zero]; linarith
    | right p =>
      induction q using Fin.addCases with
      | left q => rw [extMat_natAdd_castAdd, Matrix.zero_apply, abs_zero]; linarith
      | right q =>
        rw [extMat_natAdd_natAdd, Matrix.one_apply]
        split_ifs <;> simp <;> linarith
  rw [extNormSq_blk]
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ (k + 2) * (((k + 2).factorial : ℝ) *
    T ^ (k + 2)))]
  exact Real.sqrt_le_sqrt (extNormSq_le_uniform _ hT hent)

end Lin

/-! ## 2. Measurability -/

section Meas

/-- the exterior norm is lower semicontinuous in the matrix (a supremum of continuous
functions), hence measurable -/
lemma measurable_extNormSq (n l : ℕ) :
    Measurable fun A : Matrix (Fin n) (Fin n) ℝ => extNormSq l A := by
  refine LowerSemicontinuous.measurable fun A y hy => ?_
  rcases lt_or_ge y 0 with hy0 | hy0
  · exact Filter.Eventually.of_forall fun A' => hy0.trans_le (extNormSq_nonneg A')
  by_cases hex : ∃ P : Matrix (Fin n) (Fin l) ℝ, gramDet P = 1 ∧ y < gramDet (A * P)
  · obtain ⟨P, hP, hyP⟩ := hex
    have hc : Continuous fun A' : Matrix (Fin n) (Fin n) ℝ => gramDet (A' * P) := by
      unfold gramDet; fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hyP)] with A' hA'
    have := gramDet_mul_le_extNormSq (l := l) A' P
    rw [hP, mul_one] at this
    exact hA'.trans_le this
  · exfalso
    push Not at hex
    have : extNormSq l A ≤ y := by
      refine Real.sSup_le ?_ hy0
      rintro r ⟨P, hP, rfl⟩
      exact hex P hP
    linarith

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d r : ℕ}

/-- the relative cocycle `M(g, ·)` is measurable -/
lemma measurable_relM (R : RelCocycle Ω d r) (g : SL(2, ℝ)) : Measurable (R.M g) := by
  refine measurable_pi_iff.2 fun p => measurable_pi_iff.2 fun q => ?_
  have hA := R.A_meas g
  have hC := R.C_meas g
  unfold RelCocycle.M
  induction p using Fin.addCases with
  | left p =>
    induction q using Fin.addCases with
    | left q =>
      simp only [extMat_castAdd_castAdd]
      exact measurable_pi_iff.1 (measurable_pi_iff.1 hA p) q
    | right q => simp only [extMat_castAdd_natAdd]; exact measurable_const
  | right p =>
    induction q using Fin.addCases with
    | left q =>
      simp only [extMat_natAdd_castAdd]
      exact measurable_pi_iff.1 (measurable_pi_iff.1 hC p) q
    | right q => simp only [extMat_natAdd_natAdd]; exact measurable_const

end Meas

/-! ## 3. Tail certificates: the conclusions of Lemma 5.5 (forward) and Lemma 5.2 (start shear)

They are proved on the stratum (`Thm18.relTailsUp_stratum`). -/

section Tails

variable {Ω : Type*} [MeasurableSpace Ω] [MulAction SL(2, ℝ) Ω] {d r : ℕ}

/-- **the forward upper tails of Lemma 5.5 at the rate `Λn`**: for every degree `i` and slack
`ε > 0`, the exterior norm of degree `i` of the forward transport `M(a_j, a_{-j} x)` exceeds
`e^{(Λn + ε) j}` with probability at most `C e^{-c j}`, uniformly over the class `Good`
("Lemma 5.5 … for the measures `ρ_s`", tex 1808–1810; on the stratum `Λn = Λ_{(N-2)/2}`
dominates every rate `relRate`, `Thm18.relTailsUp_stratum`) -/
def RelTailsUp (R : RelCocycle Ω d r) (Good : Measure Ω → Prop) (Λn : ℝ) : Prop :=
  ∀ i ≤ d + r, ∀ ε : ℝ, 0 < ε → ∃ C c : ℝ, 0 < c ∧ ∀ (j : ℕ) (ρ : Measure Ω), Good ρ →
    ρ.real {x | (j : ℝ) * (Λn + ε) <
      Real.log (extNormSq i (R.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x))) / 2} ≤
      C * Real.exp (-c * j)

lemma RelTailsUp.ofEq {R : RelCocycle Ω d r} {Good : Measure Ω → Prop} {Λ Λ' : ℝ}
    (H : RelTailsUp R Good Λ) (h : Λ' = Λ) : RelTailsUp R Good Λ' :=
  h ▸ H

/-- **the mass bound of the forward tails** in the degrees `b ≤ i` at time `j`, slack `ε`
(the constants of `RelTailsUp`) -/
noncomputable def tailA {R : RelCocycle Ω d r} {Good : Measure Ω → Prop} {Λn : ℝ}
    (H : RelTailsUp R Good Λn) {ε : ℝ} (hε : 0 < ε) (j i : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (i + 1), if hb : b ≤ d + r then
    max (H b hb ε hε).choose 0 * Real.exp (-(H b hb ε hε).choose_spec.choose * j) else 0

end Tails

section Stratum

open Dynamics Moduli Thm18 Thm18.Cover

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **polynomial tails of the start shear** (Lemma 5.2 with the systole moment (2.2)): under every
`ρ_s = (a_{-s})_* ρ`, some entry of `M(u_σ, x)`, `|σ| ≤ 1`, exceeds `T ≥ 1` with probability at
most `C T^{-c}` ("for bounded `g` the norm of `C` is `O(r_Z^{-2})`", Lemma 5.2; "the bounded-time
shear at the start, allowing `e^{εR}` distortion for the latter by the systole moment", tex
4731–4732; proved on the stratum) -/
def ShearTailU (G : Cover (g := g) (κ := κ) μ) (ρ : Measure (unitAreaLocus A)) : Prop :=
  ∃ C c : ℝ, 0 < c ∧ ∀ (s : ℕ) (T : ℝ), 1 ≤ T →
    (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x).real
      {x | ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ p q, T < |G.relCocycle.M (SL2.uSL σ) x p q|} ≤
      C * T ^ (-c)

/-- the mass bound of `ShearTailU` at the level `T` -/
noncomputable def ShearTailU.bd {G : Cover (g := g) (κ := κ) μ} {ρ : Measure (unitAreaLocus A)}
    (H : ShearTailU G ρ) (T : ℝ) : ℝ :=
  H.choose * T ^ (-H.choose_spec.choose)

lemma ShearTailU.le_bd {G : Cover (g := g) (κ := κ) μ} {ρ : Measure (unitAreaLocus A)}
    (H : ShearTailU G ρ) (s : ℕ) {T : ℝ} (hT : 1 ≤ T) :
    (ρ.map fun x => SL2.aSL (-(s : ℝ)) • x).real
      {x | ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ p q, T < |G.relCocycle.M (SL2.uSL σ) x p q|} ≤ H.bd T :=
  H.choose_spec.choose_spec.2 s T hT

/-- **Lemma 5.5 at a visit: the mass of `badA`** for the pinned transport
`Tr(g, z) = M(g, π z) ⊕ 1₂`, centers of law `ρ_{J}`, `R ≤ J`: if `thr ≥ C(k+2, i)² e^{R(Λn+ε)}`,
the centers where the degree `i` norm of `Tr(a_R)` exceeds `thr` have mass at most
`tailA` (one forward tail of degree `b ∈ [i-2, i]` must fail, `sqrt_extNormSq_blk_le`, under
`ρ_{J-R}`, which is in the backward class) -/
theorem measure_badA_le {G : Cover (g := g) (κ := κ) μ} {Zc : Type} [MeasurableSpace Zc]
    (ν : Measure Zc) (pz : Zc → unitAreaLocus A) (hpz : Measurable pz) {d : ℕ}
    (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (Tr : SL(2, ℝ) → Zc → Matrix (Fin d) (Fin d) ℝ)
    (hTr : ∀ g z, Tr g z = blk eV (G.relCocycle.M g (pz z)))
    (ρ : Measure (unitAreaLocus A)) [IsProbabilityMeasure ρ] {Jv R : ℕ} (hR : R ≤ Jv)
    (hν : ν.map pz = ρ.map fun x => SL2.aSL (-(Jv : ℝ)) • x) {Λn : ℝ}
    (H : RelTailsUp G.relCocycle (backwardClass ρ) Λn) {ε : ℝ} (hε : 0 < ε) {i : ℕ} {thr : ℝ}
    (hthr : ((G.V.N - 2 + G.V.r + 2).choose i : ℝ) ^ 2 * Real.exp (R * (Λn + ε)) ≤ thr) :
    ν (badA Tr i R thr) ≤ ENNReal.ofReal (tailA H hε R i) := by
  set f : unitAreaLocus A → unitAreaLocus A := fun x => SL2.aSL (-(R : ℝ)) • x
  set ρ' := ρ.map fun x => SL2.aSL (-((Jv - R : ℕ) : ℝ)) • x with hρ'
  have hρ'c : backwardClass ρ ρ' := ⟨((Jv - R : ℕ) : ℝ), Nat.cast_nonneg _, rfl⟩
  have : IsProbabilityMeasure ρ' := backwardClass_prob measurable_smul_unitArea ρ hρ'c
  have hmap : (ρ.map fun x => SL2.aSL (-(Jv : ℝ)) • x) = ρ'.map f := by
    rw [hρ', Measure.map_map (measurable_smul_unitArea _) (measurable_smul_unitArea _)]
    congr 1
    funext x
    simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul]
    congr 2
    rw [Nat.cast_sub hR]
    ring
  set E : ℕ → Set (unitAreaLocus A) := fun b => {y | b ≤ G.V.N - 2 + G.V.r ∧ (R : ℝ) * (Λn + ε) <
    Real.log (extNormSq b (G.relCocycle.M (SL2.aSL R) y)) / 2} with hE
  have hEm : ∀ b, MeasurableSet (E b) := by
    intro b
    by_cases hb : b ≤ G.V.N - 2 + G.V.r
    · have : E b = {y | (R : ℝ) * (Λn + ε) <
          Real.log (extNormSq b (G.relCocycle.M (SL2.aSL R) y)) / 2} := by
        ext y; simp [hE, hb]
      rw [this]
      exact measurableSet_lt measurable_const ((Real.measurable_log.comp
        ((measurable_extNormSq _ b).comp (measurable_relM _ _))).div_const 2)
    · have : E b = ∅ := by ext y; simp [hE, hb]
      rw [this]; exact MeasurableSet.empty
  have hsub : badA Tr i R thr ⊆ pz ⁻¹' ⋃ b ∈ Finset.range (i + 1), E b := by
    intro z hz
    have hz' : thr < Real.sqrt (extNormSq i (Tr (SL2.aSL R) z)) := hz
    by_contra hno
    simp only [mem_preimage, mem_iUnion, Finset.mem_range, exists_prop, not_exists,
      not_and] at hno
    rw [hTr] at hz'
    have hB : ∀ b ≤ G.V.N - 2 + G.V.r, b ≤ i → i - b ≤ 2 →
        Real.sqrt (extNormSq b (G.relCocycle.M (SL2.aSL R) (pz z))) ≤
          Real.exp (R * (Λn + ε)) := by
      intro b hb hbi _
      have h1 := hno b (by omega)
      simp only [hE, mem_ofPred_eq, not_and, not_lt] at h1
      exact Thm18.L57R.sqrt_le_exp_of_log (extNormSq_nonneg _) (h1 hb)
    have h2 := sqrt_extNormSq_blk_le eV _ (Real.exp_pos _).le hB
    linarith
  have hterm : ∀ b ∈ Finset.range (i + 1), (ρ'.map f) (E b) ≤ ENNReal.ofReal
      (if hb : b ≤ G.V.N - 2 + G.V.r then max (H b hb ε hε).choose 0 *
        Real.exp (-(H b hb ε hε).choose_spec.choose * R) else 0) := by
    intro b _
    rw [Measure.map_apply (measurable_smul_unitArea _) (hEm b)]
    by_cases hb : b ≤ G.V.N - 2 + G.V.r
    · simp only [hb, ↓reduceDIte]
      have h1 := (H b hb ε hε).choose_spec.choose_spec.2 R ρ' hρ'c
      have hsb : f ⁻¹' E b ⊆ {x | (R : ℝ) * (Λn + ε) < Real.log (extNormSq b
          (G.relCocycle.M (SL2.aSL R) (SL2.aSL (-(R : ℝ)) • x))) / 2} := fun x hx => hx.2
      calc ρ' (f ⁻¹' E b) ≤ ρ' {x | (R : ℝ) * (Λn + ε) < Real.log (extNormSq b
            (G.relCocycle.M (SL2.aSL R) (SL2.aSL (-(R : ℝ)) • x))) / 2} := measure_mono hsb
        _ = ENNReal.ofReal (ρ'.real {x | (R : ℝ) * (Λn + ε) < Real.log (extNormSq b
            (G.relCocycle.M (SL2.aSL R) (SL2.aSL (-(R : ℝ)) • x))) / 2}) :=
            (ofReal_measureReal (measure_ne_top _ _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (h1.trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
    · simp only [hb, ↓reduceDIte]
      have : f ⁻¹' E b = ∅ := by ext x; simp [hE, hb]
      rw [this, measure_empty]
      exact zero_le
  calc ν (badA Tr i R thr) ≤ ν (pz ⁻¹' ⋃ b ∈ Finset.range (i + 1), E b) := measure_mono hsub
    _ ≤ (ν.map pz) (⋃ b ∈ Finset.range (i + 1), E b) := Measure.le_map_apply hpz.aemeasurable _
    _ = (ρ'.map f) (⋃ b ∈ Finset.range (i + 1), E b) := by rw [hν, hmap]
    _ ≤ ∑ b ∈ Finset.range (i + 1), (ρ'.map f) (E b) := measure_biUnion_finset_le _ _
    _ ≤ ∑ b ∈ Finset.range (i + 1), ENNReal.ofReal
        (if hb : b ≤ G.V.N - 2 + G.V.r then max (H b hb ε hε).choose 0 *
          Real.exp (-(H b hb ε hε).choose_spec.choose * R) else 0) := Finset.sum_le_sum hterm
    _ = ENNReal.ofReal (tailA H hε R i) := by
        rw [tailA, ENNReal.ofReal_sum_of_nonneg]
        intro b _
        split_ifs
        · exact mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
        · exact le_rfl

/-- **Lemma 5.2 at a visit: the mass of `badU`** for the pinned transport: if
`thr ≥ 2^{k+2} (k+2)! T^{k+2}`, the centers with a start shear `Tr(u_σ)`, `|σ| ≤ 1`, of degree
`i` norm above `thr` lie over points where some entry of `M(u_σ)` exceeds `T`
(`sqrt_extNormSq_blk_le_entry`) -/
theorem measure_badU_le {G : Cover (g := g) (κ := κ) μ} {Zc : Type} [MeasurableSpace Zc]
    (ν : Measure Zc) (pz : Zc → unitAreaLocus A) (hpz : Measurable pz) {d : ℕ}
    (eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)) (Tr : SL(2, ℝ) → Zc → Matrix (Fin d) (Fin d) ℝ)
    (hTr : ∀ g z, Tr g z = blk eV (G.relCocycle.M g (pz z)))
    (ρ' : Measure (unitAreaLocus A)) [IsFiniteMeasure ρ'] (hν : ν.map pz = ρ') {i : ℕ}
    {T thr : ℝ} (hT : 1 ≤ T)
    (hthr : 2 ^ (G.V.N - 2 + G.V.r + 2) * (((G.V.N - 2 + G.V.r + 2).factorial : ℝ) *
      T ^ (G.V.N - 2 + G.V.r + 2)) ≤ thr) :
    ν (badU Tr i thr) ≤ ENNReal.ofReal (ρ'.real
      {x | ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ p q, T < |G.relCocycle.M (SL2.uSL σ) x p q|}) := by
  have hsub : badU Tr i thr ⊆ pz ⁻¹'
      {x | ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ p q, T < |G.relCocycle.M (SL2.uSL σ) x p q|} := by
    rintro z ⟨σ, hσ, hz⟩
    refine ⟨σ, hσ, ?_⟩
    by_contra hno
    push Not at hno
    rw [hTr] at hz
    have := sqrt_extNormSq_blk_le_entry (l := i) eV _ hT hno
    linarith
  calc ν (badU Tr i thr) ≤ ν (pz ⁻¹'
        {x | ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ p q, T < |G.relCocycle.M (SL2.uSL σ) x p q|}) :=
        measure_mono hsub
    _ ≤ (ν.map pz) {x | ∃ σ ∈ Icc (-1 : ℝ) 1, ∃ p q, T < |G.relCocycle.M (SL2.uSL σ) x p q|} :=
        Measure.le_map_apply hpz.aemeasurable _
    _ = _ := by rw [hν, ofReal_measureReal (measure_ne_top _ _)]

end Stratum

/-! ## 4. Lemma 11.5 at a visit with the transports pinned to the stratum -/

section ExcS

open Dynamics Moduli Thm18 FlatGr Thm18.Cover StratumRel RelDirections StageRelV6 StageRelV7
  MixedCase RelForecastTests RelFlat

variable {g : ℕ} {mS : ℕ} {κ : Fin mS → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g mS)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **`Exc115InC` with the centers, their law and the transport pinned to the stratum**. `C`
carries all fields of `RelCocyclePin.Exc115InC` (same classification and quotes there); the other
fields:
* `pz, hpz` (D): the base point of a center;
* `hpzact` (D): the action on the centers lies over the action on the stratum;
* `Jv, hJv, hνpin` (D): **the centers have law `ρ_j = (a_{-j})_* ρ` with `R = L m ≤ j`**, `ρ` the
  base law of the walk ("let `R = Lm ≤ j`. Outside mass `Ce^{-cm}` under `ρ_j`", tex 4690–4691; on
  the stratum `ρ = ν`, `Thm18.basePin`);
* `eV, hTrpin` (D): **the transport of the tests is `M(g, π z) ⊕ 1₂`** in adapted coordinates `eV`
  of `V` (the first `N - 2 + r` coordinates those of `𝓑 = π⁻¹B`, in which `M = Cover.relCocycle.M`
  is the relative cocycle, tex 1782–1790, then the two coordinates of the tautological plane, on
  which the tests see nothing): "Take affine pencils `W(s) = v + sw` with `v, w ∈ p₀ ∧ 𝓑`" (tex
  4688–4689); "Removing the actual `y` coordinate by the projection `𝒫` to `𝓑` commutes with
  transport between fibers" (tex 4755–4756). The cocycle law `C.hTr` is then automatic. -/
structure Exc115InS {G : Cover (g := g) (κ := κ) μ} (RW : RelWalk G) (BL : BaseLaw RW)
    (Λ Dl η' : ℝ) (L m d i : ℕ) : Type 1 where
  C : Exc115InC RW BL Λ Dl η' L m d i
  pz : C.B.Z → unitAreaLocus A
  hpz : Measurable pz
  hpzact : ∀ g z, pz (C.act g z) = g • pz z
  Jv : ℕ
  hJv : L * m ≤ Jv
  hνpin : C.B.ν.map pz = BL.ρ.map fun x => SL2.aSL (-(Jv : ℝ)) • x
  eV : Fin d ≃ Fin (G.V.N - 2 + G.V.r + 2)
  hTrpin : ∀ g z, C.Tr g z = blk eV (G.relCocycle.M g (pz z))

namespace Exc115InS

variable {G : Cover (g := g) (κ := κ) μ} {RW : RelWalk G} {BL : BaseLaw RW} {Λ Dl η' : ℝ}
  {L m d i : ℕ}

/-- the base law is a probability measure (the centers have a probability law) -/
lemma isProbabilityMeasure_ρ (EI : Exc115InS RW BL Λ Dl η' L m d i) :
    IsProbabilityMeasure BL.ρ := by
  constructor
  have h : (EI.C.B.ν.map EI.pz) univ =
      (BL.ρ.map fun x => SL2.aSL (-(EI.Jv : ℝ)) • x) univ := by rw [EI.hνpin]
  rw [Measure.map_apply EI.hpz MeasurableSet.univ, preimage_univ, measure_univ,
    Measure.map_apply (measurable_smul_unitArea _) MeasurableSet.univ, preimage_univ] at h
  exact h.symm

/-- **the mass of `badA` at the visit** (`measure_badA_le`): Lemma 5.5 forward -/
theorem measure_badA (EI : Exc115InS RW BL Λ Dl η' L m d i) {Λn : ℝ}
    (H : RelTailsUp G.relCocycle (backwardClass BL.ρ) Λn) {ε : ℝ} (hε : 0 < ε)
    (hthr : ((G.V.N - 2 + G.V.r + 2).choose i : ℝ) ^ 2 *
      Real.exp (((L * m : ℕ) : ℝ) * (Λn + ε)) ≤ EI.C.thrA) :
    EI.C.B.ν (badA EI.C.Tr i ((L : ℝ) * m) EI.C.thrA) ≤
      ENNReal.ofReal (tailA H hε (L * m) i) := by
  have := EI.isProbabilityMeasure_ρ
  have h := measure_badA_le EI.C.B.ν EI.pz EI.hpz EI.eV EI.C.Tr EI.hTrpin BL.ρ EI.hJv EI.hνpin H
    hε hthr
  rwa [Nat.cast_mul] at h

/-- **the mass of `badU` at the visit** (`measure_badU_le`, `ShearTailU`): Lemma 5.2 with the
systole moment -/
theorem measure_badU (EI : Exc115InS RW BL Λ Dl η' L m d i) (H : ShearTailU G BL.ρ) {T : ℝ}
    (hT : 1 ≤ T)
    (hthr : 2 ^ (G.V.N - 2 + G.V.r + 2) * (((G.V.N - 2 + G.V.r + 2).factorial : ℝ) *
      T ^ (G.V.N - 2 + G.V.r + 2)) ≤ EI.C.thrU) :
    EI.C.B.ν (badU EI.C.Tr i EI.C.thrU) ≤ ENNReal.ofReal (H.bd T) := by
  have := EI.isProbabilityMeasure_ρ
  refine (measure_badU_le EI.C.B.ν EI.pz EI.hpz EI.eV EI.C.Tr EI.hTrpin _ EI.hνpin hT
    hthr).trans ?_
  exact ENNReal.ofReal_le_ofReal (H.le_bd EI.Jv hT)

end Exc115InS

end ExcS

end CocyclePinS

namespace Thm18

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups

section Tails25

open Dynamics Moduli Top10

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)}

/-- **Lemma 5.5 forward on `π⁻¹B` for the measures `ρ_s = (a_{-s})_* ν`, at the peak rate
`Λ_{(N-2)/2}`** (tex 1808–1810): `RelCocycle.ext_norm_bound_inv` for `Cover.relCocycle` over the
class `{(a_{-s})_* ν}` (exterior rates of the absolute part from
`normRates_backwardClass_of_oseledets`, shear tails from `stepTails_backwardClass` and the moments
(2.2) via `BackwardMoments.sysmoment`, as in `L57R.ae_relCocycle_ext`), and every rate
`relRate b ≤ Λ_{(N-2)/2}` (`L57R.Λ_le_mid`, `Λ_nonneg`).  Hypotheses: the setting of Theorem 1.10
and its inputs `hdich, huniq` (Lemma 2.3), `hlen` (G), `O` (MET), `hgood` (E:
`ae_good_of_heights`). -/
theorem relTailsUp_stratum {𝔐 : SurfaceModel g κ A} [𝔐.CoverFacts] (hg : 2 ≤ g)
    (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) :
    CocyclePinS.RelTailsUp I.G.relCocycle (backwardClass ν) (I.Λ ((I.G.V.N - 2) / 2)) := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨C, hC, hCs⟩ := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  let Λ' : ℕ → ℝ := fun b => if b ≤ I.G.V.N - 2 then I.Λ b else 0
  have hΛ' : ∀ b, 0 ≤ Λ' b := fun b => by
    by_cases hb : b ≤ I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact I.Λ_nonneg hb
    · simp only [Λ', hb, ↓reduceIte, le_refl]
  have hΛΛ' : ∀ b ≤ I.G.V.N - 2, I.Λ b = Λ' b := fun b hb => by simp only [Λ', hb, ↓reduceIte]
  have hnorm := RelCocycle.normRates_congr (Λ := I.Λ) (Λ' := Λ') _ _ hΛΛ'
    (Cover.normRates_backwardClass_of_oseledets I FI hg hκ x₀ hμ herg hsupp hdec hdich huniq F
      hF ⟨∅, Or.inl rfl⟩ O ν hU hgood Cb hCb (fun j a => hH a j))
  have hstep := I.stepTails_backwardClass hg hκ ν ⟨C, hC, hCs⟩
  have hpk : 0 ≤ I.Λ ((I.G.V.N - 2) / 2) := I.Λ_nonneg (Nat.div_le_self _ _)
  have hΛle : ∀ b, Λ' b ≤ I.Λ ((I.G.V.N - 2) / 2) := fun b => by
    by_cases hb : b ≤ I.G.V.N - 2
    · simp only [Λ', hb, ↓reduceIte]; exact L57R.Λ_le_mid I hb
    · simp only [Λ', hb, ↓reduceIte]; exact hpk
  intro i hi ε hε
  have hrate : RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r i ≤ I.Λ ((I.G.V.N - 2) / 2) := by
    unfold RelCocycle.relRate
    split_ifs with hne
    · exact Finset.sup'_le _ _ fun b _ => hΛle b
    · exact hpk
  obtain ⟨C', c', hc', hbd⟩ := I.G.relCocycle.ext_norm_bound_inv measurable_smul_unitArea
    (backwardClass ν) (fun ρ h => backwardClass_prob measurable_smul_unitArea ν h)
    (fun ρ h s => backwardClass_map measurable_smul_unitArea h (Nat.cast_nonneg s)) Λ' hΛ'
    hnorm hstep hi hε
  refine ⟨C', c', hc', fun j ρ hρ => ?_⟩
  have := backwardClass_prob measurable_smul_unitArea ν hρ
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hbd j ρ hρ)
  intro x hx
  have hx' : (j : ℝ) * (I.Λ ((I.G.V.N - 2) / 2) + ε) < Real.log (extNormSq i
      (I.G.relCocycle.M (SL2.aSL j) (SL2.aSL (-(j : ℝ)) • x))) / 2 := hx
  change ε * j < |Real.log (extNormSq i (I.G.relCocycle.M (SL2.aSL j)
      (SL2.aSL (-(j : ℝ)) • x))) / 2 - j * RelCocycle.relRate Λ' (I.G.V.N - 2) I.G.V.r i|
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have := mul_le_mul_of_nonneg_left hrate hj
  exact lt_of_lt_of_le (by nlinarith) (le_abs_self _)

end Tails25

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups
open Dynamics Moduli Centered LabelMeas Units2 SectionToBox StratumDisc2 DiscreteAssembly
open StratumCharts

end Thm18

end RationalBilliards
