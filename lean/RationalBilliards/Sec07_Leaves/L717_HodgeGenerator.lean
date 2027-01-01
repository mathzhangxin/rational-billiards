/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.L717_ScalarRule

/-!
# Lemma 7.17, step P-2: a measurable Hodge generator

Paper: proof of Lemma 7.17, tex 2747–2748: "the generator `v` of unit quotient norm in its scalar
summand with shortest representative". `Sheets717ModW` uses two generators: the chart generator
`v_c` and the representative `v_h` of least Hodge norm of `v_c` modulo the free directions `W`.
This file gives `v_h` **by a formula**, measurably.

* §1: the polar form `pol` of the Hodge norm `harmQ` (bilinear, symmetric, `pol a a = harmQ a`).
* §2: for a matrix `M` whose columns span `W`: the Gram matrix `gram` of the columns for `pol`,
  the coefficient vector `cvec = -gram⁻¹ b`, and the candidate `v + M cvec`, which is
  `pol`-orthogonal to `W` when `det gram ≠ 0` (`pol_cand`), hence of least Hodge norm in its
  class (`harmQ_cand_le`).  `det gram ≠ 0` when `M` is injective (`det_gram_ne_zero`, from
  positive definiteness `Cover.harmQ_pos`).
* §3: the measurable family `vhFam M v` (the candidate where `det gram ≠ 0` and the candidate is
  not zero; `v` elsewhere): `measurable_vhFam`, `vhFam_cls` (everywhere), `harmQ_vhFam_le`
  (everywhere), `vhFam_ne_zero` (everywhere, if `v ≠ 0`), `vhFam_min` (where `M` is injective and
  `v ∉ range M`).
* §4: the stage: `vhOf D = vhFam (Mw D ∘ Zs D) (vcOf D)`; at every point satisfying the frame
  conditions `NFrame D` it is the representative of least Hodge norm of `vcOf D` modulo `WOf D`
  (`vhOf_min`).
-/

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal MatrixGroups Matrix

namespace RationalBilliards
namespace Sheets717Hodge

open Dynamics Moduli Thm18 Sheets717ModW

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-! ### 1. The polar form of the Hodge norm -/

section Polar

variable (G : Cover (g := g) (κ := κ) μ)

/-- the polar form of the ambient harmonic norm `harmQ` at `q` (`Cover.harmQ_eq`) -/
noncomputable def pol (q : G.Mt) (a w : Fin G.V.dV → ℝ) : ℝ :=
  (G.hL q *ᵥ G.V.absP a) ⬝ᵥ (G.hL q *ᵥ G.V.absP w) +
    ((G.V.adapt a).2 - G.hs q *ᵥ G.V.absP a) ⬝ᵥ ((G.V.adapt w).2 - G.hs q *ᵥ G.V.absP w)

lemma pol_self (q : G.Mt) (a : Fin G.V.dV → ℝ) : pol G q a a = G.harmQ q a :=
  (G.harmQ_eq q a).symm

lemma pol_comm (q : G.Mt) (a w : Fin G.V.dV → ℝ) : pol G q a w = pol G q w a := by
  unfold pol
  rw [dotProduct_comm (G.hL q *ᵥ G.V.absP a),
    dotProduct_comm ((G.V.adapt a).2 - G.hs q *ᵥ G.V.absP a)]

lemma pol_add_left (q : G.Mt) (a a' w : Fin G.V.dV → ℝ) :
    pol G q (a + a') w = pol G q a w + pol G q a' w := by
  simp only [pol, map_add, Prod.snd_add, Matrix.mulVec_add, add_dotProduct, sub_dotProduct]
  ring

lemma pol_smul_left (q : G.Mt) (c : ℝ) (a w : Fin G.V.dV → ℝ) :
    pol G q (c • a) w = c * pol G q a w := by
  simp only [pol, map_smul, Prod.smul_snd, Matrix.mulVec_smul, smul_dotProduct, sub_dotProduct,
    smul_eq_mul]
  ring

lemma pol_add_right (q : G.Mt) (a w w' : Fin G.V.dV → ℝ) :
    pol G q a (w + w') = pol G q a w + pol G q a w' := by
  rw [pol_comm G q a (w + w'), pol_add_left, pol_comm G q w a, pol_comm G q w' a]

lemma pol_smul_right (q : G.Mt) (c : ℝ) (a w : Fin G.V.dV → ℝ) :
    pol G q a (c • w) = c * pol G q a w := by
  rw [pol_comm G q a (c • w), pol_smul_left, pol_comm G q w a]

/-- the Hodge norm of a sum -/
lemma harmQ_add_eq (q : G.Mt) (a w : Fin G.V.dV → ℝ) :
    G.harmQ q (a + w) = G.harmQ q a + 2 * pol G q a w + G.harmQ q w := by
  rw [← pol_self, pol_add_left, pol_add_right, pol_add_right, pol_self, pol_self,
    pol_comm G q w a]
  ring

/-- the polar form is measurable along measurable fields -/
lemma measurable_pol {a w : G.Mt → Fin G.V.dV → ℝ} (ha : Measurable a) (hw : Measurable w) :
    Measurable fun q => pol G q (a q) (w q) := by
  have e : ∀ q, pol G q (a q) (w q) =
      (G.harmQ q (a q + w q) - G.harmQ q (a q) - G.harmQ q (w q)) / 2 := fun q => by
    rw [harmQ_add_eq]
    ring
  simp only [e]
  have hh : Measurable fun q : G.Mt × (Fin G.V.dV → ℝ) => G.harmQ q.1 q.2 :=
    G.continuous_harmQ.measurable
  exact (((hh.comp (measurable_id.prodMk (ha.add hw))).sub
    (hh.comp (measurable_id.prodMk ha))).sub (hh.comp (measurable_id.prodMk hw))).div_const 2

end Polar

/-! ### 2. The representative of least Hodge norm modulo the range of a matrix -/

section Pointwise

variable {G : Cover (g := g) (κ := κ) μ} {k : ℕ}

/-- a vector `pol`-orthogonal to the columns of `M` is `pol`-orthogonal to the range of `M` -/
lemma pol_mulVec_eq_zero (q : G.Mt) (M : Matrix (Fin G.V.dV) (Fin k) ℝ) {a : Fin G.V.dV → ℝ}
    (h : ∀ j, pol G q a (M *ᵥ Pi.single j 1) = 0) (u : Fin k → ℝ) :
    pol G q a (M *ᵥ u) = 0 := by
  let f : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => pol G q a (M *ᵥ u)
      map_add' := fun u u' => by rw [Matrix.mulVec_add, pol_add_right]
      map_smul' := fun c u => by rw [Matrix.mulVec_smul, pol_smul_right]; rfl }
  have hf : f = 0 := by
    refine LinearMap.pi_ext fun j x => ?_
    have e : (Pi.single j x : Fin k → ℝ) = x • (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
      ext i; by_cases hij : i = j <;> simp [hij]
    rw [e, map_smul, map_smul]
    congr 1
    exact h j
  exact LinearMap.congr_fun hf u

/-- the Gram matrix of the columns of `M` for the polar form at `q` -/
noncomputable def gram (G : Cover (g := g) (κ := κ) μ) (q : G.Mt)
    (M : Matrix (Fin G.V.dV) (Fin k) ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun j i => pol G q (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1)

/-- the products of `v` with the columns of `M` -/
noncomputable def bvec (G : Cover (g := g) (κ := κ) μ) (q : G.Mt)
    (M : Matrix (Fin G.V.dV) (Fin k) ℝ) (v : Fin G.V.dV → ℝ) : Fin k → ℝ :=
  fun j => pol G q v (M *ᵥ Pi.single j 1)

lemma gram_mulVec (q : G.Mt) (M : Matrix (Fin G.V.dV) (Fin k) ℝ) (c : Fin k → ℝ) (j : Fin k) :
    (gram G q M *ᵥ c) j = pol G q (M *ᵥ c) (M *ᵥ Pi.single j 1) := by
  let f : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun c => pol G q (M *ᵥ c) (M *ᵥ Pi.single j 1)
      map_add' := fun u u' => by rw [Matrix.mulVec_add, pol_add_left]
      map_smul' := fun c u => by rw [Matrix.mulVec_smul, pol_smul_left]; rfl }
  have hf : (LinearMap.proj j).comp (gram G q M).mulVecLin = f := by
    refine LinearMap.pi_ext fun i x => ?_
    have e : (Pi.single i x : Fin k → ℝ) = x • (Pi.single i (1 : ℝ) : Fin k → ℝ) := by
      ext l; by_cases hli : l = i <;> simp [hli]
    rw [e, map_smul, map_smul]
    congr 1
    show (gram G q M *ᵥ Pi.single i 1) j = _
    rw [Matrix.mulVec_single_one]
    rfl
  exact LinearMap.congr_fun hf c

/-- the coefficients of the correction: `-gram⁻¹ b` -/
noncomputable def cvec (G : Cover (g := g) (κ := κ) μ) (q : G.Mt)
    (M : Matrix (Fin G.V.dV) (Fin k) ℝ) (v : Fin G.V.dV → ℝ) : Fin k → ℝ :=
  -((gram G q M)⁻¹ *ᵥ bvec G q M v)

/-- the candidate `v + M cvec` is `pol`-orthogonal to the columns of `M` if `det gram ≠ 0` -/
lemma pol_cand (q : G.Mt) (M : Matrix (Fin G.V.dV) (Fin k) ℝ) (v : Fin G.V.dV → ℝ)
    (hdet : (gram G q M).det ≠ 0) (j : Fin k) :
    pol G q (v + M *ᵥ cvec G q M v) (M *ᵥ Pi.single j 1) = 0 := by
  have h1 : gram G q M *ᵥ cvec G q M v = -bvec G q M v := by
    unfold cvec
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec]
  rw [pol_add_left, ← gram_mulVec, h1]
  show pol G q v (M *ᵥ Pi.single j 1) + -(pol G q v (M *ᵥ Pi.single j 1)) = 0
  ring

/-- **the candidate has least Hodge norm in its class modulo the range of `M`** -/
lemma harmQ_cand_le (q : G.Mt) (M : Matrix (Fin G.V.dV) (Fin k) ℝ) (v : Fin G.V.dV → ℝ)
    (hdet : (gram G q M).det ≠ 0) (u : Fin k → ℝ) :
    G.harmQ q (v + M *ᵥ cvec G q M v) ≤ G.harmQ q (v + M *ᵥ cvec G q M v + M *ᵥ u) := by
  rw [harmQ_add_eq G q (v + M *ᵥ cvec G q M v) (M *ᵥ u),
    pol_mulVec_eq_zero q M (pol_cand q M v hdet) u]
  have := G.harmQ_nonneg q (M *ᵥ u)
  linarith

/-- the Gram matrix is invertible when `M` is injective (`harmQ` is positive definite) -/
lemma det_gram_ne_zero (q : G.Mt) (M : Matrix (Fin G.V.dV) (Fin k) ℝ)
    (hM : Function.Injective M.mulVec) : (gram G q M).det ≠ 0 := by
  have hinj : Function.Injective (gram G q M).mulVec := by
    intro c c' h
    have h0 : gram G q M *ᵥ (c - c') = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have h1 : ∀ j, pol G q (M *ᵥ (c - c')) (M *ᵥ Pi.single j 1) = 0 := fun j => by
      rw [← gram_mulVec, h0]
      rfl
    have h2 := pol_mulVec_eq_zero q M h1 (c - c')
    rw [pol_self] at h2
    have h3 : M *ᵥ (c - c') = 0 := by
      by_contra hne
      exact (G.harmQ_pos q hne).ne' h2
    have h4 : M *ᵥ (c - c') = M *ᵥ 0 := by rw [h3, Matrix.mulVec_zero]
    exact sub_eq_zero.1 (hM h4)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)).ne_zero

end Pointwise

/-! ### 3. The measurable family -/

section Family

variable (G : Cover (g := g) (κ := κ) μ) {k : ℕ}

open Classical in
/-- **the Hodge generator by a formula**: the candidate `v + M cvec` where the Gram matrix is
invertible and the candidate does not vanish, `v` elsewhere -/
noncomputable def vhFam (M : G.Mt → Matrix (Fin G.V.dV) (Fin k) ℝ)
    (v : G.Mt → Fin G.V.dV → ℝ) (q : G.Mt) : Fin G.V.dV → ℝ :=
  if (gram G q (M q)).det ≠ 0 ∧ v q + M q *ᵥ cvec G q (M q) (v q) ≠ 0 then
    v q + M q *ᵥ cvec G q (M q) (v q)
  else v q

variable {G}
variable {M : G.Mt → Matrix (Fin G.V.dV) (Fin k) ℝ} {v : G.Mt → Fin G.V.dV → ℝ}

open Classical in
theorem measurable_vhFam (hM : Measurable M) (hv : Measurable v) :
    Measurable (vhFam G M v) := by
  have hcol : ∀ i : Fin k, Measurable fun q => M q *ᵥ (Pi.single i (1 : ℝ)) := fun i =>
    StratumInputs.CoordData.measurable_mulVec_gen hM measurable_const
  have hgram : Measurable fun q => gram G q (M q) :=
    Measurable.of_eval_matrix _ fun j i => measurable_pol G (hcol i) (hcol j)
  have hb : Measurable fun q => bvec G q (M q) (v q) :=
    measurable_pi_iff.2 fun j => measurable_pol G hv (hcol j)
  have hc : Measurable fun q => cvec G q (M q) (v q) :=
    (StratumInputs.CoordData.measurable_mulVec_gen (measurable_matrix_inv' hgram) hb).neg
  have hcand : Measurable fun q => v q + M q *ᵥ cvec G q (M q) (v q) :=
    hv.add (StratumInputs.CoordData.measurable_mulVec_gen hM hc)
  have hdet : MeasurableSet {q | (gram G q (M q)).det ≠ 0} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage (measurable_matrix_det hgram)
  have hne : MeasurableSet {q | v q + M q *ᵥ cvec G q (M q) (v q) ≠ 0} :=
    (measurableSet_singleton (0 : Fin G.V.dV → ℝ)).compl.preimage hcand
  exact Measurable.ite (hdet.inter hne) hcand hv

/-- the Hodge generator differs from `v` by a vector of the range of `M`, at every point -/
theorem vhFam_cls (q : G.Mt) : ∃ u : Fin k → ℝ, vhFam G M v q - v q = M q *ᵥ u := by
  unfold vhFam
  split_ifs with h
  · exact ⟨_, add_sub_cancel_left _ _⟩
  · exact ⟨0, by rw [sub_self, Matrix.mulVec_zero]⟩

/-- `hmin` of `Stage717.mkIn717FW`: the Hodge generator is not longer than `v`, at every point -/
theorem harmQ_vhFam_le (q : G.Mt) : G.harmQ q (vhFam G M v q) ≤ G.harmQ q (v q) := by
  unfold vhFam
  split_ifs with h
  · have h1 := harmQ_cand_le q (M q) (v q) h.1 (-cvec G q (M q) (v q))
    rwa [Matrix.mulVec_neg, add_neg_cancel_right] at h1
  · exact le_rfl

/-- `hvh0` of `Stage717.mkIn717FW`: the Hodge generator does not vanish where `v` does not -/
theorem vhFam_ne_zero (q : G.Mt) (hv0 : v q ≠ 0) : vhFam G M v q ≠ 0 := by
  unfold vhFam
  split_ifs with h
  · exact h.2
  · exact hv0

/-- where `M` is injective and `v` is not in its range, the Hodge generator is the candidate -/
theorem vhFam_eq_cand (q : G.Mt) (hM : Function.Injective (M q).mulVec)
    (hv : ∀ u : Fin k → ℝ, M q *ᵥ u ≠ v q) :
    vhFam G M v q = v q + M q *ᵥ cvec G q (M q) (v q) := by
  have hc : (gram G q (M q)).det ≠ 0 ∧ v q + M q *ᵥ cvec G q (M q) (v q) ≠ 0 := by
    refine ⟨det_gram_ne_zero q (M q) hM, fun h0 => hv (-cvec G q (M q) (v q)) ?_⟩
    rw [Matrix.mulVec_neg]
    exact (eq_neg_of_add_eq_zero_left h0).symm
  unfold vhFam
  split_ifs
  rfl

/-- **the Hodge generator has least Hodge norm in its class modulo the range of `M`**, where
`M` is injective and `v` is not in its range -/
theorem vhFam_min (q : G.Mt) (hM : Function.Injective (M q).mulVec)
    (hv : ∀ u : Fin k → ℝ, M q *ᵥ u ≠ v q) (u : Fin k → ℝ) :
    G.harmQ q (vhFam G M v q) ≤ G.harmQ q (vhFam G M v q + M q *ᵥ u) := by
  rw [vhFam_eq_cand q hM hv]
  exact harmQ_cand_le q (M q) (v q) (det_gram_ne_zero q (M q) hM) u

end Family

/-! ### 4. The Hodge generator of the stage frames -/

end Sheets717Hodge

namespace Thm18
namespace Sheets717Hodge

open Dynamics Moduli GeomCoords StratumInputs Sheets717ModW SheetInputs
open _root_.RationalBilliards.Sheets717Hodge Thm18.Sheets717Scalar

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **the Hodge generator of the stage frames** ("the generator … with shortest representative",
tex 2747–2748): the representative of least Hodge norm of the chart generator `vcOf D` modulo
`W = WOf D = range (Mw D (Zs D q))`, by the formula of `vhFam` -/
noncomputable def vhOf (D : I.CoordData dw dq) : I.G.Mt → Fin I.G.V.dV → ℝ :=
  vhFam I.G (fun q => Mw D (Zs D q)) (vcOf D)

/-- the Hodge generator is measurable (`GD`: G, for the measurability of `Zs`) -/
theorem measurable_vhOf (GD : GeomData I) (D : I.CoordData dw dq) : Measurable (vhOf D) :=
  measurable_vhFam ((measurable_Mw D).comp (measurable_Zs GD D)) (measurable_vcOf D)

/-- the Hodge generator is in the class of the chart generator, at every point -/
theorem vhOf_cls (D : I.CoordData dw dq) (q : I.G.Mt) : vhOf D q - vcOf D q ∈ WOf D q := by
  obtain ⟨u, hu⟩ := vhFam_cls (G := I.G) (M := fun q => Mw D (Zs D q)) (v := vcOf D) q
  exact mem_WOf.2 ⟨u, hu.symm⟩

/-- the Hodge generator has least norm in its class, at every point -/
theorem harmQ_vhOf_le (D : I.CoordData dw dq) (q : I.G.Mt) :
    I.G.harmQ q (vhOf D q) ≤ I.G.harmQ q (vcOf D q) :=
  harmQ_vhFam_le q

/-- `V ≠ 0`: `dim V > 0` as soon as the cover has a point (the second row of a developed point is
not zero, `StratumInputs.dev_snd_ne_zero`) -/
lemma dV_pos (q : I.G.Mt) : 0 < I.G.V.dV := by
  rcases Nat.eq_zero_or_pos I.G.V.dV with h | h
  · exfalso
    refine I.dev_snd_ne_zero q (funext fun i => ?_)
    have hi : (i : ℕ) < 0 := lt_of_lt_of_eq i.2 h
    exact (Nat.not_lt_zero _ hi).elim
  · exact h

/-- the Hodge generator is not zero, at every point (`hV : 0 < dim V`) -/
theorem vhOf_ne_zero (D : I.CoordData dw dq) (hV : 0 < I.G.V.dV) (q : I.G.Mt) : vhOf D q ≠ 0 :=
  vhFam_ne_zero q (vcOf_ne_zero D hV q)

/-- on a full frame the scalar direction is not in the span of the free directions (the sum
(7.3) is direct) -/
lemma e_not_mem_range_Mw (D : I.CoordData dw dq) {q : I.G.Mt} (hq : D.Full q)
    (u : Fin (dw + 1) → ℝ) : Mw D q *ᵥ u ≠ D.e q := by
  intro h
  have h1 : D.Z q *ᵥ cz 0 0 u = D.Z q *ᵥ cz 1 0 0 := by
    rw [Z_cz, Z_cz, zero_smul, Matrix.mulVec_zero, zero_add, zero_add, h, one_smul,
      Matrix.mulVec_zero, add_zero, add_zero]
  have h2 := congrArg (D.Lm q *ᵥ ·) h1
  simp only [D.Lm_Z_mulVec hq] at h2
  exact zero_ne_one (cz_injective h2).1

/-- **The Hodge generator is minimal**: at every point satisfying the frame conditions `NFrame`
(D), the Hodge generator has least Hodge norm in the class of `vcOf D` modulo `WOf D`. -/
theorem vhOf_min (D : I.CoordData dw dq) {q : I.G.Mt} (hq : NFrame D q) :
    ∀ w ∈ WOf D q, I.G.harmQ q (vhOf D q) ≤ I.G.harmQ q (vhOf D q + w) := by
  intro w hw
  obtain ⟨u, rfl⟩ := mem_WOf.1 hw
  have hvc : vcOf D q = D.e (Zs D q) :=
    vcOf_eq_e_Zs D hq.complete0 (e_ne_zero_of_full D hq.2.1)
  refine vhFam_min (G := I.G) (M := fun q => Mw D (Zs D q)) (v := vcOf D) q
    (Mw_injective D hq.full_Zs) (fun u' => ?_) u
  rw [hvc]
  exact e_not_mem_range_Mw D hq.full_Zs u'

/-- **the second half of `hY` for the Hodge generator** (`Ω(v_h, y) = 0`, "`W⁺ ⊂ y^⊥`", tex
2457–2499): at every point satisfying the frame conditions `NFrame` (whose third clause is
`Ω(W⁺, y) = 0` at the normalized centre), the Hodge generator is `Ω`-orthogonal to the second
row.  From `Sheets717ModW.omega_eq_zero_of_class`: `vcOf D q = e` and `WOf D q` lie in `W⁺`. -/
theorem omega_vhOf (D : I.CoordData dw dq) {q : I.G.Mt} (hq : NFrame D q) :
    I.G.V.Ωf (vhOf D q) (I.G.dev q).2 = 0 := by
  have hy : (I.G.dev (Z0 I q)).2 = Real.exp (-nrm I q) • (I.G.dev q).2 := by rw [dev_Z0]
  have h0 : I.G.V.Ωf (vhOf D q) (I.G.dev (Z0 I q)).2 = 0 := by
    refine omega_eq_zero_of_class (W' := WOf D q) (a := vcOf D q) (vhOf_cls D q) ?_ ?_
    · have hvc : vcOf D q = D.Z (Z0 I q) *ᵥ cz 1 0 0 := by
        rw [Z_cz, one_smul, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero, add_zero]
        unfold vcOf
        split_ifs with h
        · exact absurd h (e_ne_zero_of_full D hq.2.1)
        · rfl
      rw [hvc]
      exact hq.2.2 _
    · intro w hw
      obtain ⟨u, rfl⟩ := mem_WOf.1 hw
      rw [Mw_eq_of_comp D hq.comp_Zs, Mw_mulVec_eq_Z]
      exact hq.2.2 _
  rw [hy, map_smul, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (Real.exp_pos _).ne'

/-! ### 5. The set of good frames and the builder with the Hodge generator constructed -/

/-- **the deck-saturated set of good frames**: the points of `TW D` all of whose deck translates
satisfy the frame conditions `NFrame D` -/
def TN (D : I.CoordData dw dq) : Set I.G.Mt :=
  {p | p ∈ TW D ∧ ∀ γ : I.G.Γ, NFrame D (γ • p)}

lemma smul_mem_TN {D : I.CoordData dw dq} (γ₀ : I.G.Γ) (p : I.G.Mt) (hp : p ∈ TN D) :
    γ₀ • p ∈ TN D :=
  ⟨smul_mem_TW γ₀ p hp.1, fun γ => by
    have := hp.2 (γ * γ₀)
    rwa [mul_smul] at this⟩

lemma TN_subset_TW (D : I.CoordData dw dq) : TN D ⊆ TW D := fun _ h => h.1

lemma nframe_of_mem_TN {D : I.CoordData dw dq} {p : I.G.Mt} (hp : p ∈ TN D) : NFrame D p := by
  simpa using hp.2 1

/-- almost every point lies in `TN`, from the fields `hW` (plane equivariance) and the frame
conditions `hF` of the stage (the deck group is countable, the lift is deck invariant) -/
theorem ae_mem_TN {D : I.CoordData dw dq} {η : Measure (unitAreaLocus A)}
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw D (Zs D p) *ᵥ u) = Mw D (Zs D (γ • p)) *ᵥ u')
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame D p) : ∀ᵐ p ∂(I.G.lift η), p ∈ TN D := by
  filter_upwards [ae_mem_TW hW, ae_all_iff.2 fun γ : I.G.Γ => I.ae_deck_of_ae η γ hF]
    with p h1 h2
  exact ⟨h1, h2⟩

end Sheets717Hodge
end Thm18
end RationalBilliards
