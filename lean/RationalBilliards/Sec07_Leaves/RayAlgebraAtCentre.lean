/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.F77_Coordinates

/-!
# The ray algebra at the centre of a stage

For Lemma 7.17: when the kernel of the projection to `(r, α)` is trivial, the coefficient `B` of
the field `(0, 1, B, D)` is a measurable function of the ray (`RayStage.xi0Ray`, `xi0Ray_spec`);
the origin, the coordinates (7.7) and the coset index do not change along horocycles (`Zs_uSL`,
`PsiN_uSL`, `qcP_uSL`). Paper: tex 2662–2830, 2709–2830, 2803–2805, 2735, 2799–2800.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported

namespace RationalBilliards
namespace RayStage

set_option linter.unusedSectionVars false

open LabelMeas StratumExp ExperimentCore

section XiSelect

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] [MeasurableSpace Q] [BorelSpace Q]

/-- the fields of the ray algebra whose projection to `(r, α)` is `(0, 1)` -/
def fieldsB (Θ : Measure (ℝ × ℝ × Q)) : Set (ℝ × ℝ × ℝ × Q) :=
  rayAlgebra Θ ∩ {F | prRA F = ((0 : ℝ), (1 : ℝ))}

theorem zeroRep_fieldsB (Θ : Ω → Measure (ℝ × ℝ × Q)) [∀ x, IsFiniteMeasureOnCompacts (Θ x)]
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun x => ∫ z, f z ∂(Θ x)) :
    ZeroRep fun x => fieldsB (Θ x) := by
  obtain ⟨φ, hφ0, hdet⟩ := exists_determining_seq (E := ℝ × ℝ × Q)
  obtain ⟨qe, hqe⟩ := exists_surjective_nat ℚ
  have h1 : ZeroRep fun x => rayAlgebra (Θ x) :=
    ZeroRep.of_countable (ι := Unit) (fun _ x F => fieldViol (Θ x) φ qe F)
      (fun _ x => continuous_fieldViol (Θ x) φ qe) (fun _ F => measurable_fieldViol Θ hΘm φ qe F)
      (fun x F => by
        simp only [forall_const]
        exact (fieldViol_eq_zero_iff (Θ x) φ hφ0 hdet hqe F).symm)
  have h2 : ZeroRep fun _ : Ω => {F : ℝ × ℝ × ℝ × Q | prRA F = ((0 : ℝ), (1 : ℝ))} :=
    ZeroRep.of_countable (ι := Unit) (fun _ _ F => ‖prRA F - ((0 : ℝ), (1 : ℝ))‖)
      (fun _ _ => (continuous_prRA.sub continuous_const).norm) (fun _ _ => measurable_const)
      (fun x F => by simp only [forall_const, norm_eq_zero, sub_eq_zero]; rfl)
  exact h1.inter h2

/-- the set of centers where some field of `fieldsB` has `B < c` -/
def setLt (Θ : Ω → Measure (ℝ × ℝ × Q)) (c : ℝ) : Set Ω :=
  {x | (fieldsB (Θ x) ∩ {F | F.2.2.1 < c}).Nonempty}

theorem measurableSet_setLt (Θ : Ω → Measure (ℝ × ℝ × Q)) [∀ x, IsFiniteMeasureOnCompacts (Θ x)]
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun x => ∫ z, f z ∂(Θ x)) (c : ℝ) :
    MeasurableSet (setLt Θ c) :=
  (zeroRep_fieldsB Θ hΘm).measurableSet_inter_nonempty_of_isOpen
    (isOpen_lt (continuous_fst.comp (continuous_snd.comp continuous_snd)) continuous_const)

open Classical in
/-- **the coefficient `B` of the field `(0, 1, B, D)`, read measurably**: the infimum of the
coefficients `B` of the fields of the ray algebra projecting to `(0, 1)` (computed through
rationals; `0` if there is none) -/
noncomputable def xi0Ray (Θ : Ω → Measure (ℝ × ℝ × Q)) (x : Ω) : ℝ :=
  (⨅ c : ℚ, if x ∈ setLt Θ c then (((c : ℝ) : EReal)) else ⊤).toReal

open Classical in
theorem measurable_xi0Ray (Θ : Ω → Measure (ℝ × ℝ × Q)) [∀ x, IsFiniteMeasureOnCompacts (Θ x)]
    (hΘm : ∀ f : C_c(ℝ × ℝ × Q, ℝ), Measurable fun x => ∫ z, f z ∂(Θ x)) :
    Measurable (xi0Ray Θ) := by
  refine Measurable.ereal_toReal (Measurable.iInf fun c => ?_)
  exact Measurable.ite (measurableSet_setLt Θ hΘm c) measurable_const measurable_const

open Classical in
/-- if all fields projecting to `(0, 1)` have the same coefficient `b`, `xi0Ray` reads it -/
theorem xi0Ray_eq {Θ : Ω → Measure (ℝ × ℝ × Q)} {x : Ω} {b : ℝ} {F0 : ℝ × ℝ × ℝ × Q}
    (hF0 : F0 ∈ fieldsB (Θ x)) (hb : F0.2.2.1 = b) (huniq : ∀ F ∈ fieldsB (Θ x), F.2.2.1 = b) :
    xi0Ray Θ x = b := by
  have hmem : ∀ c : ℝ, x ∈ setLt Θ c ↔ b < c := by
    intro c
    constructor
    · rintro ⟨F, hF, hFc⟩
      rw [← huniq F hF]; exact hFc
    · intro hc
      exact ⟨F0, hF0, by show F0.2.2.1 < c; rw [hb]; exact hc⟩
  have key : (⨅ c : ℚ, if x ∈ setLt Θ c then (((c : ℝ) : EReal)) else ⊤) = (b : EReal) := by
    apply le_antisymm
    · refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
      obtain ⟨q, hq1, hq2⟩ := EReal.lt_iff_exists_rat_btwn.1 he
      refine (iInf_le _ q).trans ?_
      have hq : x ∈ setLt Θ (q : ℝ) := (hmem q).2 (EReal.coe_lt_coe_iff.1 hq1)
      simp only [hq, ↓reduceIte]
      exact hq2.le
    · refine le_iInf fun c => ?_
      split_ifs with h
      · exact EReal.coe_le_coe_iff.2 ((hmem c).1 h).le
      · exact le_top
  rw [xi0Ray, key, EReal.toReal_coe]

/-- **`hB` from the triviality of the kernel**: if the ray algebra has no nonzero field with
`(r, α) = (0, 0)` (the hypothesis `hker` of Lemma 7.17, derived at the stage from discreteness of
`J_x`), the coefficient `B` of every field `(0, 1, B, D)` is `xi0Ray`. -/
theorem xi0Ray_spec {Θ : Ω → Measure (ℝ × ℝ × Q)} [∀ x, IsFiniteMeasureOnCompacts (Θ x)] {x : Ω}
    (hker : ∀ (b : ℝ) (d : Q), ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (Θ x) → b = 0 ∧ d = 0)
    {b : ℝ} {d : Q} (hF : ((0 : ℝ), (1 : ℝ), b, d) ∈ rayAlgebra (Θ x)) : b = xi0Ray Θ x := by
  refine (xi0Ray_eq (F0 := ((0 : ℝ), (1 : ℝ), b, d)) ⟨hF, rfl⟩ rfl fun F hF' => ?_).symm
  obtain ⟨hFa, hFp⟩ := hF'
  obtain ⟨r, α, b', d'⟩ := F
  simp only [mem_ofPred_eq, prRA_apply, Prod.mk.injEq] at hFp
  obtain ⟨rfl, rfl⟩ := hFp
  have hsub : ((0 : ℝ), (1 : ℝ), b', d') - ((0 : ℝ), (1 : ℝ), b, d) ∈ rayAlgSub (Θ x) :=
    (rayAlgSub (Θ x)).sub_mem hFa hF
  have e : ((0 : ℝ), (1 : ℝ), b', d') - ((0 : ℝ), (1 : ℝ), b, d) =
      ((0 : ℝ), (0 : ℝ), b' - b, d' - d) := by
    simp only [Prod.mk_sub_mk, sub_self]
  rw [e] at hsub
  have := (hker _ _ hsub).1
  show b' = b
  linarith

end XiSelect

end RayStage

namespace Thm18
namespace RayStage

set_option linter.unusedSectionVars false

open Dynamics Moduli GeomCoords StratumInputs LabelMeas StratumExp ExperimentCore
open Centered LabelMeas Units2 SectionToBox Glue18 Meas77 RaysV3
open _root_.RationalBilliards.RayStage (xi0Ray measurable_xi0Ray xi0Ray_spec)

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-! ### 2. `htime` in the coordinates (7.7) -/

/-- `a_s` shifts the time coordinate of (7.7) -/
lemma aSL_smul_PsiN' (D : I.CoordData dw dq) (q : I.G.Mt) (s h t : ℝ) (z : Fin dq → ℝ)
    (u : Fin (dw + 1) → ℝ) :
    SL2.aSL s • PsiN D q ((h, t, z), u) = PsiN D q ((h + s, t, z), u) := by
  simp only [PsiN]
  rw [← mul_smul, SL2.aSL_mul, add_comm s h]

/-- the first row of a point in the coordinates (7.7) -/
lemma dev_fst_PsiN {D : I.CoordData dw dq} {p : I.G.Mt} (hp : NFrame D p) (h t : ℝ)
    (z : Fin dq → ℝ) (u : Fin (dw + 1) → ℝ) :
    (I.G.dev (PsiN D p ((h, t, z), u))).1 =
      Real.exp h • ((I.G.dev (Zs D p)).1 + D.Z (Zs D p) *ᵥ cz t z u) := by
  simp only [PsiN]
  rw [I.G.dev_aSL, dev_shift hp.complete_Zs (hp.perp_Zs _)]

lemma comp_PsiN_complete {D : I.CoordData dw dq} {p : I.G.Mt} (hp : NFrame D p)
    (x : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ)) :
    I.G.comp (PsiN D p x) ∈ I.G.completeC := by
  simp only [PsiN]
  exact comp_aSL_complete (by rw [comp_shift hp.complete_Zs]; exact hp.complete_Zs) _

/-! ### 3. `R_{ι_Q v}` in the coordinates (7.7) (for `hflow`) -/

/-- **A relative translation along `Q` in the coordinates (7.7)**: `R_{ι_Q v}` is
`(h, t, z, u) ↦ (h, t, z + e^{-h} v, u)` (the first row of `a_h X` is `e^h` times that of `X`). -/
theorem Rwc_PsiN {D : I.CoordData dw dq} {p : I.G.Mt} (hp : NFrame D p) {v : Fin dq → ℝ}
    (hv : D.ιQ *ᵥ v ∈ I.G.V.K) (h t : ℝ) (z : Fin dq → ℝ) (u : Fin (dw + 1) → ℝ) :
    I.G.Rwc (D.ιQ *ᵥ v) (PsiN D p ((h, t, z), u)) =
      PsiN D p ((h, t, z + Real.exp (-h) • v), u) := by
  have hc := comp_PsiN_complete hp ((h, t, z), u)
  have hc' := comp_PsiN_complete hp ((h, t, z + Real.exp (-h) • v), u)
  have hcomp : ∀ x y : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ), x.1.1 = y.1.1 →
      I.G.comp (PsiN D p x) = I.G.comp (PsiN D p y) := by
    intro x y hxy
    simp only [PsiN, I.G.comp_a, comp_shift hp.complete_Zs, hxy]
  rw [I.G.Rwc_of_complete hc]
  obtain ⟨h1, h2⟩ := I.G.Rw_spec hc hv
  refine (I.G.eq_of_dev_fst_eq hc' (by rw [h1]; exact hcomp _ _ rfl) ?_)
  have hk : Real.exp h • Real.exp (-h) • (D.ιQ *ᵥ v) = D.ιQ *ᵥ v := by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  rw [h2, dev_fst_PsiN hp, dev_fst_PsiN hp, Z_cz, Z_cz, Matrix.mulVec_add, Matrix.mulVec_smul]
  simp only [smul_add, hk]
  abel

/-! ### 5. `hUfree` for the stage coordinates and the coset index -/

/-- the normalizing time is unchanged by horocycles (the second row is) -/
lemma nrm_uSL (s : ℝ) (p : I.G.Mt) : nrm I (SL2.uSL s • p) = nrm I p := by
  simp only [nrm, I.G.dev_uSL]

/-- the normalized center moves by a horocycle inside its component: same component, first row
moved along the second row -/
lemma comp_Z0_uSL (s : ℝ) (p : I.G.Mt) : I.G.comp (Z0 I (SL2.uSL s • p)) = I.G.comp (Z0 I p) := by
  simp only [Z0, nrm_uSL, I.G.comp_a, I.G.comp_u]

lemma dev_Z0_uSL (s : ℝ) (p : I.G.Mt) :
    I.G.dev (Z0 I (SL2.uSL s • p)) = ((I.G.dev (Z0 I p)).1 +
      (Real.exp (nrm I p) * s * Real.exp (nrm I p)) • (I.G.dev (Z0 I p)).2,
      (I.G.dev (Z0 I p)).2) := by
  rw [Z0, Z0, nrm_uSL, I.G.dev_aSL, I.G.dev_uSL, I.G.dev_aSL]
  refine Prod.ext ?_ rfl
  simp only [smul_add, smul_smul]
  congr 2
  rw [mul_assoc _ (Real.exp _), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one,
    mul_comm]

/-- **The origin of the coordinates (7.7) is unchanged by horocycles**: `u_s` moves the
normalized center along the second row `y ∈ W⁺`, which the projection killing `W⁺` removes. -/
lemma Zs_uSL (D : I.CoordData dw dq) {p : I.G.Mt} (hF : D.Full (Z0 I p)) (s : ℝ) :
    Zs D (SL2.uSL s • p) = Zs D p := by
  have hc := comp_Z0_uSL (I := I) s p
  have hZ : D.Z (Z0 I (SL2.uSL s • p)) = D.Z (Z0 I p) := D.Z_eq_of_comp hc
  have hL : D.Lm (Z0 I (SL2.uSL s • p)) = D.Lm (Z0 I p) := by
    simp only [StratumInputs.CoordData.Lm, hZ]
  have key : ∀ c : ℝ, D.Z (Z0 I p) *ᵥ (D.Lm (Z0 I p) *ᵥ (c • (I.G.dev (Z0 I p)).2)) =
      c • (I.G.dev (Z0 I p)).2 := by
    intro c
    rw [← D.Z_cy (Z0 I p), Matrix.mulVec_smul, D.Lm_Z_mulVec hF, Matrix.mulVec_smul]
  unfold Zs GeomCoords.shift
  rw [hc, hZ, hL, dev_Z0_uSL]
  refine congrArg (I.G.Φ (I.G.comp (Z0 I p)))
    (congrArg (secInv I (I.G.comp (Z0 I p)) *ᵥ ·) ?_)
  rw [Matrix.mulVec_add, Matrix.mulVec_add, key]
  module

/-- **The coordinates (7.7) are unchanged by horocycles** at a center with a direct frame. -/
lemma PsiN_uSL (D : I.CoordData dw dq) {p : I.G.Mt} (hF : D.Full (Z0 I p)) (s : ℝ) :
    PsiN D (SL2.uSL s • p) = PsiN D p := by
  funext x
  simp only [PsiN, Zs_uSL D hF s]

/-- **The coset index is unchanged by horocycles**, for a projection family constant on
components that kills the second row at the normalized center. -/
lemma qcP_uSL {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q') {p : I.G.Mt}
    (hPy : Pf (Z0 I p) *ᵥ (I.G.dev (Z0 I p)).2 = 0) (s : ℝ) :
    qcP Pf (SL2.uSL s • p) = qcP Pf p := by
  simp only [qcP]
  rw [comp_Z0_uSL, hPc _ _ (comp_Z0_uSL s p), dev_Z0_uSL]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hPy, smul_zero, add_zero]

end RayStage
end Thm18
end RationalBilliards
