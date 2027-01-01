/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.L717_Recentering
import RationalBilliards.Sec07_Leaves.L717_GlobalLift
import RationalBilliards.Sec11_Relative.WalkAndLabels

/-!
# Lemma 7.17 for the centred coordinates of a stage

The coordinates (7.7) at a point, centred by the recentering (7.8) (tex 2662–2707). The chart facts
(`stageCF`) and the ray facts (`stageRF`) from which Lemma 7.17 is proved hold for them, and are
transported by a change of coordinates in the group `𝒢` that fixes the origin.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal MatrixGroups Matrix CompactlySupported BoundedContinuousFunction

namespace RationalBilliards
namespace Thm18
namespace Stage717

set_option linter.unusedSectionVars false

open Dynamics Moduli GeomCoords StratumInputs StageForecastV3 LabelMeas StratumExp ExperimentCore
open Centered Units2 SectionToBox Glue18 Meas77 RaysV3 BackwardMoments
open _root_.RationalBilliards.Ray717E Thm18.Ray717E SheetInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-! ### 1. Transport of the slice agreements under an element of `𝒢` -/

section Transport

variable (I)
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [MeasurableSpace Q] [BorelSpace Q]

omit [IsAbelianStratum g κ A] in
/-- the time slice of a conjugated field: `α (a t + b) + (a B - α b) = a (α t + B)` -/
lemma slice_adN (gp : StageForecastV3.GPar Q) (F : ℝ × ℝ × ℝ × Q) (x : ℝ × ℝ × Q) :
    (adN (DPar.ofG gp) F).2.1 * (gp • x).2.1 + (adN (DPar.ofG gp) F).2.2.1 =
      gp.1.2.1 * (F.2.1 * x.2.1 + F.2.2.1) := by
  rw [GPar.smul_def]
  simp only [adN, DPar.ofG, gAct]
  ring

/-- **`SliceAgree1` is transported by a change of coordinates in `𝒢` fixing the lift of `u`**:
if `Ψ' (x, u) = Ψ (g x, A u)` and `Ψ` has the slice agreement for every field `(1, α, B, D)`,
so has `Ψ'` (the conjugated field `adN g F` has the slice `a (α t + B) = 0`). -/
theorem sliceAgree1_of_recenter {w : ℕ} {Ψ Ψ' : (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt}
    (gp : StageForecastV3.GPar Q) (Au : (Fin w → ℝ) → Fin w → ℝ)
    (hΨ : ∀ v u, Ψ' (v, u) = Ψ (gp • v, Au u))
    (h : ∀ F' : ℝ × ℝ × ℝ × Q, F'.1 = 1 → SliceAgree1 I Ψ F') {F : ℝ × ℝ × ℝ × Q}
    (hF : F.1 = 1) : SliceAgree1 I Ψ' F := by
  intro x u hs
  have hs' : (adN (DPar.ofG gp) F).2.1 * (gp • x).2.1 + (adN (DPar.ofG gp) F).2.2.1 = 0 := by
    rw [slice_adN, hs, mul_zero]
  obtain ⟨z, hz, heq⟩ := h (adN (DPar.ofG gp) F) hF (gp • x) (Au u) hs'
  refine ⟨z, hz, ?_⟩
  rw [hΨ, hΨ, heq, ← dAct_ofG, ← dAct_ofG, gAct_fieldFlow_adN]

/-- **`SliceAgree0` is transported by a change of coordinates in `𝒢` fixing the lift of `u`**
(the constant `c` becomes `c e^{-r}`). -/
theorem sliceAgree0_of_recenter {w : ℕ} (ιQ : Q →ₗ[ℝ] (Fin I.G.V.dV → ℝ))
    {Ψ Ψ' : (ℝ × ℝ × Q) × (Fin w → ℝ) → I.G.Mt}
    (gp : StageForecastV3.GPar Q) (Au : (Fin w → ℝ) → Fin w → ℝ)
    (hΨ : ∀ v u, Ψ' (v, u) = Ψ (gp • v, Au u))
    (h : ∀ F' : ℝ × ℝ × ℝ × Q, F'.1 = 0 → F'.2.1 = 1 → SliceAgree0 I ιQ Ψ F')
    {F : ℝ × ℝ × ℝ × Q} (hF0 : F.1 = 0) (hF1 : F.2.1 = 1) : SliceAgree0 I ιQ Ψ' F := by
  intro x u hs
  have hs' : (gp • x).2.1 + (adN (DPar.ofG gp) F).2.2.1 = 0 := by
    have := slice_adN gp F x
    simp only [adN, hF1, one_mul] at this ⊢
    rw [this, hs, mul_zero]
  obtain ⟨c, hc, hL⟩ := h (adN (DPar.ofG gp) F) hF0 hF1 (gp • x) (Au u) hs'
  refine ⟨c * Real.exp (-gp.1.1), mul_ne_zero hc (Real.exp_pos _).ne', fun L => ?_⟩
  have e : (c * L) • (adN (DPar.ofG gp) F).2.2.2 = (c * Real.exp (-gp.1.1) * L) • F.2.2.2 := by
    simp only [adN, hF0, zero_smul, add_zero]
    show (c * L) • (Real.exp (-gp.1.1) • F.2.2.2) = _
    rw [smul_smul]
    congr 1; ring
  rw [hΨ, hΨ, ← e, hL, ← dAct_ofG, ← dAct_ofG, gAct_fieldFlow_adN]

end Transport

/-! ### 2. The centred coordinates -/

/-- **the element of `𝒢` recentering (7.8) at the point with coordinates `(h₀, t₀, z₀)`**, with
the generator `v` itself (`c = 1`, `w = 0`, tex 2694–2697): `(h', t', z') ↦ (h' + h₀,
e^{-h₀} t' + t₀, e^{-h₀} z' + z₀)`, the inverse of `h' = h - h₀, t' = e^{h₀}(t - t₀),
z' = e^{h₀}(z - z₀)`. -/
noncomputable def cenG {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (x : ℝ × ℝ × Q) :
    StageForecastV3.GPar Q :=
  ⟨(x.1, Real.exp (-x.1), x.2.1, x.2.2), (Real.exp_pos _).ne'⟩

lemma cenG_smul {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (x y : ℝ × ℝ × Q) :
    cenG x • y = (y.1 + x.1, Real.exp (-x.1) * y.2.1 + x.2.1, Real.exp (-x.1) • y.2.2 + x.2.2) :=
  rfl

lemma cenG_smul_zero {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (x : ℝ × ℝ × Q) :
    cenG x • (0 : ℝ × ℝ × Q) = x := by
  rw [cenG_smul]
  obtain ⟨h, t, z⟩ := x
  simp

/-- **The centred coordinates of the stage** ("For almost every center, use its centered ray",
tex 2711): the coordinates (7.7) of the enlarged coset of `p` (`PsiN`, origin the canonical point
`Z₀`), composed with the recentering (7.8) at the coordinates `coordsN D p` of `p` itself, with
the free basis `M` (`N = 1`): `u = u₀ + e^{-h₀} u'`. -/
noncomputable def PsiC (D : I.CoordData dw dq) (p : I.G.Mt) :
    (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt := fun x =>
  PsiN D p (cenG (coordsN D p).1 • x.1, Real.exp (-(coordsN D p).1.1) • x.2 + (coordsN D p).2)

/-- **`hcen`: the centred coordinates are centred at `p`** (tex 2711) -/
theorem PsiC_zero {D : I.CoordData dw dq} {p : I.G.Mt} (hp : NFrame D p) :
    PsiC D p (0, 0) = p := by
  simp only [PsiC, cenG_smul_zero, smul_zero, zero_add]
  exact PsiN_coordsN hp

/-- the scalar linear map `c • id` has nonzero determinant for `c ≠ 0` -/
lemma det_smul_id_ne {w : ℕ} {c : ℝ} (hc : c ≠ 0) :
    LinearMap.det (c • LinearMap.id : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) ≠ 0 := by
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
  exact pow_ne_zero _ hc

/-- **two recenterings of the same coordinates are recentered from each other** -/
theorem recentered_of_two {M : Type*} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [MeasurableSpace Q]
    {w : ℕ} {Ψ Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M} (g₁ g₂ : StageForecastV3.GPar Q) {a₁ a₂ : ℝ}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (c₁ c₂ : Fin w → ℝ)
    (h₁ : ∀ v u, Ψ₁ (v, u) = Ψ (g₁ • v, a₁ • u + c₁))
    (h₂ : ∀ v u, Ψ₂ (v, u) = Ψ (g₂ • v, a₂ • u + c₂)) : Recentered Ψ₁ Ψ₂ := by
  refine ⟨g₂⁻¹ * g₁, (a₂⁻¹ * a₁) • LinearMap.id, fun _ => a₂⁻¹ • (c₁ - c₂),
    det_smul_id_ne (mul_ne_zero (inv_ne_zero ha₂) ha₁), measurable_const, fun v u => ?_⟩
  rw [h₁, h₂, mul_smul, smul_inv_smul]
  have e : a₂ • ((a₂⁻¹ * a₁) • LinearMap.id (R := ℝ) (M := Fin w → ℝ) u + a₂⁻¹ • (c₁ - c₂)) +
      c₂ = a₁ • u + c₁ := by
    simp only [LinearMap.id_apply, smul_add, smul_smul, ← mul_assoc, mul_inv_cancel₀ ha₂,
      one_mul, one_smul]
    abel
  exact congrArg (fun y => Ψ (g₁ • v, y)) e.symm

/-- **`hrec` for the centred coordinates**: two points of one enlarged coset (with the frame
conditions at the first) have centred coordinates related by (7.8) -/
theorem recentered_PsiC {D : I.CoordData dw dq}
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p') {p p' : I.G.Mt}
    (hp : SlicePL.GoodF D Pf p) (hq : qcP Pf p' = qcP Pf p) :
    Recentered (PsiC D p) (PsiC D p') := by
  have he := SlicePL.PsiN_eq_of_qcP hPc hp hq
  refine recentered_of_two (Ψ := PsiN D p) (Ψ₁ := PsiC D p) (Ψ₂ := PsiC D p')
    (cenG (coordsN D p).1) (cenG (coordsN D p').1)
    (Real.exp_pos (-(coordsN D p).1.1)).ne' (Real.exp_pos (-(coordsN D p').1.1)).ne'
    (coordsN D p).2 (coordsN D p').2
    (fun v u => rfl) (fun v u => ?_)
  simp only [PsiC, he]

/-- **`hag1` pointwise: the slice agreement of `g_1` with `a_1 R_z` in the centred coordinates**,
for every vector `F = (1, α, B, D)` (from `sliceAgree1_PsiN` for the conjugated field,
`sliceAgree1_of_recenter`).  Hypotheses (D) as in `sliceAgree1_PsiN`. -/
theorem sliceAgree1_PsiC {D : I.CoordData dw dq} {p : I.G.Mt} (hp : NFrame D p)
    (hQK : ∀ v, D.ιQ *ᵥ v ∈ I.G.V.K) {F : ℝ × ℝ × ℝ × (Fin dq → ℝ)} (hF : F.1 = 1) :
    SliceAgree1 I (PsiC D p) F := by
  refine sliceAgree1_of_recenter I (cenG (coordsN D p).1)
    (fun u => Real.exp (-(coordsN D p).1.1) • u + (coordsN D p).2) (fun v u => rfl)
    (fun F' hF' => ?_) hF
  obtain ⟨r, α, B, d⟩ := F'
  simp only at hF'
  subst hF'
  exact sliceAgree1_PsiN hp hQK

/-- **`hag0` pointwise: the slice agreement of `g_L` with `R_{ι_Q (c L D)}` in the centred
coordinates**, for every vector `F = (0, 1, B, D)` (`sliceAgree0_PsiN`, `sliceAgree0_of_recenter`).
-/
theorem sliceAgree0_PsiC {D : I.CoordData dw dq} {p : I.G.Mt} (hp : NFrame D p)
    (hQK : ∀ v, D.ιQ *ᵥ v ∈ I.G.V.K) {F : ℝ × ℝ × ℝ × (Fin dq → ℝ)} (hF0 : F.1 = 0)
    (hF1 : F.2.1 = 1) : SliceAgree0 I D.ιQ.mulVecLin (PsiC D p) F := by
  refine sliceAgree0_of_recenter I D.ιQ.mulVecLin (cenG (coordsN D p).1)
    (fun u => Real.exp (-(coordsN D p).1.1) • u + (coordsN D p).2) (fun v u => rfl)
    (fun F' hF0' hF1' => ?_) hF0 hF1
  obtain ⟨r, α, B, d⟩ := F'
  simp only at hF0' hF1'
  subst hF0' hF1'
  exact sliceAgree0_PsiN hp hQK

/-- the `(t, z)`-coordinates of the normalized point are unchanged by horocycles: `u_s` moves the
normalized first row along `y`, whose coordinate vector `cy` has no `(t, z)`-component -/
lemma cOf_uSL_inr (D : I.CoordData dw dq) {p : I.G.Mt} (hF : D.Full (Z0 I p)) (s : ℝ)
    (j : Unit ⊕ Fin dq) : cOf D (SL2.uSL s • p) (Sum.inr j) = cOf D p (Sum.inr j) := by
  have hc := RayStage.comp_Z0_uSL (I := I) s p
  have hL : D.Lm (Z0 I (SL2.uSL s • p)) = D.Lm (Z0 I p) := by
    simp only [StratumInputs.CoordData.Lm, D.Z_eq_of_comp hc]
  have hy : D.Lm (Z0 I p) *ᵥ (I.G.dev (Z0 I p)).2 = StratumInputs.CoordData.cy := by
    rw [← D.Z_cy (Z0 I p), D.Lm_Z_mulVec hF]
  simp only [cOf, hL, RayStage.dev_Z0_uSL, Matrix.mulVec_add, Matrix.mulVec_smul, hy,
    Pi.add_apply, Pi.smul_apply]
  simp [StratumInputs.CoordData.cy]

/-- the coordinates `(h, t, z)` of a point in the chart of its coset are unchanged by `u_s` -/
lemma coordsN_uSL_fst (D : I.CoordData dw dq) {p : I.G.Mt} (hF : D.Full (Z0 I p)) (s : ℝ) :
    (coordsN D (SL2.uSL s • p)).1 = (coordsN D p).1 := by
  simp only [coordsN, RayStage.nrm_uSL, cOf_uSL_inr D hF]

/-- **`u_s` acts within the free directions of the centred coordinates** (tex 2737: "Since `U`
acts within the free directions"): a translation of `u` by a constant. -/
theorem PsiC_uSL (D : I.CoordData dw dq) {p : I.G.Mt} (hF : D.Full (Z0 I p)) (s : ℝ)
    (v : ℝ × ℝ × (Fin dq → ℝ)) (u : Fin (dw + 1) → ℝ) :
    PsiC D p (v, u) = PsiC D (SL2.uSL s • p) (v, u + Real.exp ((coordsN D p).1.1) •
      ((coordsN D p).2 - (coordsN D (SL2.uSL s • p)).2)) := by
  simp only [PsiC, RayStage.PsiN_uSL D hF s, coordsN_uSL_fst D hF s]
  have e : Real.exp (-(coordsN D p).1.1) • (u + Real.exp ((coordsN D p).1.1) •
      ((coordsN D p).2 - (coordsN D (SL2.uSL s • p)).2)) + (coordsN D (SL2.uSL s • p)).2 =
      Real.exp (-(coordsN D p).1.1) • u + (coordsN D p).2 := by
    rw [smul_add, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
    abel
  rw [e]

/-! ### 3. The centred coordinates of the stage, almost surely -/

/-- **the centred stage coordinates**: at a point `q` of the cover, the centred coordinates of the
coordinate data of the label of `q` -/
noncomputable def PsiCL (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (q : I.G.Mt) :
    (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt :=
  PsiC (D (lab (I.G.pr q))) q

variable {η : Measure (unitAreaLocus A)} {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}

/-- **`hcen` for the stage** (tex 2711): at almost every center of the label, the centred
coordinates send the origin to the center. Hypotheses (D): `hlab` (a.e. center has label `η`,
Definition 2.4), `hF` (the frame conditions, `StageFrames.hF`). -/
theorem hcen_PsiCL (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame (D η) p) :
    ∀ᵐ p ∂(I.G.lift η), ∃ u, PsiCL D lab p (0, u) = p := by
  filter_upwards [hlab, hF] with p h1 h2
  exact ⟨0, by rw [PsiCL, h1]; exact PsiC_zero h2⟩

/-- **`hag1` for the stage**: for every family of measures and every vector `F` with `F.1 = 1`
(not only for fields of the ray algebra). Hypotheses (D): `hlab`, `hF`, `hQK` (the frame of `Q`
lies in `K`). -/
theorem hag1_PsiCL (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame (D η) p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (Θ : I.G.Mt → Measure (ℝ × ℝ × (Fin dq → ℝ))) :
    ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × (Fin dq → ℝ), F.1 = 1 → F ∈ rayAlgebra (Θ p) →
      SliceAgree1 I (PsiCL D lab p) F := by
  filter_upwards [hlab, hF] with p h1 h2 F hF1 _
  rw [PsiCL, h1]
  exact sliceAgree1_PsiC h2 hQK hF1

/-- **`hag0` for the stage**, with `ι_Q = (D η).ιQ`.  Hypotheses as in `hag1_PsiCL`. -/
theorem hag0_PsiCL (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame (D η) p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (Θ : I.G.Mt → Measure (ℝ × ℝ × (Fin dq → ℝ))) :
    ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × (Fin dq → ℝ), F.1 = 0 → F.2.1 = 1 →
      F ∈ rayAlgebra (Θ p) → SliceAgree0 I (D η).ιQ.mulVecLin (PsiCL D lab p) F := by
  filter_upwards [hlab, hF] with p h1 h2 F hF0 hF1 _
  rw [PsiCL, h1]
  exact sliceAgree0_PsiC h2 hQK hF0 hF1

/-- **`hUfree` for the centred stage coordinates and the coset index** (tex 2737): at almost every
center, `u_s` keeps the index `qcP Pf` and acts on the centred coordinates by a translation of `u`.
Hypotheses (D): the frames of the coordinate data are full and their spans are nested. -/
theorem hUfree_PsiCL [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hF : ∀ᵐ p ∂(I.G.lift η), (D η).Full (Z0 I p))
    (hP : ∀ᵐ p ∂(I.G.lift η), Pf (Z0 I p) = (D η).Mm (Z0 I p)) (s : ℝ) :
    ∀ᵐ p ∂(I.G.lift η), qcP Pf (SL2.uSL s • p) = qcP Pf p ∧
      ∃ (Au : (Fin (dw + 1) → ℝ) →ₗ[ℝ] (Fin (dw + 1) → ℝ))
        (bu : ℝ × ℝ × (Fin dq → ℝ) → Fin (dw + 1) → ℝ),
        LinearMap.det Au ≠ 0 ∧ Measurable bu ∧
        ∀ v u, PsiCL D lab p (v, u) = PsiCL D lab (SL2.uSL s • p) (v, Au u + bu v) := by
  filter_upwards [hlab, StratumInputs.ae_uSL_of_ae (I := I) η s hlab, hF, hP]
    with p h1 h2 h3 h4
  have hPy : Pf (Z0 I p) *ᵥ (I.G.dev (Z0 I p)).2 = 0 := by
    rw [h4, ← (D η).Z_cy (Z0 I p), (D η).Mm_Z_mulVec h3]
  refine ⟨RayStage.qcP_uSL hPc hPy s, LinearMap.id, fun _ => Real.exp ((coordsN (D η) p).1.1) •
    ((coordsN (D η) p).2 - (coordsN (D η) (SL2.uSL s • p)).2), by simp, measurable_const, ?_⟩
  intro v u
  simp only [PsiCL, h1, h2, LinearMap.id_apply]
  exact PsiC_uSL (D η) h3 s v u

omit [IsAbelianStratum g κ A] in
/-- an almost sure property of the points holds on almost every leaf through almost every point -/
lemma ae_leaf_of_ae {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B] {m : Measure Y}
    {π : Y → B} {β : Measure B} {κ' : B → Measure Y} (h : IsFiberDisintegration m π β κ')
    {P : Y → Prop} (hP : ∀ᵐ x ∂m, P x) : ∀ᵐ x ∂m, ∀ᵐ y ∂κ' (π x), P y := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  rw [h.measure_eq _ hNm] at hN0
  have hb : ∀ᵐ b ∂β, κ' b N = 0 := (lintegral_eq_zero_iff (h.measurable_leaf _ hNm)).1 hN0
  exact F77.ae_comp_of_ae_base h (hb.mono fun b hb => ae_iff.2 (measure_mono_null hNsub hb))

/-- **`hrec` for the centred stage coordinates** ((7.8) between two centers of one fiber, tex
2694–2708): for almost every center and almost every point of its leaf, the two centred charts
are recentered from each other (they are recenterings of the same chart (7.7) of the coset,
`SlicePL.PsiN_eq_of_qcP`).  Hypotheses (D): `I7` (G, Lemma 7.2 package), `GD` (G: standard Borel
components), `hPm`, `hPc` (`StageFrames`), `hlab`, `hG` (the good-coset conditions `GoodF`,
`StageFrames.hF` and `hP`). -/
theorem hrec_PsiCL [IsFiniteMeasure η] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) :
    ∀ᵐ p ∂(I.G.lift η), ∀ᵐ p' ∂(lcOf I (qcP Pf) η (qcP Pf p)),
      Recentered (PsiCL D lab p) (PsiCL D lab p') := by
  have := GD.stdCmp
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 η (measurable_qcP hPm))
  filter_upwards [hlab, hG, ae_leaf_of_ae hdis hlab] with p h1 h2 h3
  filter_upwards [h3, ae_leaf_fiber hdis p] with p' h4 h5
  rw [PsiCL, PsiCL, h1, h4]
  exact recentered_PsiC hPc h2 h5

/-! ### 4. The sheets need only cover the returns: `In717F` -/

section Enlarge

open In717Repair

omit [IsAbelianStratum g κ A] in
/-- **Enlarging the source set of a sheet by a set that the returns do not visit.**  If
`m (φ_j⁻¹ G₀ᶜ) = 0` for every `j`, the source set `U` of a sheet may be replaced by `U ∪ G₀ᶜ`:
the only field involving `U` is `lift_apply`, whose right side does not change. -/
noncomputable def enlargeU {Ω Y Z Ωd : Type*} [MeasurableSpace Ω] [TopologicalSpace Y]
    [MeasurableSpace Z] [TopologicalSpace Ωd] [MeasurableSpace Ωd] {m : Measure Ω}
    {ηd : Measure Ωd} {φ : ℕ → Ω → Y} {ρ : ℤ → Measure Z} {q : ℕ → Z → Ω} {qd : ℕ → Z → Ωd}
    {P : ℤ → Z → Z} {ξ ζn : ℕ → Z → ℝ} {ξ0 ζ0n : Ω → ℝ} {ξ0d : Ωd → ℝ} {e : ℕ → Ω → ℝ}
    {χ : Z → ℝ} {χ0 : Ω → ℝ} (S : ZeroOneSheetD m ηd φ ρ q qd P ξ ζn ξ0 ζ0n ξ0d e χ χ0)
    (G₀ : Set Y) (hG₀ : ∀ j, m (φ j ⁻¹' G₀ᶜ) = 0) :
    ZeroOneSheetD m ηd φ ρ q qd P ξ ζn ξ0 ζ0n ξ0d e χ χ0 :=
  { S with
    U := S.U ∪ G₀ᶜ
    lift_apply := fun j E hE => by
      rw [S.lift_apply j E hE]
      refine le_antisymm (measure_mono (inter_subset_inter_right _
        (preimage_mono subset_union_left))) ?_
      calc m (E ∩ φ j ⁻¹' (S.U ∪ G₀ᶜ))
          ≤ m (E ∩ φ j ⁻¹' S.U ∪ φ j ⁻¹' G₀ᶜ) := measure_mono fun y hy => by
            rcases hy.2 with h | h
            · exact Or.inl ⟨hy.1, h⟩
            · exact Or.inr h
        _ ≤ m (E ∩ φ j ⁻¹' S.U) + m (φ j ⁻¹' G₀ᶜ) := measure_union_le _ _
        _ = m (E ∩ φ j ⁻¹' S.U) := by rw [hG₀, add_zero] }

end Enlarge

variable (I) in
/-- **The centred rays are a measurable family off a null set** (D, tex 2710 "For almost every
center, use its centered ray `Θ`" and tex 2734-2739 "The algebra is measurable in the ray"): there
is a family `Θ'` with Borel integrals of compactly supported functions which agrees with the centred
rays at almost every centre.  Nothing is asked at the remaining centres (non-complete components,
bad frames), where the coordinates `Ψ p` and the chosen leaves are arbitrary. -/
def RayMeasAe (η : Measure (unitAreaLocus A)) {B : Type} [MeasurableSpace B]
    (qc : I.G.Mt → B) {n w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt) : Prop :=
  ∃ Θ' : I.G.Mt → Measure (ℝ × ℝ × (Fin n → ℝ)),
    (∀ f : C_c(ℝ × ℝ × (Fin n → ℝ), ℝ), Measurable fun p => ∫ z, f z ∂(Θ' p)) ∧
    ∀ᵐ p ∂(I.G.lift η), theta77 φ (Ψ p) (lcOf I qc η (qc p)) = Θ' p

/-- a family measurable at every centre is measurable off a null set -/
lemma RayMeasAe.of_measurable {η : Measure (unitAreaLocus A)} {B : Type} [MeasurableSpace B]
    {qc : I.G.Mt → B} {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt}
    (h : ∀ f : C_c(ℝ × ℝ × (Fin n → ℝ), ℝ),
      Measurable fun p => ∫ z, f z ∂(theta77 φ (Ψ p) (lcOf I qc η (qc p)))) :
    RayMeasAe I η qc φ Ψ :=
  ⟨_, h, Eventually.of_forall fun _ => rfl⟩

variable (I) in
/-- **The inputs of Lemma 7.17 with the sheets covering only the returns**.  All fields are those
of `In717E` (same classification and quotes) except the covering field and the measurability `hΘm`,
which is asked off a null set only (`RayMeasAe`): `hsheets0` asks that inner sheets cover `C ∩ G₀`
for every compact `C`, for one set `G₀` that the returns `φ_j` visit almost surely (`hG₀`), instead
of every compact set. Interface finding of `SheetInputs`: the sheet fields hold only at good
points, so covering every compact set forces every point of the cover to be good.  The paper's
argument uses the sheets only along late returns of a positive-mass event ("any event of positive
mass at index zero has images with mass bounded below in some inner sheet along a subsequence of
late returns", tex 2783–2785), which is what `hG₀` provides. -/
structure In717F (η : Measure (unitAreaLocus A)) {B : Type} [MeasurableSpace B]
    (qc : I.G.Mt → B) {n w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞)
    (Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt) : Type 1 where
  hm0 : I.G.lift η ≠ 0
  hΘm : RayMeasAe I η qc φ Ψ
  hUfree : ∀ s : ℝ, ∀ᵐ p ∂(I.G.lift η), qc (SL2.uSL s • p) = qc p ∧
    ∃ (Au : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ)) (bu : ℝ × ℝ × (Fin n → ℝ) → Fin w → ℝ),
      LinearMap.det Au ≠ 0 ∧ Measurable bu ∧
      ∀ v u, Ψ p (v, u) = Ψ (SL2.uSL s • p) (v, Au u + bu v)
  τd : I.G.Γ → B ≃ᵐ B
  hτd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), qc (γ • p) = τd γ (qc p)
  hdeckN : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η),
    ∃ (gd : DPar (Fin n → ℝ)) (Ad : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ))
      (bd : ℝ × ℝ × (Fin n → ℝ) → Fin w → ℝ), LinearMap.det Ad ≠ 0 ∧ Measurable bd ∧
      ∀ v u, γ • Ψ p (v, u) = Ψ (γ • p) (dAct gd v, Ad u + bd v)
  hcen : ∀ᵐ p ∂(I.G.lift η), ∃ u, Ψ p (0, u) = p
  hrec : ∀ᵐ p ∂(I.G.lift η), ∀ᵐ p' ∂(lcOf I qc η (qc p)), Recentered (Ψ p) (Ψ p')
  hag1 : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × (Fin n → ℝ), F.1 = 1 →
    F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) → SliceAgree1 I (Ψ p) F
  hdataPos : ∀ α : ℝ, 0 ≤ α → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin n → ℝ), Measurable Fv →
    (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) ∧
      prRA (Fv p) = (1, α) ∧
      ∀ F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))), prRA F = (1, α) → F = Fv p) →
    Nonempty (I.FieldOnePosDataB η α fun p => (Fv p).2.2.1)
  hdataNeg : ∀ α : ℝ, α < 0 → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin n → ℝ), Measurable Fv →
    (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) ∧
      prRA (Fv p) = (1, α) ∧
      ∀ F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))), prRA F = (1, α) → F = Fv p) →
    Nonempty (I.FieldOneNegDataB η α)
  ιQ : (Fin n → ℝ) →ₗ[ℝ] (Fin I.G.V.dV → ℝ)
  hιQ : Function.Injective ιQ
  hιQK : ∀ q, ιQ q ∈ I.G.V.K
  hQS : LinearMap.range ιQ ⊓ I.relStab η = ⊥
  hag0 : ∀ᵐ p ∂(I.G.lift η), ∀ F : ℝ × ℝ × ℝ × (Fin n → ℝ), F.1 = 0 → F.2.1 = 1 →
    F ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) → SliceAgree0 I ιQ (Ψ p) F
  ξ0 : I.G.Mt → ℝ
  hξ0 : Measurable ξ0
  hB : ∀ᵐ p ∂(I.G.lift η), (∀ (b : ℝ) (d : Fin n → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) →
        b = 0 ∧ d = 0) →
    ∀ (b : ℝ) (d : Fin n → ℝ),
      (0, 1, b, d) ∈ rayAlgebra (theta77 φ (Ψ p) (lcOf I qc η (qc p))) → b = ξ0 p
  Y0 : Type
  Z0 : Type
  [tY0 : TopologicalSpace Y0]
  [mY0 : MeasurableSpace Y0]
  [mZ0 : MeasurableSpace Z0]
  φ0 : ℕ → I.G.Mt → Y0
  ρ0 : ℤ → Measure Z0
  q0 : ℕ → Z0 → I.G.Mt
  hq0 : ∀ j, Measurable (q0 j)
  qd0 : ℕ → Z0 → unitAreaLocus A
  P0 : ℤ → Z0 → Z0
  ξ : ℕ → Z0 → ℝ
  ζn : ℕ → Z0 → ℝ
  hξm : ∀ j, Measurable (ξ j)
  hζnm : ∀ j, Measurable (ζn j)
  ζ0n : I.G.Mt → ℝ
  hζ0 : Measurable ζ0n
  ξ0d : unitAreaLocus A → ℝ
  hξ0d : Measurable ξ0d
  e0 : ℕ → I.G.Mt → ℝ
  he0 : ∀ j, Measurable (e0 j)
  hdec0 : ∀ᵐ y ∂(I.G.lift η), Tendsto (fun j => e0 j y) atTop (𝓝 0)
  hret0 : In717Repair.ReturnsL (I.G.lift η) φ0
  χ : Z0 → ℝ
  χ0 : I.G.Mt → ℝ
  hχ0 : Measurable χ0
  G₀ : Set Y0
  hG₀ : ∀ j, I.G.lift η (φ0 j ⁻¹' G₀ᶜ) = 0
  hsheets0 : ∀ C : Set Y0, IsCompact C → ∃ (N : ℕ)
    (S : Fin N → In717Repair.ZeroOneSheetD (I.G.lift η) η φ0 ρ0 q0 qd0 P0 ξ ζn ξ0 ζ0n ξ0d e0 χ
      χ0), C ∩ G₀ ⊆ ⋃ i, (S i).U

attribute [instance] In717F.tY0 In717F.mY0 In717F.mZ0

/-- **`In717F` depends on the coordinates `Ψ` only off a null set.** -/
noncomputable def In717F.congr {η : Measure (unitAreaLocus A)} [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] (I7 : Sec7Inputs I.G)
    {B : Type} [MeasurableSpace B] [MeasurableEq B] {qc : I.G.Mt → B} (hqc : Measurable qc)
    {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ Ψ' : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt} (D : In717F I η qc φ Ψ)
    (h : ∀ᵐ p ∂(I.G.lift η), Ψ' p = Ψ p) : In717F I η qc φ Ψ' :=
  { D with
    hΘm := by
      obtain ⟨Θ', h1, h2⟩ := D.hΘm
      refine ⟨Θ', h1, ?_⟩
      filter_upwards [h, h2] with p e1 e2
      rw [e1, e2]
    hUfree := fun s => by
      filter_upwards [D.hUfree s, h, ae_uSL_of_ae η s h] with p ⟨h0, Au, bu, h1, h2, h3⟩ e1 e2
      exact ⟨h0, Au, bu, h1, h2, fun v u => by rw [e1, e2]; exact h3 v u⟩
    hdeckN := fun γ => by
      filter_upwards [D.hdeckN γ, h, I.ae_deck_of_ae η γ h] with p ⟨gd, Ad, bd, h1, h2, h3⟩ e1 e2
      exact ⟨gd, Ad, bd, h1, h2, fun v u => by rw [e1, e2]; exact h3 v u⟩
    hcen := by
      filter_upwards [D.hcen, h] with p h1 e1
      rw [e1]; exact h1
    hrec := by
      obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 η hqc)
      filter_upwards [D.hrec, h, ae_leaf_of_ae hdis h] with p h1 e1 h2
      filter_upwards [h1, h2] with p' h3 e2
      rw [e1, e2]; exact h3
    hag1 := by
      filter_upwards [D.hag1, h] with p h1 e1
      rw [e1]; exact h1
    hdataPos := fun α hα Fv hFv hF => D.hdataPos α hα Fv hFv (by
      filter_upwards [hF, h] with p h1 e1
      rw [← e1]; exact h1)
    hdataNeg := fun α hα Fv hFv hF => D.hdataNeg α hα Fv hFv (by
      filter_upwards [hF, h] with p h1 e1
      rw [← e1]; exact h1)
    hag0 := by
      filter_upwards [D.hag0, h] with p h1 e1
      rw [e1]; exact h1
    hB := by
      filter_upwards [D.hB, h] with p h1 e1
      rw [e1]; exact h1 }

/-- **`In717F` gives `In717E`** when the centred rays are measurable at every centre: the sheets
covering `C ∩ G₀` are enlarged by `G₀ᶜ`
(`enlargeU`), which the returns visit with mass zero; all other fields are copied. -/
noncomputable def In717F.toIn717E {η : Measure (unitAreaLocus A)} {B : Type} [MeasurableSpace B]
    {qc : I.G.Mt → B} {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt} (D : In717F I η qc φ Ψ)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin n → ℝ), ℝ),
      Measurable fun p => ∫ z, f z ∂(theta77 φ (Ψ p) (lcOf I qc η (qc p)))) :
    In717E I η qc φ Ψ where
  hm0 := D.hm0
  hΘm := hΘm
  hUfree := D.hUfree
  τd := D.τd
  hτd := D.hτd
  hdeckN := D.hdeckN
  hcen := D.hcen
  hrec := D.hrec
  hag1 := D.hag1
  hdataPos := D.hdataPos
  hdataNeg := D.hdataNeg
  ιQ := D.ιQ
  hιQ := D.hιQ
  hιQK := D.hιQK
  hQS := D.hQS
  hag0 := D.hag0
  ξ0 := D.ξ0
  hξ0 := D.hξ0
  hB := D.hB
  Y0 := D.Y0
  Z0 := D.Z0
  φ0 := D.φ0
  ρ0 := D.ρ0
  q0 := D.q0
  hq0 := D.hq0
  qd0 := D.qd0
  P0 := D.P0
  ξ := D.ξ
  ζn := D.ζn
  hξm := D.hξm
  hζnm := D.hζnm
  ζ0n := D.ζ0n
  hζ0 := D.hζ0
  ξ0d := D.ξ0d
  hξ0d := D.hξ0d
  e0 := D.e0
  he0 := D.he0
  hdec0 := D.hdec0
  hret0 := D.hret0
  χ := D.χ
  χ0 := D.χ0
  hχ0 := D.hχ0
  hsheets0 C hC := by
    obtain ⟨y₁, hy₁⟩ : D.G₀.Nonempty := by
      by_contra h0
      rw [not_nonempty_iff_eq_empty] at h0
      have h := D.hG₀ 0
      rw [h0, compl_empty, preimage_univ, Measure.measure_univ_eq_zero] at h
      exact D.hm0 h
    obtain ⟨N, S, hS⟩ := D.hsheets0 (C ∪ {y₁}) (hC.union isCompact_singleton)
    obtain ⟨i₁, hi₁⟩ := mem_iUnion.1 (hS ⟨Or.inr rfl, hy₁⟩)
    refine ⟨N, fun i => enlargeU (S i) D.G₀ D.hG₀, fun y hy => ?_⟩
    by_cases hy0 : y ∈ D.G₀
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (hS ⟨Or.inl hy, hy0⟩)
      exact mem_iUnion.2 ⟨i, Or.inl hi⟩
    · exact mem_iUnion.2 ⟨i₁, Or.inr hy0⟩

/-- constant coordinates give the zero ray (the comap along a non-injective map is zero) -/
lemma theta77_const {n w : ℕ} (φ : (Fin w → ℝ) → ℝ≥0∞) (q : I.G.Mt) (l : Measure I.G.Mt) :
    theta77 φ (fun _ : (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) => q) l = 0 := by
  have h : l.comap (fun _ : (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) => q) = 0 := by
    refine Measure.comap_undef fun hc => ?_
    have := @hc.1 ((0, 0, 0), 0) ((1, 0, 0), 0) rfl
    simp at this
  have h0 : extract φ (0 : Measure ((ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ))) = 0 := by
    simp [extract]
  unfold theta77
  rw [h, h0]
  split_ifs <;> rfl

open In717Repair in
/-- **Lemma 7.17 at one label from `In717F`** (same hypotheses and conclusion as
`Ray717E.In717E.lemma717Given`).  Off a measurable null set, outside of which the rays agree with
a measurable family, the coordinates are replaced by constant ones (whose ray is zero); this changes
neither the inputs (`In717F.congr`) nor the conclusion, and `In717F.toIn717E` applies. -/
theorem In717F.lemma717Given (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    {η : Measure (unitAreaLocus A)} [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η]
    (hgood : ∀ᵐ x ∂η, x ∈ I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    (hgen : ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂η) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    (hexc : BackwardMoments.IsExceptional id μ η)
    {B : Type} [MeasurableSpace B] [MeasurableEq B] {qc : I.G.Mt → B} (hqc : Measurable qc)
    (I7 : Sec7Inputs I.G) {n w : ℕ}
    {φ : (Fin w → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt} (hΨ : ∀ p, Measurable (Ψ p))
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (Ψ p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (Ψ p))
    (h77 : ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lcOf I qc η (qc p) = c • ((theta77 φ (Ψ p) (lcOf I qc η (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p))
    (D : In717F I η qc φ Ψ) : Lemma717Given I η qc (lcOf I qc η) φ Ψ := by
  classical
  obtain ⟨Θ', hΘ'm, hΘ'⟩ := D.hΘm
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hΘ')
  have hNe : ∀ p, p ∉ N → theta77 φ (Ψ p) (lcOf I qc η (qc p)) = Θ' p := fun p hp => by
    by_contra hc
    exact hp (hNsub hc)
  set Ψ' : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt :=
    fun p => if p ∈ N then fun _ => p else Ψ p with hΨ'
  have hae : ∀ᵐ p ∂(I.G.lift η), Ψ' p = Ψ p := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with p hp
    simp only [hΨ', hp, ↓reduceIte]
  have hm' : ∀ f : C_c(ℝ × ℝ × (Fin n → ℝ), ℝ),
      Measurable fun p => ∫ z, f z ∂(theta77 φ (Ψ' p) (lcOf I qc η (qc p))) := fun f => by
    have e : (fun p => ∫ z, f z ∂(theta77 φ (Ψ' p) (lcOf I qc η (qc p)))) =
        fun p => if p ∈ N then 0 else ∫ z, f z ∂(Θ' p) := by
      funext p
      by_cases hp : p ∈ N
      · simp only [hΨ', hp, ↓reduceIte]
        rw [theta77_const, integral_zero_measure]
      · simp only [hΨ', hp, ↓reduceIte]
        rw [hNe p hp]
    rw [e]
    exact Measurable.ite hNm measurable_const (hΘ'm f)
  have hΨ'm : ∀ p, Measurable (Ψ' p) := fun p => by
    simp only [hΨ']
    split_ifs
    exacts [measurable_const, hΨ p]
  have H := ((D.congr I7 hqc hae).toIn717E hm').lemma717Given hR hdeck hμ herg hgood hC hgen hexc
    hqc I7 hφ hφ1 hΨ'm
    (by filter_upwards [hΨe, hae] with p h e; rw [e]; exact h)
    (by filter_upwards [hΨc, hae] with p h e; rw [e]; exact h)
    (by filter_upwards [h77, hae] with p h e; rw [e]; exact h)
  intro hker
  filter_upwards [H (by filter_upwards [hker, hae] with p h e; rw [e]; exact h), hae] with p h e
  rw [e] at h
  exact h

open StageRelV7 in
/-- **The builder field `h717S` from `In717F`** (same hypotheses `In717F` in place of `In717E`,
same conclusion). -/
theorem h717S_of_in717F (hR : ∀ z ∈ I.G.V.K, Nonempty (I.G.RelTransDomain z))
    (hdeck : I.G.DeckPermutesComponents)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    {S : Set (Measure (unitAreaLocus A))}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {B : Type} [MeasurableSpace B] [MeasurableEq B] {qc : I.G.Mt → B} (hqc : Measurable qc)
    {n w : ℕ} {φ : (Fin w → ℝ) → ℝ≥0∞}
    {Ψ : I.G.Mt → (ℝ × ℝ × (Fin n → ℝ)) × (Fin w → ℝ) → I.G.Mt} (hΨ : ∀ p, Measurable (Ψ p))
    (C77 : F77.Coord77 I ν lab S Wst qc φ Ψ) (I7 : Sec7Inputs I.G)
    (hfinS : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z))
    (hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC)
    (hlf : ∀ᵐ z ∂ν, lab z ∈ S → RelLabelFacts I (lab z))
    (hgen : ∀ᵐ z ∂ν, ∀ f : unitAreaLocus A →ᵇ ℝ, Tendsto (fun T : ℝ =>
      (∫ t in (0 : ℝ)..T, ∫ x, f (SL2.aSL (-t) • x) ∂(lab z)) / T) atTop (𝓝 (∫ x, f x ∂μ)))
    (hin : ∀ᵐ z ∂ν, lab z ∈ S → Nonempty (In717F I (lab z) qc φ Ψ)) :
    ∀ᵐ z ∂ν, lab z ∈ S → Lemma717Given I (lab z) qc (lcOf I qc (lab z)) φ Ψ := by
  filter_upwards [C77.hΨe, C77.hΨc, C77.h77S I7 hqc hfinS hsec hc, hlf, hgen, hin]
    with z h1 h2 h4 h5 h6 h7 hz
  obtain ⟨hp, he, hg, hC, hx⟩ := h5 hz
  obtain ⟨D⟩ := h7 hz
  exact D.lemma717Given hR hdeck hμ herg hg hC h6 hx hqc I7 C77.hφ C77.hφ1 hΨ (h1 hz) (h2 hz)
    (h4 hz)

/-! ### 6. Deck changes in the coordinates (`hdeckN`) -/

omit [IsAbelianStratum g κ A] in
/-- a linear inclusion between ranges of linear maps is given by a matrix -/
lemma exists_mat_of_forall {k k' : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : (Fin k → ℝ) →ₗ[ℝ] V) (g' : (Fin k' → ℝ) →ₗ[ℝ] V) (h : ∀ u, ∃ u', f u = g' u') :
    ∃ T : Matrix (Fin k') (Fin k) ℝ, ∀ u, f u = g' (T *ᵥ u) := by
  choose c hc using h
  refine ⟨Matrix.of fun i j => c (Pi.single j 1) i, fun u => ?_⟩
  have hfg : f = g'.comp (Matrix.of fun i j => c (Pi.single j 1) i).mulVecLin := by
    refine LinearMap.pi_ext fun j x => ?_
    have e : (Pi.single j x : Fin k → ℝ) = x • (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
      ext i; by_cases hij : i = j <;> simp [hij]
    rw [e, map_smul, map_smul, hc, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_single_one]
    rfl
  exact LinearMap.congr_fun hfg u

omit [IsAbelianStratum g κ A] in
/-- the linear algebra of `deck_PsiN` (abstract vectors, so that the kernel does not unfold the
geometric definitions) -/
lemma deck_alg {V : Type*} [AddCommGroup V] [Module ℝ V] {k q : ℕ} (ρ : V →ₗ[ℝ] V)
    (Q : (Fin q → ℝ) →ₗ[ℝ] V) (Mp Mγ : (Fin k → ℝ) →ₗ[ℝ] V)
    (T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ)) {ep eγ : V} {a : ℝ} {ue : Fin k → ℝ}
    (hQ : ∀ v, ρ (Q v) = Q v) (hM : ∀ v, ρ (Mp v) = Mγ (T v)) (he : ρ ep = a • eγ + Mγ ue)
    (F E t t0 t1 : ℝ) (x0 : V) (z z0 z1 : Fin q → ℝ) (u u0 u1 : Fin k → ℝ) :
    ρ ((F * E) • (x0 - (t0 • ep + Q z0 + Mp u0) + t • ep + Q z + Mp u)) =
      F • (E • ρ x0 - (t1 • eγ + Q z1 + Mγ u1) + (E * a * t + (t1 - E * a * t0)) • eγ +
        Q (E • z + (z1 - E • z0)) + Mγ (E • T u + (u1 - E • (t0 • ue + T u0) + (E * t) • ue))) := by
  simp only [map_add, map_sub, map_smul, hQ, hM, he]
  module

/-- **A deck change acts on the coordinates (7.7) by an element of `𝒢` on `(h, t, z)` and
affinely on `u`** (tex 2740–2741: "The projected space is unchanged … by deck changes").
Derived from the cover (G: `dev_deck`, `deck_comm`, `ρ_K` — the deck matrices fix `K ⊃ Q`
pointwise — and `hdeck`: deck maps permute components) and two (D) equivariance facts of the
frames of the coordinate data at the two centers (the planes are intrinsic, so deck changes,
which are changes of marking, carry them to each other, tex 2675–2678 "the spaces `W`, `W⁺` and
the splitting of `W⁺/W` are common to the regular centers"): `hW`: `ρ_γ W(p) ⊆ W(γ p)`; `he`:
`ρ_γ e(p) ∈ a e(γ p) + W(γ p)` with `a ≠ 0` (`ρ_γ W_{ℓ+1} = W_{ℓ+1}`).  The parameters are
explicit: `r = -(nrm (γ p) - nrm p)` and the offsets are read from `coordsN`. -/
theorem deck_PsiN (hdeck : I.G.DeckPermutesComponents) {D : I.CoordData dw dq} {p : I.G.Mt}
    {γ : I.G.Γ} (hp : NFrame D p) (hγ : NFrame D (γ • p)) (hQK : ∀ v, D.ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ u, ∃ u', I.G.ρ γ (Mw D (Zs D p) *ᵥ u) = Mw D (Zs D (γ • p)) *ᵥ u')
    (he : ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ (D.e (Zs D p)) = a • D.e (Zs D (γ • p)) + Mw D (Zs D (γ • p)) *ᵥ ue) :
    ∃ (gd : StageForecastV3.GPar (Fin dq → ℝ))
      (Ad : (Fin (dw + 1) → ℝ) →ₗ[ℝ] (Fin (dw + 1) → ℝ))
      (bd : ℝ × ℝ × (Fin dq → ℝ) → Fin (dw + 1) → ℝ),
      LinearMap.det Ad ≠ 0 ∧ Measurable bd ∧
      ∀ v u, γ • PsiN D p (v, u) = PsiN D (γ • p) (gd • v, Ad u + bd v) := by
  obtain ⟨Tw, hTw⟩ := exists_mat_of_forall
    ((I.G.ρ γ).toLinearMap ∘ₗ (Mw D (Zs D p)).mulVecLin) (Mw D (Zs D (γ • p))).mulVecLin hW
  have hρM : ∀ u, I.G.ρ γ (Mw D (Zs D p) *ᵥ u) = Mw D (Zs D (γ • p)) *ᵥ (Tw *ᵥ u) := fun u => by
    simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply, LinearEquiv.coe_toLinearMap]
      using hTw u
  obtain ⟨a, ha, ue, hea⟩ := he
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = nrm I (γ • p) - nrm I p := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp r := ⟨_, rfl⟩
  have hE0 : E ≠ 0 := hE ▸ (Real.exp_pos r).ne'
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = coordsN D p := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1, c1 = coordsN D (γ • p) := ⟨_, rfl⟩
  have hdet : Tw.det ≠ 0 := by
    have hinj : Function.Injective Tw.mulVec := fun u u' huu => by
      refine Mw_injective D hp.full_Zs ((I.G.ρ γ).injective ?_)
      rw [hρM, hρM, huu]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)).ne_zero
  obtain ⟨gd, hgd⟩ : ∃ gd : StageForecastV3.GPar (Fin dq → ℝ), ∀ v : ℝ × ℝ × (Fin dq → ℝ),
      gd • v = (v.1 + -r, E * a * v.2.1 + (c1.1.2.1 - E * a * c0.1.2.1),
        E • v.2.2 + (c1.1.2.2 - E • c0.1.2.2)) := by
    let g0 : StageForecastV3.GPar (Fin dq → ℝ) :=
      ⟨(-r, E * a, c1.1.2.1 - E * a * c0.1.2.1, c1.1.2.2 - E • c0.1.2.2), mul_ne_zero hE0 ha⟩
    refine ⟨g0, fun v => (GPar.smul_def g0 v).trans ?_⟩
    simp only [g0, gAct, neg_neg, ← hE]
  refine ⟨gd, (E • Tw).mulVecLin,
    fun v => c1.2 - E • (c0.1.2.1 • ue + Tw *ᵥ c0.2) + (E * v.2.1) • ue, ?_, by fun_prop, ?_⟩
  · rw [Matrix.det_mulVecLin, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ hE0) hdet
  rintro ⟨h, t, z⟩ u
  rw [hgd]
  simp only [Matrix.mulVecLin_apply]
  refine I.G.eq_of_dev_fst_eq (RayStage.comp_PsiN_complete hγ _) ?_ ?_
  · -- components
    rw [hdeck γ _ _ (hp.psiN_apply h t z u).1, (hγ.psiN_apply _ _ _ _).1]
    have h1 : I.G.comp (SL2.aSL h • Zs D p) = I.G.comp (SL2.aSL h • Z0 I p) := by
      rw [I.G.comp_a, I.G.comp_a, hp.comp_Zs]
    rw [hdeck γ _ _ h1, I.G.comp_a, hγ.comp_Zs, ← I.G.comp_a, Z0, Z0,
      I.G.deck_comm γ (SL2.aSL h), I.G.deck_comm γ (SL2.aSL (nrm I p)) p, smul_smul, smul_smul,
      SL2.aSL_mul, SL2.aSL_mul]
    congr 3
    rw [hr]; ring
  · -- first rows
    have hxp : (I.G.dev (Zs D p)).1 = (I.G.dev (Z0 I p)).1 -
        (c0.1.2.1 • D.e (Zs D p) + D.ιQ *ᵥ c0.1.2.2 + Mw D (Zs D p) *ᵥ c0.2) := by
      rw [← Z_cz, hp.Z_Zs, hc0, cz_coordsN, hp.dev_Zs, cOf, StratumInputs.CoordData.Mm,
        Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hxγ : (I.G.dev (Zs D (γ • p))).1 = (I.G.dev (Z0 I (γ • p))).1 -
        (c1.1.2.1 • D.e (Zs D (γ • p)) + D.ιQ *ᵥ c1.1.2.2 + Mw D (Zs D (γ • p)) *ᵥ c1.2) := by
      rw [← Z_cz, hγ.Z_Zs, hc1, cz_coordsN, hγ.dev_Zs, cOf, StratumInputs.CoordData.Mm,
        Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
    have hx0 : (I.G.dev (Z0 I (γ • p))).1 = E • I.G.ρ γ (I.G.dev (Z0 I p)).1 := by
      rw [dev_Z0, dev_Z0, I.G.dev_deck, map_smul, smul_smul, hE, ← Real.exp_add, hr,
        sub_add_cancel]
    have hQ : ∀ v, I.G.ρ γ (D.ιQ *ᵥ v) = D.ιQ *ᵥ v := fun v => I.G.ρ_K γ _ (hQK v)
    have hEh : Real.exp h = Real.exp (h + -r) * E := by
      rw [hE, ← Real.exp_add]; congr 1; ring
    rw [I.G.dev_deck, (hp.psiN_apply h t z u).2, (hγ.psiN_apply _ _ _ _).2, hxp, hxγ, hx0, hEh,
      Matrix.smul_mulVec]
    have key := deck_alg (I.G.ρ γ).toLinearMap D.ιQ.mulVecLin (Mw D (Zs D p)).mulVecLin
      (Mw D (Zs D (γ • p))).mulVecLin Tw.mulVecLin hQ hρM hea (Real.exp (h + -r)) E t
      c0.1.2.1 c1.1.2.1 (I.G.dev (Z0 I p)).1 z c0.1.2.2 c1.1.2.2 u c0.2 c1.2
    simp only [Matrix.mulVecLin_apply, LinearEquiv.coe_toLinearMap] at key
    exact key

/-- **Deck changes pass to recentered coordinates**: if a map `act` sends the chart `Ψ₁` to `Ψ₂`
by `(g, A u + b v)`, it sends the recentered charts `Ψ₁' = Ψ₁ ∘ (g₁, a₁ u + c₁)`,
`Ψ₂' = Ψ₂ ∘ (g₂, a₂ u + c₂)` to each other by `(g₂⁻¹ g g₁, (a₂⁻¹ a₁) A u + b' v)`. -/
theorem deck_of_recenter {M : Type*} {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {w : ℕ} (act : M → M) {Ψ₁ Ψ₂ Ψ₁' Ψ₂' : (ℝ × ℝ × Q) × (Fin w → ℝ) → M}
    (g g₁ g₂ : StageForecastV3.GPar Q) (Ad : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ))
    (bd : ℝ × ℝ × Q → Fin w → ℝ) {a₁ a₂ : ℝ} (ha₂ : a₂ ≠ 0) (c₁ c₂ : Fin w → ℝ)
    (hdk : ∀ v u, act (Ψ₁ (v, u)) = Ψ₂ (g • v, Ad u + bd v))
    (h₁ : ∀ v u, Ψ₁' (v, u) = Ψ₁ (g₁ • v, a₁ • u + c₁))
    (h₂ : ∀ v u, Ψ₂' (v, u) = Ψ₂ (g₂ • v, a₂ • u + c₂)) (v : ℝ × ℝ × Q) (u : Fin w → ℝ) :
    act (Ψ₁' (v, u)) = Ψ₂' ((g₂⁻¹ * g * g₁) • v,
      ((a₂⁻¹ * a₁) • Ad) u + a₂⁻¹ • (Ad c₁ + bd (g₁ • v) - c₂)) := by
  rw [h₁, hdk, h₂, mul_smul, mul_smul, smul_inv_smul]
  have e : a₂ • (((a₂⁻¹ * a₁) • Ad) u + a₂⁻¹ • (Ad c₁ + bd (g₁ • v) - c₂)) + c₂ =
      Ad (a₁ • u + c₁) + bd (g₁ • v) := by
    simp only [LinearMap.smul_apply, map_add, map_smul, smul_add, smul_smul, ← mul_assoc,
      mul_inv_cancel₀ ha₂, one_mul, one_smul]
    abel
  rw [e]

/-- **A deck change acts on the centred coordinates by an element of `𝒢` and affinely on `u`**
(`deck_PsiN` composed with the two recenterings, `deck_of_recenter`).  Same hypotheses as
`deck_PsiN`. -/
theorem deck_PsiC (hdeck : I.G.DeckPermutesComponents) {D : I.CoordData dw dq} {p : I.G.Mt}
    {γ : I.G.Γ} (hp : NFrame D p) (hγ : NFrame D (γ • p)) (hQK : ∀ v, D.ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ u, ∃ u', I.G.ρ γ (Mw D (Zs D p) *ᵥ u) = Mw D (Zs D (γ • p)) *ᵥ u')
    (he : ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ (D.e (Zs D p)) = a • D.e (Zs D (γ • p)) + Mw D (Zs D (γ • p)) *ᵥ ue) :
    ∃ (gd : StageForecastV3.GPar (Fin dq → ℝ))
      (Ad : (Fin (dw + 1) → ℝ) →ₗ[ℝ] (Fin (dw + 1) → ℝ))
      (bd : ℝ × ℝ × (Fin dq → ℝ) → Fin (dw + 1) → ℝ),
      LinearMap.det Ad ≠ 0 ∧ Measurable bd ∧
      ∀ v u, γ • PsiC D p (v, u) = PsiC D (γ • p) (gd • v, Ad u + bd v) := by
  obtain ⟨g, Ad, bd, hA, hb, hk⟩ := deck_PsiN hdeck hp hγ hQK hW he
  set a₁ := Real.exp (-(coordsN D p).1.1)
  set a₂ := Real.exp (-(coordsN D (γ • p)).1.1)
  have ha₂ : a₂ ≠ 0 := (Real.exp_pos _).ne'
  refine ⟨(cenG (coordsN D (γ • p)).1)⁻¹ * g * cenG (coordsN D p).1, (a₂⁻¹ * a₁) • Ad,
    fun v => a₂⁻¹ • (Ad (coordsN D p).2 + bd (cenG (coordsN D p).1 • v) - (coordsN D (γ • p)).2),
    ?_, ?_, fun v u => deck_of_recenter (fun x => γ • x) g _ _ Ad bd ha₂ _ _ hk
      (fun _ _ => rfl) (fun _ _ => rfl) v u⟩
  · rw [LinearMap.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (inv_ne_zero ha₂) (Real.exp_pos _).ne')) hA
  · have hg : Measurable fun v : ℝ × ℝ × (Fin dq → ℝ) => cenG (coordsN D p).1 • v :=
      measurable_gAct' _
    exact ((measurable_const.add (hb.comp hg)).sub_const _).const_smul a₂⁻¹

/-- **`hdeckN` for the centred stage coordinates**: for every deck transformation `γ`, at almost
every center the deck change acts on the centred coordinates by a deck parameter (`DPar`, here
even an element of `𝒢`) and affinely on `u`.  Hypotheses: `hdeck` (G: deck maps permute
components); `hlab`, `hF`, `hQK` (D, stage frames); `hW`, `he` (D: equivariance of the planes
`W`, `W_{ℓ+1}` of the coordinate data under the deck group, see `deck_PsiN`). -/
theorem hdeckN_PsiCL (hdeck : I.G.DeckPermutesComponents) {η : Measure (unitAreaLocus A)}
    {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame (D η) p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (γ : I.G.Γ) :
    ∀ᵐ p ∂(I.G.lift η),
      ∃ (gd : DPar (Fin dq → ℝ)) (Ad : (Fin (dw + 1) → ℝ) →ₗ[ℝ] (Fin (dw + 1) → ℝ))
        (bd : ℝ × ℝ × (Fin dq → ℝ) → Fin (dw + 1) → ℝ), LinearMap.det Ad ≠ 0 ∧
        Measurable bd ∧
        ∀ v u, γ • PsiCL D lab p (v, u) = PsiCL D lab (γ • p) (dAct gd v, Ad u + bd v) := by
  filter_upwards [hlab, hF, I.ae_deck_of_ae η γ hF, hW γ, he γ] with p h1 h2 h3 h4 h5
  obtain ⟨gd, Ad, bd, hA, hb, hk⟩ := deck_PsiC hdeck h2 h3 hQK h4 h5
  refine ⟨DPar.ofG gd, Ad, bd, hA, hb, fun v u => ?_⟩
  rw [dAct_ofG, PsiCL, PsiCL, I.G.pr_deck, h1]
  exact hk v u

/-! ### 7. The coefficient of `hB` for the centred coordinates is the moving-origin component -/

section XiCentred

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [MeasurableSpace Q] [BorelSpace Q]

omit [IsAbelianStratum g κ A] in
/-- `Ray717E.recenter_field` with the recentering element named: the time coefficient at the new
origin is `a (B + α t)` with `a` the time factor of the given element of `𝒢`. -/
theorem recenter_field_of {M : Type*} [MeasurableSpace M] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψ₁ Ψ₂ : (ℝ × ℝ × Q) × (Fin w → ℝ) → M} (hΨ₂ : MeasurableEmbedding Ψ₂) {l : Measure M}
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ l = c₀ • ((theta77 φ Ψ₁ l).prod volume).map Ψ₁)
    (g' : StageForecastV3.GPar Q) (A' : (Fin w → ℝ) →ₗ[ℝ] (Fin w → ℝ))
    (hA : LinearMap.det A' ≠ 0) (b : ℝ × ℝ × Q → Fin w → ℝ) (hb : Measurable b)
    (hsub : ∀ v u, Ψ₁ (v, u) = Ψ₂ (g' • v, A' u + b v))
    {x : ℝ × ℝ × Q} {u u₀ : Fin w → ℝ} (hcen : Ψ₂ (0, u₀) = Ψ₁ (x, u))
    {F : ℝ × ℝ × ℝ × Q} (hF : F ∈ rayAlgebra (theta77 φ Ψ₁ l)) :
    (F.1, F.2.1, g'.1.2.1 * (F.2.2.1 + F.2.1 * x.2.1), (Top21.adF g'.1 F).2.2.2) ∈
      rayAlgebra (theta77 φ Ψ₂ l) := by
  have hray := WitnessLimits.ray_theta77_recenter φ hφ hφ1 hΨ₂ h77 g' A' hA b hb hsub
  rw [smul_ray] at hray
  obtain ⟨c, hc0, hct, hc⟩ := Quotient.exact (s := raySetoid Q) hray
  have hx : g' • x = 0 := by
    have h1 : Ψ₂ (g' • x, A' u + b x) = Ψ₂ (0, u₀) := by rw [← hsub, hcen]
    exact congrArg Prod.fst (hΨ₂.injective h1)
  rw [GPar.smul_def] at hx
  have ht : g'.1.2.1 * x.2.1 + g'.1.2.2.1 = 0 := congrArg (fun y => y.2.1) hx
  have hmem := Top21.adF_mem_rayAlgebra (g := g'.1) hF
  rw [← Top21.rayAlgebra_smul _ hc0 hct, ← hc] at hmem
  have e : Top21.adF g'.1 F =
      (F.1, F.2.1, g'.1.2.1 * (F.2.2.1 + F.2.1 * x.2.1), (Top21.adF g'.1 F).2.2.2) := by
    simp only [Top21.adF, Prod.mk.injEq, true_and, and_true]
    linear_combination (-F.2.1) * ht
  rwa [e] at hmem

end XiCentred

/-- **A field of the coset ray, read in the centred ray** (fix of the `PLξ`/`hB` interface finding
of `SheetInputs`): a field `(0, α, B, D)` of the ray of the coordinates (7.7) of the coset becomes
the field `(0, α, ξ, D')` of the centred ray at `p`, where `ξ = e^{h₀} (B + α t₀) = xiCoord` is the
spatial component of the field at the moving origin `p` ("The two spatial components of the field
at the moving origin are, by (7.8), `ξ_j = e^h (B + α t)`", tex 2749–2751).  Hypotheses: `φ` (D,
bump), `h77` ((7.7) for the coset chart, finite constant), `hemb` (G: the centred chart is a
measurable embedding). -/
theorem centred_field {D : I.CoordData dw dq} {p : I.G.Mt}
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {l : Measure I.G.Mt}
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧ l = c₀ • ((theta77 φ (PsiN D p) l).prod volume).map (PsiN D p))
    (hemb : MeasurableEmbedding (PsiC D p)) {α B : ℝ} {d : Fin dq → ℝ}
    (hF : ((0 : ℝ), α, B, d) ∈ rayAlgebra (theta77 φ (PsiN D p) l)) :
    ∃ d' : Fin dq → ℝ,
      ((0 : ℝ), α, xiCoord D (fun _ => B) α p, d') ∈ rayAlgebra (theta77 φ (PsiC D p) l) := by
  set c := coordsN D p with hc
  have hsub : ∀ v u, PsiN D p (v, u) = PsiC D p ((cenG c.1)⁻¹ • v,
      (Real.exp c.1.1 • LinearMap.id (R := ℝ) (M := Fin (dw + 1) → ℝ)) u +
        (fun _ => -(Real.exp c.1.1 • c.2)) v) := by
    intro v u
    simp only [PsiC, ← hc, LinearMap.smul_apply, LinearMap.id_apply, smul_add,
      smul_neg, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul,
      neg_add_cancel_right, mul_inv_cancel]
  have hcen : PsiC D p (0, 0) = PsiN D p (c.1, c.2) := by
    simp only [PsiC, ← hc, cenG_smul_zero, smul_zero, zero_add]
  have h := recenter_field_of φ hφ hφ1 hemb h77 (cenG c.1)⁻¹ _
    (det_smul_id_ne (Real.exp_pos _).ne') _ measurable_const hsub hcen hF
  have e : xiCoord D (fun _ => B) α p = ((cenG c.1)⁻¹ : StageForecastV3.GPar _).1.2.1 *
      (B + α * c.1.2.1) := by
    have hinv : ((cenG c.1)⁻¹ : StageForecastV3.GPar (Fin dq → ℝ)).1.2.1 = Real.exp c.1.1 := by
      rw [GPar.coe_inv]
      show (Real.exp (-c.1.1))⁻¹ = _
      rw [Real.exp_neg, inv_inv]
    rw [hinv, xiCoord, ← hc]
  exact ⟨_, by rw [e]; exact h⟩

/-- **The coefficient `ξ₀` of `hB` for the centred coordinates is `xiCoord`**: where the kernel of
the centred ray is trivial (`hker`, premise of `hB`), `xi0Ray` of the centred rays at `p` equals
`e^{h₀}(B + t₀)` for the coefficient `B` of any field `(0, 1, B, D)` of the coset ray. So with the
centred coordinates the sheets' `ξ` and the coefficient of `hB` coincide, and `PLξ` is the
substitution formula, not the conclusion "`ξ₀ = 0`". -/
theorem xi0Ray_PsiC_eq {D : I.CoordData dw dq} {lc : I.G.Mt → Measure I.G.Mt} {p : I.G.Mt}
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (h77 : ∃ c₀ : ℝ≥0∞, c₀ ≠ ⊤ ∧
      lc p = c₀ • ((theta77 φ (PsiN D p) (lc p)).prod volume).map (PsiN D p))
    (hemb : MeasurableEmbedding (PsiC D p))
    (hker : ∀ (b : ℝ) (d : Fin dq → ℝ),
      ((0 : ℝ), (0 : ℝ), b, d) ∈ rayAlgebra (theta77 φ (PsiC D p) (lc p)) → b = 0 ∧ d = 0)
    {B : ℝ} {d : Fin dq → ℝ}
    (hF : ((0 : ℝ), (1 : ℝ), B, d) ∈ rayAlgebra (theta77 φ (PsiN D p) (lc p))) :
    RayStage.xi0Ray (fun q => theta77 φ (PsiC D q) (lc q)) p = xiCoord D (fun _ => B) 1 p := by
  obtain ⟨d', hd'⟩ := centred_field φ hφ hφ1 h77 hemb hF
  exact (RayStage.xi0Ray_spec (Θ := fun q => theta77 φ (PsiC D q) (lc q)) hker hd').symm

/-! ### 8. The stage constructor -/

section StageBuilder

open Sheets717 In717Repair GeomIn717 Sheets717D

variable {η : Measure (unitAreaLocus A)} {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- **The chart facts of Lemma 7.17 for the centred stage coordinates** (`ChartFacts717E` for
`Ψ = PsiCL`, `qc = qcP Pf`): `hUfree`, `hcen`, `hrec`, `hdeckN` proved (`hUfree_PsiCL`,
`hcen_PsiCL`, `hrec_PsiCL`, `hdeckN_PsiCL`). -/
noncomputable def stageCF [IsProbabilityMeasure η]
    [ErgodicSMul horocycleSubgroup (unitAreaLocus A) η] (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hdeck : I.G.DeckPermutesComponents) (hPm : Measurable Pf)
    (hPc : ∀ q q', I.G.comp q = I.G.comp q' → Pf q = Pf q')
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hG : ∀ᵐ p ∂(I.G.lift η), SlicePL.GoodF (D η) Pf p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (hW : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∀ u, ∃ u',
      I.G.ρ γ (Mw (D η) (Zs (D η) p) *ᵥ u) = Mw (D η) (Zs (D η) (γ • p)) *ᵥ u')
    (he : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), ∃ a : ℝ, a ≠ 0 ∧ ∃ ue : Fin (dw + 1) → ℝ,
      I.G.ρ γ ((D η).e (Zs (D η) p)) =
        a • (D η).e (Zs (D η) (γ • p)) + Mw (D η) (Zs (D η) (γ • p)) *ᵥ ue)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))))
    (τd : I.G.Γ → (I.G.Cmp × (Fin I.G.V.dV → ℝ)) ≃ᵐ (I.G.Cmp × (Fin I.G.V.dV → ℝ)))
    (hτd : ∀ γ : I.G.Γ, ∀ᵐ p ∂(I.G.lift η), qcP Pf (γ • p) = τd γ (qcP Pf p)) :
    ChartFacts717E I η (qcP Pf) φ (PsiCL D lab) where
  hΘm := hΘm
  hUfree := hUfree_PsiCL hPc hlab (hG.mono fun _ h => h.1.2.1) (hG.mono fun _ h => h.2)
  τd := τd
  hτd := hτd
  hdeckN := hdeckN_PsiCL hdeck hlab (hG.mono fun _ h => h.1) hQK hW he
  hcen := hcen_PsiCL hlab (hG.mono fun _ h => h.1)
  hrec := hrec_PsiCL I7 GD hPm hPc hlab hG

/-- **The ray facts of Lemma 7.17 for the centred stage coordinates** (`RayFacts717E`): `hag1`,
`hag0` proved (`hag1_PsiCL`, `hag0_PsiCL`), `ξ₀ = xi0Ray` of the centred rays with `hB`
(`Ray717E.hB_xi0Ray`; it equals the moving-origin component `xiCoord`, `xi0Ray_PsiC_eq`). -/
noncomputable def stageRF (hP : ProperModDeck I.G)
    (hlab : ∀ᵐ p ∂(I.G.lift η), lab (I.G.pr p) = η)
    (hF : ∀ᵐ p ∂(I.G.lift η), NFrame (D η) p) (hQK : ∀ v, (D η).ιQ *ᵥ v ∈ I.G.V.K)
    (QF : QFrame717 I η dq) (hQF : QF.ιQ = (D η).ιQ.mulVecLin)
    (φ : (Fin (dw + 1) → ℝ) → ℝ≥0∞)
    (hΘm : ∀ f : C_c(ℝ × ℝ × (Fin dq → ℝ), ℝ), Measurable fun p =>
      ∫ z, f z ∂(theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))))
    (hdataPos : ∀ α : ℝ, 0 ≤ α → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ), Measurable Fv →
      (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
          (lcOf I (qcP Pf) η (qcP Pf p))) ∧ prRA (Fv p) = (1, α) ∧
        ∀ F ∈ rayAlgebra (theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))),
          prRA F = (1, α) → F = Fv p) →
      Nonempty (I.FieldOnePosDataD hP η α fun p => (Fv p).2.2.1))
    (hdataNeg : ∀ α : ℝ, α < 0 → ∀ Fv : I.G.Mt → ℝ × ℝ × ℝ × (Fin dq → ℝ), Measurable Fv →
      (∀ᵐ p ∂(I.G.lift η), Fv p ∈ rayAlgebra (theta77 φ (PsiCL D lab p)
          (lcOf I (qcP Pf) η (qcP Pf p))) ∧ prRA (Fv p) = (1, α) ∧
        ∀ F ∈ rayAlgebra (theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))),
          prRA F = (1, α) → F = Fv p) →
      Nonempty (I.FieldOneNegDataD hP η α)) :
    RayFacts717E I hP η (qcP Pf) φ (PsiCL D lab) QF.ιQ where
  hag1 := hag1_PsiCL hlab hF hQK _
  hdataPos := hdataPos
  hdataNeg := hdataNeg
  hag0 := by rw [hQF]; exact hag0_PsiCL hlab hF hQK _
  ξ0 := RayStage.xi0Ray fun p => theta77 φ (PsiCL D lab p) (lcOf I (qcP Pf) η (qcP Pf p))
  hξ0 := (hB_xi0Ray hΘm).1
  hB := (hB_xi0Ray hΘm).2

end StageBuilder

end Stage717
end Thm18
end RationalBilliards
