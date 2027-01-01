/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.FineCells
import RationalBilliards.Sec08_Matching.LengthTestMap

/-!
# The main term of Lemma 9.6 at a discrete stage

"By the inverse dual action on `G^⊥/P`, `dist(𝖠w, 𝖠P) ≪ cD_j/a`. Multiplicativity of the line norm
gives `b_j = a b_{j+h}` … Thus the main term is `O(cD_{j+h})`" (tex 3876–3883): `allowed_image` is
the first step; `PlaneMoves` says that the planes of the visits are transported by the deck
matrices.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat13Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageDiscV7 NearTwoMesh Disc38AbsTest
  RelPrefix58 StageTestsV4 Sat7Rel MixedCase StageRelV6 ChartRestStage Sat10Len Sat12Disc
open Dynamics Moduli Thm18 Thm18.StratumInputs StageCodingV3 StageGoodBlocks StageGraphObjs
  StageChartsV2 StratumCharts Cover Cover.FlatBundle Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Dual

variable (G : Cover (g := g) (κ := κ) μ)

/-- the deck matrices preserve the pairing `u ⬝ J v` -/
lemma symp_dot (γ : G.Γ) (u v : Fin G.V.N → ℝ) :
    (G.ρabs γ *ᵥ u) ⬝ᵥ (G.V.J *ᵥ v) = u ⬝ᵥ (G.V.J *ᵥ (G.ρabs γ⁻¹ *ᵥ v)) := by
  have h1 : G.ρabs γ * G.ρabs γ⁻¹ = 1 := by rw [← G.ρabs_mul, mul_inv_cancel, G.ρabs_one]
  have h2 : v = G.ρabs γ *ᵥ (G.ρabs γ⁻¹ *ᵥ v) := by rw [mulVec_mulVec, h1, one_mulVec]
  conv_lhs => rw [h2]
  have h3 : ∀ x y : Fin G.V.N → ℝ, (G.ρabs γ *ᵥ x) ⬝ᵥ (G.V.J *ᵥ (G.ρabs γ *ᵥ y)) =
      x ⬝ᵥ (G.V.J *ᵥ y) := fun x y => by
    conv_rhs => rw [← G.ρabs_symp γ]
    rw [← mulVec_mulVec, ← mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
  exact h3 _ _

/-- a vector annihilated by the symplectic complement of a plane lies in the plane -/
lemma mem_of_perp {q : ℕ} (F : Matrix (Fin G.V.dV) (Fin q) ℝ) {w : Fin G.V.N → ℝ}
    (hw : ∀ u, (∀ c, G.V.absP (F *ᵥ c) ⬝ᵥ (G.V.J *ᵥ u) = 0) → w ⬝ᵥ (G.V.J *ᵥ u) = 0) :
    ∃ c, w = G.V.absP (F *ᵥ c) := by
  by_contra hcon
  have h1 : w ∉ LinearMap.range (G.V.absP ∘ₗ F.mulVecLin) := by
    rintro ⟨c, hc⟩
    exact hcon ⟨c, hc.symm⟩
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_notMem h1
  have hJJ : G.V.J * G.V.J.transpose = 1 := mul_eq_one_comm.1 G.V.J_orth
  set z : Fin G.V.N → ℝ := fun i => f (Pi.single i 1) with hz
  have hfz : ∀ x, f x = x ⬝ᵥ z := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : (fun j => if i = j then (1 : ℝ) else 0) = Pi.single i 1 := by
      funext j; simp [Pi.single_apply, eq_comm]
    rw [e, smul_eq_mul]
  have hJ : G.V.J *ᵥ (G.V.J.transpose *ᵥ z) = z := by rw [mulVec_mulVec, hJJ, one_mulVec]
  refine hf ?_
  rw [hfz, ← hJ]
  refine hw _ fun c => ?_
  rw [hJ, ← hfz]
  exact hker ⟨c, rfl⟩

/-- **The inverse dual action on `G^⊥/P`** (tex 3876–3879): for the unit vectors `l`, `l'` of
`F ∩ G^⊥` at the two ends and the transport `T = ρ(γ)⁻¹` backwards, which carries `G'` into `G`,
the image of the allowed direction `J l` is `(l · T l') J l'` modulo the next plane `P' = F'^⊥` -/
theorem allowed_image (γ : G.Γ) {q : ℕ} (F' : Matrix (Fin G.V.dV) (Fin q) ℝ)
    {Gj Gn : Submodule ℝ (Fin G.V.N → ℝ)} {l l' : Fin G.V.N → ℝ}
    (hP : ∀ u, u ∈ Gn ⊔ Submodule.span ℝ {l'} ↔
      ∀ c, G.V.absP (F' *ᵥ c) ⬝ᵥ (G.V.J *ᵥ u) = 0)
    (hln : ∀ u ∈ Gn, l' ⬝ᵥ u = 0) (hl1 : l' ⬝ᵥ l' = 1)
    (hT : ∀ u ∈ Gn, G.ρabs γ⁻¹ *ᵥ u ∈ Gj) (hlj : ∀ u ∈ Gj, l ⬝ᵥ u = 0) :
    ∃ c, G.ρabs γ *ᵥ (G.V.J *ᵥ l) =
      (l ⬝ᵥ G.ρabs γ⁻¹ *ᵥ l') • (G.V.J *ᵥ l') + G.V.absP (F' *ᵥ c) := by
  obtain ⟨c, hc⟩ := mem_of_perp G F'
    (w := G.ρabs γ *ᵥ (G.V.J *ᵥ l) - (l ⬝ᵥ G.ρabs γ⁻¹ *ᵥ l') • (G.V.J *ᵥ l')) (fun u hu => by
      obtain ⟨u₁, h1, w, hw, rfl⟩ := Submodule.mem_sup.1 ((hP u).2 hu)
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hw
      rw [sub_dotProduct, symp_dot, smul_dotProduct, pairing_ln, pairing_ln, mulVec_add,
        dotProduct_add, dotProduct_add, hlj _ (hT _ h1), hln _ h1, mulVec_smul, dotProduct_smul,
        dotProduct_smul, hl1]
      simp only [smul_eq_mul]; ring)
  exact ⟨c, by rw [← hc]; abel⟩

end Dual

section Main

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}
  {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- the size of the absolute part of a vector, as a constant of the linear model -/
noncomputable def cAP (V : VModel) : ℝ := entrySum (LinearMap.toMatrix' V.absP)

/-- the size of the absolute inclusion, as a constant of the linear model -/
noncomputable def cIn (V : VModel) : ℝ := entrySum (LinearMap.toMatrix' V.incl)

lemma eucl_absP_le (V : VModel) (v : Fin V.dV → ℝ) : eucl (V.absP v) ≤ cAP V * eucl v := by
  have h := eucl_mulVec_le (LinearMap.toMatrix' V.absP) v
  rwa [LinearMap.toMatrix'_mulVec] at h

lemma eucl_incl_le (V : VModel) (a : Fin V.N → ℝ) : eucl (V.incl a) ≤ cIn V * eucl a := by
  have h := eucl_mulVec_le (LinearMap.toMatrix' V.incl) a
  rwa [LinearMap.toMatrix'_mulVec] at h

lemma cAP_nonneg (V : VModel) : 0 ≤ cAP V := entrySum_nonneg _

lemma cIn_nonneg (V : VModel) : 0 ≤ cIn V := entrySum_nonneg _

lemma absProj_eq (G : Cover (g := g) (κ := κ) μ) (v : Fin G.V.dV → ℝ) :
    absProj G *ᵥ v = G.V.incl (G.V.absP v) := by
  rw [absProj, LinearMap.toMatrix'_mulVec]; rfl

lemma eucl_J {V : VModel} (l : Fin V.N → ℝ) : eucl (V.J *ᵥ l) = eucl l := by
  unfold eucl; rw [pairing_ln]

/-- **The main term in the absolute plane** (tex 3873–3883), in the coordinates `Fin dV`: with
`z = H_*(πx)` the absolute increment at the first row, `𝖠 = ρ(γ)` the block map and `P'` the next
absolute plane, `𝖠 z` is within
`e^h (C_1 c e^{-W_{j+h}}) + C_2 e^h τ c e^{-W_j}` of `P'`.

`hW` is the multiplicativity of the line norm, `b_j = a b_{j+h}` with `D_j = e^{-j} b_j = e^{-W_j}`
(tex 3879–3880; it is the property `FlatDepth.hsub` of the constructed depth); `htest` is the first
test of (eq:tests) at the actual depth. -/
theorem main_abs (DL : FlagLabelIn I FI Fg Fk P Kr) {h j : ℕ} {ω : unitAreaLocus A}
    (h1 : ω ∈ DL.H j) (h2 : ω ∈ DL.H (j + h)) {W : ℕ → unitAreaLocus A → ℝ}
    (hW : W j ω - W (j + h) ω = (j : ℝ) - ((j + h : ℕ) : ℝ) +
      Real.log |DL.ln (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ
        flatTr I.G (j + h) j ω *ᵥ DL.ln (PlaqueAtlasT.earlyPt P (j + h) ω).1|)
    {a : ℕ × P.𝒜} {τ c Rb CH CB : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (hc : 0 ≤ c) (hCB : 0 ≤ CB)
    {a₁ : Fin 1 → ℝ}
    (htest : eucl ((absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ
        srcCone I.G P j ω - CgL I.G.V (DL.ln (PlaqueAtlasT.earlyPt P j ω).1) *ᵥ a₁) ≤
      τ * c * Real.exp (-W j ω) * Rb) (hRb : 0 ≤ Rb)
    (hH : eucl ((absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ
      srcCone I.G P j ω) ≤ CH * (c * Real.exp (-W j ω)))
    (hB : ∀ v, eucl (I.G.ρ (γint I.G j (j + h) ω) v) ≤ CB * Real.exp h * eucl v) :
    ∃ (c' : Fin (p + 1) → ℝ) (u : Fin I.G.V.dV → ℝ),
      absProj I.G *ᵥ I.G.ρ (γint I.G j (j + h) ω)
        ((absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ srcCone I.G P j ω) =
      absProj I.G *ᵥ (labFrame I.G P (PlaqueAtlasT.earlyPt P (j + h) ω).1 *ᵥ c') + u ∧
      eucl u ≤ Real.exp h * (cAP I.G.V * (CH + Rb) * cIn I.G.V *
          (c * Real.exp (-W (j + h) ω))) +
        Real.exp h * (entrySum (absProj I.G) * CB * Rb * (τ * (c * Real.exp (-W j ω)))) := by
  set γ := γint I.G j (j + h) ω with hγ
  set l := DL.ln (PlaqueAtlasT.earlyPt P j ω).1 with hl
  set l' := DL.ln (PlaqueAtlasT.earlyPt P (j + h) ω).1 with hl'
  set z := (absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ srcCone I.G P j ω
  set b := CgL I.G.V l *ᵥ a₁ with hb
  set t := l ⬝ᵥ I.G.ρabs γ⁻¹ *ᵥ l' with ht
  have hT : flatTr I.G (j + h) j ω = I.G.ρabs γ⁻¹ := rfl
  rw [hT, ← ht] at hW
  obtain ⟨c', hc'⟩ := allowed_image I.G γ (labFrame I.G P (PlaqueAtlasT.earlyPt P (j + h) ω).1)
    (DL.hPF (j + h) ω h2) (DL.hlnG (j + h) ω h2) (DL.hln1 (j + h) ω h2)
    (fun u hu => DL.hTG (j + h) j ω h1 h2 u hu) (DL.hlnG j ω h1)
  have e1 : I.G.V.absP b = a₁ 0 • (I.G.V.J *ᵥ l) := by rw [hb, CgL_mulVec, VModel.absP_incl]
  have hD := (Real.exp_pos (-W j ω)).le
  have hcD : 0 ≤ c * Real.exp (-W j ω) := mul_nonneg hc hD
  have hle : τ * c * Real.exp (-W j ω) * Rb ≤ Rb * (c * Real.exp (-W j ω)) := by
    have := mul_le_mul_of_nonneg_right hτ1 (mul_nonneg hcD hRb)
    nlinarith
  -- the size of the coefficient
  have e2 : |a₁ 0| ≤ cAP I.G.V * ((CH + Rb) * (c * Real.exp (-W j ω))) := by
    have h3 : eucl (I.G.V.J *ᵥ l) = 1 := by
      rw [eucl_J, eucl, hl, DL.hln1 j ω h1, Real.sqrt_one]
    have h4 : |a₁ 0| = eucl (I.G.V.absP b) := by rw [e1, eucl_smul7, h3, mul_one]
    rw [h4]
    refine (eucl_absP_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (cAP_nonneg _))
    have h5 : b = z + -(z - b) := by abel
    have h6 : eucl (-(z - b)) = eucl (z - b) := by
      rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_neg, norm_neg]
    calc eucl b = eucl (z + -(z - b)) := by rw [← h5]
      _ ≤ eucl z + eucl (z - b) := (eucl_add_le _ _).trans (by rw [h6])
      _ ≤ CH * (c * Real.exp (-W j ω)) + Rb * (c * Real.exp (-W j ω)) :=
          add_le_add hH (htest.trans hle)
      _ = _ := by ring
  have e3 : |t| ≤ Real.exp h * (Real.exp (W j ω) * Real.exp (-W (j + h) ω)) := by
    refine (Real.le_exp_log _).trans (le_of_eq ?_)
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    push_cast at hW
    linarith
  have e4 : absProj I.G *ᵥ I.G.ρ γ z = absProj I.G *ᵥ
      (labFrame I.G P (PlaqueAtlasT.earlyPt P (j + h) ω).1 *ᵥ (a₁ 0 • c')) +
      ((a₁ 0 * t) • I.G.V.incl (I.G.V.J *ᵥ l') + absProj I.G *ᵥ I.G.ρ γ (z - b)) := by
    have h5 : z = b + (z - b) := by abel
    conv_lhs => rw [h5]
    rw [map_add, mulVec_add, ← add_assoc]
    congr 1
    rw [absProj_eq, I.G.absP_ρ, e1, mulVec_smul, hc', absProj_eq, mulVec_smul, map_smul, map_smul,
      map_add, smul_add, map_smul, smul_smul, map_smul, ← ht]
    abel
  refine ⟨_, _, e4, (eucl_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · have h5 : eucl (I.G.V.incl (I.G.V.J *ᵥ l')) ≤ cIn I.G.V := by
      refine (eucl_incl_le _ _).trans (le_of_eq ?_)
      rw [eucl_J, eucl, hl', DL.hln1 (j + h) ω h2, Real.sqrt_one, mul_one]
    have h6 := cIn_nonneg I.G.V
    have h7 := cAP_nonneg I.G.V
    have hCH : 0 ≤ (CH + Rb) * (c * Real.exp (-W j ω)) := by
      have := (eucl_nonneg _).trans hH
      nlinarith [mul_nonneg hRb hcD]
    rw [eucl_smul7, abs_mul]
    calc |a₁ 0| * |t| * eucl (I.G.V.incl (I.G.V.J *ᵥ l')) ≤
          (cAP I.G.V * ((CH + Rb) * (c * Real.exp (-W j ω)))) *
            (Real.exp h * (Real.exp (W j ω) * Real.exp (-W (j + h) ω))) * cIn I.G.V := by
          gcongr
          exact eucl_nonneg _
      _ = Real.exp h * (cAP I.G.V * (CH + Rb) * cIn I.G.V * (c * Real.exp (-W (j + h) ω))) *
          (Real.exp (-W j ω) * Real.exp (W j ω)) := by ring
      _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  · have h5 := entrySum_nonneg (absProj I.G)
    calc eucl (absProj I.G *ᵥ I.G.ρ γ (z - b)) ≤
          entrySum (absProj I.G) * (CB * Real.exp h * (τ * c * Real.exp (-W j ω) * Rb)) :=
          (eucl_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left ((hB _).trans
            (mul_le_mul_of_nonneg_left htest (mul_nonneg hCB (Real.exp_pos _).le))) h5)
      _ = _ := by ring

/-- the absolute rank of the plaque plane at a visit: `dim πD = N - dim F` (tex 2465: `P = F^⊥`) -/
theorem finrank_absPlane (DL : FlagLabelIn I FI Fg Fk P Kr) {j : ℕ} {ω : unitAreaLocus A}
    (h1 : ω ∈ DL.H j) :
    Module.finrank ℝ (LinearMap.ker (I.G.V.absP ∘ₗ
      (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin)) + I.G.V.N = p + 1 + (r + 1) := by
  set F := DL.Gp (PlaqueAtlasT.earlyPt P j ω).1 ⊔
      Submodule.span ℝ {DL.ln (PlaqueAtlasT.earlyPt P j ω).1} with hF
  have h2 : Module.finrank ℝ F = r + 1 := by
    obtain ⟨Q, -, hQ⟩ := DL.hFp j ω h1
    have h3 := FlatGr.finrank_range_of_isOrthProj Q.2.1 (k := r + 1) Q.2.2
    rw [← hQ] at h3
    exact h3
  set M := I.G.V.absP ∘ₗ (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin with hM
  have hJ : IsUnit I.G.V.J.det := by
    have h3 := congrArg Matrix.det I.G.V.J_orth
    rw [Matrix.det_mul, Matrix.det_one] at h3
    exact IsUnit.of_mul_eq_one_right _ h3
  set B := LinearMap.toMatrix' M with hB
  have h4 : F = LinearMap.ker (B.transpose * I.G.V.J).mulVecLin := by
    ext u
    rw [hF, DL.hPF j ω h1 u, LinearMap.mem_ker, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec]
    have e : ∀ c, I.G.V.absP (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) ⬝ᵥ
        (I.G.V.J *ᵥ u) = c ⬝ᵥ (B.transpose *ᵥ (I.G.V.J *ᵥ u)) := fun c => by
      have e1 : I.G.V.absP (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) = B *ᵥ c := by
        rw [hB, LinearMap.toMatrix'_mulVec]; rfl
      rw [e1, Matrix.dotProduct_mulVec c, Matrix.vecMul_transpose]
    constructor
    · intro hu
      have h5 := hu (B.transpose *ᵥ (I.G.V.J *ᵥ u))
      rw [e] at h5
      exact dotProduct_self_eq_zero.1 h5
    · intro hu c
      rw [e, hu, dotProduct_zero]
  have h5 := LinearMap.finrank_range_add_finrank_ker (B.transpose * I.G.V.J).mulVecLin
  have h6 : (B.transpose * I.G.V.J).rank = B.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hJ, Matrix.rank_transpose]
  rw [← h4, h2, Module.finrank_fin_fun] at h5
  have h7 := LinearMap.finrank_range_add_finrank_ker M
  rw [Module.finrank_fin_fun] at h7
  have h8 : B.rank = Module.finrank ℝ (LinearMap.range M) := by
    rw [Matrix.rank_eq_finrank_range_toLin B (Pi.basisFun ℝ _) (Pi.basisFun ℝ _), hB,
      Matrix.toLin_eq_toLin', Matrix.toLin'_apply', LinearMap.mulVecLin_toMatrix']
  have h9 : Module.finrank ℝ (LinearMap.range (B.transpose * I.G.V.J).mulVecLin) = B.rank := by
    rw [← h6, Matrix.rank_eq_finrank_range_toLin (B.transpose * I.G.V.J) (Pi.basisFun ℝ _)
      (Pi.basisFun ℝ _), Matrix.toLin_eq_toLin', Matrix.toLin'_apply']
  omega

/-- **If `Q = 0` then `K ⊂ D`** ("Omit the relative test if `Q = 0`", tex 3343; `D` is then the
preimage of `P`): `hQ` is the count `p + 1 + dim F = dim V`, i.e. `dim (D ∩ K) = r` -/
theorem K_le_plane (DL : FlagLabelIn I FI Fg Fk P Kr) {j : ℕ} {ω : unitAreaLocus A}
    (h1 : ω ∈ DL.H j) (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC)
    (hQ : p + 1 + (r + 1) = I.G.V.N + I.G.V.r) {k : Fin I.G.V.dV → ℝ} (hk : k ∈ I.G.V.K) :
    ∃ c, k = labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c := by
  set L := (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin with hL
  have hinj : Function.Injective L := (injective_iff_map_eq_zero _).2 fun x hx =>
    labFrame_injective I.G P hc _ hx
  have h2 := finrank_absPlane DL h1
  rw [← hL] at h2
  have h3 : (LinearMap.ker (I.G.V.absP ∘ₗ L)).map L ≤ I.G.V.K := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have h4 : Module.finrank ℝ ((LinearMap.ker (I.G.V.absP ∘ₗ L)).map L) = I.G.V.r := by
    rw [Sat7Rel.finrank_map_inj hinj]
    omega
  have h5 : Module.finrank ℝ I.G.V.K = I.G.V.r := I.finrank_K
  have h6 := Submodule.eq_of_le_of_finrank_eq h3 (h4.trans h5.symm)
  rw [← h6] at hk
  obtain ⟨x, -, rfl⟩ := hk
  exact ⟨x, rfl⟩

/-- the dimension of the absolute planes `P = F^⊥` of a stage, `dim P = N - dim F` -/
def kAbs (I : StratumInputs 𝔐 μ) (r : ℕ) : ℕ := I.G.V.N - (r + 1)

/-- **`dim (D ∩ K) = p + 1 - dim P`** at a visit (at one stage the dimension `s` of `S = D ∩ K` is
fixed, tex 632, 2297, 2305–2306) -/
theorem finrank_ker_abs (DL : FlagLabelIn I FI Fg Fk P Kr) {j : ℕ} {ω : unitAreaLocus A}
    (h1 : ω ∈ DL.H j) :
    Module.finrank ℝ (LinearMap.ker (absProj I.G *
      labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin) + kAbs I r = p + 1 := by
  have h2 := finrank_absPlane DL h1
  have h3 : LinearMap.ker (absProj I.G *
      labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin = LinearMap.ker (I.G.V.absP ∘ₗ
      (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin) := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec]
    constructor
    · intro h
      have h4 := absP_absProj_mulVec I.G (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c)
      rw [h, map_zero] at h4
      exact h4.symm
    · intro h
      rw [absProj_eq]
      exact (congrArg I.G.V.incl h).trans (map_zero _)
  have h4 : r + 1 ≤ I.G.V.N := by
    obtain ⟨Q, -, hQ⟩ := DL.hFp j ω h1
    have h5 := FlatGr.finrank_range_of_isOrthProj Q.2.1 (k := r + 1) Q.2.2
    rw [← h5]
    exact (Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le
  rw [h3, kAbs]
  omega

/-- the absolute plane of a visit has dimension `kAbs` -/
theorem finrank_absPl {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    (DL : FlagLabelIn I FI Fg Fk P Kr) {j : ℕ} {ω : unitAreaLocus A} (h1 : ω ∈ DL.H j)
    (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC) :
    Module.finrank ℝ ((planeOf I.G P hd (PlaqueAtlasT.earlyPt P j ω).1).map
      (absK I.G hd).mulVecLin) = kAbs I r := by
  have h2 := finrank_ker_abs DL h1
  set M := absProj I.G * labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 with hM
  have h3 : (planeOf I.G P hd (PlaqueAtlasT.earlyPt P j ω).1).map (absK I.G hd).mulVecLin =
      (LinearMap.range M.mulVecLin).map (rowCastL I.G hd).toLinearMap := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := (mem_planeOf_iff I.G P hd _ _).1 hw
      refine ⟨_, ⟨c, rfl⟩, ?_⟩
      rw [mulVecLin_apply, mulVecLin_apply, coneMatK_eq_labFrame I.G P hd hc, absK_mulVec_rowCast,
        mulVec_mulVec]
      rfl
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      refine ⟨_, (mem_planeOf_iff I.G P hd _ _).2 ⟨c, rfl⟩, ?_⟩
      rw [mulVecLin_apply, mulVecLin_apply, coneMatK_eq_labFrame I.G P hd hc, absK_mulVec_rowCast,
        mulVec_mulVec]
      rfl
  have h4 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h4
  rw [h3, finrank_map_inj (f := (rowCastL I.G hd).toLinearMap) (rowCastL I.G hd).injective]
  omega

/-- the absolute plane of a visit is not `0`: it contains `πx`, `Ω(x, y) = 1` -/
theorem kAbs_pos (DL : FlagLabelIn I FI Fg Fk P Kr) {j : ℕ} {ω : unitAreaLocus A}
    (h1 : ω ∈ DL.H j) (hS1 : I.G.V.Ωf (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ
      srcCone I.G P j ω) (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) = 1) : 0 < kAbs I r := by
  rcases Nat.eq_zero_or_pos (kAbs I r) with h0 | h0
  swap
  · exact h0
  exfalso
  have h2 := finrank_ker_abs DL h1
  rw [h0, add_zero] at h2
  have h3 := Submodule.eq_top_of_finrank_eq (h2.trans (Module.finrank_fin_fun ℝ).symm)
  have h4 : srcCone I.G P j ω ∈ LinearMap.ker (absProj I.G *
      labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin := by rw [h3]; trivial
  rw [LinearMap.mem_ker, mulVecLin_apply, ← mulVec_mulVec] at h4
  rw [← Ωf_absProj_mulVec, h4, map_zero, LinearMap.zero_apply] at hS1
  exact zero_ne_one hS1

/-- **the absolute plane of a close partner has the dimension of that of the source**: `P'` is the
graph of the increment over `P` (tex 3069), and the increment is small -/
theorem finrank_pplAbs {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1)
    → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p} {K : DiscreteConstants} (hd : K.d = G.V.dV)
    {src a : ℕ × P.𝒜} (hc : P.cmp src.2 ∈ G.completeC) (hc' : P.cmp a.2 ∈ G.completeC)
    (htr : IsUnit (annL G.V (labFrame G P src) (labFrame G P a)).det) {k₂ : ℕ}
    (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ)
    (hPg : ∀ x ∈ pplAbs G P hd a, ∃ c₂, x = frAbs G P hd L src *ᵥ c₂ + giAbs G P hd L src a *ᵥ c₂)
    (hFi : IsUnit ((frAbs G P hd L src).transpose * frAbs G P hd L src).det) {θ : ℝ} (hθ : θ < 1)
    (hsm : ∀ c, eucl (giAbs G P hd L src a *ᵥ c) ≤ θ * eucl (frAbs G P hd L src *ᵥ c)) :
    Module.finrank ℝ (pplAbs G P hd a) = k₂ := by
  set Fr := frAbs G P hd L src with hFr
  set Gi := giAbs G P hd L src a with hGi
  have h1 : pplAbs G P hd a = LinearMap.range (Fr + Gi).mulVecLin := by
    refine le_antisymm (fun x hx => ?_) ?_
    · obtain ⟨c, hc⟩ := hPg x hx
      exact ⟨c, by rw [mulVecLin_apply, add_mulVec, hc]⟩
    · rintro _ ⟨c, rfl⟩
      refine ⟨_, (mem_planeOf_iff G P hd a _).2
        ⟨((annL G.V (labFrame G P src) (labFrame G P a))⁻¹ * annL G.V (labFrame G P src)
          (labFrame G P src)) *ᵥ (L src *ᵥ c), rfl⟩, ?_⟩
      have h2 := gIncN_graph G.V (labFrame G P src) (labFrame G P a) (L src *ᵥ c)
      rw [mulVecLin_apply, coneMatK_eq_labFrame G P hd hc', ← h2, absK_mulVec_rowCast, mulVec_add,
        rowCast_add7, mulVecLin_apply, add_mulVec, hFr, hGi, frAbs_mulVec, giAbs_mulVec,
        ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      rfl
  have h3 : Function.Injective (Fr + Gi).mulVecLin := (injective_iff_map_eq_zero _).2 fun c h => by
    rw [mulVecLin_apply, add_mulVec] at h
    have h4 : Fr *ᵥ c = -(Gi *ᵥ c) := eq_neg_of_add_eq_zero_left h
    have h5 : eucl (Fr *ᵥ c) = eucl (Gi *ᵥ c) := by
      rw [h4, eucl_eq_norm, eucl_eq_norm, WithLp.toLp_neg, norm_neg]
    have h6 := hsm c
    rw [← h5] at h6
    have h7 := eucl_nonneg (Fr *ᵥ c)
    have h8 : eucl (Fr *ᵥ c) = 0 := by nlinarith
    have h9 : Fr *ᵥ c = 0 := by
      rw [eucl_eq_norm] at h8
      simpa using congrArg WithLp.ofLp (norm_eq_zero.1 h8)
    have h10 : (Fr.transpose * Fr)⁻¹ *ᵥ ((Fr.transpose * Fr) *ᵥ c) = c := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hFi, one_mulVec]
    rw [← h10, ← mulVec_mulVec, h9, mulVec_zero, mulVec_zero]
  rw [h1, LinearMap.finrank_range_of_inj h3, Module.finrank_fin_fun]

section Units

variable {K : DiscreteConstants} (hd : K.d = I.G.V.dV) {C : CodeIn P} {κ₂ κ' : ℝ}
  {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)}

/-- the constant of the main term: it is fixed before `h` ("compatible norms at this pair of hits",
tex 3880) -/
noncomputable def cMain (Rb CL cw : ℝ) : ℝ :=
  cRow I.G hd Rb * (cAP I.G.V * (CL * Real.exp 2 * (entrySum (absK I.G hd) * Rb) + Rb) *
    cIn I.G.V + entrySum (absProj I.G) * K.C * Rb * Real.exp cw)

/-- **The decomposition of the image of the increment at the first row**, with the bound in units of
the next cell of the absolute plane (tex 3873–3883): `h0` holds for the first row and the first
test; `hm'`, `hst` relate the integer `m'` of the next message to the two depths -/
theorem main_units (DL : FlagLabelIn I FI Fg Fk P Kr) {h j : ℕ} {ω : unitAreaLocus A}
    (h1 : ω ∈ DL.H j) (h2 : ω ∈ DL.H (j + h)) {W : ℕ → unitAreaLocus A → ℝ}
    (hW : W j ω - W (j + h) ω = (j : ℝ) - ((j + h : ℕ) : ℝ) +
      Real.log |DL.ln (PlaqueAtlasT.earlyPt P j ω).1 ⬝ᵥ
        flatTr I.G (j + h) j ω *ᵥ DL.ln (PlaqueAtlasT.earlyPt P (j + h) ω).1|)
    (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC) (hg : ω ∈ goodAt I.G j)
    (hS1 : I.G.V.Ωf (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω)
      (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) = 1)
    {Tp : TestPar} (hwc : Tp.c = C.c) (hτ : Tp.τ = Real.exp (-(10 * (h : ℝ)))) {a : ℕ × P.𝒜}
    (hok : ∃ a₁ : Fin 1 → ℝ, ∀ c : Fin (p + 1) → ℝ,
      eucl ((absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ c -
        I.G.V.Ωf (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c)
          (labRow I.G P (PlaqueAtlasT.earlyPt P j ω).1) •
            (CgL I.G.V (DL.ln (PlaqueAtlasT.earlyPt P j ω).1) *ᵥ a₁)) ≤
      Tp.τ * Tp.c * Real.exp (-W j ω) *
        eucl (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c))
    {N : ℕ} (hr1 : ω ∈ Ret N j) (hr2 : ω ∈ Ret N (j + h)) (ha : a ∈ Sc N j ω)
    (Li : IncLip I.G hd P h C Ret Sc κ₂ κ') {m : ℤ} (hm : W j ω - m < 2)
    (hp : cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc a) =
      cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc (PlaqueAtlasT.earlyPt P j ω).1))
    {Rb : ℝ} (hRb : 0 ≤ Rb) (hx : eucl (rows I.G j ω).1 ≤ Rb)
    (hup : ∀ v, eucl (blockMat I.G hd h j ω *ᵥ v) ≤ K.C * Real.exp h * eucl v)
    {m' : ℤ} {cw : ℝ} (hcw : 0 ≤ cw) (hm' : 0 ≤ W (j + h) ω - m')
    (hst : (m' : ℝ) ≤ W j ω + 2 * h + cw) :
    ∃ (c' : Fin (p + 1) → ℝ) (u : Fin I.G.V.dV → ℝ),
      absProj I.G *ᵥ I.G.ρ (γint I.G j (j + h) ω)
        ((absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ srcCone I.G P j ω) =
      absProj I.G *ᵥ (labFrame I.G P (PlaqueAtlasT.earlyPt P (j + h) ω).1 *ᵥ c') + u ∧
      Real.exp (-(h : ℝ)) * cRow I.G hd Rb * eucl u ≤ cMain (I := I) hd Rb Li.CL cw * sideA C m' :=
          by
  obtain ⟨a₁, ht⟩ := hok
  have hs := entrySum_nonneg (absK I.G hd)
  have hs' := entrySum_nonneg (absProj I.G)
  have hK := K.hC
  have hCL := Li.hCL
  have hx' : eucl (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω) ≤ Rb := by
    rw [(stratum_rows I.G P hg hc).1]; exact hx
  have hτ0 : 0 ≤ Tp.τ := hτ ▸ (Real.exp_pos _).le
  have hτ1 : Tp.τ ≤ 1 := by rw [hτ]; exact Real.exp_le_one_iff.2 (by simp)
  have hcD := (mul_pos C.hc (Real.exp_pos (-W j ω))).le
  have hT := ht (srcCone I.G P j ω)
  rw [hS1, one_smul, hwc] at hT
  have hT' := hT.trans (mul_le_mul_of_nonneg_left hx'
    (mul_nonneg (mul_nonneg hτ0 C.hc.le) (Real.exp_pos _).le))
  have hH : eucl ((absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ
      srcCone I.G P j ω) ≤ Li.CL * Real.exp 2 * (entrySum (absK I.G hd) * Rb) *
        (C.c * Real.exp (-W j ω)) := by
    have h3 := Li.hHu hr1 hr2 ha hm hp (srcCone I.G P j ω)
    rw [gIncLK_mulVec, absK_mulVec_rowCast, eucl_rowCast7, mulVec_mulVec] at h3
    refine h3.trans ?_
    have h4 : eucl (absK I.G hd *ᵥ (coneMatK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ
        srcCone I.G P j ω)) ≤ entrySum (absK I.G hd) * Rb := by
      refine (eucl_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left ?_ hs)
      rw [coneMatK_eq_labFrame I.G P hd hc, eucl_rowCast7]; exact hx'
    calc _ ≤ Li.CL * Real.exp 2 * (C.c * Real.exp (-W j ω)) * (entrySum (absK I.G hd) * Rb) := by
          gcongr
      _ = _ := by ring
  have hB : ∀ v, eucl (I.G.ρ (γint I.G j (j + h) ω) v) ≤ K.C * Real.exp h * eucl v := fun v => by
    have h3 := hup (rowCast I.G hd v)
    rwa [Sat11Row.blockMat_rowCast, eucl_rowCast7, eucl_rowCast7] at h3
  obtain ⟨c', u, e, hu⟩ := main_abs DL h1 h2 hW hτ0 hτ1 C.hc.le hK hT' hRb hH hB
  refine ⟨c', u, e, ?_⟩
  have hcR := cRow_nonneg I.G hd hRb
  have h3 : C.c * Real.exp (-W (j + h) ω) ≤ sideA C m' :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) C.hc.le
  have h4 : Tp.τ * (C.c * Real.exp (-W j ω)) ≤ Real.exp cw * sideA C m' := by
    have h5 : Real.exp (-(10 * (h : ℝ))) * Real.exp (-W j ω) ≤
        Real.exp cw * Real.exp (-(m' : ℝ)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
      exact Real.exp_le_exp.2 (by linarith)
    calc _ = C.c * (Real.exp (-(10 * (h : ℝ))) * Real.exp (-W j ω)) := by rw [hτ]; ring
      _ ≤ C.c * (Real.exp cw * Real.exp (-(m' : ℝ))) := mul_le_mul_of_nonneg_left h5 C.hc.le
      _ = _ := by unfold sideA; ring
  have hin := cIn_nonneg I.G.V
  have hap := cAP_nonneg I.G.V
  have he : Real.exp (-(h : ℝ)) * Real.exp h = 1 := by rw [← Real.exp_add]; simp
  set M := cAP I.G.V * (Li.CL * Real.exp 2 * (entrySum (absK I.G hd) * Rb) + Rb) * cIn I.G.V
    with hM
  have hM0 : 0 ≤ M := by positivity
  have hN0 : 0 ≤ entrySum (absProj I.G) * K.C * Rb := by positivity
  calc Real.exp (-(h : ℝ)) * cRow I.G hd Rb * eucl u ≤
        Real.exp (-(h : ℝ)) * cRow I.G hd Rb * (Real.exp h * (M * (C.c * Real.exp (-W (j + h) ω))) +
          Real.exp h * (entrySum (absProj I.G) * K.C * Rb * (Tp.τ * (C.c * Real.exp (-W j ω))))) :=
        mul_le_mul_of_nonneg_left hu (mul_nonneg (Real.exp_pos _).le hcR)
    _ = (Real.exp (-(h : ℝ)) * Real.exp h) * (cRow I.G hd Rb * (M * (C.c * Real.exp (-W (j + h) ω))
        +
          entrySum (absProj I.G) * K.C * Rb * (Tp.τ * (C.c * Real.exp (-W j ω))))) := by ring
    _ ≤ (Real.exp (-(h : ℝ)) * Real.exp h) * (cRow I.G hd Rb * (M * sideA C m' +
          entrySum (absProj I.G) * K.C * Rb * (Real.exp cw * sideA C m'))) := by
        rw [he]; gcongr
    _ = _ := by rw [he, cMain, ← hM]; ring

/-- the map of the coordinates preserves distances to planes -/
lemma distTo_rowCast_le {E : Submodule ℝ (Fin K.d → ℝ)} {v e u : Fin I.G.V.dV → ℝ}
    (he : rowCast I.G hd e ∈ E) (h : v = e + u) : distTo E (rowCast I.G hd v) ≤ eucl u := by
  rw [h, rowCast_add7]
  refine (distTo_mem_add E _ he).le.trans ?_
  exact (distTo_le_eucl _ _).trans (eucl_rowCast7 I.G hd u).le

/-- **The main term in the absolute plane in units of the next mesh** (tex 3875–3881), at the
objects of the grid inputs -/
theorem hmain₂_of (h : ℕ) {j : ℕ} {ω : unitAreaLocus A} {a : ℕ × P.𝒜} {k₂ : ℕ}
    (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ) (Lr : Matrix (Fin k₂) (Fin (p + 1)) ℝ)
    (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC)
    (hc' : P.cmp (PlaqueAtlasT.earlyPt P (j + h) ω).1.2 ∈ I.G.completeC)
    (hLF : ∀ c : Fin (p + 1) → ℝ, labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ
      (c - L (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ (Lr *ᵥ c)) ∈ I.G.V.K)
    (hLG : ∀ c : Fin (p + 1) → ℝ,
      (absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ
        (c - L (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ (Lr *ᵥ c)) = 0)
    (hE : planeOf I.G P hd (PlaqueAtlasT.earlyPt P (j + h) ω).1 =
      (planeOf I.G P hd (PlaqueAtlasT.earlyPt P j ω).1).map (blockMat I.G hd h j ω).mulVecLin)
    {u : Fin I.G.V.dV → ℝ} {c' : Fin (p + 1) → ℝ}
    (e : absProj I.G *ᵥ I.G.ρ (γint I.G j (j + h) ω)
        ((absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ srcCone I.G P j ω) =
      absProj I.G *ᵥ (labFrame I.G P (PlaqueAtlasT.earlyPt P (j + h) ω).1 *ᵥ c') + u) :
    distTo ((eplAbs I.G P hd L (PlaqueAtlasT.earlyPt P j ω).1).map
        (amAbs I.G hd (blockMat I.G hd h j ω)).mulVecLin)
      (amAbs I.G hd (blockMat I.G hd h j ω) *ᵥ (giAbs I.G P hd L (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ
        (Lr *ᵥ srcCone I.G P j ω))) ≤ eucl u := by
  have e1 : giAbs I.G P hd L (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ (Lr *ᵥ srcCone I.G P j ω) =
      absK I.G hd *ᵥ rowCast I.G hd
        ((absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ srcCone I.G P j ω) := by
    have h0 := hLG (srcCone I.G P j ω)
    rw [Matrix.mulVec_sub, sub_eq_zero] at h0
    rw [giAbs_mulVec, ← Matrix.mulVec_mulVec, ← h0, absK_mulVec_rowCast, ← Matrix.mulVec_mulVec]
    congr 1
    have h1 := absK_idem I.G hd (rowCast I.G hd (gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ
      srcCone I.G P j ω))
    rw [absK_mulVec_rowCast, absK_mulVec_rowCast] at h1
    have h2 : ∀ x y : Fin I.G.V.dV → ℝ, rowCast I.G hd x = rowCast I.G hd y → x = y := fun x y h =>
      (rowCastL I.G hd).injective h
    exact (h2 _ _ h1).symm
  rw [e1, amAbs_absK, Sat11Row.blockMat_rowCast, absK_mulVec_rowCast,
    eplAbs_eq hd hc L Lr hLF, ← map_absK, ← hE]
  refine distTo_rowCast_le hd ?_ e
  refine ⟨_, (mem_planeOf_iff I.G P hd _ _).2 ⟨c', rfl⟩, ?_⟩
  rw [mulVecLin_apply, coneMatK_eq_labFrame I.G P hd hc', absK_mulVec_rowCast]

/-- **The main term in the full plane if `Q = 0`**: then `K ⊂ D` (`K_le_plane`) and the estimate is
that of the absolute plane, since `𝖠` fixes `K` -/
theorem hmain₁_of (h : ℕ) {j : ℕ} {ω : unitAreaLocus A} {a : ℕ × P.𝒜}
    (hc' : P.cmp (PlaqueAtlasT.earlyPt P (j + h) ω).1.2 ∈ I.G.completeC)
    (hK : ∀ k ∈ I.G.V.K, ∃ c, k = labFrame I.G P (PlaqueAtlasT.earlyPt P (j + h) ω).1 *ᵥ c)
    (hE : planeOf I.G P hd (PlaqueAtlasT.earlyPt P (j + h) ω).1 =
      (planeOf I.G P hd (PlaqueAtlasT.earlyPt P j ω).1).map (blockMat I.G hd h j ω).mulVecLin)
    {u : Fin I.G.V.dV → ℝ} {c' : Fin (p + 1) → ℝ}
    (e : absProj I.G *ᵥ I.G.ρ (γint I.G j (j + h) ω)
        ((absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a) *ᵥ srcCone I.G P j ω) =
      absProj I.G *ᵥ (labFrame I.G P (PlaqueAtlasT.earlyPt P (j + h) ω).1 *ᵥ c') + u) :
    distTo ((planeOf I.G P hd (PlaqueAtlasT.earlyPt P j ω).1).map (blockMat I.G hd h j ω).mulVecLin)
      (blockMat I.G hd h j ω *ᵥ (gIncLK I.G P hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ
        srcCone I.G P j ω)) ≤ eucl u := by
  set γ := γint I.G j (j + h) ω
  set x := gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ srcCone I.G P j ω
  set D' := labFrame I.G P (PlaqueAtlasT.earlyPt P (j + h) ω).1
  have hsub : ∀ v : Fin I.G.V.dV → ℝ, v - absProj I.G *ᵥ v ∈ I.G.V.K := fun v => by
    rw [absProj_eq]; exact I.G.V.sub_incl_mem_K v
  have e1 : absProj I.G *ᵥ I.G.ρ γ x = absProj I.G *ᵥ I.G.ρ γ (absProj I.G *ᵥ x) := by
    have h1 := absProj_mulVec_of_mem_K I.G (hsub x)
    have h2 := I.G.ρ_K γ _ (hsub x)
    rw [map_sub, sub_eq_iff_eq_add] at h2
    rw [h2, mulVec_add, h1, zero_add]
  rw [← Matrix.mulVec_mulVec] at e
  rw [e] at e1
  obtain ⟨c₁, h1⟩ := hK _ (hsub (I.G.ρ γ x))
  obtain ⟨c₂, h2⟩ := hK _ (hsub (D' *ᵥ c'))
  rw [← hE, gIncLK_mulVec, Sat11Row.blockMat_rowCast]
  refine distTo_rowCast_le hd (e := D' *ᵥ (c₁ + (c' - c₂))) ?_ ?_
  · exact (mem_planeOf_iff I.G P hd _ _).2 ⟨_, (coneMatK_eq_labFrame I.G P hd hc' _).symm⟩
  · rw [mulVec_add, mulVec_sub, ← h1, ← h2, e1]; abel

/-- **whether a coarser graph into the kernel is present**, `Q ≠ 0`, `dim Q = d_q` (tex 2878, 2880)
-/
def qB (dq : ℕ) : Bool := decide (dq ≠ 0)

lemma qB_true {dq : ℕ} : qB dq = true ↔ dq ≠ 0 := by simp [qB]

lemma qB_false {dq : ℕ} : qB dq = false ↔ dq = 0 := by simp [qB]

/-- the constant of the main term in the full plane: that of `Sat12Disc.main_full` if `Q ≠ 0` (tex
3885–3894), that of the absolute plane if `Q = 0` -/
noncomputable def cMainF (q : Bool) (Rb CL cw : ℝ) : ℝ :=
  if q then cRow I.G hd Rb * (CL * Real.exp 2 * Rb * (2 + (1 + K.C) * entrySum (absK I.G hd)))
  else cMain (I := I) hd Rb CL cw

lemma cMain_nonneg (hd : K.d = I.G.V.dV) {Rb CL cw : ℝ} (hRb : 0 ≤ Rb) (hCL : 0 ≤ CL) :
    0 ≤ cMain (I := I) hd Rb CL cw := by
  have h1 := cRow_nonneg I.G hd hRb
  have h2 := cAP_nonneg I.G.V
  have h3 := cIn_nonneg I.G.V
  have h4 := entrySum_nonneg (absK I.G hd)
  have h5 := entrySum_nonneg (absProj I.G)
  have h6 := K.hC
  unfold cMain
  positivity

/-- the increments at a late visit are contractions -/
lemma small_of_late {h : ℕ} {CH ρ ρ₂ : ℝ} (hCH : 0 ≤ CH) (hρ : ρ ≤ ρ₂) (hρ₂ : 0 ≤ ρ₂)
    (hl : cAbs I.G hd K.C ^ 2 * Real.exp (2 * h) * CH * ρ₂ ≤ 1 / 2) : CH * ρ ≤ 1 / 2 := by
  have h1 : 1 ≤ cAbs I.G hd K.C := by
    have h2 := entrySum_nonneg (absK I.G hd)
    have h3 := K.hC
    unfold cAbs
    nlinarith [mul_nonneg (sq_nonneg (entrySum (absK I.G hd))) h3]
  have h4 : 1 ≤ cAbs I.G hd K.C ^ 2 * Real.exp (2 * h) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) (Real.one_le_exp (by positivity))
  have h5 : 0 ≤ CH * ρ₂ := mul_nonneg hCH hρ₂
  calc CH * ρ ≤ CH * ρ₂ := mul_le_mul_of_nonneg_left hρ hCH
    _ ≤ cAbs I.G hd K.C ^ 2 * Real.exp (2 * h) * (CH * ρ₂) := le_mul_of_one_le_left h5 h4
    _ ≤ 1 / 2 := by rw [← mul_assoc]; exact hl

/-- **Data for Lemma 9.6 at a discrete stage** (tex 3832–3896), once the fine cells
(`Sat12Disc.PlaneCode`) and the increments (`Sat12Disc.IncLip`, `C_L`) are given: that the partners
are labels of complete components, and four inequalities between constants. `cw` is the constant of
the change of the depth, `ρ₁, ρ₂` the bounds of the test scales at the late visits, `Rn` the radius
of the cells. the main terms, the dimensions of the absolute planes (`hk₂`, `hdim₂`) are theorems
-/
structure NearNum (Ret : ℕ → ℕ → Set (unitAreaLocus A))
    (Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)) (h : ℕ) (q : Bool) (κ₂ CL Rb cw ρ₁ ρ₂ Rn : ℝ) :
    Prop where
  /-- (D) the partners in the matching cell are labels of complete components (they lie in the patch
  of a hit, tex 2868–2872) -/
  hcP : ∀ N j ω, ω ∈ Ret N j → ω ∈ Ret N (j + h) → ∀ a ∈ Sc N j ω, P.cmp a.2 ∈ I.G.completeC
  /-- (C) "Take `e^{2h} r_*` sufficiently small, by using late visits" (tex 3845–3846) -/
  hlate₁ : K.C ^ 2 * Real.exp (2 * h) * (CL * Real.exp 2) * ρ₁ ≤ 1 / 2
  /-- (C) the same in the absolute plane -/
  hlate₂ : cAbs I.G hd K.C ^ 2 * Real.exp (2 * h) * (CL * Real.exp 2) * ρ₂ ≤ 1 / 2
  /-- (C) the radius of the successor cells -/
  hRn₁ : 4 * (2 * (cMainF (I := I) hd q Rb CL cw + cRow I.G hd Rb * K.C * Rb * (2 * Real.exp cw) +
    K.C ^ 2 * (2 * Real.exp cw))) ≤ Rn
  /-- (C) the same in the absolute plane -/
  hRn₂ : 4 * (2 * (cMain (I := I) hd Rb CL cw + cRow I.G hd Rb * cAbs I.G hd K.C *
    (entrySum (absK I.G hd) * Rb) * (κ₂ * Real.exp cw) +
    cAbs I.G hd K.C ^ 2 * (κ₂ * Real.exp cw))) ≤ Rn

end Units

end Main

section Moves

variable (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p)

/-- **The planes of the visits are transported by the deck matrices**, `D_{j+l} = 𝖠 D_j` (tex
3719, 3687–3689), at all visits of the source. Almost every source of the stage has this property
-/
def PlaneMoves : Set (unitAreaLocus A) :=
  {ω | ∀ j l : ℕ, LinearMap.range (labFrame G P (PlaqueAtlasT.earlyPt P (j + l) ω).1).mulVecLin =
    (LinearMap.range (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1).mulVecLin).map
      (G.ρ (γint G j (j + l) ω)).toLinearMap}

variable {G P}

lemma planeOf_eq_map {K : DiscreteConstants} (hd : K.d = G.V.dV) {a : ℕ × P.𝒜}
    (ha : P.cmp a.2 ∈ G.completeC) : planeOf G P hd a =
      (LinearMap.range (labFrame G P a).mulVecLin).map (rowCastL G hd).toLinearMap := by
  ext v
  rw [mem_planeOf_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨_, ⟨c, rfl⟩, (coneMatK_eq_labFrame G P hd ha c).symm⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨c, (coneMatK_eq_labFrame G P hd ha c).symm⟩

/-- the field `PlaneCode.hEt`, at a source with transported planes -/
theorem PlaneMoves.epl {K : DiscreteConstants} (hd : K.d = G.V.dV) {ω : unitAreaLocus A}
    (h : ω ∈ PlaneMoves G P) (j l : ℕ)
    (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC)
    (hc' : P.cmp (PlaqueAtlasT.earlyPt P (j + l) ω).1.2 ∈ G.completeC) :
    planeOf G P hd (PlaqueAtlasT.earlyPt P (j + l) ω).1 =
      (planeOf G P hd (PlaqueAtlasT.earlyPt P j ω).1).map (blockMat G hd l j ω).mulVecLin := by
  rw [planeOf_eq_map hd hc', planeOf_eq_map hd hc, h j l, ← Submodule.map_comp,
      ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun v => ?_
  exact (Sat11Row.blockMat_rowCast G hd l j ω v).symm

end Moves

end Sat13Disc
end RationalBilliards
