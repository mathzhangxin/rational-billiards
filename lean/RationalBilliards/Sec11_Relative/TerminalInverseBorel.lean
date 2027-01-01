/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PartnerBranches
import RationalBilliards.Sec11_Relative.TerminalChoice
import RationalBilliards.Sec11_Relative.TerminalCorrectionAlgebra

/-!
# The terminal right inverse of the relative case as a Borel function

For the second row `y` at the terminal point the splitting of `π` over `E_n`, corrected so that it
is orthogonal to `y`, is given by a formula in the marked frame; its components in `E_n` and `K`
are Borel (`measurable_borH`, `measurable_borK`) and bounded (`eucl_embL_le`, tex 1995).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Rel

open Dynamics Moduli Thm18 StratumCharts StageRelV6 StageRelV7 StratumRel RelForecastTests MixedCase
  RelPins StageMixRelV9 StageChartsV2 RelCocyclePin CocyclePinS Pencils115 RelPrefix58 Sat6RelGraph
  Cor59Alg Sat9Rel Sat10Rel Sat11Rel Sat13Rel Sat14Rel

section Alg

variable {d nB r n : ℕ}

/-- the Euclidean projection off the line of `y` -/
noncomputable def pyL (y : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  LinearMap.id - (((y ⬝ᵥ y)⁻¹ • (dotProductBilin ℝ ℝ y))).smulRight y

lemma pyL_apply (y v : Fin d → ℝ) : pyL y v = v - ((y ⬝ᵥ y)⁻¹ * (y ⬝ᵥ v)) • y := rfl

lemma pyL_self {y : Fin d → ℝ} (hy : y ⬝ᵥ y ≠ 0) : pyL y y = 0 := by
  rw [pyL_apply, inv_mul_cancel₀ hy, one_smul, sub_self]

lemma pyL_dot_self {y : Fin d → ℝ} (hy : y ⬝ᵥ y ≠ 0) (a : Fin d → ℝ) : pyL y a ⬝ᵥ y = 0 := by
  rw [pyL_apply, sub_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm a y]
  field_simp
  ring

lemma pyL_dot {y : Fin d → ℝ} (hy : y ⬝ᵥ y ≠ 0) (a v : Fin d → ℝ) :
    pyL y a ⬝ᵥ pyL y v = pyL y a ⬝ᵥ v := by
  conv_lhs => rw [pyL_apply y v, dotProduct_sub, dotProduct_smul, pyL_dot_self hy, smul_zero,
    sub_zero]

/-- if `a + p` is orthogonal to `p`, then `a + p` is shorter than `a` -/
lemma eucl_add_le_of_orth {a p : Fin d → ℝ} (h : p ⬝ᵥ (a + p) = 0) : eucl (a + p) ≤ eucl a := by
  rw [eucl, eucl]
  refine Real.sqrt_le_sqrt ?_
  have h1 : a ⬝ᵥ a = (a + p) ⬝ᵥ (a + p) + p ⬝ᵥ p := by
    have h2 : a ⬝ᵥ a = (a + p) ⬝ᵥ (a + p) - 2 * (p ⬝ᵥ (a + p)) + p ⬝ᵥ p := by
      simp only [dotProduct_add, add_dotProduct]
      rw [dotProduct_comm p a]; ring
    rw [h2, h]; ring
  rw [h1]
  have : 0 ≤ p ⬝ᵥ p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  linarith

lemma eucl_pyL_le {y : Fin d → ℝ} (hy : y ⬝ᵥ y ≠ 0) (v : Fin d → ℝ) :
    eucl (pyL y v) ≤ eucl v := by
  have h : pyL y v = v + -(((y ⬝ᵥ y)⁻¹ * (y ⬝ᵥ v)) • y) := by rw [pyL_apply, sub_eq_add_neg]
  rw [h]
  refine eucl_add_le_of_orth ?_
  rw [← h, neg_dotProduct, smul_dotProduct, dotProduct_comm y (pyL y v), pyL_dot_self hy,
      smul_zero, neg_zero]

/-- `(b, k) ↦ (P b, k)`, the frame of the preimage of `E_n` in `𝓑 = B ⊕ K` -/
noncomputable def embL (P : Matrix (Fin nB) (Fin n) ℝ) :
    (Fin (n + r) → ℝ) →ₗ[ℝ] (Fin (nB + r) → ℝ) where
  toFun z := Fin.append (P *ᵥ bP z) (kP z)
  map_add' b b' := by
    funext i
    simp only [map_add, Matrix.mulVec_add, Pi.add_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp
  map_smul' t b := by
    funext i
    simp only [map_smul, Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp

lemma embL_apply (P : Matrix (Fin nB) (Fin n) ℝ) (z : Fin (n + r) → ℝ) :
    embL (r := r) P z = Fin.append (P *ᵥ bP z) (kP z) := rfl

lemma bP_embL (P : Matrix (Fin nB) (Fin n) ℝ) (z : Fin (n + r) → ℝ) :
    bP (embL (r := r) P z) = P *ᵥ bP z := bP_append _ _

lemma embL_append (P : Matrix (Fin nB) (Fin n) ℝ) (h : Fin n → ℝ) (k : Fin r → ℝ) :
    embL (r := r) P (Fin.append h k) = Fin.append (P *ᵥ h) k := by
  rw [embL_apply, bP_append]
  congr 1
  funext i
  simp [kP, LinearMap.funLeft_apply]

lemma embL_injective {P : Matrix (Fin nB) (Fin n) ℝ} (hP : 0 < gramDet P) :
    Function.Injective (embL (r := r) P) := by
  intro z z' h
  have h1 := congrArg bP h
  rw [bP_embL, bP_embL] at h1
  have h2 := (gramDet_pos_iff _).1 hP h1
  have h3 : kP z = kP z' := by
    have h4 := congrArg kP h
    have e : ∀ w : Fin (n + r) → ℝ, kP (embL (r := r) P w) = kP w := fun w => by
      funext i; simp [embL_apply, kP, LinearMap.funLeft_apply]
    rwa [e, e] at h4
  rw [← append_bP_kP z, ← append_bP_kP z', h2, h3]

/-- the frame off `y` -/
noncomputable def ofA (MF : Matrix (Fin d) (Fin (nB + r)) ℝ) (y : Fin d → ℝ) :
    Matrix (Fin d) (Fin (nB + r)) ℝ := LinearMap.toMatrix' (pyL y) * MF

/-- the frame of `Ê_n + K` off `y` -/
noncomputable def ofB (MF : Matrix (Fin d) (Fin (nB + r)) ℝ) (y : Fin d → ℝ)
    (P : Matrix (Fin nB) (Fin n) ℝ) : Matrix (Fin d) (Fin (n + r)) ℝ :=
  ofA MF y * LinearMap.toMatrix' (embL (r := r) P)

/-- the solution of the normal equations -/
noncomputable def corM (J : Matrix (Fin nB) (Fin nB) ℝ) (MF : Matrix (Fin d) (Fin (nB + r)) ℝ)
    (y : Fin d → ℝ) (P : Matrix (Fin nB) (Fin n) ℝ) : Matrix (Fin (n + r)) (Fin n) ℝ :=
  -(((ofB MF y P)ᵀ * ofB MF y P)⁻¹ * ((ofB MF y P)ᵀ * (ofA MF y *
    LinearMap.toMatrix' (refL (r := r) J P))))

variable {MF : Matrix (Fin d) (Fin (nB + r)) ℝ} {y : Fin d → ℝ} {P : Matrix (Fin nB) (Fin n) ℝ}
  {J : Matrix (Fin nB) (Fin nB) ℝ}

lemma ofA_mulVec (u : Fin (nB + r) → ℝ) : ofA MF y *ᵥ u = pyL y (MF *ᵥ u) := by
  rw [ofA, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec]

lemma ofB_mulVec (z : Fin (n + r) → ℝ) : ofB MF y P *ᵥ z = pyL y (MF *ᵥ embL P z) := by
  rw [ofB, ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, ofA_mulVec]

lemma corM_mulVec (b : Fin n → ℝ) : corM J MF y P *ᵥ b =
    -(((ofB MF y P)ᵀ * ofB MF y P)⁻¹ *ᵥ ((ofB MF y P)ᵀ *ᵥ (pyL y (MF *ᵥ refL J P b)))) := by
  rw [corM, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, LinearMap.toMatrix'_mulVec, ofA_mulVec]

/-- the vector of the complement -/
noncomputable def cmpV (J : Matrix (Fin nB) (Fin nB) ℝ) (MF : Matrix (Fin d) (Fin (nB + r)) ℝ)
    (y : Fin d → ℝ) (P : Matrix (Fin nB) (Fin n) ℝ) (b : Fin n → ℝ) : Fin (nB + r) → ℝ :=
  refL J P b + embL P (corM J MF y P *ᵥ b)

/-- the normal equations -/
lemma normal_eq (hB : 0 < gramDet (ofB MF y P)) (b : Fin n → ℝ) (w : Fin (n + r) → ℝ) :
    pyL y (MF *ᵥ embL P w) ⬝ᵥ pyL y (MF *ᵥ cmpV J MF y P b) = 0 := by
  have h1 : (ofB MF y P)ᵀ *ᵥ pyL y (MF *ᵥ cmpV J MF y P b) = 0 := by
    rw [cmpV, Matrix.mulVec_add, map_add, ← ofB_mulVec, Matrix.mulVec_add, corM_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_gram hB), Matrix.one_mulVec, add_neg_cancel]
  rw [← ofB_mulVec, dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, h1,
    zero_dotProduct]

/-- a vector of `𝓑` that solves the normal equations is a vector of the complement -/
lemma exists_cmpV (hB : 0 < gramDet (ofB MF y P)) {u : Fin (nB + r) → ℝ} {b : Fin n → ℝ}
    {z : Fin (n + r) → ℝ} (hu : u = refL J P b + embL P z)
    (h : ∀ w, pyL y (MF *ᵥ embL P w) ⬝ᵥ pyL y (MF *ᵥ u) = 0) : u = cmpV J MF y P b := by
  have h1 : (ofB MF y P)ᵀ *ᵥ (ofB MF y P *ᵥ (z - corM J MF y P *ᵥ b)) = 0 := by
    have h2 : ofB MF y P *ᵥ (z - corM J MF y P *ᵥ b) =
        pyL y (MF *ᵥ u) - pyL y (MF *ᵥ cmpV J MF y P b) := by
      rw [ofB_mulVec, ← map_sub, ← Matrix.mulVec_sub, hu, cmpV, map_sub]
      congr 2; abel
    rw [h2]
    refine dotProduct_eq_zero _ fun w => ?_
    rw [Matrix.mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm, ofB_mulVec, dotProduct_sub,
      h w, normal_eq hB b w, sub_zero]
  have h3 : z - corM J MF y P *ᵥ b = 0 := by
    have h4 := congrArg (((ofB MF y P)ᵀ * ofB MF y P)⁻¹ *ᵥ ·) h1
    simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at h4
    rwa [← Matrix.mul_assoc, Matrix.mul_assoc _ _ (ofB MF y P), Matrix.nonsing_inv_mul _
      (isUnit_gram hB), Matrix.one_mulVec] at h4
  rw [hu, cmpV, sub_eq_zero.1 h3]

/-- **the bound of the correction** (tex 1995) -/
lemma eucl_embL_le (hy : y ⬝ᵥ y ≠ 0) (hB : 0 < gramDet (ofB MF y P)) {C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ u, eucl (MF *ᵥ u) ≤ C * eucl u)
    (h2 : ∀ u, eucl u ≤ C ^ 2 * eucl (pyL y (MF *ᵥ u))) (b : Fin n → ℝ) :
    eucl (embL (r := r) P (corM J MF y P *ᵥ b)) ≤ 2 * (C ^ 3) ^ 2 * eucl (refL (r := r) J P b) := by
  set a := refL (r := r) J P b with ha
  set e := embL (r := r) P (corM J MF y P *ᵥ b) with he
  have k1 : eucl (pyL y (MF *ᵥ (a + e))) ≤ eucl (pyL y (MF *ᵥ a)) := by
    rw [Matrix.mulVec_add, map_add]
    refine eucl_add_le_of_orth ?_
    rw [← map_add, ← Matrix.mulVec_add]
    exact normal_eq hB b _
  have k2 : eucl (a + e) ≤ C ^ 3 * eucl a := by
    calc eucl (a + e) ≤ C ^ 2 * eucl (pyL y (MF *ᵥ (a + e))) := h2 _
      _ ≤ C ^ 2 * (C * eucl a) := mul_le_mul_of_nonneg_left
          (k1.trans ((eucl_pyL_le hy _).trans (h1 a))) (by positivity)
      _ = _ := by ring
  have k3 : eucl e ≤ eucl (a + e) + eucl a := by
    have h3 : e = (a + e) + -a := by abel
    calc eucl e = eucl ((a + e) + -a) := by rw [← h3]
      _ ≤ _ := (eucl_add_le _ _).trans (by rw [eucl_neg])
  have k4 : eucl a ≤ C ^ 3 * eucl a := by
    calc eucl a ≤ C ^ 2 * eucl (pyL y (MF *ᵥ a)) := h2 _
      _ ≤ C ^ 2 * (C * eucl a) := mul_le_mul_of_nonneg_left
          ((eucl_pyL_le hy _).trans (h1 a)) (by positivity)
      _ = _ := by ring
  have k5 : C ^ 3 * eucl a ≤ C ^ 3 * (C ^ 3 * eucl a) :=
    mul_le_mul_of_nonneg_left k4 (by positivity)
  calc eucl e ≤ 2 * (C ^ 3 * eucl a) := by linarith
    _ ≤ 2 * (C ^ 3 * (C ^ 3 * eucl a)) := by linarith
    _ = _ := by ring

/-- `B = E_n ⊕ J E_n` for a Lagrangian frame -/
lemma exists_split (hJo : Jᵀ * J = 1) (hP : 0 < gramDet P) (hlag : IsLag J P)
    (u : Fin (nB + r) → ℝ) : ∃ (b : Fin n → ℝ) (z : Fin (n + r) → ℝ),
      u = refL J P b + embL P z := by
  obtain ⟨h, hh⟩ := hlag (bP u - yv J P (Pᵀ *ᵥ (Jᵀ *ᵥ bP u))) fun w => by
    rw [dot_mulVec_r, dot_mulVec_r, Matrix.mulVec_sub, Matrix.mulVec_sub, pair_yv hJo hP, sub_self,
      zero_dotProduct]
  refine ⟨Pᵀ *ᵥ (Jᵀ *ᵥ bP u), Fin.append h (kP u), ?_⟩
  rw [embL_append, ← hh]
  conv_lhs => rw [← append_bP_kP u]
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp [refL]

end Alg

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ}

/-- the bounds of the marked data at a good point, from its size -/
lemma bounds_of_good {C : ℝ} {Y : unitAreaLocus A} (hg : Y ∈ I.G.good) (h4 : szY I Y ≤ C) : 0 ≤ C ∧
    (∀ u, eucl (frS I.G Y u) ≤ C * eucl u) ∧ (∀ u, eucl u ≤ C * eucl (frS I.G Y u)) ∧
    ∀ v, eucl (v - I.G.V.Ωf (I.G.dev (I.G.sec Y)).1 v • (I.G.dev (I.G.sec Y)).2) ≤ C * eucl v := by
  have h1 := entrySum_nonneg' (matF I Y)
  have h2 := entrySum_nonneg' (((matF I Y)ᵀ * matF I Y)⁻¹ * (matF I Y)ᵀ)
  have h3 := entrySum_nonneg' (matP I Y)
  rw [szY] at h4
  have hF : ∀ u, frS I.G Y u = matF I Y *ᵥ u := fun u => by
    rw [matF, LinearMap.toMatrix'_mulVec]
  have hg' : I.G.pr (I.G.sec Y) ∈ I.G.good := by rw [I.G.pr_sec _ hg.2]; exact hg
  have hpos : 0 < gramDet (matF I Y) := (gramDet_pos_iff _).2 fun u v huv => by
    have h5 := frV_injective hg'
    rw [frV_sec hg] at h5
    exact h5 (by rw [hF, hF]; exact huv)
  refine ⟨by linarith, fun u => ?_, fun u => ?_, fun v => ?_⟩
  · rw [hF]
    exact (eucl_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (eucl_nonneg _))
  · have h5 : (((matF I Y)ᵀ * matF I Y)⁻¹ * (matF I Y)ᵀ) *ᵥ (matF I Y *ᵥ u) = u := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_gram hpos),
        Matrix.one_mulVec]
    have h6 := eucl_mulVec_le (((matF I Y)ᵀ * matF I Y)⁻¹ * (matF I Y)ᵀ) (matF I Y *ᵥ u)
    rw [h5] at h6
    rw [hF]
    exact h6.trans (mul_le_mul_of_nonneg_right (by linarith) (eucl_nonneg _))
  · have h5 : v - I.G.V.Ωf (I.G.dev (I.G.sec Y)).1 v • (I.G.dev (I.G.sec Y)).2 =
        matP I Y *ᵥ v := by
      rw [matP, LinearMap.toMatrix'_mulVec]; rfl
    rw [h5]
    exact (eucl_mulVec_le _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (eucl_nonneg _))

/-- the second row at a terminal point -/
noncomputable def yS (I : StratumInputs 𝔐 μ) (Y : unitAreaLocus A) : Fin I.G.V.dV → ℝ :=
  (I.G.dev (I.G.sec Y)).2

lemma matF_mulVec (Y : unitAreaLocus A) (u : Fin (I.G.V.N - 2 + I.G.V.r) → ℝ) :
    matF I Y *ᵥ u = frS I.G Y u := by rw [matF, LinearMap.toMatrix'_mulVec]

lemma yS_ne (Y : unitAreaLocus A) : yS I Y ⬝ᵥ yS I Y ≠ 0 := fun h => by
  have h1 : yS I Y = 0 := dotProduct_self_eq_zero.1 h
  have h2 : I.G.V.Ωf (I.G.dev (I.G.sec Y)).1 (yS I Y) = 1 := I.G.dev_area _
  rw [h1, map_zero] at h2
  exact zero_ne_one h2

variable {n : ℕ} {PS : unitAreaLocus A → Matrix (Fin (I.G.V.N - 2)) (Fin n) ℝ}

/-- the frame is bounded below off `y` -/
lemma le_pyL {C : ℝ} {Y : unitAreaLocus A} (hg : Y ∈ I.G.good) (hC : szY I Y ≤ C)
    (u : Fin (I.G.V.N - 2 + I.G.V.r) → ℝ) :
    eucl u ≤ C ^ 2 * eucl (pyL (yS I Y) (matF I Y *ᵥ u)) := by
  obtain ⟨hC0, -, a2, a3⟩ := bounds_of_good hg hC
  rw [matF_mulVec]
  have h5 : frS I.G Y u ∈ (LinearMap.range (frS I.G Y) : Set (Fin I.G.V.dV → ℝ)) := ⟨u, rfl⟩
  rw [range_frS hg] at h5
  have h1 := a3 (pyL (yS I Y) (frS I.G Y u))
  have h2 : pyL (yS I Y) (frS I.G Y u) - I.G.V.Ωf (I.G.dev (I.G.sec Y)).1
      (pyL (yS I Y) (frS I.G Y u)) • (I.G.dev (I.G.sec Y)).2 = frS I.G Y u := by
    rw [pyL_apply, map_sub, h5.1, map_smul]
    have h3 : I.G.V.Ωf (I.G.dev (I.G.sec Y)).1 (yS I Y) = 1 := I.G.dev_area _
    rw [h3]
    simp only [yS, smul_eq_mul, mul_one, zero_sub, neg_smul]
    abel
  rw [h2] at h1
  calc eucl u ≤ C * eucl (frS I.G Y u) := a2 u
    _ ≤ C * (C * eucl (pyL (yS I Y) (frS I.G Y u))) := mul_le_mul_of_nonneg_left h1 hC0
    _ = _ := by ring

lemma ofB_pos {Y : unitAreaLocus A} (hg : Y ∈ I.G.good) (hP : 0 < gramDet (PS Y)) :
    0 < gramDet (ofB (matF I Y) (yS I Y) (PS Y)) := by
  refine (gramDet_pos_iff _).2 fun z z' h => ?_
  rw [ofB_mulVec, ofB_mulVec] at h
  have h1 := le_pyL hg le_rfl (embL (r := I.G.V.r) (PS Y) z - embL (PS Y) z')
  rw [Matrix.mulVec_sub, map_sub, h, sub_self, (eucl_eq_zero_iff _).2 rfl, mul_zero] at h1
  exact embL_injective hP (sub_eq_zero.1 ((eucl_eq_zero_iff _).1 (le_antisymm h1 (eucl_nonneg _))))

variable (PS) in
open Classical in
/-- **the terminal correction** `(b ↦ (Hc b, Kc b))` of the Borel flat choice with the cutoff `C` -/
noncomputable def borM (C : ℝ) (Y : unitAreaLocus A) : Matrix (Fin (n + I.G.V.r)) (Fin n) ℝ :=
  if Y ∈ I.G.good ∧ 0 < gramDet (PS Y) ∧ szY I Y ≤ C then
    corM I.G.V.Jb (matF I Y) (yS I Y) (PS Y) else 0

variable (PS) in
/-- the terminal correction in `E_n` -/
noncomputable def borH (C : ℝ) (Y : unitAreaLocus A) : Matrix (Fin n) (Fin n) ℝ :=
  (borM PS C Y).submatrix (Fin.castAdd I.G.V.r) id

variable (PS) in
/-- the terminal correction in `K` -/
noncomputable def borK (C : ℝ) (Y : unitAreaLocus A) : Matrix (Fin I.G.V.r) (Fin n) ℝ :=
  (borM PS C Y).submatrix (Fin.natAdd n) id

lemma termL_bor (C : ℝ) (Y : unitAreaLocus A) (b : Fin n → ℝ) :
    termL I.G PS (borH PS C Y) (borK PS C Y) Y b =
      refL I.G.V.Jb (PS Y) b + embL (PS Y) (borM PS C Y *ᵥ b) := by
  have e : termL I.G PS (borH PS C Y) (borK PS C Y) Y b =
    Fin.append (yv I.G.V.Jb (PS Y) b + PS Y *ᵥ (borH PS C Y *ᵥ b)) (borK PS C Y *ᵥ b) := rfl
  have h1 : borH PS C Y *ᵥ b = bP (borM PS C Y *ᵥ b) := rfl
  have h2 : borK PS C Y *ᵥ b = kP (borM PS C Y *ᵥ b) := rfl
  rw [e, h1, h2, embL_apply]
  funext i
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;> simp [refL]

variable (PS) in
/-- **the choice has norm at most `M`** (tex 1995), at every terminal point -/
theorem corr_bor (C : ℝ) (Y : unitAreaLocus A) (b : Fin n → ℝ) :
    eucl (PS Y *ᵥ (borH PS C Y *ᵥ b)) ≤ 2 * (C ^ 3) ^ 2 * qY I.G PS 0 Y b ∧
      eucl (borK PS C Y *ᵥ b) ≤ 2 * (C ^ 3) ^ 2 * qY I.G PS 0 Y b := by
  have h0 : GY I.G PS 0 Y = PS Y := by rw [GY]; exact Matrix.one_mul _
  have h1 : borH PS C Y *ᵥ b = bP (borM PS C Y *ᵥ b) := rfl
  have h2 : borK PS C Y *ᵥ b = kP (borM PS C Y *ᵥ b) := rfl
  have k1 : PS Y *ᵥ bP (borM PS C Y *ᵥ b) = bP (embL (r := I.G.V.r) (PS Y) (borM PS C Y *ᵥ b)) :=
    (bP_embL _ _).symm
  have k2 : kP (borM PS C Y *ᵥ b) = kP (embL (r := I.G.V.r) (PS Y) (borM PS C Y *ᵥ b)) := by
    funext i; simp [embL_apply, kP, LinearMap.funLeft_apply]
  have key : eucl (embL (r := I.G.V.r) (PS Y) (borM PS C Y *ᵥ b)) ≤
      2 * (C ^ 3) ^ 2 * qY I.G PS 0 Y b := by
    by_cases h : Y ∈ I.G.good ∧ 0 < gramDet (PS Y) ∧ szY I Y ≤ C
    · obtain ⟨hC, a1, -, -⟩ := bounds_of_good h.1 h.2.2
      have h3 := eucl_embL_le (J := I.G.V.Jb) (yS_ne Y) (ofB_pos h.1 h.2.1) hC
        (fun u => by rw [matF_mulVec]; exact a1 u) (le_pyL h.1 h.2.2) b
      rw [eucl_refL I.G.V.Jb_orth h.2.1] at h3
      rw [borM, ite_eq_left h, qY, h0]
      exact h3
    · rw [borM, ite_eq_right h, Matrix.zero_mulVec, map_zero, (eucl_eq_zero_iff _).2 rfl]
      exact mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  rw [h1, h2, k1, k2]
  exact ⟨(eucl_bP_le _).trans key, (eucl_kP_le _).trans key⟩

variable {P57 : Plane57 I.G PS}

/-- **the complement of the choice** at a retained terminal point -/
theorem mem_termF_bor {C : ℝ} {Y : unitAreaLocus A} (hY : Y ∈ TmC PS P57 C)
    (v : Fin I.G.V.dV → ℝ) : v ∈ termF I.G PS (borH PS C) (borK PS C) Y ↔
      (I.G.V.Ωf (I.G.dev (I.G.sec Y)).1 v = 0 ∧ I.G.V.Ωf (yS I Y) v = 0) ∧
        ∀ e ∈ cenPl I.G PS (I.G.sec Y) ⊔ I.G.V.K, pyL (yS I Y) e ⬝ᵥ v = 0 := by
  obtain ⟨⟨r1, r2, r3, r4, r5, r6⟩, hC⟩ := hY
  have hc : Y ∈ I.G.good ∧ 0 < gramDet (PS Y) ∧ szY I Y ≤ C := ⟨r2, r4, hC⟩
  have hB := ofB_pos (PS := PS) r2 r4
  have hy := yS_ne (I := I) Y
  -- the test vectors
  have hE : (∀ e ∈ cenPl I.G PS (I.G.sec Y) ⊔ I.G.V.K, pyL (yS I Y) e ⬝ᵥ v = 0) ↔
      ∀ w, pyL (yS I Y) (matF I Y *ᵥ embL (PS Y) w) ⬝ᵥ v = 0 := by
    rw [← map_hat_sup r2]
    constructor
    · intro h w
      refine h _ (Submodule.mem_sup_left ⟨embL (PS Y) w, ?_, (matF_mulVec _ _).symm⟩)
      refine (mem_hat_sup_iff I.G.relCocycle Y (PS Y) _).2 ?_
      rw [bP_embL, colSpan_eq_range]
      exact ⟨_, rfl⟩
    · intro h e he
      obtain ⟨_, ⟨u, hu, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 he
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have h1 := (mem_hat_sup_iff I.G.relCocycle Y (PS Y) u).1 hu
      rw [colSpan_eq_range] at h1
      obtain ⟨c, hc'⟩ := h1
      have h2 : u = embL (PS Y) (Fin.append c (kP u)) := by
        rw [embL_append]
        conv_lhs => rw [← append_bP_kP u, ← hc']
        rfl
      have h3 : pyL (yS I Y) (t • (I.G.dev (I.G.sec Y)).2) = 0 := by
        rw [map_smul]; exact (congrArg _ (pyL_self hy)).trans (smul_zero _)
      rw [map_add, h3, add_zero, ← matF_mulVec, h2]
      exact h _
  have hT : ∀ b, frS I.G Y (termL I.G PS (borH PS C Y) (borK PS C Y) Y b) =
      matF I Y *ᵥ cmpV I.G.V.Jb (matF I Y) (yS I Y) (PS Y) b := fun b => by
    rw [termL_bor, borM, ite_eq_left hc, matF_mulVec]; rfl
  rw [hE]
  constructor
  · rintro ⟨b, rfl⟩
    rw [LinearMap.comp_apply, hT]
    refine ⟨?_, fun w => ?_⟩
    · rw [matF_mulVec]
      have h5 : frS I.G Y (cmpV I.G.V.Jb (matF I Y) (yS I Y) (PS Y) b) ∈
        (LinearMap.range (frS I.G Y) : Set (Fin I.G.V.dV → ℝ)) := ⟨_, rfl⟩
      rw [range_frS r2] at h5
      exact h5
    · rw [← pyL_dot hy]; exact normal_eq hB b w
  · rintro ⟨h1, h2⟩
    have h5 : v ∈ (LinearMap.range (frS I.G Y) : Set (Fin I.G.V.dV → ℝ)) := by
      rw [range_frS r2]; exact h1
    obtain ⟨u, rfl⟩ := h5
    obtain ⟨b, z, hu⟩ := exists_split I.G.V.Jb_orth r4 r6 u
    refine ⟨b, ?_⟩
    rw [LinearMap.comp_apply, hT, matF_mulVec, ← exists_cmpV hB hu fun w => ?_]
    rw [pyL_dot hy, matF_mulVec Y u]; exact h2 w

variable (PS P57) in
/-- **the choice is flat on the components** (tex 1936–1940, 4745–4749) -/
theorem shearOK_bor (C : ℝ) : ShearOK I.G PS (borH PS C) (borK PS C) (TmC PS P57 C) := by
  intro Y hY Y' hY' γ hγ v hv
  have hc := comp_of_deck I.G γ hγ
  have hyy : (I.G.dev (I.G.sec Y)).2 = (I.G.dev (I.G.sec Y')).2 := I.G.comp_fiber _ _ hc
  have hy : yS I Y = yS I Y' := hyy
  have hE : cenPl I.G PS (I.G.sec Y) ⊔ I.G.V.K = cenPl I.G PS (I.G.sec Y') ⊔ I.G.V.K :=
    congrArg (· ⊔ I.G.V.K) (P57.hR _ _ (by rw [I.G.pr_sec _ hY.1.2.1.2]; exact hY.1.1)
      (by rw [I.G.pr_sec _ hY'.1.2.1.2]; exact hY'.1.1) hc hY.1.2.2.1)
  obtain ⟨⟨h1, h2⟩, h3⟩ := (mem_termF_bor hY v).1 hv
  have hx' : I.G.V.Ωf (I.G.dev (I.G.sec Y')).1 (I.G.dev (I.G.sec Y')).2 = 1 := I.G.dev_area _
  have hx : I.G.V.Ωf (I.G.dev (I.G.sec Y)).1 (I.G.dev (I.G.sec Y')).2 = 1 := by
    rw [← hyy]; exact I.G.dev_area _
  refine ⟨v - I.G.V.Ωf (I.G.dev (I.G.sec Y')).1 v • (I.G.dev (I.G.sec Y')).2,
    (mem_termF_bor hY' _).2 ⟨⟨?_, ?_⟩, fun e he => ?_⟩, ?_⟩
  · rw [map_sub, map_smul, hx', smul_eq_mul, mul_one, sub_self]
  · rw [← hy, map_sub, h2, map_smul, ← hyy]
    have : I.G.V.Ωf (yS I Y) (I.G.dev (I.G.sec Y)).2 = 0 := I.G.V.Ωf_self _
    rw [this, smul_zero, sub_zero]
  · rw [← hE] at he
    have h4 : pyL (yS I Y) e ⬝ᵥ (I.G.dev (I.G.sec Y')).2 = 0 := by
      rw [← hyy]; exact pyL_dot_self (yS_ne Y) e
    rw [← hy, dotProduct_sub, h3 e he, dotProduct_smul, h4, smul_zero, sub_zero]
  · simp only [map_sub, map_smul, LinearMap.sub_apply, h1, hx, hx', smul_eq_mul, sub_smul]
    module

/-! ### The choice is Borel -/

section Meas

variable {Ω : Type*} [MeasurableSpace Ω] {d nB r : ℕ}

lemma measurable_toMatrix_pyL {y : Ω → Fin d → ℝ} (hy : Measurable y) :
    Measurable fun ω => LinearMap.toMatrix' (pyL (y ω)) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  have hyi : ∀ i, Measurable fun ω => y ω i := fun i => (measurable_pi_apply i).comp hy
  have h1 : Measurable fun ω => y ω ⬝ᵥ y ω := by
    simp only [dotProduct]
    exact Finset.measurable_sum _ fun i _ => (hyi i).mul (hyi i)
  have h2 : ∀ ω, LinearMap.toMatrix' (pyL (y ω)) i k =
      (Pi.single k 1 : Fin d → ℝ) i - ((y ω ⬝ᵥ y ω)⁻¹ * y ω k) * y ω i := fun ω => by
    rw [LinearMap.toMatrix'_apply]
    simp [pyL_apply]
  simp only [h2]
  exact measurable_const.sub ((h1.inv.mul (hyi k)).mul (hyi i))

lemma measurable_toMatrix_embL {P : Ω → Matrix (Fin nB) (Fin n) ℝ} (hP : Measurable P) :
    Measurable fun ω => LinearMap.toMatrix' (embL (r := r) (P ω)) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  simp only [LinearMap.toMatrix'_apply, embL_apply]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [Fin.append_left]
    exact (measurable_pi_apply a).comp (measurable_mulVec' hP measurable_const)
  · simp only [Fin.append_right]
    exact measurable_const

lemma measurable_toMatrix_refL (J : Matrix (Fin nB) (Fin nB) ℝ)
    {P : Ω → Matrix (Fin nB) (Fin n) ℝ} (hP : Measurable P) :
    Measurable fun ω => LinearMap.toMatrix' (refL (r := r) J (P ω)) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  have h0 : ∀ ω b, refL (r := r) J (P ω) b = Fin.append (yv J (P ω) b) 0 := fun _ _ => rfl
  simp only [LinearMap.toMatrix'_apply, h0]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i
  · simp only [Fin.append_left, yv]
    exact (measurable_pi_apply a).comp (measurable_mulVec' measurable_const
      (measurable_mulVec' hP (measurable_mulVec' (StageTestsV4.measurable_matrix_inv.comp
        (measurable_matrix_mul (measurable_matrix_transpose hP) hP)) measurable_const)))
  · simp only [Fin.append_right]
    exact measurable_const

lemma measurable_corM (J : Matrix (Fin nB) (Fin nB) ℝ) {MF : Ω → Matrix (Fin d) (Fin (nB + r)) ℝ}
    (hF : Measurable MF) {y : Ω → Fin d → ℝ} (hy : Measurable y)
    {P : Ω → Matrix (Fin nB) (Fin n) ℝ} (hP : Measurable P) :
    Measurable fun ω => corM J (MF ω) (y ω) (P ω) := by
  have hA : Measurable fun ω => ofA (MF ω) (y ω) :=
    measurable_matrix_mul (measurable_toMatrix_pyL hy) hF
  have hB : Measurable fun ω => ofB (MF ω) (y ω) (P ω) :=
    measurable_matrix_mul hA (measurable_toMatrix_embL hP)
  have hBt := measurable_matrix_transpose hB
  exact (measurable_matrix_mul (StageTestsV4.measurable_matrix_inv.comp
    (measurable_matrix_mul hBt hB)) (measurable_matrix_mul hBt (measurable_matrix_mul hA
      (measurable_toMatrix_refL J hP)))).neg

end Meas

lemma measurable_borM (hP : Measurable PS) (C : ℝ) : Measurable (borM PS C) := by
  classical
  have hy : Measurable (yS I) := measurable_snd.comp (I.G.dev_cont.measurable.comp I.G.sec_meas)
  have hg : Measurable fun Y => gramDet (PS Y) :=
    measurable_matrix_det (measurable_matrix_mul (measurable_matrix_transpose hP) hP)
  have hs : MeasurableSet (I.G.good ∩ ({Y | 0 < gramDet (PS Y)} ∩ {Y | szY I Y ≤ C})) :=
    (Sheets717.measurableSet_good (G := I.G)).inter
      ((measurableSet_lt measurable_const hg).inter
        (measurableSet_le (measurable_szY (I := I)) measurable_const))
  exact Measurable.ite hs (measurable_corM _ measurable_matF hy hP) measurable_const

/-- **the terminal correction in `E_n` is Borel** -/
theorem measurable_borH (hP : Measurable PS) (C : ℝ) : Measurable (borH PS C) :=
  Measurable.of_eval_matrix _ fun i k => (measurable_borM hP C).eval_matrix (i := Fin.castAdd _
      i) (j := k)

/-- **the terminal correction in `K` is Borel** -/
theorem measurable_borK (hP : Measurable PS) (C : ℝ) : Measurable (borK PS C) :=
  Measurable.of_eval_matrix _ fun i k => (measurable_borM hP C).eval_matrix (i := Fin.natAdd _ i)
      (j := k)

end Sat15Rel
end RationalBilliards
