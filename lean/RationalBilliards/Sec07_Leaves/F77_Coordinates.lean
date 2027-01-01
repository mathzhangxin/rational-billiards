/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.GeometricData
import RationalBilliards.Sec07_Leaves.L717_FromDiscreteness

/-!
# The coordinates (7.7) of a stage

The coordinates of tex 2672–2691, constructed from the geometry of the marked cover and the
coordinate data of a stage: the matrix of the section parametrization of a component (`secMat`),
the translation of the first row inside the component (`shift`), and the map of (7.7) at a point of
the cover (`PsiL`).
-/

open MeasureTheory Filter Topology Set Matrix Module
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace GeomCoords

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}

/-- an injective matrix has invertible Gram matrix -/
lemma isUnit_det_gram {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    {M : Matrix n k ℝ} (hinj : Function.Injective M.mulVec) : IsUnit (M.transpose * M).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  apply hinj
  have h0 : (M.transpose * M).mulVec (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_mul_self_mulVec_eq_zero, Matrix.mulVec_sub] at h0
  exact sub_eq_zero.1 h0

variable (I) in
/-- **The matrix of the section parametrization** `ι_b` of a component, read off the flat chart
`Φ_b` (column `k` is the developed displacement of `Φ_b(e_k)` from `Φ_b(0)`). -/
noncomputable def secMat (b : I.G.Cmp) : Matrix (Fin I.G.V.dV) (Fin (I.G.V.dV - 1)) ℝ :=
  Matrix.of fun i k => (I.G.dev (I.G.Φ b (Pi.single k 1))).1 i - (I.G.dev (I.G.Φ b 0)).1 i

lemma secMat_eq {b : I.G.Cmp} (hb : b ∈ I.G.completeC) :
    secMat I b = LinearMap.toMatrix' (I.G.secι b) := by
  obtain ⟨-, -, -, hd⟩ := I.G.sec_spec hb
  ext i k
  simp only [secMat, Matrix.of_apply, LinearMap.toMatrix'_apply, hd, map_zero, add_zero,
    Pi.add_apply, add_sub_cancel_left]

lemma secMat_mulVec {b : I.G.Cmp} (hb : b ∈ I.G.completeC) (w : Fin (I.G.V.dV - 1) → ℝ) :
    secMat I b *ᵥ w = I.G.secι b w := by
  rw [secMat_eq hb, LinearMap.toMatrix'_mulVec]

lemma secMat_injective {b : I.G.Cmp} (hb : b ∈ I.G.completeC) :
    Function.Injective (secMat I b).mulVec := by
  intro w w' h
  simp only [secMat_mulVec hb] at h
  exact (I.G.sec_spec hb).1 h

lemma measurable_secMat (GD : GeomData I) : Measurable (secMat I) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  have h1 : Measurable fun b : I.G.Cmp => I.G.Φ b (Pi.single k 1) :=
    GD.jointΦ.comp (measurable_id.prodMk measurable_const)
  have h0 : Measurable fun b : I.G.Cmp => I.G.Φ b 0 :=
    GD.jointΦ.comp (measurable_id.prodMk measurable_const)
  have hd : Measurable fun p : I.G.Mt => (I.G.dev p).1 i :=
    (measurable_pi_apply i).comp (measurable_fst.comp I.G.dev_cont.measurable)
  exact (hd.comp h1).sub (hd.comp h0)

variable (I) in
/-- the left inverse `(LᵀL)⁻¹Lᵀ` of the section matrix -/
noncomputable def secInv (b : I.G.Cmp) : Matrix (Fin (I.G.V.dV - 1)) (Fin I.G.V.dV) ℝ :=
  ((secMat I b).transpose * secMat I b)⁻¹ * (secMat I b).transpose

lemma secInv_mul {b : I.G.Cmp} (hb : b ∈ I.G.completeC) : secInv I b * secMat I b = 1 := by
  rw [secInv, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ (isUnit_det_gram (secMat_injective hb))

lemma measurable_secInv (GD : GeomData I) : Measurable (secInv I) :=
  measurable_matrix_mul (measurable_matrix_inv (measurable_matrix_mul
    (measurable_matrix_transpose (measurable_secMat GD)) (measurable_secMat GD)))
    (measurable_matrix_transpose (measurable_secMat GD))

/-- every vector of `y^⊥` is in the range of the section matrix of a complete component -/
lemma secMat_secInv {b : I.G.Cmp} (hb : b ∈ I.G.completeC) {v : Fin I.G.V.dV → ℝ}
    (hv : I.G.V.Ωf v (I.G.secY b) = 0) : secMat I b *ᵥ (secInv I b *ᵥ v) = v := by
  obtain ⟨hι, hxy, hιy, -⟩ := I.G.sec_spec hb
  have hv' : v ∈ LinearMap.range (I.G.secι b) := by
    rw [I.G.range_ι_eq hι hxy hιy]; exact hv
  obtain ⟨u, rfl⟩ := hv'
  rw [← secMat_mulVec hb, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    secInv_mul hb, Matrix.mul_one]

variable (I) in
/-- **Translation of the first row inside the component** `H_T q`: the point of the component of
`q` whose developed first row is `x_q + T` (read through the flat chart `Φ` of the component;
it is that point whenever the component is complete and `T ∈ y^⊥`, `dev_shift`). -/
noncomputable def shift (q : I.G.Mt) (T : Fin I.G.V.dV → ℝ) : I.G.Mt :=
  I.G.Φ (I.G.comp q) (secInv I (I.G.comp q) *ᵥ
    ((I.G.dev q).1 - (I.G.dev (I.G.Φ (I.G.comp q) 0)).1 + T))

lemma comp_shift {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) (T : Fin I.G.V.dV → ℝ) :
    I.G.comp (shift I q T) = I.G.comp q :=
  I.G.comp_Φ _ hq _

lemma dev_shift {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) {T : Fin I.G.V.dV → ℝ}
    (hT : I.G.V.Ωf T (I.G.dev q).2 = 0) :
    I.G.dev (shift I q T) = ((I.G.dev q).1 + T, (I.G.dev q).2) := by
  set b := I.G.comp q with hbdef
  obtain ⟨-, -, hιy, hd⟩ := I.G.sec_spec hq
  obtain ⟨w, hw⟩ := I.G.surj_Φ _ hq q rfl
  have hq1 : I.G.dev q = (I.G.secX b + I.G.secι b w, I.G.secY b) := by rw [← hw, hd]
  rw [hq1] at hT
  have hv : I.G.V.Ωf (I.G.secι b w + T) (I.G.secY b) = 0 := by
    rw [map_add, LinearMap.add_apply, hιy, hT, zero_add]
  have e : (I.G.dev q).1 - (I.G.dev (I.G.Φ b 0)).1 + T = I.G.secι b w + T := by
    rw [hq1, hd, map_zero, add_zero, add_sub_cancel_left]
  show I.G.dev (I.G.Φ b (secInv I b *ᵥ ((I.G.dev q).1 - (I.G.dev (I.G.Φ b 0)).1 + T))) = _
  rw [e, hd, ← secMat_mulVec hq, secMat_secInv hq hv, hq1, add_assoc]

lemma measurable_shift (GD : GeomData I) :
    Measurable fun qT : I.G.Mt × (Fin I.G.V.dV → ℝ) => shift I qT.1 qT.2 := by
  have hc : Measurable fun qT : I.G.Mt × (Fin I.G.V.dV → ℝ) => I.G.comp qT.1 :=
    I.G.measurable_comp.comp measurable_fst
  have h0 : Measurable fun qT : I.G.Mt × (Fin I.G.V.dV → ℝ) => I.G.Φ (I.G.comp qT.1) 0 :=
    GD.jointΦ.comp (hc.prodMk measurable_const)
  have hd := I.G.dev_cont.measurable
  have hv : Measurable fun qT : I.G.Mt × (Fin I.G.V.dV → ℝ) =>
      (I.G.dev qT.1).1 - (I.G.dev (I.G.Φ (I.G.comp qT.1) 0)).1 + qT.2 :=
    ((measurable_fst.comp (hd.comp measurable_fst)).sub (measurable_fst.comp (hd.comp h0))).add
      measurable_snd
  exact GD.jointΦ.comp (hc.prodMk (StratumInputs.CoordData.measurable_mulVec_gen
    ((measurable_secInv GD).comp hc) hv))

lemma continuous_shift (I7 : Sec7Inputs I.G) {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) :
    Continuous (shift I q) := by
  refine (I7.continuous_Φ _ hq).comp ?_
  exact Continuous.matrix_mulVec continuous_const (continuous_const.add continuous_id)

/-! ## 2. The normalized center and the frame of `W` -/

variable (I) in
/-- the normalizing time `h = log ‖y‖` ("Normalize the second row by applying `a_{-h}`, where
`h = -log ‖y‖`", tex 2673; here `a_{nrm q}` normalizes `q`) -/
noncomputable def nrm (q : I.G.Mt) : ℝ := Real.log ‖(I.G.dev q).2‖

variable (I) in
/-- **the normalized center** `a_{log ‖y‖} q`: its second row has norm one -/
noncomputable def Z0 (q : I.G.Mt) : I.G.Mt := SL2.aSL (nrm I q) • q

lemma norm_dev_snd_pos (q : I.G.Mt) : 0 < ‖(I.G.dev q).2‖ :=
  norm_pos_iff.2 (I.dev_snd_ne_zero q)

lemma exp_nrm (q : I.G.Mt) : Real.exp (nrm I q) = ‖(I.G.dev q).2‖ :=
  Real.exp_log (norm_dev_snd_pos q)

lemma dev_Z0 (q : I.G.Mt) : I.G.dev (Z0 I q) =
    (Real.exp (nrm I q) • (I.G.dev q).1, Real.exp (-nrm I q) • (I.G.dev q).2) :=
  I.G.dev_aSL _ q

lemma nrm_aSL (t : ℝ) (q : I.G.Mt) : nrm I (SL2.aSL t • q) = nrm I q - t := by
  rw [nrm, I.G.dev_aSL, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.exp_pos _).ne' (norm_dev_snd_pos q).ne', Real.log_exp, nrm]
  ring

lemma Z0_aSL (t : ℝ) (q : I.G.Mt) : Z0 I (SL2.aSL t • q) = Z0 I q := by
  rw [Z0, nrm_aSL, smul_smul, SL2.aSL_mul, sub_add_cancel, Z0]

lemma measurable_nrm : Measurable (nrm I) :=
  Real.measurable_log.comp (continuous_norm.measurable.comp
    (measurable_snd.comp I.G.dev_cont.measurable))

lemma measurable_Z0 : Measurable (Z0 I) := by
  have h : Measurable fun q : I.G.Mt => (SL2.aSL (nrm I q), q) :=
    (SL2.continuous_aSL.measurable.comp measurable_nrm).prodMk measurable_id
  exact I.G.act_cont.measurable.comp h

lemma comp_aSL_complete {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) (t : ℝ) :
    I.G.comp (SL2.aSL t • q) ∈ I.G.completeC := by
  rw [I.G.comp_a]; exact I.G.complete_τa t _ hq

/-- the coordinate vector of `(t, z, u)` in the frame `(y, A, e, ι_Q)` of `W⁺` (the free
coordinate `u` parametrizes `W = span(y, A)`) -/
def cz {dw dq : ℕ} (t : ℝ) (z : Fin dq → ℝ) (u : Fin (dw + 1) → ℝ) :
    StratumInputs.IZ dw dq → ℝ :=
  Sum.elim (Sum.elim (fun _ => u 0) fun k => u k.succ) (Sum.elim (fun _ => t) z)

lemma cz_injective {dw dq : ℕ} {t t' : ℝ} {z z' : Fin dq → ℝ} {u u' : Fin (dw + 1) → ℝ}
    (h : (cz t z u : StratumInputs.IZ dw dq → ℝ) = cz t' z' u') : t = t' ∧ z = z' ∧ u = u' := by
  refine ⟨congrFun h (Sum.inr (Sum.inl ())), funext fun k => congrFun h (Sum.inr (Sum.inr k)),
    funext fun k => ?_⟩
  refine Fin.cases ?_ (fun k => ?_) k
  · exact congrFun h (Sum.inl (Sum.inl ()))
  · exact congrFun h (Sum.inl (Sum.inr k))

variable {dw dq : ℕ}

/-- **the frame `M` of `W = span(y, A)`** at a center (columns `y` and the columns of `A`):
"`M ℝ^{dim W} = W`" (tex 2683) -/
noncomputable def Mw (D : I.CoordData dw dq) (q : I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin (dw + 1)) ℝ :=
  Matrix.of fun i => Fin.cons ((I.G.dev q).2 i) fun k => D.A q i k

lemma Mw_mulVec (D : I.CoordData dw dq) (q : I.G.Mt) (u : Fin (dw + 1) → ℝ) :
    Mw D q *ᵥ u = u 0 • (I.G.dev q).2 + D.A q *ᵥ fun k => u k.succ := by
  funext i
  simp only [Mw, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma Z_cz (D : I.CoordData dw dq) (q : I.G.Mt) (t : ℝ) (z : Fin dq → ℝ) (u : Fin (dw + 1) → ℝ) :
    D.Z q *ᵥ cz t z u = t • D.e q + D.ιQ *ᵥ z + Mw D q *ᵥ u := by
  rw [D.Z_mulVec, Mw_mulVec]
  simp only [cz, Sum.elim_inl, Sum.elim_inr]
  abel

lemma range_Mw (D : I.CoordData dw dq) (q : I.G.Mt) :
    LinearMap.range (Mw D q).mulVecLin =
      Submodule.span ℝ (insert (I.G.dev q).2 (Set.range (D.A q).transpose)) := by
  rw [Matrix.range_mulVecLin]
  congr 1
  have h : (Mw D q).col = Fin.cons (I.G.dev q).2 (fun k i => D.A q i k) := by
    funext k i
    refine Fin.cases ?_ (fun k => ?_) k <;> rfl
  rw [h, Fin.range_cons]
  rfl

lemma Mw_injective (D : I.CoordData dw dq) {q : I.G.Mt} (hq : D.Full q) :
    Function.Injective (Mw D q).mulVec := by
  intro u u' h
  have h1 : D.Z q *ᵥ cz 0 0 u = D.Z q *ᵥ cz 0 0 u' := by
    rw [Z_cz, Z_cz, h]
  have h2 := congrArg (D.Lm q *ᵥ ·) h1
  simp only [D.Lm_Z_mulVec hq] at h2
  exact (cz_injective h2).2.2

/-- the projection killing `W⁺` is idempotent on a full frame -/
lemma Mm_Mm (D : I.CoordData dw dq) {q : I.G.Mt} (hq : D.Full q) (v : Fin I.G.V.dV → ℝ) :
    D.Mm q *ᵥ (D.Mm q *ᵥ v) = D.Mm q *ᵥ v := by
  have h1 : D.Mm q *ᵥ v = v - D.Z q *ᵥ (D.Lm q *ᵥ v) := by
    rw [StratumInputs.CoordData.Mm, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec]
  calc D.Mm q *ᵥ (D.Mm q *ᵥ v) = D.Mm q *ᵥ (v - D.Z q *ᵥ (D.Lm q *ᵥ v)) := congrArg _ h1
    _ = D.Mm q *ᵥ v := by rw [Matrix.mulVec_sub, D.Mm_Z_mulVec hq, sub_zero]

/-! ## 3. The coordinates `a_h H_{tv+z+Mu} Z_0` (tex 2678–2683) -/

lemma Mm_eq_of_comp (D : I.CoordData dw dq) {p p' : I.G.Mt} (h : I.G.comp p = I.G.comp p') :
    D.Mm p = D.Mm p' := by
  simp only [StratumInputs.CoordData.Mm, StratumInputs.CoordData.Lm, D.Z_eq_of_comp h]

/-- **the origin `Z₀` of the coordinates**: "In the normalized coset take the point `Z_0` of least
first-row norm" (tex 2679–2680).  The normalized center `Z0 q` is moved inside its component by
`-Z Lm x`, i.e. to the first row `Mm x`, the orthogonal projection of `x` killing `W⁺`. -/
noncomputable def Zs (D : I.CoordData dw dq) (q : I.G.Mt) : I.G.Mt :=
  shift I (Z0 I q) (-(D.Z (Z0 I q) *ᵥ (D.Lm (Z0 I q) *ᵥ (I.G.dev (Z0 I q)).1)))

/-- **The coordinates (7.7)** `Ψ q ((h, t, z), u) = a_h H_{t e + ι_Q z + M u} Z₀` (tex 2681–2683):
`H_w` adds `w` to the first row inside the component (`shift`), `Z₀ = Zs D q` is the least-norm
point of the normalized `W⁺`-coset of `q`, `e` the scalar direction, `ι_Q` the frame of `Q` and
`M = Mw` the frame `(y, A)` of `W`. -/
noncomputable def PsiN (D : I.CoordData dw dq) (q : I.G.Mt) :
    (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt := fun x =>
  SL2.aSL x.1.1 • shift I (Zs D q) (D.Z (Zs D q) *ᵥ cz x.1.2.1 x.1.2.2 x.2)

/-- **The frame conditions at a center** (D, properties of the stage data, to be checked for the
paper's data): the component is complete (Lemma 7.2); the frame of `W⁺` read at the normalized
center is direct ((7.3): "the sum is direct"); and `W⁺ ⊂ y^⊥` there (every direction of `W⁺` is a
first-row move inside the fiber of the second row: `y` itself, `S ⊂ K`, `Ê ⊂ B`, `Q ⊂ K`,
tex 2457–2499). -/
def NFrame (D : I.CoordData dw dq) (p : I.G.Mt) : Prop :=
  I.G.comp p ∈ I.G.completeC ∧ D.Full (Z0 I p) ∧
    ∀ c, I.G.V.Ωf (D.Z (Z0 I p) *ᵥ c) (I.G.dev (Z0 I p)).2 = 0

section NFrameFacts

variable {D : I.CoordData dw dq} {p : I.G.Mt}

lemma NFrame.complete0 (hp : NFrame D p) : I.G.comp (Z0 I p) ∈ I.G.completeC :=
  comp_aSL_complete hp.1 _

lemma NFrame.comp_Zs (hp : NFrame D p) : I.G.comp (Zs D p) = I.G.comp (Z0 I p) :=
  comp_shift hp.complete0 _

lemma NFrame.complete_Zs (hp : NFrame D p) : I.G.comp (Zs D p) ∈ I.G.completeC := by
  rw [hp.comp_Zs]; exact hp.complete0

lemma NFrame.Z_Zs (hp : NFrame D p) : D.Z (Zs D p) = D.Z (Z0 I p) :=
  D.Z_eq_of_comp hp.comp_Zs

lemma NFrame.full_Zs (hp : NFrame D p) : D.Full (Zs D p) := by
  unfold StratumInputs.CoordData.Full; rw [hp.Z_Zs]; exact hp.2.1

lemma NFrame.dev_Zs (hp : NFrame D p) :
    I.G.dev (Zs D p) = (D.Mm (Z0 I p) *ᵥ (I.G.dev (Z0 I p)).1, (I.G.dev (Z0 I p)).2) := by
  rw [Zs, dev_shift hp.complete0]
  · rw [StratumInputs.CoordData.Mm, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      sub_eq_add_neg]
  · rw [map_neg, LinearMap.neg_apply, hp.2.2, neg_zero]

lemma NFrame.perp_Zs (hp : NFrame D p) (c : StratumInputs.IZ dw dq → ℝ) :
    I.G.V.Ωf (D.Z (Zs D p) *ᵥ c) (I.G.dev (Zs D p)).2 = 0 := by
  rw [hp.Z_Zs, hp.dev_Zs]; exact hp.2.2 c

/-- **the formula (7.7) of the coordinates** at a center satisfying the frame conditions -/
theorem NFrame.psiN_apply (hp : NFrame D p) (h t : ℝ) (z : Fin dq → ℝ) (u : Fin (dw + 1) → ℝ) :
    I.G.comp (PsiN D p ((h, t, z), u)) = I.G.comp (SL2.aSL h • Zs D p) ∧
      I.G.dev (PsiN D p ((h, t, z), u)) =
        (Real.exp h • ((I.G.dev (Zs D p)).1 + t • D.e (Zs D p) + D.ιQ *ᵥ z +
          Mw D (Zs D p) *ᵥ u), Real.exp (-h) • (I.G.dev (Zs D p)).2) := by
  refine ⟨?_, ?_⟩
  · simp only [PsiN]
    rw [I.G.comp_a, I.G.comp_a, comp_shift hp.complete_Zs]
  · simp only [PsiN]
    rw [I.G.dev_aSL, dev_shift hp.complete_Zs (hp.perp_Zs _), Z_cz]
    simp only [add_assoc]

end NFrameFacts

lemma measurable_PsiN (GD : GeomData I) (D : I.CoordData dw dq) (q : I.G.Mt) :
    Measurable (PsiN D q) := by
  have hT : Measurable fun x : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) =>
      D.Z (Zs D q) *ᵥ cz x.1.2.1 x.1.2.2 x.2 := by
    refine StratumInputs.CoordData.measurable_mulVec_gen measurable_const ?_
    refine measurable_pi_iff.2 fun j => ?_
    rcases j with (u | k) | (u | k)
    · exact (measurable_pi_apply 0).comp measurable_snd
    · exact (measurable_pi_apply k.succ).comp measurable_snd
    · exact measurable_fst.comp (measurable_snd.comp measurable_fst)
    · exact (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hs : Measurable fun x : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) =>
      shift I (Zs D q) (D.Z (Zs D q) *ᵥ cz x.1.2.1 x.1.2.2 x.2) :=
    (measurable_shift GD).comp (measurable_const.prodMk hT)
  exact I.G.act_cont.measurable.comp
    ((SL2.continuous_aSL.measurable.comp (measurable_fst.comp measurable_fst)).prodMk hs)

/-! ## 4. Continuity, injectivity, measurable embedding -/

section Embedding

variable {D : I.CoordData dw dq} {p : I.G.Mt}

lemma continuous_cz : Continuous fun x : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) =>
    (cz x.1.2.1 x.1.2.2 x.2 : StratumInputs.IZ dw dq → ℝ) := by
  refine continuous_pi fun j => ?_
  rcases j with (u | k) | (u | k)
  · exact (continuous_apply 0).comp continuous_snd
  · exact (continuous_apply k.succ).comp continuous_snd
  · exact continuous_fst.comp (continuous_snd.comp continuous_fst)
  · exact (continuous_apply k).comp (continuous_snd.comp (continuous_snd.comp continuous_fst))

/-- the coordinates are continuous (`Φ_b` is continuous on complete components, Sec7Inputs) -/
theorem NFrame.continuous_PsiN (I7 : Sec7Inputs I.G) (hp : NFrame D p) :
    Continuous (PsiN D p) := by
  have hs : Continuous fun x : (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) =>
      shift I (Zs D p) (D.Z (Zs D p) *ᵥ cz x.1.2.1 x.1.2.2 x.2) :=
    (continuous_shift I7 hp.complete_Zs).comp (continuous_const.matrix_mulVec continuous_cz)
  exact I.G.act_cont.comp
    ((SL2.continuous_aSL.comp (continuous_fst.comp continuous_fst)).prodMk hs)

/-- the coordinates are injective (the second row fixes `h`, the first row fixes `(t, z, u)`
since the frame of `W⁺` is direct) -/
theorem NFrame.injective_PsiN (hp : NFrame D p) : Function.Injective (PsiN D p) := by
  rintro ⟨⟨h, t, z⟩, u⟩ ⟨⟨h', t', z'⟩, u'⟩ he
  have hd := congrArg I.G.dev he
  simp only [PsiN] at hd
  rw [I.G.dev_aSL, I.G.dev_aSL, dev_shift hp.complete_Zs (hp.perp_Zs _),
    dev_shift hp.complete_Zs (hp.perp_Zs _)] at hd
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hd
  have hh : h = h' := by
    have h3 := smul_left_injective ℝ (I.dev_snd_ne_zero (Zs D p)) h2
    have h4 := Real.exp_injective h3
    linarith
  subst hh
  have h3 := smul_right_injective _ (Real.exp_pos h).ne' h1
  have h4 := add_left_cancel h3
  have h5 := congrArg (D.Lm (Zs D p) *ᵥ ·) h4
  simp only [D.Lm_Z_mulVec hp.full_Zs] at h5
  obtain ⟨rfl, rfl, rfl⟩ := cz_injective h5
  rfl

/-- the coordinates are a measurable embedding (Lusin–Souslin for a continuous injection of a
Polish space) -/
theorem NFrame.measurableEmbedding_PsiN (I7 : Sec7Inputs I.G) (hp : NFrame D p) :
    MeasurableEmbedding (PsiN D p) :=
  (hp.continuous_PsiN I7).measurableEmbedding hp.injective_PsiN

end Embedding

/-! ## 5. The enlarged coset index (tex 2672–2685) -/

/-- **The enlarged coset index**: the normalized component and the first row of the normalized
center modulo `W⁺` ("Record the normalized row, its marked horizontal component and the
normalized `W⁺`-coset", tex 2674–2675), with the projection killing `W⁺` read from a family `Pf`
of projections (constant on components).  For the paper's data `Pf` is the projection of the
normalized component; it is a separate argument because the index must be one measurable map for
all labels of a stage, while the coordinate data `D η` are chosen label by label. -/
noncomputable def qcP (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (q : I.G.Mt) :
    I.G.Cmp × (Fin I.G.V.dV → ℝ) :=
  (I.G.comp (Z0 I q), Pf (Z0 I q) *ᵥ (I.G.dev (Z0 I q)).1)

lemma measurable_qcP {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPm : Measurable Pf) : Measurable (qcP Pf) :=
  (I.G.measurable_comp.comp measurable_Z0).prodMk
    (StratumInputs.CoordData.measurable_mulVec_gen (hPm.comp measurable_Z0)
      (measurable_fst.comp (I.G.dev_cont.measurable.comp measurable_Z0)))

/-! ## 6. The carrying of the leaves by the parametrized coset (`hrange`) -/

/-- every coordinate vector is a `cz` -/
lemma exists_cz {dw dq : ℕ} (c : StratumInputs.IZ dw dq → ℝ) :
    ∃ t z u, (cz t z u : StratumInputs.IZ dw dq → ℝ) = c := by
  refine ⟨c (Sum.inr (Sum.inl ())), fun k => c (Sum.inr (Sum.inr k)),
    Fin.cons (c (Sum.inl (Sum.inl ()))) fun k => c (Sum.inl (Sum.inr k)), ?_⟩
  funext j
  rcases j with (u | k) | (u | k) <;> rfl

/-- **The fiber of the enlarged coset index through a center lies in the range of its
coordinates** ("Slicing first at `h` and then at `(t, z)` gives precisely the previous cosets",
tex 2686): a point `q'` with the same index as `p` is `a_{-s'}` of a point of the normalized
`W⁺`-coset of `p`, which is `H_{Z c} Z₀` for coordinates `c` of `W⁺`. -/
theorem fiber_subset_range {D : I.CoordData dw dq} {p : I.G.Mt} (hp : NFrame D p)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hP : Pf (Z0 I p) = D.Mm (Z0 I p)) {q' : I.G.Mt} (hq : qcP Pf q' = qcP Pf p) :
    q' ∈ range (PsiN D p) := by
  obtain ⟨hc, hx⟩ := Prod.ext_iff.1 hq
  simp only [qcP] at hc hx
  rw [hPc _ _ hc, hP] at hx
  set r := Z0 I q' with hr
  -- the normalized point `r` and the origin are on one complete component
  have hcr : I.G.comp r = I.G.comp (Zs D p) := by rw [hp.comp_Zs]; exact hc
  have hM : D.Mm (Z0 I p) *ᵥ ((I.G.dev r).1 - (I.G.dev (Zs D p)).1) = 0 := by
    rw [Matrix.mulVec_sub, hx, hp.dev_Zs, Mm_Mm D hp.2.1, sub_self]
  have hW := D.eq_Z_of_Mm hM
  obtain ⟨t, z, u, hcz⟩ := exists_cz (D.Lm (Z0 I p) *ᵥ ((I.G.dev r).1 - (I.G.dev (Zs D p)).1))
  refine ⟨((-nrm I q', t, z), u), ?_⟩
  have hsh : shift I (Zs D p) (D.Z (Zs D p) *ᵥ cz t z u) = r := by
    refine I.G.eq_of_dev_fst_eq (by rw [hcr]; exact hp.complete_Zs) ?_ ?_
    · rw [comp_shift hp.complete_Zs, hcr]
    · rw [dev_shift hp.complete_Zs (hp.perp_Zs _), hp.Z_Zs, hcz, ← hW, add_sub_cancel]
  simp only [PsiN]
  rw [hsh, hr, Z0, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]

/-! ## 7. The stage: one index and one family of coordinates for all labels -/

/-- **the bump of unit integral** in the free coordinate ("Extract `Θ` by a bump function of
unit integral in `u`", tex 2690): the indicator of the unit cube -/
noncomputable def bump (w : ℕ) : (Fin w → ℝ) → ℝ≥0∞ := (Icc (0 : Fin w → ℝ) 1).indicator 1

lemma measurable_bump (w : ℕ) : Measurable (bump w) :=
  measurable_one.indicator measurableSet_Icc

lemma lintegral_bump (w : ℕ) : ∫⁻ u, bump w u = 1 := by
  rw [bump, lintegral_indicator_one measurableSet_Icc, Real.volume_Icc_pi]
  simp

/-- **the coordinates of the stage**: at a point `q` of the cover, the coordinates (7.7) of the
coordinate data of the label of `q` -/
noncomputable def PsiL (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (q : I.G.Mt) :
    (ℝ × ℝ × (Fin dq → ℝ)) × (Fin (dw + 1) → ℝ) → I.G.Mt :=
  PsiN (D (lab (I.G.pr q))) q

lemma measurable_PsiL (GD : GeomData I) (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (q : I.G.Mt) :
    Measurable (PsiL D lab q) :=
  measurable_PsiN GD _ q

/-- **The frame hypotheses of a stage** (all (D): properties of the stage data `D η`, the
projection family `Pf` and the labels; they are to be checked for the paper's data, not geometric
inputs).  For the labels `η = lab z` of the stage set `S`:
* `hPm, hPc`: the projection family is measurable and constant on components;
* `hatom`: labels are concentrated on their atoms (Definition 2.4);
* `hfin` (D): labels are finite measures;
* `hF`: the frame conditions `NFrame` at almost every center (complete component, Lemma 7.2;
  direct frame of `W⁺` and `W⁺ ⊂ y^⊥` at the normalized center, (7.3));
* `hP`: at almost every center the projection killing `W⁺` is the same at the center and at the
  normalized center, and `Pf` reads it ("By Lemma [secondrow] the spaces `W`, `W⁺` and the
  splitting of `W⁺/W` are common to the regular centers over the normalized component. They are
  measurable in these data", tex 2675–2678). -/
structure StageFrames (ν : Measure (unitAreaLocus A))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (D : Measure (unitAreaLocus A) → I.CoordData dw dq)
    (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) : Prop where
  hPm : Measurable Pf
  hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p'
  hatom : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), lab x = lab z
  hfin : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z)
  hF : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), NFrame (D (lab z)) p
  hP : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)),
    Pf (Z0 I p) = (D (lab z)).Mm p ∧ (D (lab z)).Mm (Z0 I p) = (D (lab z)).Mm p

namespace StageFrames

variable {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {S : Set (Measure (unitAreaLocus A))} {D : Measure (unitAreaLocus A) → I.CoordData dw dq}
  {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}

/-- at almost every center of a label of the stage, the stage coordinates are those of the
label's data -/
lemma ae_PsiL_eq (H : StageFrames ν lab S D Pf) :
    ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), PsiL D lab p = PsiN (D (lab z)) p := by
  filter_upwards [H.hatom] with z hz hS
  filter_upwards [StratumCharts.ae_lift_lab_eq I.G lab (hz hS)] with p hp
  rw [PsiL, hp]

/-- `hΨe` of the builders -/
theorem hΨe (H : StageFrames ν lab S D Pf) (I7 : Sec7Inputs I.G) :
    ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), MeasurableEmbedding (PsiL D lab p) := by
  filter_upwards [H.hF, H.ae_PsiL_eq] with z hF hE hS
  filter_upwards [hF hS, hE hS] with p hp he
  rw [he]
  exact hp.measurableEmbedding_PsiN I7

/-- `hΨc` of the builders -/
theorem hΨc (H : StageFrames ν lab S D Pf) (I7 : Sec7Inputs I.G) :
    ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), Continuous (PsiL D lab p) := by
  filter_upwards [H.hF, H.ae_PsiL_eq] with z hF hE hS
  filter_upwards [hF hS, hE hS] with p hp he
  rw [he]
  exact hp.continuous_PsiN I7

/-- `hrange` of `F77.Coord77`: the leaf of the enlarged disintegration through almost every
center is carried by the range of its coordinates -/
theorem hrange (H : StageFrames ν lab S D Pf) (GD : GeomData I) (I7 : Sec7Inputs I.G) :
    ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)),
      StratumInputs.lcOf I (qcP Pf) (lab z) (qcP Pf p) (range (PsiL D lab p))ᶜ = 0 := by
  have := GD.stdCmp
  filter_upwards [H.hF, H.hP, H.ae_PsiL_eq, H.hfin] with z hF hP hE hfin hS
  have := hfin hS
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 (lab z) (measurable_qcP H.hPm))
  filter_upwards [hF hS, hP hS, hE hS] with p hp hpP he
  refine measure_mono_null (fun q hq => ?_)
    (hdis.fiber (qcP Pf p) {qcP Pf p}ᶜ (measurableSet_singleton _).compl (by simp))
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
  intro hqp
  rw [he] at hq
  exact hq (fiber_subset_range hp H.hPc (hpP.1.trans hpP.2.symm) hqp)

end StageFrames

/-! ## 8. The translations along `W` and the coordinate facts `Coord77` -/

lemma Mw_eq_of_comp (D : I.CoordData dw dq) {p p' : I.G.Mt} (h : I.G.comp p = I.G.comp p') :
    Mw D p = Mw D p' := by
  simp only [Mw, I.G.comp_fiber p p' h, D.const_A p p' h]

lemma Mw_mulVec_eq_Z (D : I.CoordData dw dq) (q : I.G.Mt) (v : Fin (dw + 1) → ℝ) :
    Mw D q *ᵥ v = D.Z q *ᵥ cz 0 0 v := by
  rw [Z_cz, zero_smul, Matrix.mulVec_zero, zero_add, zero_add]

lemma measurable_Mw (D : I.CoordData dw dq) : Measurable (Mw D) := by
  refine Measurable.of_eval_matrix _ fun i k => ?_
  refine Fin.cases ?_ (fun k => ?_) k
  · exact (measurable_pi_apply i).comp (measurable_snd.comp I.G.dev_cont.measurable)
  · exact D.measurable_A.eval_matrix

lemma norm_dev_Z0 (q : I.G.Mt) : ‖(I.G.dev (Z0 I q)).2‖ = 1 := by
  rw [dev_Z0, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg, exp_nrm,
    inv_mul_cancel₀ (norm_dev_snd_pos q).ne']

lemma comp_smul_eq {q q' : I.G.Mt} (h : I.G.comp q = I.G.comp q') (t : ℝ) :
    I.G.comp (SL2.aSL t • q) = I.G.comp (SL2.aSL t • q') := by
  rw [I.G.comp_a, I.G.comp_a, h]

/-- a dense sequence of free coordinates -/
noncomputable def vd (w : ℕ) : ℕ → Fin w → ℝ :=
  (TopologicalSpace.exists_dense_seq (Fin w → ℝ)).choose

lemma denseRange_vd (w : ℕ) : DenseRange (vd w) :=
  (TopologicalSpace.exists_dense_seq (Fin w → ℝ)).choose_spec

/-- **the translations along `W`** (one for each element of a dense sequence `v_i` of the free
coordinate): translate the first row of `q` inside its component by `e^{-nrm q} M v_i`, with `M`
the frame of `W` read at the normalized center.  In the coordinates of a center this is
`u ↦ u + v_i` (`NFrame.tauW_PsiN`). -/
noncomputable def tauW (D : I.CoordData dw dq) (i : ℕ) (q : I.G.Mt) : I.G.Mt :=
  shift I q (Real.exp (-nrm I q) • (Mw D (Z0 I q) *ᵥ vd (dw + 1) i))

lemma measurable_tauW (GD : GeomData I) (D : I.CoordData dw dq) (i : ℕ) :
    Measurable (tauW D i) := by
  have hT : Measurable fun q : I.G.Mt =>
      Real.exp (-nrm I q) • (Mw D (Z0 I q) *ᵥ vd (dw + 1) i) :=
    (Real.measurable_exp.comp measurable_nrm.neg).smul
      (StratumInputs.CoordData.measurable_mulVec_gen ((measurable_Mw D).comp measurable_Z0)
        measurable_const)
  exact (measurable_shift GD).comp (measurable_id.prodMk hT)

section Translations

variable {D : I.CoordData dw dq}

lemma NFrame.perp_Mw0 {p : I.G.Mt} (hp : NFrame D p) (v : Fin (dw + 1) → ℝ) :
    I.G.V.Ωf (Mw D (Z0 I p) *ᵥ v) (I.G.dev (Z0 I p)).2 = 0 := by
  rw [Mw_mulVec_eq_Z]; exact hp.2.2 _

/-- **the translations act in the coordinates of a center as `u ↦ u + v_i`** -/
theorem NFrame.tauW_PsiN {p : I.G.Mt} (hp : NFrame D p) (i : ℕ)
    (e : ℝ × ℝ × (Fin dq → ℝ)) (u : Fin (dw + 1) → ℝ) :
    tauW D i (PsiN D p (e, u)) = PsiN D p (e, u + vd (dw + 1) i) := by
  obtain ⟨h, t, z⟩ := e
  obtain ⟨hc1, hd1⟩ := hp.psiN_apply h t z u
  obtain ⟨hc2, hd2⟩ := hp.psiN_apply h t z (u + vd (dw + 1) i)
  set q := PsiN D p ((h, t, z), u) with hq
  have hy0 : ‖(I.G.dev (Zs D p)).2‖ = 1 := by rw [hp.dev_Zs]; exact norm_dev_Z0 p
  have hn : nrm I q = -h := by
    rw [nrm, hd1, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hy0, mul_one,
      Real.log_exp]
  have hcZ : I.G.comp (Z0 I q) = I.G.comp (Zs D p) := by
    rw [Z0, hn, comp_smul_eq hc1, smul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero,
      one_smul]
  have hM : Mw D (Z0 I q) = Mw D (Zs D p) := Mw_eq_of_comp D hcZ
  have hcq : I.G.comp q ∈ I.G.completeC := by rw [hc1]; exact comp_aSL_complete hp.complete_Zs h
  have hperp : I.G.V.Ωf (Mw D (Zs D p) *ᵥ vd (dw + 1) i) (I.G.dev (Zs D p)).2 = 0 := by
    rw [Mw_mulVec_eq_Z]; exact hp.perp_Zs _
  have hT : I.G.V.Ωf (Real.exp (-nrm I q) • (Mw D (Z0 I q) *ᵥ vd (dw + 1) i))
      (I.G.dev q).2 = 0 := by
    simp only [hM, hd1, map_smul, LinearMap.smul_apply, hperp, smul_zero]
  refine I.G.eq_of_dev_fst_eq (p := PsiN D p ((h, t, z), u + vd (dw + 1) i))
    (by rw [hc2]; exact comp_aSL_complete hp.complete_Zs h) ?_ ?_
  · rw [tauW, comp_shift hcq, hc1, hc2]
  · rw [tauW, dev_shift hcq hT, hd1, hd2, hM, hn, neg_neg, Matrix.mulVec_add]
    simp only [smul_add, add_assoc]

/-- **the translations keep the enlarged coset index** at a center with the frame conditions -/
theorem NFrame.qcP_tauW {x : I.G.Mt} (hx : NFrame D x)
    {Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hPc : ∀ p p', I.G.comp p = I.G.comp p' → Pf p = Pf p')
    (hP : Pf (Z0 I x) = D.Mm (Z0 I x)) (i : ℕ) : qcP Pf (tauW D i x) = qcP Pf x := by
  have hy : (I.G.dev (Z0 I x)).2 = Real.exp (-nrm I x) • (I.G.dev x).2 := by rw [dev_Z0]
  have hperp : I.G.V.Ωf (Mw D (Z0 I x) *ᵥ vd (dw + 1) i) (I.G.dev x).2 = 0 := by
    have h0 := hx.perp_Mw0 (vd (dw + 1) i)
    rw [hy, map_smul, smul_eq_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left (Real.exp_pos _).ne'
  have hT : I.G.V.Ωf (Real.exp (-nrm I x) • (Mw D (Z0 I x) *ᵥ vd (dw + 1) i))
      (I.G.dev x).2 = 0 := by
    rw [map_smul, LinearMap.smul_apply, hperp, smul_zero]
  have hc : I.G.comp (tauW D i x) = I.G.comp x := comp_shift hx.1 _
  have hd : I.G.dev (tauW D i x) =
      ((I.G.dev x).1 + Real.exp (-nrm I x) • (Mw D (Z0 I x) *ᵥ vd (dw + 1) i), (I.G.dev x).2) :=
    dev_shift hx.1 hT
  have hn : nrm I (tauW D i x) = nrm I x := by
    rw [nrm, hd, nrm]
  have hcZ : I.G.comp (Z0 I (tauW D i x)) = I.G.comp (Z0 I x) := by
    rw [Z0, Z0, hn]; exact comp_smul_eq hc _
  refine Prod.ext hcZ ?_
  simp only [qcP]
  rw [hPc _ _ hcZ, hP, dev_Z0, dev_Z0, hn, hd]
  simp only
  rw [smul_add, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul,
    Matrix.mulVec_add, Mw_mulVec_eq_Z, D.Mm_Z_mulVec hx.2.1, add_zero]

end Translations

/-- the index space of the enlarged cosets has a measurable diagonal (the component space is
standard Borel, `GeomData.stdCmp`), as the builders ask (`[MeasurableEq B]`) -/
theorem measurableEq_idx (GD : GeomData I) : MeasurableEq (I.G.Cmp × (Fin I.G.V.dV → ℝ)) := by
  have := GD.stdCmp
  infer_instance

end GeomCoords
end Thm18
end RationalBilliards
