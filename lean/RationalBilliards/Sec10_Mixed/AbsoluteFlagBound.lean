/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.NormComparison
import RationalBilliards.Sec08_Matching.DiscreteFirstRow

/-!
# The absolute flag bound of Lemma 10.1

"The denominator has lower rate `Λ_i`, by the absolute flag bound and bounded lifts" (tex
4240–4241).  The denominator is `Jac(T|_{Ê_i})`.

* `absM`: the matrix of the absolute part `π : V → V_a` in the coordinates of the stage;
* `AbsCmp G hd L D`: on a compact set `L` of lifts the Hodge Gram matrices are comparable to the
  Euclidean one with the constant `D`, and `‖π‖² ≤ D` (compactness; `exists_absCmp`);
* `JacGood`: the data at the source `ω`: the absolute parts of the frame `F` of `Ê_i` at the earlier
  lift span the flag plane `F_i` of the source (`FlatPlaneAt`), both end lifts are in `L`, and the
  logarithmic volume cocycle of the plane `F_i` over the segment is at least `R` (E, Lemma 4.2).
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat10Mix

open Thm18 Thm18.StratumInputs Dynamics Moduli FlatGr Thm18.Cover Thm18.Cover.FlatBundle RelFlat
  MixedCase StageMixedV6 StageCodingV3 StageIncV3 StageDiscV7 Sat9Mix DiscreteAssembly StageMixRelV9
  StratumDisc2 Sat8Depth

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-! ## 1. Volumes of frames in a Gram matrix -/

lemma det_conj_le {N k : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (E : Matrix (Fin N) (Fin k) ℝ) {D : ℝ}
    (hD : 0 ≤ D) (h : ∀ v, (L *ᵥ v) ⬝ᵥ (L *ᵥ v) ≤ D ^ 2 * (v ⬝ᵥ v)) :
    (Eᵀ * (Lᵀ * L) * E).det ≤ D ^ (2 * k) * gramDet E := by
  have e : Eᵀ * (Lᵀ * L) * E = (L * E)ᵀ * (L * E) := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [e]
  exact gramDet_mul_le_of_opNorm L E hD h

lemma le_det_conj {N k : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : IsUnit L.det)
    (E : Matrix (Fin N) (Fin k) ℝ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ v, v ⬝ᵥ v ≤ D ^ 2 * ((L *ᵥ v) ⬝ᵥ (L *ᵥ v))) :
    gramDet E ≤ D ^ (2 * k) * (Eᵀ * (Lᵀ * L) * E).det := by
  have e : Eᵀ * (Lᵀ * L) * E = (L * E)ᵀ * (L * E) := by
    rw [transpose_mul]; simp only [Matrix.mul_assoc]
  have h1 := gramDet_mul_le_of_opNorm L⁻¹ (L * E) hD fun v => by
    have h2 := h (L⁻¹ *ᵥ v)
    rwa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hL, Matrix.one_mulVec] at h2
  rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL, Matrix.one_mul] at h1
  rw [e]; exact h1

/-! ## 2. The comparison on a compact set of lifts -/

variable (G : Cover (g := g) (κ := κ) μ) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- the matrix of the absolute part `π : V → V_a` -/
noncomputable def absM : Matrix (Fin G.V.N) (Fin K.d) ℝ :=
  LinearMap.toMatrix' (G.V.absP ∘ₗ (toEn G hd).symm.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin K.d → ℝ)).symm.toLinearMap)

lemma absM_mulVec (v : Fin K.d → ℝ) :
    absM G hd *ᵥ v = G.V.absP ((toEn G hd).symm (WithLp.toLp 2 v)) := by
  rw [absM, LinearMap.toMatrix'_mulVec]; rfl

/-- **The bounds on a compact set of lifts** (D) -/
structure AbsCmp (L : Set G.Mt) (D : ℝ) : Prop where
  one_le : 1 ≤ D
  up : ∀ q ∈ L, ∀ v, (G.hL q *ᵥ v) ⬝ᵥ (G.hL q *ᵥ v) ≤ D ^ 2 * (v ⬝ᵥ v)
  dn : ∀ q ∈ L, ∀ v, v ⬝ᵥ v ≤ D ^ 2 * ((G.hL q *ᵥ v) ⬝ᵥ (G.hL q *ᵥ v))
  abs : ∀ v, (absM G hd *ᵥ v) ⬝ᵥ (absM G hd *ᵥ v) ≤ D ^ 2 * (v ⬝ᵥ v)

lemma hL_quad (q : G.Mt) (v : Fin G.V.N → ℝ) :
    (G.hL q *ᵥ v) ⬝ᵥ (G.hL q *ᵥ v) = v ⬝ᵥ (G.hodgeG q *ᵥ v) := by
  rw [G.hodgeG_eq, dot_mulVec_gram]

lemma exists_mat_bound {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ B ^ 2 * (v ⬝ᵥ v) := by
  let L : En b →L[ℝ] En a := LinearMap.toContinuousLinearMap
    ((WithLp.linearEquiv 2 ℝ (Fin a → ℝ)).symm.toLinearMap ∘ₗ M.mulVecLin ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin b → ℝ)).toLinearMap)
  refine ⟨‖L‖, norm_nonneg _, fun v => ?_⟩
  have h1 : eucl (M *ᵥ v) ≤ ‖L‖ * eucl v := by
    rw [eucl_eq_norm, eucl_eq_norm]; exact L.le_opNorm (WithLp.toLp 2 v)
  rw [← eucl_sq, ← eucl_sq, ← mul_pow]
  exact pow_le_pow_left₀ (eucl_nonneg _) h1 2

/-- **The bounds exist for every compact set of lifts** -/
theorem exists_absCmp {L : Set G.Mt} (hL : IsCompact L) : ∃ D, AbsCmp G hd L D := by
  obtain ⟨C, hC, h⟩ := exists_quad_bounds_of hL (fun q => G.hodgeG q) G.hodgeG_cont
    fun q v hv => by
      rw [← hL_quad]
      refine dot_self_pos fun h0 => hv ?_
      have h1 := congrArg ((G.hL q)⁻¹ *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (G.isUnit_hL q)] using h1
  obtain ⟨B, hB, hBv⟩ := exists_mat_bound (absM G hd)
  set M := max C B with hM
  have hCM : C ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := hC.trans hCM
  have hCM2 : C ≤ M ^ 2 := by nlinarith
  refine ⟨M, hM1, fun q hq v => ?_, fun q hq v => ?_, fun v => (hBv v).trans ?_⟩
  · rw [hL_quad]
    exact (h q hq v).1.trans (mul_le_mul_of_nonneg_right hCM2 (FlatGr.dot_self_nonneg' _))
  · have h1 := (h q hq v).2
    rw [← hL_quad] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hCM2 (FlatGr.dot_self_nonneg' _))
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB (le_max_right _ _) 2)
      (FlatGr.dot_self_nonneg' _)

/-! ## 3. The volume cocycle on a frame of the flag plane -/

variable {G} (FI : FlatInputs G)

/-- **The volume cocycle of a flag plane through a frame at the earlier lift**: for `z` over the
source `ω`, `E` a frame of the plane of `a_{-j} z` at the lift `s(a_{-j} ω)`, `γ` the deck element
of the transport to time zero, the volume of `ρ(γ) E` at `s(ω)` is `e^{-2 c(a_{-j}, z)}` times the
volume of `E` at `s(a_{-j} ω)`, in the Hodge norms -/
theorem hodgeVol_transport {k : ℕ} {z : FlatBundle FI k} {j : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ G.good) {E : Matrix (Fin G.V.N) (Fin k) ℝ}
    (hE : 0 < gramDet E)
    (hP : FlatPlaneAt FI (SL2.aSL (-(j : ℝ)) • z) (G.sec (SL2.aSL (-(j : ℝ)) • ω))
      (LinearMap.range E.mulVecLin)) :
    ((G.ρabs (γint G j 0 ω) * E)ᵀ * G.hodgeG (G.sec ω) * (G.ρabs (γint G j 0 ω) * E)).det =
      Real.exp (-2 * FlatBundle.c FI k (SL2.aSL (-(j : ℝ))) z) *
        (Eᵀ * G.hodgeG (G.sec (SL2.aSL (-(j : ℝ)) • ω)) * E).det := by
  set q := G.sec (SL2.aSL (-(j : ℝ)) • ω) with hq
  set γ := γint G j 0 ω with hγd
  have hγ : γ = G.deckElt (SL2.aSL (-(j : ℝ))) ω := by
    have e0 : SL2.aSL (-((0 : ℕ) : ℝ)) • ω = ω := by simp [SL2.aSL_zero]
    rw [hγd, γint, e0]; congr 2; simp
  have hsp : γ • q = SL2.aSL (-(j : ℝ)) • G.sec ω := by
    rw [hγ]; exact G.deckElt_spec _ hω
  obtain ⟨Q, hQ, hr⟩ := hP
  set ρ := G.ρabs γ with hρ
  have hu : IsUnit ρ.det := G.isUnit_ρabs γ
  have hρE : 0 < gramDet (ρ * E) := Pencils115.gramDet_mul_pos hu hE
  -- the plane of `z` at `s(ω)`
  have hz0 : z = FlatBundle.mk FI k (G.sec ω, γ • Q) := by
    have h1 : SL2.aSL (-(j : ℝ)) • z = SL2.aSL (-(j : ℝ)) •
        FlatBundle.mk FI k (G.sec ω, γ • Q) := by
      rw [← hQ, ← mk_smul FI k γ (q, Q)]
      change FlatBundle.mk FI k (γ • q, γ • Q) = _
      rw [hsp]; rfl
    exact smul_left_cancel _ h1
  have hproj : (γ • Q).1 = projOf (ρ * E) := by
    refine orthProj_eq_of_range_eq (γ • Q).2.1 (projOf_mem hρE).1 ?_
    rw [range_projOf hρE, smul_gr_val, RelFlat.range_push hu Q.2.1, ← hr]
    rw [Matrix.mulVecLin_mul, LinearMap.range_comp]
  have hc : 2 * FlatBundle.c FI k (SL2.aSL (-(j : ℝ))) z =
      Real.log (volSq (G.hodgeG (γ • q)) (projOf (ρ * E))) -
        Real.log (volSq (G.hodgeG (G.sec ω)) (projOf (ρ * E))) := by
    rw [hz0, FlatBundle.c_mk, Cover.cT, ← hsp, hproj]; ring
  have hpos : ∀ p : G.Mt, 0 < volSq (G.hodgeG p) (projOf (ρ * E)) := fun p =>
    RelFlat.volSq_pos (G.hodgeG_symm p) (fun v hv => by
      rw [← hL_quad]
      refine dot_self_pos fun h0 => hv ?_
      have h1 := congrArg ((G.hL p)⁻¹ *ᵥ ·) h0
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (G.isUnit_hL p)] using h1)
      (projOf_mem hρE).1
  have h1 := volSq_projOf_mul (G.hodgeG (G.sec ω)) hρE
  have h2 := volSq_projOf_mul (G.hodgeG (γ • q)) hρE
  have h3 : (ρ * E)ᵀ * G.hodgeG (γ • q) * (ρ * E) = Eᵀ * G.hodgeG q * E := by
    rw [G.hodgeG_deck γ q, transpose_mul]; simp only [Matrix.mul_assoc]; rfl
  rw [h3] at h2
  rw [← h1, ← h2, show -2 * FlatBundle.c FI k (SL2.aSL (-(j : ℝ))) z =
    Real.log (volSq (G.hodgeG (G.sec ω)) (projOf (ρ * E))) -
      Real.log (volSq (G.hodgeG (γ • q)) (projOf (ρ * E))) by linarith, Real.exp_sub,
    Real.exp_log (hpos _), Real.exp_log (hpos _)]
  have := (hpos (γ • q)).ne'
  field_simp

/-! ## 4. The bound -/

/-- **The data of the absolute flag bound at the source `ω`** (tex 4237–4241), for the frame `F` of
`Ê_k` at the earlier lift, the lower bound `R` of the logarithm of the volume:
* `good, h0, hj`: a good source with both end lifts in the compact set `L`;
* `plane` (D): the absolute parts of the columns of `F` span the flag plane `F_k` of `ω`, `z` its
  point of the bundle, moved to the time `-j`;
* `ev` (Lemma 4.2; the failure has mass `C e^{-cj}`): `Jac(T_a|_{F_k}) ≥ e^R`;
* `hc` (C, "bounded lifts"): `Ê_k` is a graph over `F_k` of bounded slope: the absolute volume of
  `F` is at least `c_J² D^{6k}`. -/
structure JacGood (hd : K.d = G.V.dV) (L : Set G.Mt) (D : ℝ) (j : ℕ) (ω : unitAreaLocus A) {k : ℕ}
    (z : FlatBundle FI k) (F : Matrix (Fin K.d) (Fin k) ℝ) (cJ R : ℝ) : Prop where
  good : ω ∈ G.good
  h0 : G.sec ω ∈ L
  hj : G.sec (SL2.aSL (-(j : ℝ)) • ω) ∈ L
  plane : FlatPlaneAt FI (SL2.aSL (-(j : ℝ)) • z) (G.sec (SL2.aSL (-(j : ℝ)) • ω))
    (LinearMap.range (absM G hd * F).mulVecLin)
  ev : R ≤ -FlatBundle.c FI k (SL2.aSL (-(j : ℝ))) z
  hcJ : 0 < cJ
  hc : cJ ^ 2 * (D ^ (2 * k)) ^ 3 ≤ gramDet (absM G hd * F)

/-- **The absolute flag bound of Lemma 10.1** (tex 4240–4241) -/
theorem JacGood.jac {hd : K.d = G.V.dV} {L : Set G.Mt} {D : ℝ} (HD : AbsCmp G hd L D) {j : ℕ}
    {ω : unitAreaLocus A} {k : ℕ} {z : FlatBundle FI k} {F : Matrix (Fin K.d) (Fin k) ℝ} {cJ R : ℝ}
    (H : JacGood FI hd L D j ω z F cJ R) {T : En K.d ≃L[ℝ] En K.d}
    (hT : ∀ v, T (toEn G hd v) = toEn G hd (G.ρ (γint G j 0 ω) v)) :
    (cJ * Real.exp R) ^ 2 ≤ gramDet (opM (T : En K.d →L[ℝ] En K.d) * F) := by
  have hD0 : 0 < D := zero_lt_one.trans_le HD.one_le
  set P := D ^ (2 * k) with hP
  have hP0 : 0 < P := pow_pos hD0 _
  set E := absM G hd * F with hE
  have hEpos : 0 < gramDet E :=
    (mul_pos (pow_pos H.hcJ 2) (pow_pos hP0 3)).trans_le H.hc
  set ρ := G.ρabs (γint G j 0 ω) with hρ
  -- `π T = T_a π`
  have h1 : absM G hd * (opM (T : En K.d →L[ℝ] En K.d) * F) = ρ * E := by
    rw [hE, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    refine mat_ext_mulVec fun v => ?_
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, absM_mulVec, absM_mulVec]
    obtain ⟨w, hw⟩ := (toEn G hd).surjective (WithLp.toLp 2 v)
    have h2 : WithLp.toLp 2 (opM (T : En K.d →L[ℝ] En K.d) *ᵥ v) = T (WithLp.toLp 2 v) := by
      rw [← WithLp.toLp_ofLp 2 (T (WithLp.toLp 2 v))]
      congr 1
      exact (opM_mulVec (T : En K.d →L[ℝ] En K.d) (WithLp.toLp 2 v)).symm
    rw [h2, ← hw, hT, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, G.absP_ρ]
  have h2 : gramDet (ρ * E) ≤ P * gramDet (opM (T : En K.d →L[ℝ] En K.d) * F) := by
    rw [← h1]; exact gramDet_mul_le_of_opNorm _ _ hD0.le HD.abs
  have h3 := hodgeVol_transport FI H.good hEpos H.plane
  have h4 := det_conj_le (L := G.hL (G.sec ω)) (ρ * E) hD0.le (HD.up _ H.h0)
  have h5 := le_det_conj (G.isUnit_hL (G.sec (SL2.aSL (-(j : ℝ)) • ω))) E hD0.le (HD.dn _ H.hj)
  rw [← G.hodgeG_eq] at h4 h5
  rw [h3] at h4
  set V := (Eᵀ * G.hodgeG (G.sec (SL2.aSL (-(j : ℝ)) • ω)) * E).det
  have h6 : Real.exp R ^ 2 ≤ Real.exp (-2 * FlatBundle.c FI k (SL2.aSL (-(j : ℝ))) z) := by
    rw [← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have := H.ev
    push_cast; linarith
  have hV : 0 ≤ V := by
    by_contra hn
    have : P * V < 0 := mul_neg_of_pos_of_neg hP0 (not_le.1 hn)
    exact absurd (hEpos.trans_le h5) (not_lt.2 this.le)
  set Y := gramDet (opM (T : En K.d →L[ℝ] En K.d) * F)
  have h7 : Real.exp R ^ 2 * V ≤ P * (P * Y) :=
    (mul_le_mul_of_nonneg_right h6 hV).trans (h4.trans (mul_le_mul_of_nonneg_left h2 hP0.le))
  have h8 : cJ ^ 2 * P ^ 3 ≤ P * V := H.hc.trans h5
  have h9 : P ^ 3 * (cJ * Real.exp R) ^ 2 ≤ P ^ 3 * Y := by
    calc P ^ 3 * (cJ * Real.exp R) ^ 2 = Real.exp R ^ 2 * (cJ ^ 2 * P ^ 3) := by ring
      _ ≤ Real.exp R ^ 2 * (P * V) := mul_le_mul_of_nonneg_left h8 (sq_nonneg _)
      _ = P * (Real.exp R ^ 2 * V) := by ring
      _ ≤ P * (P * (P * Y)) := mul_le_mul_of_nonneg_left h7 hP0.le
      _ = P ^ 3 * Y := by ring
  exact le_of_mul_le_mul_left h9 (pow_pos hP0 3)

end Sat10Mix
end RationalBilliards
