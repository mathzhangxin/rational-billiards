/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.FlagPlanesFromLabels
import RationalBilliards.Sec09_Counting.TransportedVolumes

/-!
# The volume cocycle on the canonical flag, read at two visits

`flag_transport`: the return matrix carries the frame of the canonical lift `Ê_i` at one visit to
that at the later visit by a matrix `C` with `det C² = e^{2c}`, `c` the volume cocycle of `F_i`
(tex 3638–3642).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Com

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  FlatGr RelPrefix58 Sat10Inc Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {𝔐 : SurfaceModel g κ A} (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k)

/-- the change of frame that makes the canonical frame orthonormal -/
noncomputable def onR (i : ℕ) (x : unitAreaLocus A) : Matrix (Fin i) (Fin i) ℝ :=
  onz ((I.canonFrames FI Fl i x).transpose * I.canonFrames FI Fl i x)

/-- a Hodge-orthonormal frame of the plane `F_i(x)` of the canonical flag -/
noncomputable def onFrame (i : ℕ) (x : unitAreaLocus A) : Matrix (Fin (I.G.V.N - 2)) (Fin i) ℝ :=
  I.canonFrames FI Fl i x * onR I FI Fl i x

/-- the frame of the canonical lift `Ê_i` above `onFrame` -/
noncomputable def liftFr (i : ℕ) (q : I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin i) ℝ :=
  I.ptLift FI Fl i q * onR I FI Fl i (I.G.pr q)

variable {I FI Fl}

lemma gramDet_canon_pos {i : ℕ} (hi : i ≤ I.G.V.N - 2) (x : unitAreaLocus A) :
    0 < gramDet (I.canonFrames FI Fl i x) :=
  (gramDet_pos_iff _).2 (I.canonFrames_injective FI Fl hi x)

lemma onFrame_orth {i : ℕ} (hi : i ≤ I.G.V.N - 2) (x : unitAreaLocus A) :
    (onFrame I FI Fl i x).transpose * onFrame I FI Fl i x = 1 := by
  have h := onz_spec (gramDet_canon_pos (FI := FI) (Fl := Fl) hi x)
  rw [onFrame, transpose_mul]
  calc _ = (onR I FI Fl i x).transpose * ((I.canonFrames FI Fl i x).transpose *
        I.canonFrames FI Fl i x) * onR I FI Fl i x := by simp only [Matrix.mul_assoc]
    _ = 1 := h

lemma isUnit_onR {i : ℕ} (hi : i ≤ I.G.V.N - 2) (x : unitAreaLocus A) :
    IsUnit (onR I FI Fl i x).det := by
  have h := congrArg det (onFrame_orth (FI := FI) (Fl := Fl) hi x)
  rw [← gd, onFrame, gd_mul, det_one] at h
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h0] at h; simp at h

/-- the deck element between two visits is the inverse of the deck element of `a_{-l}` -/
lemma γint_eq_inv (G : Cover (g := g) (κ := κ) μ) {ω : unitAreaLocus A} (hω : ω ∈ G.good)
    (j l : ℕ) : SL2.aSL (-(l : ℝ)) • SL2.aSL (-(j : ℝ)) • ω = SL2.aSL (-((j + l : ℕ) : ℝ)) • ω ∧
      G.deckElt (SL2.aSL (-(l : ℝ))) (SL2.aSL (-(j : ℝ)) • ω) = (γint G j (j + l) ω)⁻¹ := by
  have e : SL2.aSL (-(l : ℝ)) • SL2.aSL (-(j : ℝ)) • ω = SL2.aSL (-((j + l : ℕ) : ℝ)) • ω := by
    rw [smul_aSL_aSL]; congr 2; push_cast; ring
  refine ⟨e, G.deckElt_unique ((G.smul_mem_good_iff _ _).2 hω) ?_⟩
  have hg' : SL2.aSL (-((j + l : ℕ) : ℝ)) • ω ∈ G.good := (G.smul_mem_good_iff _ _).2 hω
  have h1 := G.deckElt_spec (SL2.aSL (((j + l : ℕ) : ℝ) - j)) hg'
  have hx : SL2.aSL (((j + l : ℕ) : ℝ) - j) • SL2.aSL (-((j + l : ℕ) : ℝ)) • ω =
      SL2.aSL (-(j : ℝ)) • ω := by
    rw [smul_aSL_aSL]; congr 2; ring
  rw [hx] at h1
  rw [e, inv_smul_eq_iff, G.deck_comm]
  have h2 : γint G j (j + l) ω • G.sec (SL2.aSL (-(j : ℝ)) • ω) =
      SL2.aSL (((j + l : ℕ) : ℝ) - j) • G.sec (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω) := h1
  rw [h2, ← mul_smul, SL2.aSL_mul]
  have h3 : -(l : ℝ) + (((j + l : ℕ) : ℝ) - j) = 0 := by push_cast; ring
  rw [h3, SL2.aSL_zero, one_smul]

lemma bframe_bal_visit {ω : unitAreaLocus A} (hω : ω ∈ I.G.good) (j l : ℕ) :
    I.G.bframe (secAtJ I.G (j + l) ω) *
        I.G.balCocycle (SL2.aSL (-(l : ℝ))) (SL2.aSL (-(j : ℝ)) • ω) =
      I.G.ρabs (γint I.G j (j + l) ω) * I.G.bframe (secAtJ I.G j ω) := by
  obtain ⟨h1, h2⟩ := γint_eq_inv I.G hω j l
  have h3 := I.G.bframe_mul_balCocycle (SL2.aSL (-(l : ℝ)))
    ((I.G.smul_mem_good_iff (SL2.aSL (-(j : ℝ))) _).2 hω)
  rw [h2, inv_inv, h1] at h3
  exact h3

lemma inB_visit {ω : unitAreaLocus A} (hω : ω ∈ I.G.good) (j l : ℕ)
    (u : Fin (I.G.V.N - 2) → ℝ) : I.G.inB (secAtJ I.G (j + l) ω)
      (I.G.ρabs (γint I.G j (j + l) ω) *ᵥ (I.G.bframe (secAtJ I.G j ω) *ᵥ u)) := by
  rw [mulVec_mulVec, ← bframe_bal_visit hω j l, ← mulVec_mulVec]
  exact I.G.bframe_perp _ _

/-- `det C²` is the volume of the transported orthonormal frame -/
lemma gramDet_cocycle {i : ℕ} (hi : i ≤ I.G.V.N - 2) {x : unitAreaLocus A} (hx : x ∈ I.G.good)
    (hπ : piB FI i (Fl i hi (τB FI x)).1 = τB FI x) (h : SL(2, ℝ)) :
    gramDet (I.G.balCocycle h x * onFrame I FI Fl i x) =
      Real.exp (2 * c FI i h (Fl i hi (τB FI x)).1) := by
  have hcan : I.canonFrames FI Fl i x = relFrame FI i (Fl i hi) x := by
    simp only [StratumInputs.canonFrames, hi, ↓reduceDIte]
  set z := (Fl i hi (τB FI x)).1 with hz
  have hOO := orthB_mul_transpose FI (h • x)
  have h1 : gramDet (I.G.balCocycle h x * I.canonFrames FI Fl i x) =
      gramDet (cocB FI h (τB FI x) * frS FI i z) := by
    rw [hcan, balCocycle_mul_relFrame FI i h hx, gramDet, gramDet, transpose_mul,
      transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (orthB FI (h • x)), hOO,
      Matrix.one_mul]
  have h2 : gramDet (I.canonFrames FI Fl i x) = gramDet (frS FI i z) := by
    rw [hcan, relFrame, gramDet, gramDet, transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (orthB FI x), orthB_mul_transpose, Matrix.one_mul]
  have hp2 := gramDet_canon_pos (FI := FI) (Fl := Fl) hi x
  rw [h2] at hp2
  have hp1 : 0 < gramDet (cocB FI h (τB FI x) * frS FI i z) :=
    gramDet_mul_left_pos (isUnit_cocB FI h _) ((gramDet_pos_iff _).1 hp2)
  have h3 : gramDet (I.G.balCocycle h x * onFrame I FI Fl i x) =
      (onR I FI Fl i x).det ^ 2 * gramDet (cocB FI h (τB FI x) * frS FI i z) := by
    rw [onFrame, ← Matrix.mul_assoc, ← gd_fin, gd_mul, gd_fin, h1]
  have h4 : (onR I FI Fl i x).det ^ 2 * gramDet (frS FI i z) = 1 := by
    have h := congrArg det (onFrame_orth (FI := FI) (Fl := Fl) hi x)
    rw [← gd, onFrame, gd_mul, det_one, gd_fin, h2] at h
    exact h
  have h5 : c FI i h z = logJac (cocB FI h (τB FI x)) (frS FI i z) := by
    have hzB : z ∈ bSub FI i := (Fl i hi (τB FI x)).2
    rw [← hπ]
    clear_value z
    obtain ⟨⟨p, P⟩, rfl⟩ := mk_surjective FI i z
    exact cT_eq_logJac_cocB FI i h ((mem_bSub_mk FI i _).1 hzB)
  rw [h3, h5, logJac, mul_div_cancel₀ _ (two_ne_zero' ℝ), Real.exp_sub, Real.exp_log hp1,
    Real.exp_log hp2, eq_div_iff hp2.ne']
  linear_combination gramDet (cocB FI h (τB FI x) * frS FI i z) * h4

/-- **The transport of the canonical lift between two visits** (tex 3638–3642; Lemma 5.7): in the
Hodge-orthonormal frames, `ρ(γ) Ê_i(q_j) = Ê_i(q_{j+l}) C`, and `det C²` is the volume cocycle of
Lemma 4.2 on the plane `F_i(a_{-j} ω)`.  `hrel` is the invariance of `ℝy + Ê_i`
(`Sat13Disc.range_relPl_visit`). -/
theorem flag_transport {i : ℕ} (hi : i ≤ I.G.V.N - 2) {j l : ℕ} {ω : unitAreaLocus A}
    (hω : ω ∈ I.G.good) (hπ : ∀ ω, piB FI i (Fl i hi ω).1 = ω)
    (hrel : LinearMap.range (I.relPl FI Fl i (secAtJ I.G (j + l) ω)).mulVecLin =
      (LinearMap.range (I.relPl FI Fl i (secAtJ I.G j ω)).mulVecLin).map
        (I.G.ρ (γint I.G j (j + l) ω)).toLinearMap) :
    ∃ C : Matrix (Fin i) (Fin i) ℝ,
      flatHom I.G (γint I.G j (j + l) ω) * liftFr I FI Fl i (secAtJ I.G j ω) =
        liftFr I FI Fl i (secAtJ I.G (j + l) ω) * C ∧
      I.G.ρabs (γint I.G j (j + l) ω) * (I.G.bframe (secAtJ I.G j ω) *
          onFrame I FI Fl i (SL2.aSL (-(j : ℝ)) • ω)) =
        I.G.bframe (secAtJ I.G (j + l) ω) *
          onFrame I FI Fl i (SL2.aSL (-((j + l : ℕ) : ℝ)) • ω) * C ∧
      C.det ^ 2 = Real.exp (2 * c FI i (SL2.aSL (-(l : ℝ)))
        (Fl i hi (τB FI (SL2.aSL (-(j : ℝ)) • ω))).1) := by
  set γ := γint I.G j (j + l) ω with hγ
  set q := secAtJ I.G j ω with hq
  set q' := secAtJ I.G (j + l) ω with hq'
  set x := SL2.aSL (-(j : ℝ)) • ω with hx
  set x' := SL2.aSL (-((j + l : ℕ) : ℝ)) • ω with hx'
  have hxg : x ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hω
  have hxg' : x' ∈ I.G.good := (I.G.smul_mem_good_iff _ _).2 hω
  have hpr : I.G.pr q = x := I.G.pr_sec x hxg.2
  have hpr' : I.G.pr q' = x' := I.G.pr_sec x' hxg'.2
  have hR' := isUnit_onR (FI := FI) (Fl := Fl) hi x'
  -- the absolute parts of the lifted frames
  have habs : ∀ {y : unitAreaLocus A} (_ : y ∈ I.G.good) (u : Fin i → ℝ),
      I.G.V.absP (liftFr I FI Fl i (I.G.sec y) *ᵥ u) =
        I.G.bframe (I.G.sec y) *ᵥ (onFrame I FI Fl i y *ᵥ u) := fun {y} hy u => by
    rw [liftFr, ← mulVec_mulVec, Sat13Disc.absP_ptLift_sec hy hy.2, I.G.pr_sec y hy.2, onFrame,
      mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  -- the image of one column
  have hcol : ∀ u : Fin i → ℝ, ∃ v : Fin i → ℝ,
      I.G.ρ γ (liftFr I FI Fl i q *ᵥ u) = liftFr I FI Fl i q' *ᵥ v := fun u => by
    have h1 : I.G.ρ γ (liftFr I FI Fl i q *ᵥ u) ∈
        LinearMap.range (I.relPl FI Fl i q').mulVecLin := by
      rw [hrel]
      refine ⟨_, ⟨Fin.snoc (α := fun _ => ℝ) (onR I FI Fl i (I.G.pr q) *ᵥ u) 0, rfl⟩, ?_⟩
      show I.G.ρ γ (I.relPl FI Fl i q *ᵥ _) = _
      rw [StratumInputs.relPl, CD2.snocCol_mulVec]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
      rw [liftFr, mulVec_mulVec]
    obtain ⟨w, hw⟩ := h1
    rw [mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec] at hw
    set a : Fin i → ℝ := fun k => w k.castSucc
    set t := w (Fin.last i)
    -- `t = 0`: pair with `πx'`
    have h2 := congrArg I.G.V.absP hw
    have hw' : I.ptLift FI Fl i q' *ᵥ a = liftFr I FI Fl i q' *ᵥ
        ((onR I FI Fl i x')⁻¹ *ᵥ a) := by
      rw [liftFr, hpr', mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hR',
        Matrix.mul_one]
    have hin : I.G.inB q' (I.G.ρabs γ *ᵥ (I.G.bframe q *ᵥ (onFrame I FI Fl i x *ᵥ u))) := by
      have h3 := inB_visit (I := I) hω j l (onFrame I FI Fl i x *ᵥ u)
      exact h3
    rw [map_add, map_smul, hw', I.G.absP_ρ] at h2
    have e1 : I.G.V.absP (liftFr I FI Fl i q *ᵥ u) =
        I.G.bframe q *ᵥ (onFrame I FI Fl i x *ᵥ u) := habs hxg u
    have e2 : I.G.V.absP (liftFr I FI Fl i q' *ᵥ ((onR I FI Fl i x')⁻¹ *ᵥ a)) =
        I.G.bframe q' *ᵥ (onFrame I FI Fl i x' *ᵥ ((onR I FI Fl i x')⁻¹ *ᵥ a)) := habs hxg' _
    rw [e1, e2] at h2
    have h4 := congrArg (fun v => I.G.V.absP (I.G.dev q').1 ⬝ᵥ (I.G.V.J *ᵥ v)) h2
    simp only [mulVec_add, dotProduct_add, mulVec_smul, dotProduct_smul] at h4
    have harea : I.G.V.absP (I.G.dev q').1 ⬝ᵥ (I.G.V.J *ᵥ I.G.V.absP (I.G.dev q').2) = 1 :=
      I.G.dev_area q'
    rw [(I.G.bframe_perp q' _).1, harea, hin.1, zero_add, smul_eq_mul, mul_one] at h4
    refine ⟨(onR I FI Fl i x')⁻¹ *ᵥ a, ?_⟩
    rw [← hw, h4, zero_smul, add_zero, hw']
  choose v hv using hcol
  set C : Matrix (Fin i) (Fin i) ℝ := Matrix.of fun r k => v (Pi.single k 1) r with hC
  have h1 : flatHom I.G γ * liftFr I FI Fl i q = liftFr I FI Fl i q' * C := by
    ext r k
    have h2 := congrFun (hv (Pi.single k 1)) r
    rw [← flatHom_mulVec, mulVec_mulVec, mulVec_single_one] at h2
    refine h2.trans ?_
    simp [Matrix.mul_apply, mulVec, dotProduct, hC]
  have h2 : I.G.ρabs γ * (I.G.bframe q * onFrame I FI Fl i x) =
      I.G.bframe q' * onFrame I FI Fl i x' * C := by
    refine Matrix.mulVec_injective (funext fun u => ?_)
    have h3 := congrArg I.G.V.absP (congrFun (congrArg Matrix.mulVec h1) u)
    rw [← mulVec_mulVec, flatHom_mulVec, I.G.absP_ρ, ← mulVec_mulVec] at h3
    have e1 := habs hxg u
    have e2 := habs hxg' (C *ᵥ u)
    change I.G.V.absP (liftFr I FI Fl i q *ᵥ u) = _ at e1
    change I.G.V.absP (liftFr I FI Fl i q' *ᵥ (C *ᵥ u)) = _ at e2
    rw [e1, e2] at h3
    simp only [mulVec_mulVec] at h3 ⊢
    rw [Matrix.mul_assoc (I.G.bframe q')]
    exact h3
  refine ⟨C, h1, h2, ?_⟩
  -- the cocycle in the frames
  have h3 : I.G.balCocycle (SL2.aSL (-(l : ℝ))) x * onFrame I FI Fl i x =
      onFrame I FI Fl i x' * C := by
    have h4 := bframe_bal_visit (I := I) hω j l
    have h5 : I.G.bframe q' * (I.G.balCocycle (SL2.aSL (-(l : ℝ))) x * onFrame I FI Fl i x) =
        I.G.bframe q' * (onFrame I FI Fl i x' * C) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h2, ← Matrix.mul_assoc]
      exact congrArg (· * onFrame I FI Fl i x) h4
    have h6 := congrArg (((I.G.bframe q').transpose * I.G.hodgeG q') * ·) h5
    simpa only [← Matrix.mul_assoc, I.G.bframe_orth, Matrix.one_mul] using h6
  rw [← gramDet_cocycle hi hxg (hπ _), h3, ← gd_fin, gd_mul, gd, onFrame_orth hi, det_one, mul_one]

end Sat14Com
end RationalBilliards
