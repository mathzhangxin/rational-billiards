/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.SuccessorEstimates

/-!
# The plane data of the row packing for `ℓ > 0`

Paper, tex 4408–4430 ("Matrices and rows"), Remark 9.5 (reference plane), 4120–4132.

The reference frame, the gap of the planes of the candidates to it, the rows and the comparison of
the Jacobian on `D̃` with that on `D` are proved from the equal cells of the candidates, the
transport of the mixed vector and
numbers (`PlaneNum`).

* `exists_compare`: **Remark 9.5** for two planes with close projectors;
* `jac_enl`: the Jacobian on `D̃ = D + ℝ v` is at most `|v₁|/δ` times the Jacobian on `D`, if the
  matrix carries `v` to `± v₁` modulo the image of `D` and `v` has distance at least `δ` from `D`;
* `mix_step`: "the mixed vector maps to the next mixed vector modulo the new lifted `ℓ`-plane" (tex
  4427–4428).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat15Mix

open StageMixedV7 StageGraphObjs LabelMeas MixedForecast MixedCase StratumMixed MixedAssembly
  ExperimentCore DiscreteAssembly Sat9Mix

section Lin

variable {d k n : ℕ}

lemma eucl_projOrth_le {Q : Matrix (Fin d) (Fin k) ℝ} (hQ : Q.transpose * Q = 1) (w : Fin k → ℝ) :
    eucl (Q *ᵥ w) = eucl w := by
  have h : (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w) = w ⬝ᵥ w := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hQ,
      Matrix.one_mulVec]
  rw [eucl, eucl, h]

/-- **Remark 9.5** (tex 4428, "Changing the reference plane … costs a bounded factor"): two planes
with close projectors have frames as in the packing lemma -/
theorem exists_compare {Q Pi : Matrix (Fin d) (Fin k) ℝ} (hQ : Q.transpose * Q = 1)
    (hP : Pi.transpose * Pi = 1) {δ : ℝ} (hδ : δ ≤ 1 / 2)
    (h : ∀ v, eucl (Q *ᵥ (Q.transpose *ᵥ v) - Pi *ᵥ (Pi.transpose *ᵥ v)) ≤ δ * eucl v) :
    ∃ (Ni : Matrix (Fin d) (Fin k) ℝ) (Gm : Matrix (Fin k) (Fin k) ℝ),
      Pi.transpose * Ni = 0 ∧ Pi + Ni = Q * Gm ∧ ∀ w, eucl (Ni *ᵥ w) ≤ 2 * δ * eucl w := by
  have h0 : ∀ w, Q.transpose *ᵥ (Q *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]
  have h1 : ∀ w, (1 / 2) * eucl w ≤ eucl ((Pi.transpose * Q) *ᵥ w) := fun w => by
    have h2 := h (Q *ᵥ w)
    rw [h0, eucl_projOrth_le hQ] at h2
    have h3 : eucl (Pi *ᵥ (Pi.transpose *ᵥ (Q *ᵥ w))) = eucl ((Pi.transpose * Q) *ᵥ w) := by
      rw [eucl_projOrth_le hP, Matrix.mulVec_mulVec]
    have h4 := eucl_add_le (Q *ᵥ w - Pi *ᵥ (Pi.transpose *ᵥ (Q *ᵥ w)))
      (Pi *ᵥ (Pi.transpose *ᵥ (Q *ᵥ w)))
    rw [sub_add_cancel, eucl_projOrth_le hQ, h3] at h4
    have h5 := eucl_nonneg w
    nlinarith
  have hinj : Function.Injective (Pi.transpose * Q).mulVec := by
    refine (injective_iff_map_eq_zero (Pi.transpose * Q).mulVecLin).2 fun w hw => ?_
    have h2 := h1 w
    have h3 : (Pi.transpose * Q) *ᵥ w = 0 := hw
    rw [h3] at h2
    have h4 : eucl (0 : Fin k → ℝ) = 0 := by simp [eucl]
    rw [h4] at h2
    have h5 : eucl w = 0 := le_antisymm (by linarith) (eucl_nonneg w)
    have h6 := eucl_sq w
    rw [h5] at h6
    exact dotProduct_self_eq_zero.1 (by simpa using h6.symm)
  have hu : IsUnit (Pi.transpose * Q).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]; exact hinj
  set M := Pi.transpose * Q with hM
  refine ⟨Q * M⁻¹ - Pi, M⁻¹, ?_, by rw [add_sub_cancel], fun w => ?_⟩
  · rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← hM, Matrix.mul_nonsing_inv _ hu, hP, sub_self]
  · have e1 : M *ᵥ (M⁻¹ *ᵥ w) = w := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
    have e2 : (Q * M⁻¹ - Pi) *ᵥ w = Q *ᵥ (Q.transpose *ᵥ (Q *ᵥ (M⁻¹ *ᵥ w))) -
        Pi *ᵥ (Pi.transpose *ᵥ (Q *ᵥ (M⁻¹ *ᵥ w))) := by
      have e3 : Pi.transpose *ᵥ (Q *ᵥ (M⁻¹ *ᵥ w)) = w := by
        rw [Matrix.mulVec_mulVec, ← hM]; exact e1
      rw [h0, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, e3]
    rw [e2]
    have h2 := h (Q *ᵥ (M⁻¹ *ᵥ w))
    rw [eucl_projOrth_le hQ] at h2
    have h3 := h1 (M⁻¹ *ᵥ w)
    rw [e1] at h3
    refine h2.trans ?_
    have h4 := eucl_nonneg (M⁻¹ *ᵥ w)
    by_cases hd0 : 0 ≤ δ
    · nlinarith
    · have h5 : 0 ≤ δ * eucl (M⁻¹ *ᵥ w) := (eucl_nonneg _).trans h2
      have h6 : eucl (M⁻¹ *ᵥ w) = 0 := by nlinarith
      have h7 : w = 0 := by
        have h8 := eucl_sq (M⁻¹ *ᵥ w)
        rw [h6] at h8
        have h9 : M⁻¹ *ᵥ w = 0 := dotProduct_self_eq_zero.1 (by simpa using h8.symm)
        rw [h9, Matrix.mulVec_zero] at e1
        exact e1.symm
      subst h7
      simp [eucl]

/-- **The Jacobian on the enlarged plane** (tex 4408–4412, 4424–4428: "The same frame determinant as
above at a backward block … Here the mixed vector maps to the next mixed vector modulo the new
lifted `ℓ`-plane") -/
theorem jac_enl {A : Matrix (Fin d) (Fin d) ℝ} {F : Matrix (Fin d) (Fin n) ℝ} {v v₁ : Fin d → ℝ}
    {s δ V : ℝ} (hs : |s| = 1) {u : Fin n → ℝ} (hA : A *ᵥ v = s • v₁ + (A * F) *ᵥ u) (hδ : 0 < δ)
    (hF : gramDet F ≠ 0) (hfar : ∀ c, δ ≤ eucl (v - F *ᵥ c)) (hV : eucl v₁ ≤ V) {l : ℕ}
    (e : Fin l ≃ Fin (n + 1)) {Pi : Matrix (Fin d) (Fin l) ℝ} (hP : Pi.transpose * Pi = 1)
    (hcol : ∀ c, (fun r => MixedCase.snocCol F v r c) ∈ LinearMap.range Pi.mulVecLin) :
    Real.sqrt (gramDet (A * Pi)) ≤
      V / δ * (Real.sqrt (gramDet (A * F)) / Real.sqrt (gramDet F)) := by
  have hF0 : 0 < gramDet F := lt_of_le_of_ne (gramDet_nonneg _) (Ne.symm hF)
  have hV0 : 0 ≤ V := (eucl_nonneg _).trans hV
  -- the base times the height below
  obtain ⟨c, hc⟩ : ∃ c, F.transpose *ᵥ (v - F *ᵥ c) = 0 := by
    have hu : IsUnit (F.transpose * F).det := isUnit_iff_ne_zero.2 hF
    refine ⟨(F.transpose * F)⁻¹ *ᵥ (F.transpose *ᵥ v), ?_⟩
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (F.transpose * F),
      Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, sub_self]
  have h1 : δ ^ 2 * gramDet F ≤ gramDet (MixedCase.snocCol F v) := by
    rw [← gramDet_snocCol_sub F v c, gramDet_snocCol_of_orth _ _ hc, ← eucl_sq, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le (hfar c) 2) hF0.le
  have h2 : gramDet (A * MixedCase.snocCol F v) ≤ V ^ 2 * gramDet (A * F) := by
    rw [mul_snocCol, hA, ← gramDet_snocCol_sub (A * F) _ u, add_sub_cancel_right]
    refine (RelDirections.gramDet_snocCol_le _ _).trans ?_
    rw [← eucl_sq, eucl_smul, hs, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (eucl_nonneg _) hV 2) (gramDet_nonneg _)
  have h3 : 0 < gramDet (MixedCase.snocCol F v) := lt_of_lt_of_le (by positivity) h1
  rw [StageGoodBlocks.sqrt_gramDet_orth_eq A Pi hP _ e h3.ne' hcol]
  have h4 : Real.sqrt (gramDet (A * MixedCase.snocCol F v)) ≤ V * Real.sqrt (gramDet (A * F)) := by
    refine (Real.sqrt_le_sqrt h2).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hV0]
  have h5 : δ * Real.sqrt (gramDet F) ≤ Real.sqrt (gramDet (MixedCase.snocCol F v)) := by
    refine (le_of_eq ?_).trans (Real.sqrt_le_sqrt h1)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ.le]
  have h6 : 0 < Real.sqrt (gramDet F) := Real.sqrt_pos.2 hF0
  rw [div_mul_div_comm]
  exact div_le_div₀ (by positivity) h4 (by positivity) h5

end Lin

section Step

open StageChartsV2 StageForecastV3 StageMixedV8 StageMixedV6 Dynamics Moduli StratumCharts
  StageCodingV3 StageIncV3 StageLossV4 StratumSkel StratumDisc StratumDisc2 StratumExp Thm18
  Thm18.StratumInputs StageTestsV4 StageGoodBlocks StageDiscV7 StageMixRelV9 DiscreteLoss
  Sat10Mix Sat11Mix Sat14Mix Sat10Inc GeomAtlas GeomCoords CaseQFree CoordData Sat12Mix Sat11Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}

/-- **the mixed vector maps to `±` the next mixed vector modulo the image of `W`** (tex 4427–4428,
4452–4454) -/
theorem mix_step {j j' : ℕ} {ω : unitAreaLocus A} (ht : TermVec lab Dl Dq j ω)
    (ht' : TermVec lab Dl Dq j' ω)
    (hi : Function.Injective (planeAt lab Dl (secAtJ I.G j ω)).mulVec) :
    ∃ s : ℝ, |s| = 1 ∧ ∃ u, I.G.ρ (γint I.G j j' ω) (mixAt lab Dl Dq (secAtJ I.G j ω)) =
      s • mixAt lab Dl Dq (secAtJ I.G j' ω) +
        I.G.ρ (γint I.G j j' ω) (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) := by
  obtain ⟨r, hr, hv⟩ := ht.vec
  obtain ⟨r', hr', hv'⟩ := ht'.vec
  set T := I.G.ρ (γint I.G j j' ω) with hT
  set R := I.G.ρ (γret I.G j ω)⁻¹ with hR
  set R' := I.G.ρ (γret I.G j' ω)⁻¹ with hR'
  have hco : ∀ v, R v = R' (T v) := fun v => by
    have h1 := γret_cocycle I.G j j' ω
    have h2 : (γret I.G j ω)⁻¹ = (γret I.G j' ω)⁻¹ * γint I.G j j' ω := by
      rw [h1, _root_.mul_inv_rev, inv_mul_cancel_right]
    rw [hR, h2, map_mul]; rfl
  set Y := LinearMap.range (planeAt lab Dl (I.G.sec ω)).mulVecLin with hY
  have hon : (LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin).map R.toLinearMap =
      Y := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ht.plane u
    · refine ((LinearMap.finrank_range_le _).trans (by simp) :
        Module.finrank ℝ Y ≤ dw + 1).trans (le_of_eq ?_)
      rw [LinearEquiv.finrank_map_eq R, LinearMap.finrank_range_of_inj
        (f := (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin) hi, Module.finrank_fin_fun]
  have hrr : r' * r' = 1 := by rw [← abs_mul_abs_self, hr', one_mul]
  set M := mixAt lab Dl Dq (secAtJ I.G j ω) with hM
  set M' := mixAt lab Dl Dq (secAtJ I.G j' ω) with hM'
  have h1 : R' (T M - (r * r') • M') ∈ Y := by
    have h2 := Submodule.sub_mem _ hv (Submodule.smul_mem _ (r * r') hv')
    have h3 : R M - r • mixAt lab Dl Dq (I.G.sec ω) - (r * r') • (R' M' -
        r' • mixAt lab Dl Dq (I.G.sec ω)) = R' (T M - (r * r') • M') := by
      rw [map_sub, map_smul, hco, smul_sub, smul_smul, mul_assoc, hrr, mul_one]; abel
    rwa [h3] at h2
  rw [← hon] at h1
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := h1
  refine ⟨r * r', by rw [abs_mul, hr, hr', one_mul], u, ?_⟩
  have h4 : T (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) = T M - (r * r') • M' :=
    R'.injective ((hco _).symm.trans hu)
  rw [h4, add_sub_cancel]

/-- the vector of the plaque label of a good source is the mixed vector at its earlier point -/
theorem vecU_early {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) : vecU I (atl D Wf) D.lbl Dl Dq (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 =
      mixAt lab Dl Dq (secAtJ I.G j ω) := by
  obtain ⟨h1, h2, -⟩ := early_data (D := D) (Wf := Wf) h hp
  show mixU (Dq (D.lbl _)) (lbase D Wf _) = mixU (Dq (lab _)) _
  rw [h1]; exact mixU_congr _ h2

/-- the plane `W` of a good source is in the plane of its plaque label -/
theorem plane_early {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (u : Fin (dw + 1) → ℝ) :
    ∃ c, rowCast I.G hd (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) =
      coneMatK I.G (atl D Wf) hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c := by
  obtain ⟨h1, h2, -⟩ := early_data (D := D) (Wf := Wf) h hp
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  set a := (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with ha
  have hw : Mw (Dl (D.lbl a.2)) (lbase D Wf a) = planeAt lab Dl (secAtJ I.G j ω) := by
    show _ = Mw (Dl (lab _)) _
    rw [h1]; exact Mw_congr _ (congrArg Prod.fst h2)
  have h6 : planeAt lab Dl (secAtJ I.G j ω) *ᵥ u ∈
      LinearMap.range (coneV I.G (atl D Wf) a.2) := by
    rw [h4.range_cone hp h5, hw]
    exact Submodule.mem_sup_right ⟨u, rfl⟩
  obtain ⟨c, hc⟩ := h6
  refine ⟨WithLp.ofLp c, ?_⟩
  rw [coneMatK_mulVec7, ← hc]

/-- `y ∈ D̃` (tex 4424: "`y_i ∈ D̃_i`") -/
lemma snd_mem_dtS {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (j : ℕ) (ω : unitAreaLocus A) :
    rowCast I.G hd (rows I.G j ω).2 ∈ Sat13Mix.dtS lab Dl Dq hd j ω := by
  refine ⟨(rows I.G j ω).2, ?_, rfl⟩
  refine Submodule.mem_sup_left (Submodule.mem_sup_right ⟨Pi.single 0 1, ?_⟩)
  show Mw _ _ *ᵥ Pi.single 0 1 = _
  rw [Mw_mulVec]
  have e : (fun k : Fin dw => (Pi.single 0 1 : Fin (dw + 1) → ℝ) k.succ) = 0 := by
    funext k; simp
  rw [e, Matrix.mulVec_zero, add_zero, Pi.single_eq_same, one_smul]
  rfl

/-- **The numbers of the plane data for `ℓ > 0`** (tex 4408–4430; classes: `hCy` (C), `hKC` (C),
`hmesh` (C), `hh` (C), `hδe` (C), `hfar`, `hCm` (C)): `Cy, hCy` the bound of the second rows; `hKC`
"all the rows are in one bin", the radius of the packing; `hmesh` "restrict to visits with
`r_j + t_j ≤ ε_h e^{-4h}`", `r_j = cd|α|`, `t_j = c_r d`; `hh` the gap is large; `δe, hδe, hfar`
"All these frames are uniformly transverse on our restrictions; at the earlier end this is because
the last vector tends to `z₀`": the distance of `v̂ + z₀` from the plane of the label; `hCm` the
constant of the comparison of the Jacobians -/
structure PlaneNum {𝒳 𝒜 : Type} {n : ℕ} (K : MixedConstants) (h : ℕ) (Ret : ℕ → ℕ → Set 𝒳)
    (lb : ℕ → 𝒳 → ℕ × 𝒜) (F : ℕ × 𝒜 → Matrix (Fin K.d) (Fin n) ℝ) (v : ℕ × 𝒜 → Fin K.d → ℝ)
    (al : ℕ × 𝒜 → ℝ) (yv : ℕ × 𝒜 → Fin K.d → ℝ) (ρb cz ct Cm : ℝ) where
  Cy : ℝ
  hCy : 0 ≤ Cy ∧ ∀ N j, ∀ ω ∈ Ret N j, eucl (yv (lb j ω)) ≤ Cy
  hKC : K.d * Cy < K.C₀
  hmesh : ∀ N j, ∀ ω ∈ Ret N j, cz * Real.exp (-(j : ℝ)) * |al (lb j ω)| +
    ct * Real.exp (-(j : ℝ)) ≤ ρb * Real.exp (-(4 * (h : ℝ)))
  hh : 4 * K.d * K.C ^ 2 ≤ Real.exp (2 * h) ∧ 2 * K.d ≤ Real.exp (4 * h)
  δe : ℝ
  hδe : 0 < δe
  hfar : ∀ N j, ∀ ω ∈ Ret N j, ∀ c, δe ≤ eucl (v (lb j ω) - F (lb j ω) *ᵥ c)
  hCm : 2 / δe ≤ Real.exp Cm

/-- the projector of an orthonormal frame -/
lemma projM_orth {d k : ℕ} {Q : Matrix (Fin d) (Fin k) ℝ} (hQ : Q.transpose * Q = 1)
    (v : Fin d → ℝ) : projM Q *ᵥ v = Q *ᵥ (Q.transpose *ᵥ v) := by
  rw [projM, hQ, inv_one, Matrix.one_mul, Matrix.mulVec_mulVec]

/-- frames of one plane have one projector, for any two numbers of columns -/
lemma projM_eq_planes {d : ℕ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] {F : Matrix (Fin d) ι ℝ} {F' : Matrix (Fin d) ι' ℝ}
    (hF : IsUnit (F.transpose * F).det) (hF' : IsUnit (F'.transpose * F').det)
    (h : colS F = colS F') (v : Fin d → ℝ) : projM F *ᵥ v = projM F' *ᵥ v := by
  have key : ∀ (V : Submodule ℝ (En d)) [V.HasOrthogonalProjection], V = colS F' → ∀ v,
      V.starProjection v = WithLp.toLp 2 (projM F' *ᵥ WithLp.ofLp v) := by
    rintro V _ rfl v; exact starProjection_colS hF' v
  have h1 := key _ h (WithLp.toLp 2 v)
  rw [starProjection_colS hF] at h1
  exact congrArg WithLp.ofLp h1

/-- the column space of an orthonormal frame in the Euclidean model -/
lemma colS_of_range {d k : ℕ} {Q : Matrix (Fin d) (Fin k) ℝ} {U : Submodule ℝ (Fin d → ℝ)}
    (h : LinearMap.range Q.mulVecLin = U) : colS Q = U.map (toE d).toLinearMap := by
  subst h
  ext v
  rw [mem_colS, Submodule.mem_map]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨_, ⟨c, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨c, rfl⟩

lemma nsq_eq_sq {d : ℕ} (v : Fin d → ℝ) : nsq v = eucl v ^ 2 := (eucl_sq v).symm

/-- **The plane data of Section 10.5 for `ℓ > 0`** (tex 4418–4430), from the equal cells of the
candidates, the transport of the mixed vector to the terminal point, the bound of the slopes and
the numbers `PlaneNum` -/
theorem planeDataR {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}
    (hd : K.dc.d = I.G.V.dV) {ιs : S.X → unitAreaLocus A} {C : CellDat (atl D Wf).𝒜 p K.d}
    {e : S.Msg → MCode K.d} {ι : ℕ → S.X → (ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)}
    (hCO : CodeOf S C e ι) (hι : ∀ j ω, (ι j ω).1 = (PlaqueAtlasT.earlyPt (atl D Wf) j (ιs ω)).1)
    (hG : GridGiven S) (hρ : 0 < C.ρb) (hρ1 : C.ρb ≤ 1) (hbd : C.bd = true) (hcz : 0 < C.cz)
    (hct : 0 < C.ct)
    (hZt : ∀ a i, C.Zt a i = projM (Ft (K := K.dc) hd D Wf Dl Dq a) (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm i).2)
    (hZb : ∀ a i, C.Zb a i = projM (Matrix.fromCols (Ft (K := K.dc) hd D Wf Dl Dq a)
      (ZqF (K := K.dc) D Wf Dl Dq hd a)) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
    (hq : C.q = false → dq - 1 = 0) (hp : p = dw + 1) (hm : K.m = dw + 3) (hmd : dw + 3 ≤ K.d)
    (hsg : ∀ N j, ∀ ω ∈ S.Ret N j, ιs ω ∈ SrcGood Dl Dq top Wst lab j)
    (hsl : ∀ N j, ∀ ω ∈ S.Ret N j, SlopeOne lab Dl Dq j (ιs ω))
    (hal : ∀ N j, ∀ ω ∈ S.Ret N j, C.al (ι j ω).1 ≠ 0)
    (hA : ∀ N j l ω v, S.A (S.out N j (j + l) ω) *ᵥ rowCast I.G hd v =
      rowCast I.G hd (I.G.ρ (γint I.G j (j + l) (ιs ω)) v))
    (hy : ∀ N j ω, S.y N j ω = rowCast I.G hd (rows I.G j (ιs ω)).2) {Cm : ℝ}
    (P : PlaneNum K h S.Ret (fun j ω => (ι j ω).1) (coneMatK (K := K.dc) I.G (atl D Wf) hd)
      (mvU I (atl D Wf) D.lbl Dl Dq hd) C.al C.yv C.ρb C.cz C.ct Cm) :
    MixedPlaneDataR (hCO.objs hG hρ h) Cm
      (fun j ω => blockJac I.G (atl D Wf) hd h j (ιs ω)) := by
  classical
  intro N ζ j mm T hT _
  refine Filter.Eventually.of_forall fun a _ => ?_
  rcases T.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨Q, hQ⟩ := Sat11Row.exists_orth_frame (d := K.d) (k := K.m) (by rw [hm]; exact hmd)
    exact ⟨Q, 0, hQ, fun _ h0 => absurd h0 (by simp), fun ω hω => absurd hω (by simp)⟩
  obtain ⟨ω₀, hω₀⟩ := hne
  have hR : ∀ ω ∈ T, ω ∈ S.Ret N j := fun ω hω => (hT ω hω).1.1.2
  have hR' : ∀ ω ∈ T, ω ∈ S.Ret N (j + h) := fun ω hω => (hT ω hω).1.2
  -- orthonormal frames of the planes `D̃`
  have hfr : ∀ ω ∈ T, ∃ E : Matrix (Fin K.d) (Fin K.m) ℝ, E.transpose * E = 1 ∧
      LinearMap.range E.mulVecLin = Sat13Mix.dtS (K := K.dc) lab Dl Dq hd j (ιs ω) :=
    fun ω hω => by
      refine Sat11Row.exists_frame_of_finrank ?_
      have h1 := (hsg N j ω (hR ω hω)).2.2.2.1
      rw [hm]
      exact (LinearEquiv.finrank_map_eq _ _).trans (Sat13Mix.finrank_dtAt h1.hc h1.fr.1 h1.fr.2.1
        (Mw_injective _ h1.fr.1))
  obtain ⟨Q, hQ, hQr⟩ := hfr ω₀ hω₀
  refine ⟨Q, S.y N j ω₀, hQ, fun _ _ => ⟨ω₀, hω₀, rfl⟩, fun ω hω => ?_⟩
  obtain ⟨Pi, hP, hPr⟩ := hfr ω hω
  have hs := hsg N j ω (hR ω hω)
  have hs₀ := hsg N j ω₀ (hR ω₀ hω₀)
  have hs' := hsg N (j + h) ω (hR' ω hω)
  -- the projectors of the two planes are close: the labels are in one cell
  set r := C.cz * Real.exp (-(j : ℝ)) * |C.al (ι j ω).1| with hr
  set t := C.ct * Real.exp (-(j : ℝ)) with ht
  have hj : ((ι j ω).1.1 : ℝ) = j := by rw [hCO.time]
  have hrt : 0 ≤ r + t := by positivity
  have hmesh : r + t ≤ C.ρb * Real.exp (-(4 * (h : ℝ))) := P.hmesh N j ω (hR ω hω)
  have hcell : C.lcode (ι j ω₀).1 = C.lcode (ι j ω).1 := by
    have h1 : C.code (ι j ω₀) = C.code (ι j ω) := by
      rw [← hCO.code N j ω₀ (hR ω₀ hω₀), ← hCO.code N j ω (hR ω hω), (hT ω hω).2, (hT ω₀ hω₀).2]
    exact Prod.ext (congrArg (fun x : MCode K.d => x.1.2) h1) (congrArg (fun x : MCode K.d => x.2)
        h1)
  have hgr : ∀ {ω' : S.X} (hs : ιs ω' ∈ SrcGood Dl Dq top Wst lab j)
      {E : Matrix (Fin K.d) (Fin K.m) ℝ} (_ : E.transpose * E = 1)
      (_ : LinearMap.range E.mulVecLin = Sat13Mix.dtS (K := K.dc) lab Dl Dq hd j (ιs ω'))
      (v : Fin K.d → ℝ), projM (Ft (K := K.dc) hd D Wf Dl Dq (ι j ω').1) *ᵥ v =
        E *ᵥ (E.transpose *ᵥ v) := fun {ω'} hs {E} hE hEr v => by
    rw [← projM_orth hE]
    refine projM_eq_planes ?_ (by rw [hE]; simp) ?_ v
    · rw [hι]; exact gram_Ft (K := K.dc) hd hs hp
    · rw [hι, ← colS_Ft_early (K := K.dc) hd hs hp]; exact (colS_of_range hEr).symm
  have hclose : ∀ v, eucl (Q *ᵥ (Q.transpose *ᵥ v) - Pi *ᵥ (Pi.transpose *ᵥ v)) ≤
      K.d * (r + t) * eucl v := fun v => by
    have h1 := close_of_cell (C := C) (Fr := Ft (K := K.dc) hd D Wf Dl Dq)
      (Zr := ZqF (K := K.dc) D Wf Dl Dq hd) hcz hct hZt hZb hq (hal N j ω (hR ω hω)) hcell v
    rw [hgr hs hP hPr, hgr hs₀ hQ hQr, hj] at h1
    rw [← eucl_neg, neg_sub]
    exact h1
  have hdr : (K.d : ℝ) * (r + t) ≤ K.d * Real.exp (-(4 * (h : ℝ))) := by
    refine mul_le_mul_of_nonneg_left (hmesh.trans ?_) (Nat.cast_nonneg _)
    exact mul_le_of_le_one_left (Real.exp_pos _).le hρ1
  have hhalf : (K.d : ℝ) * (r + t) ≤ 1 / 2 := by
    refine hdr.trans ?_
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [P.hh.2]
  have hyR : ∀ ω', S.y N j ω' ∈ Sat13Mix.dtS (K := K.dc) lab Dl Dq hd j (ιs ω') := fun ω' => by
    rw [hy]; exact snd_mem_dtS hd j _
  refine ⟨fun _ => ⟨by rw [hQr]; exact hyR ω₀, Sat13Mix.dtS (K := K.dc) lab Dl Dq hd j (ιs ω),
    K.d * (r + t), K.d, P.Cy, r, t, Nat.cast_nonneg _, P.hCy.1, P.hKC, hyR ω, fun v hv => ?_,
    le_refl _, ?_, hrt, hmesh⟩, fun hn => ?_, ?_⟩
  · rw [← hPr] at hv
    obtain ⟨c, rfl⟩ := hv
    have h1 := hclose (Pi *ᵥ c)
    have h2 : Pi.transpose *ᵥ (Pi *ᵥ c) = c := by
      rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
    rw [h2, ← eucl_neg, neg_sub] at h1
    refine (distTo_le _ (Pi *ᵥ c) (e := Q *ᵥ (Q.transpose *ᵥ (Pi *ᵥ c))) ?_).trans h1
    exact ⟨Q.transpose *ᵥ (Pi *ᵥ c), rfl⟩
  · rw [← hCO.row N j ω (hR ω hω)]; exact P.hCy.2 N j ω (hR ω hω)
  · exact absurd (hbd.symm.trans hn) (by simp)
  -- the comparison of the frames (Remark 9.5) and of the Jacobians
  obtain ⟨Ni, Gm, h1, h2, h3⟩ := exists_compare hQ hP hhalf hclose
  have hnorm := hG.norm N j h ω (hR ω hω) (hR' ω hω)
  set B := S.A (S.out N j (j + h) ω) with hB
  have hup : ∀ v, nsq (B *ᵥ v) ≤ (K.C * Real.exp h) ^ 2 * nsq v := fun v => by
    have h4 := (hnorm v).2
    rw [Matrix.smul_mulVec, nsq_eq_sq (Real.exp h • _), MixedCase.eucl_smul, mul_pow, ← nsq_eq_sq,
      sq_abs] at h4
    have h5 : Real.exp (2 * (h : ℝ)) = Real.exp h * Real.exp h := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h5] at h4
    have h6 : 0 < Real.exp (h : ℝ) ^ 2 := by positivity
    refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) h6
    ring
  have hlo : ∀ v, nsq v ≤ (K.C * Real.exp h) ^ 2 * nsq (B *ᵥ v) := fun v => by
    have h4 := (hnorm v).1
    rw [Matrix.smul_mulVec, nsq_eq_sq (Real.exp h • _), MixedCase.eucl_smul, mul_pow, ← nsq_eq_sq,
      sq_abs] at h4
    exact h4.trans (le_of_eq (by ring))
  have hCe : 0 ≤ K.C * Real.exp h := mul_nonneg K.hC (Real.exp_pos _).le
  refine ⟨Pi, Ni, Gm, K.C * Real.exp h, K.C * Real.exp h, 2 * (K.d * (r + t)), hP, h1, hCe, hCe,
    by positivity, hup, hlo, fun w => ?_, ?_, h2, ?_⟩
  · rw [nsq_eq_sq, nsq_eq_sq, ← mul_pow]
    exact pow_le_pow_left₀ (eucl_nonneg _) (h3 w) 2
  · have h4 : K.C * Real.exp h * (K.C * Real.exp h) = K.C ^ 2 * Real.exp (2 * h) := by
      have : Real.exp (2 * (h : ℝ)) = Real.exp h * Real.exp h := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    have h5 : Real.exp (2 * (h : ℝ)) * Real.exp (-(4 * (h : ℝ))) = Real.exp (-(2 * (h : ℝ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h4]
    calc K.C ^ 2 * Real.exp (2 * h) * (2 * (K.d * (r + t))) ≤
          K.C ^ 2 * Real.exp (2 * h) * (2 * (K.d * Real.exp (-(4 * (h : ℝ))))) := by gcongr
      _ = (2 * K.d * K.C ^ 2) * (Real.exp (2 * h) * Real.exp (-(4 * (h : ℝ)))) := by ring
      _ = (2 * K.d * K.C ^ 2) * (Real.exp (2 * h))⁻¹ := by rw [h5, Real.exp_neg]
      _ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          have h6 : 0 ≤ (K.d : ℝ) * K.C ^ 2 := by positivity
          linarith [P.hh.1]
  · have hBb : B = blockMat (K := K.dc) I.G hd h j (ιs ω) := by
      refine Matrix.ext_of_mulVec_single fun i => ?_
      obtain ⟨v, hv⟩ := (rowCastL I.G hd).surjective (_root_.Pi.single i 1)
      have hv' : rowCast I.G hd v = _root_.Pi.single i 1 := hv
      rw [← hv', hB]
      exact (hA N j h ω v).trans (Sat11Row.blockMat_rowCast I.G hd h j (ιs ω) v).symm
    obtain ⟨sg, hsg1, u, hu⟩ := mix_step hs.2.2.2.2.1 hs'.2.2.2.2.1 (j' := j + h)
      (Mw_injective _ hs.2.2.2.1.fr.1)
    obtain ⟨c, hc⟩ := plane_early (D := D) (Wf := Wf) hs hp (K := K.dc) hd u
    have hmv : ∀ {i : ℕ} (hs : ιs ω ∈ SrcGood Dl Dq top Wst lab i),
        mvU I (atl D Wf) D.lbl Dl Dq hd (ι i ω).1 =
          rowCast I.G hd (mixAt lab Dl Dq (secAtJ I.G i (ιs ω))) := fun {i} hs => by
      rw [hι]; exact congrArg (rowCast I.G hd) (vecU_early hs hp)
    have hstep : B *ᵥ mvU I (atl D Wf) D.lbl Dl Dq hd (ι j ω).1 =
        sg • mvU I (atl D Wf) D.lbl Dl Dq hd (ι (j + h) ω).1 +
          (B * coneMatK (K := K.dc) I.G (atl D Wf) hd (ι j ω).1) *ᵥ c := by
      rw [hmv hs, hmv hs', hB, hA, hu, ← Matrix.mulVec_mulVec, hι, ← hc, hA]
      exact (rowCastL I.G hd).map_add _ _ |>.trans (by rw [map_smul]; rfl)
    have hcmp : (atl D Wf).cmp (ι j ω).1.2 ∈ I.G.completeC := by
      rw [hι]; exact (labGeo_early (D := D) (Wf := Wf) hs hp).2
    have hF : gramDet (coneMatK (K := K.dc) I.G (atl D Wf) hd (ι j ω).1) ≠ 0 := by
      rw [gramDet_coneMatK]; exact (gramDet_coneMat_pos I.G (atl D Wf) hcmp).ne'
    have hV : eucl (mvU I (atl D Wf) D.lbl Dl Dq hd (ι (j + h) ω).1) ≤ 2 := by
      rw [hmv hs', eucl_rowCast7]
      exact (eucl_mixU_le _ zero_le_one ((hsl N (j + h) ω (hR' ω hω)).trans_eq
        (one_mul _).symm)).trans_eq one_add_one_eq_two
    have h4 := jac_enl hsg1 hstep P.hδe hF (P.hfar N j ω (hR ω hω)) hV
      (finCongr (show K.m = p + 1 + 1 by omega)) hP fun c => ?_
    · refine h4.trans ?_
      have h5 : blockJac (K := K.dc) I.G (atl D Wf) hd h j (ιs ω) = Real.sqrt (gramDet (B *
          coneMatK (K := K.dc) I.G (atl D Wf) hd (ι j ω).1)) / Real.sqrt (gramDet
            (coneMatK (K := K.dc) I.G (atl D Wf) hd (ι j ω).1)) := by
        rw [blockJac, planeJac, hBb, hι]
      rw [← h5]
      refine mul_le_mul_of_nonneg_right P.hCm ?_
      rw [h5]; positivity
    · rw [hPr]
      have h6 : (WithLp.toLp 2 (fun r => Ft (K := K.dc) hd D Wf Dl Dq (ι j ω).1 r c) : En K.d) ∈
          colS (Ft (K := K.dc) hd D Wf Dl Dq (ι j ω).1) := Submodule.subset_span ⟨c, rfl⟩
      rw [hι, ← colS_Ft_early (K := K.dc) hd hs hp] at h6
      obtain ⟨w, hw, hwe⟩ := h6
      have h7 : w = fun r => Ft (K := K.dc) hd D Wf Dl Dq
          (PlaqueAtlasT.earlyPt (atl D Wf) j (ιs ω)).1 r c := congrArg WithLp.ofLp hwe
      rw [h7] at hw
      rw [hι]
      exact hw

end Step

end Sat15Mix
end RationalBilliards
