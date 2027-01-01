/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PairSetting

/-!
# The frame of `S + ℝ z₀` and the Jacobian at `ℓ = 0`

Paper, tex 4430–4436: "Both `S` and `z₀` are fixed at the original ergodic label", "For `ℓ = 0`
the reference plane is `S + ℝ z₀`, and the Jacobian is one".

* `exists_Qz`: for good sources (`SrcGood`) with one ergodic label, the frames `SL` of `S + ℝ z₀` at
  all visits have their columns in one plane of `K` of dimension `dim S + 1`, with one orthonormal
  frame;
* `RowFr0.planeData`: the plane data of Lemma 9.4 at `ℓ = 0` from it: the matrices fix `K`, so they
  fix the frame and the Jacobian is `1`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat14Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  StageIncV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas Sat8Rel Centered
  MixedCoset StageTestsV4 StageGoodBlocks StageDiscV7 StageGraphObjs Sat9Mix DiscreteAssembly
  StageMixedV6 StageMixRelV9 MixedForecast StageMixedV7 StageMixedV8

/-! ## 1. The plane data from a frame fixed by the matrices -/

section Fr0

open ExperimentCore StratumMixed MixedAssembly StratumDisc

variable {K : MixedConstants} {p₀ : ℝ} {Sk : Skeleton K.dc p₀} {h : ℕ}

/-- the norm bound of a matrix -/
lemma exists_nsq_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ v, nsq (M *ᵥ v) ≤ c ^ 2 * nsq v := by
  refine ⟨‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖, norm_nonneg _, fun v => ?_⟩
  have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm (WithLp.toLp 2 v)
  rw [Matrix.toEuclideanCLM_toLp, ← eucl_eq_norm, ← eucl_eq_norm] at h1
  have h2 := (eucl_le_iff _ (mul_nonneg (norm_nonneg _) (eucl_nonneg _))).1 h1
  rwa [mul_pow, eucl_sq] at h2

/-- an orthonormal frame of `m ≤ n` vectors -/
lemma exists_onFrame {m n : ℕ} (h : m ≤ n) :
    ∃ Q : Matrix (Fin n) (Fin m) ℝ, Q.transpose * Q = 1 := by
  refine ⟨(1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE h), ?_⟩
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (Fin.castLE h k)]
  · simp [Fin.ext_iff, eq_comm]
  · intro b _ hb; rw [ite_eq_right hb]
  · simp

/-- **Data for the geometric data of "Matrices and rows" at `ℓ = 0`** (tex 2864–2872, 4432–4436),
after the frame of `S + ℝ z₀` and the Jacobian are constructed (`exists_Qz`, `RowFr0.planeData`):
* `hrad` (C): bounded rows on the compact patches: the source is in the compact restriction and the
  corrected partner in the retained compact set;
* `hKJ` (D): the constant of the Jacobian is at least one ("the Jacobian is one", tex 4434). -/
structure RowFr0 (Mo : MixedObjects Sk h) (yP : Sk.Pt → Fin K.d → ℝ) : Prop where
  hrad : ∀ N ζ j msg, ∀ᵐ a ∂(Sk.κ N ζ j msg), ∀ ω,
    (ω ∈ Sk.Lab ζ ∩ Sk.Ret N j ∩ Sk.Ret N (j + h) ∧ Sk.msg N j ω = msg) → a ∈ Sk.Suc N j ω →
    nsq (Sk.y N j ω - yP a) ≤ (K.C₀ * Mo.ρb) ^ 2
  hKJ : 1 ≤ K.KJ

/-- **The plane data at `ℓ = 0`** (tex 4430–4436).  `hrow` (the row test (10.5) through success);
`hQ`: at the sources of one label one frame `Q` contains the test frames and is fixed by the
matrices (`exists_Qz`); `hA`: the matrices are invertible. -/
theorem RowFr0.planeData {Mo : MixedObjects Sk h} {lamJ γ τr : ℝ}
    {yP : Sk.Pt → Fin K.d → ℝ} {sz : ℕ} {SZs : ℕ → Sk.X → Matrix (Fin K.d) (Fin sz) ℝ}
    (Fr : RowFr0 Mo yP) (hbinned : Mo.binned = false)
    (hτr : τr ≤ K.C₀ * Mo.ρb * Real.exp (-(4 * (h : ℝ)))) (hlam : lamJ = 0) (hγ : 0 ≤ γ) (hm : K.m
        ≤ K.d)
    (hrow : ∀ N j ω a, ω ∈ Sk.Ret N j → a ∈ Sk.Suc N j ω →
      ∃ c : Fin sz → ℝ, eucl (yP a - Sk.y N j ω - SZs j ω *ᵥ c) ≤ τr)
    (hQ : ∀ N j ζ ω₀, ω₀ ∈ Sk.Lab ζ ∩ Sk.Ret N j → ∃ Q : Matrix (Fin K.d) (Fin K.m) ℝ,
      Q.transpose * Q = 1 ∧ ∀ ω, ω ∈ Sk.Lab ζ ∩ Sk.Ret N j →
        (∀ c, ∃ w, SZs j ω *ᵥ c = Q *ᵥ w) ∧ Sk.A (Sk.out N j (j + h) ω) * Q = Q)
    (hA : ∀ N j ω, ∃ B, B * Sk.A (Sk.out N j (j + h) ω) = 1) :
    MixedPlaneData Mo lamJ γ := by
  intro N ζ j m T hT _
  filter_upwards [Fr.hrad N ζ j m] with a h1 ha
  rcases T.eq_empty_or_nonempty with rfl | ⟨ω₀, h0⟩
  · obtain ⟨Q, hQ0⟩ := exists_onFrame hm
    exact ⟨Q, yP a, hQ0, fun _ h => absurd h (by simp), fun ω hω => absurd hω (by simp)⟩
  obtain ⟨Q, hQ0, hQ1⟩ := hQ N j ζ ω₀ ⟨(hT ω₀ h0).1.1.1, (hT ω₀ h0).1.1.2⟩
  refine ⟨Q, yP a, hQ0, fun hb => absurd (hbinned ▸ hb) (by simp), fun ω hω => ⟨fun hb =>
      absurd (hbinned ▸ hb) (by simp), fun _ => ?_, ?_⟩⟩
  · have hωR : ω ∈ Sk.Ret N j := (hT ω hω).1.1.2
    have haS : a ∈ Sk.Suc N j ω := ha ω hω
    refine ⟨h1 ω (hT ω hω) haS, ?_⟩
    obtain ⟨c, hc⟩ := hrow N j ω a hωR haS
    obtain ⟨w, hw⟩ := (hQ1 ω ⟨(hT ω hω).1.1.1, hωR⟩).1 c
    refine ⟨-w, ?_⟩
    have e : yP a + Q *ᵥ (-w) - Sk.y N j ω = yP a - Sk.y N j ω - SZs j ω *ᵥ c := by
      rw [hw, Matrix.mulVec_neg]; abel
    rw [e]
    have hr : 0 ≤ K.C₀ * Mo.ρb * Real.exp (-(4 * (h : ℝ))) :=
      (eucl_nonneg _).trans (hc.trans hτr)
    exact (eucl_le_iff _ hr).1 (hc.trans hτr)
  · obtain ⟨an, han, hAn⟩ := exists_nsq_le (Sk.A (Sk.out N j (j + h) ω))
    obtain ⟨B, hB⟩ := hA N j ω
    obtain ⟨bn, hbn, hBn⟩ := exists_nsq_le B
    refine ⟨Q, 0, 1, an, bn, 0, hQ0, by simp, han, hbn, le_rfl, hAn, fun v => ?_, fun w => ?_, by
      simp,
      by simp, ?_⟩
    · have := hBn (Sk.A (Sk.out N j (j + h) ω) *ᵥ v)
      rwa [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec] at this
    · simp [nsq]
    · rw [(hQ1 ω ⟨(hT ω hω).1.1.1, (hT ω hω).1.1.2⟩).2, gramDet, hQ0, Matrix.det_one, Real.sqrt_one,
        hlam, neg_zero, zero_add]
      exact one_le_mul_of_one_le_of_one_le Fr.hKJ (Real.one_le_exp (by positivity))

end Fr0

/-! ## 2. The frame of `S + ℝ z₀` of an ergodic label -/

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {p dw dq : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- the plane `S + ℝ z₀` of a label, from its stabilizer and its projector -/
noncomputable def szP (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    (η : Lbl I) : Submodule ℝ (Fin I.G.V.dV → ℝ) :=
  I.relStab η ⊔ LinearMap.range (Matrix.of (zzC Dl Dq η)).mulVecLin

/-- the range of the projector is the line of `z₀` -/
lemma range_zz {n : ℕ} {z : Fin n → ℝ} {C : Fin n → Fin n → ℝ} (h1 : eucl z = 1)
    (h : ∀ i k, z i * z k = C i k) :
    LinearMap.range (Matrix.of C).mulVecLin = Submodule.span ℝ {z} := by
  have e : ∀ v, Matrix.of C *ᵥ v = (z ⬝ᵥ v) • z := fun v => by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul, ← h,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    rw [Matrix.mulVecLin_apply, e]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_singleton_le_iff_mem]
    refine ⟨z, ?_⟩
    have h2 : z ⬝ᵥ z = 1 := by
      have := eucl_sq z
      rw [h1] at this
      simpa [ExperimentCore.nsq, dotProduct, sq] using this.symm
    rw [Matrix.mulVecLin_apply, e, h2, one_smul]

namespace MixGeo

variable {D₁ : I.CoordData dw dq} {D₂ : CDQ.CoordDataQ D₁ dq'}
    {W : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {η : Measure (unitAreaLocus A)}
    {q : I.G.Mt}

/-- `y ∉ K` -/
lemma y_notMem (H : MixGeo D₁ D₂ W top η q) : (I.G.dev q).2 ∉ I.G.V.K := fun h0 => by
  have h1 := area_one H.hc
  have h2 := form_K h0 (I.G.dev q).1
  rw [I.Ωf_anti, h1] at h2
  norm_num at h2

/-- `dim S = dim W - 1` at `ℓ = 0`, where `W = S ⊕ ℝ y` -/
theorem finrank_relStab (H : MixGeo D₁ D₂ W top η q) (ht : top) :
    Module.finrank ℝ (I.relStab η) = dw := by
  have h1 : Module.finrank ℝ (LinearMap.range (Mw D₁ q).mulVecLin) = dw + 1 := by
    rw [LinearMap.finrank_range_of_inj (f := (Mw D₁ q).mulVecLin) (Mw_injective _ H.fr.1)]
    simp
  have h2 := Submodule.finrank_mono (H.top0 ht)
  have h3 := Submodule.finrank_add_le_finrank_add_finrank (I.relStab η)
    (Submodule.span ℝ {(I.G.dev q).2})
  have h4 : Module.finrank ℝ (Submodule.span ℝ {(I.G.dev q).2}) ≤ 1 := by
    simpa using finrank_span_le_card (R := ℝ) ({(I.G.dev q).2} : Set (Fin I.G.V.dV → ℝ))
  have h5 : I.relStab η < LinearMap.range (Mw D₁ q).mulVecLin := by
    refine lt_of_le_of_ne H.stab fun h => H.y_notMem (I.relStab_le_K η ?_)
    rw [h]
    refine ⟨Pi.single 0 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Mw_mulVec]
    have : (fun k : Fin dw => (Pi.single (0 : Fin (dw + 1)) (1 : ℝ) : Fin (dw + 1) → ℝ) k.succ) =
        0 := by
      funext k; simp
    rw [this]; simp
  have h6 := Submodule.finrank_lt_finrank_of_lt h5
  omega

/-- `dim (S + ℝ z₀) = dim S + 1` -/
theorem finrank_sz (H : MixGeo D₁ D₂ W top η q) (ht : top) (c) (hz : zU D₂ c ≠ 0) :
    Module.finrank ℝ (I.relStab η ⊔ Submodule.span ℝ {zU D₂ c} :
      Submodule ℝ (Fin I.G.V.dV → ℝ)) = dw + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (I.relStab η) (Submodule.span ℝ {zU D₂ c})
  have h2 : I.relStab η ⊓ Submodule.span ℝ {zU D₂ c} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro v ⟨hv, hv'⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hv'
    have h3 := H.zU_perp c hv
    rw [dotProduct_smul, smul_eq_mul] at h3
    rcases mul_eq_zero.1 h3 with h | h
    · rw [h, zero_smul]
    · exact absurd (dotProduct_self_eq_zero.1 h) hz
  rw [h2, finrank_bot, finrank_span_singleton hz, H.finrank_relStab ht] at h1
  omega

end MixGeo

/-- **the plane `S + ℝ z₀` of a good source is that of its ergodic label** (tex 4432–4433) -/
theorem szP_src {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j) :
    szP Dl Dq (lab ω) = I.relStab (lab (I.G.pr (secAtJ I.G j ω))) ⊔
      Submodule.span ℝ {zAt lab Dl Dq (secAtJ I.G j ω)} := by
  have H : MixGeo _ _ _ _ _ _ := h.2.2.2.1
  rw [szP, ← h.2.2.2.2.2.stab, range_zz H.eucl_zU h.2.2.2.2.2.zz]
  rfl

/-- it lies in `K` -/
theorem szP_le_K {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j) :
    szP Dl Dq (lab ω) ≤ I.G.V.K := by
  have H : MixGeo _ _ _ _ _ _ := h.2.2.2.1
  rw [szP_src h]
  exact sup_le (I.relStab_le_K _) ((Submodule.span_singleton_le_iff_mem _ _).2 (H.zU_mem _))

/-- the columns of the test frame `SL` at the plaque label of a good source lie in the plane -/
theorem SL_mem {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j) (ht : top)
    (hp : p = dw + 1) (c : Fin (dw + 1) → ℝ) :
    ∃ u ∈ szP Dl Dq (lab ω),
      SL D Wf Dl Dq hd (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c =
        rowCast I.G hd u := by
  obtain ⟨h1, h2⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  set a := (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with ha
  have e : a = (j, D.codeOf (secAtJ I.G j ω)) := early_eq (D := D) (Wf := Wf) h.1
  have hl : D.lbl a.2 = lab (I.G.pr (secAtJ I.G j ω)) := by rw [e]; exact D.lbl_codeOf h.1.2
  have hq : (Dl (D.lbl a.2)).qc (lbase D Wf a) =
      (Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω) := by
    rw [hl, e]; exact qc_codeOf h.2.2.2.1 hp j
  have hz : zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2 = zAt lab Dl Dq (secAtJ I.G j ω) := by
    show zU (Dq (D.lbl a.2)) ((Dl (D.lbl a.2)).qc (lbase D Wf a)) = _
    rw [hq, hl]; rfl
  refine ⟨∑ k : Fin dw, c k.castSucc • sCol (Dl (D.lbl a.2)) (lbase D Wf a) k +
    c (Fin.last dw) • zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2, ?_, ?_⟩
  · rw [szP_src h]
    refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ ?_)) (Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_))
    · obtain ⟨-, -, h3⟩ := MixGeo.sCol_mem h1 ht k
      rwa [← hl]
    · rw [hz]; exact Submodule.mem_span_singleton_self _
  · ext i
    simp only [Matrix.mulVec, dotProduct, SL, Matrix.of_apply, Fin.sum_univ_castSucc,
      Fin.snoc_castSucc, Fin.snoc_last, zL, rowCast, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · exact mul_comm _ _

/-- **One orthonormal frame of `S + ℝ z₀` for all good sources of one ergodic label** (tex
4432–4433): its range is a plane of `K`, and contains the test frames of all visits -/
theorem exists_Qz {m₀ j₀ : ℕ} {ω₀ : unitAreaLocus A} (h₀ : ω₀ ∈ SrcGood Dl Dq top Wst lab j₀)
    (ht : top) (hp : p = dw + 1) (hm : m₀ = dw + 1) :
    ∃ Q : Matrix (Fin K.d) (Fin m₀) ℝ, Q.transpose * Q = 1 ∧
      (∀ w, ∃ u ∈ I.G.V.K, Q *ᵥ w = rowCast I.G hd u) ∧
      ∀ (j : ℕ) (ω : unitAreaLocus A), ω ∈ SrcGood Dl Dq top Wst lab j → lab ω = lab ω₀ →
        ∀ c, ∃ w, SL D Wf Dl Dq hd (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c =
          Q *ᵥ w := by
  have H : MixGeo _ _ _ _ _ _ := h₀.2.2.2.1
  set U : Submodule ℝ (En K.d) := (szP Dl Dq (lab ω₀)).map (toEn I.G hd).toLinearMap with hU
  have hz : zU (Dq (lab (I.G.pr (secAtJ I.G j₀ ω₀)))) ((Dl _).qc (secAtJ I.G j₀ ω₀)) ≠ 0 :=
    fun h => by
      have := H.eucl_zU
      rw [h] at this
      simp [eucl] at this
  have hf : Module.finrank ℝ U = m₀ := by
    rw [hU, LinearEquiv.finrank_map_eq, szP_src h₀, hm]
    exact H.finrank_sz ht _ hz
  obtain ⟨Q, hQ, hQU⟩ := exists_onb U
  subst hf
  refine ⟨Q, hQ, fun w => ?_, fun j ω h hl c => ?_⟩
  · obtain ⟨u, hu, hu'⟩ := (hQU (WithLp.toLp 2 (Q *ᵥ w))).2 ⟨w, rfl⟩
    exact ⟨u, szP_le_K h₀ hu, (congrArg (WithLp.ofLp) hu').symm⟩
  · obtain ⟨u, hu, hu'⟩ := SL_mem (D := D) (Wf := Wf) hd h ht hp c
    obtain ⟨w, hw⟩ := (hQU (WithLp.toLp 2 (rowCast I.G hd u))).1 ⟨u, hl ▸ hu, rfl⟩
    exact ⟨w, hu'.trans (congrArg (WithLp.ofLp) hw)⟩

/-- the plaque dimension is below the dimension of the period space -/
theorem AtlasData_dim (D : AtlasData I.G lab Wst p) : p ≤ I.G.V.dV := by
  have h : LinearIndependent ℝ (D.F.fr 0 D.b₀) := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have h1 := congrArg (fun v => D.F.fr 0 D.b₀ i ⬝ᵥ v) hc
    simp only [dotProduct_sum, dotProduct_smul, D.F.orth, smul_eq_mul, dotProduct_zero, mul_ite,
      mul_one, mul_zero] at h1
    simpa [hi] using h1
  have := h.fintype_card_le_finrank
  simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
  omega

end Sat14Mix
end RationalBilliards
