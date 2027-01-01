/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.VectorSlopes
import RationalBilliards.Sec10_Mixed.GrowthAtVisits
import RationalBilliards.Sec10_Mixed.GeneratorAndCoefficient
import RationalBilliards.Sec10_Mixed.RowPackingPlaneData
import RationalBilliards.Sec10_Mixed.SuccessorStageFacts
import RationalBilliards.Sec10_Mixed.SplittingCompactness
import RationalBilliards.Sec10_Mixed.FlagAtEarlierPoint

/-!
# The absolute complement `𝒩_a` and the flat splitting at the retained visits

Paper, tex 4137-4168, 4412-4430.

"Choose the absolute complement `𝒩_a` in a flat splitting from a patch of `D̄` alone … Compactness
gives a finite family."  Here `𝒩_a` is the orthogonal complement of `D̃ + Q'`, a measurable function
of the projector of `D̃` and of the frame of `Q'` (`naE`), so it depends on the enlarged section
only, as in the paper.  With it, at a source whose earlier point satisfies the compact restriction
`Sat16Mix.LowAt`:

* `splitBd_src`: `V = D̃ ⊕ Q' ⊕ 𝒩_a` with the bound `splC`; `inj_naE`: the frame is independent;
* `far_src`: `v̂ + z₀` is at distance at least `(1 + lowK)⁻¹` from the plane of the plaque;
* `pinBd_src`: the bounds of `p̂` (`Sat14Mix.PinBd`), with the constant `pinC`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat16Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  StageIncV3 Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas
  Sat8Rel Centered MixedCoset StageTestsV4 StageGoodBlocks StageDiscV7 StageGraphObjs Sat9Mix
  DiscreteAssembly StageMixedV6 StageMixRelV9 MixedForecast StageMixedV7 StageMixedV8 Sat14Mix
  Sat15Mix StageChartsV2

/-! ## 1. A measurable frame of the orthogonal complement of two planes -/

section Frame
variable {d nq : ℕ}

/-- the vectors killed by the matrix `P` and orthogonal to the columns of `Z` -/
def naSp (x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin nq) ℝ) : Submodule ℝ (Fin d → ℝ) :=
  LinearMap.ker x.1.mulVecLin ⊓ LinearMap.ker x.2.transpose.mulVecLin

lemma mem_naSp {x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin nq) ℝ} {v : Fin d → ℝ} :
    v ∈ naSp x ↔ x.1 *ᵥ v = 0 ∧ x.2.transpose *ᵥ v = 0 := Iff.rfl

lemma measurableSet_naSp : MeasurableSet {p : (Matrix (Fin d) (Fin d) ℝ ×
    Matrix (Fin d) (Fin nq) ℝ) × (Fin d → ℝ) | p.2 ∈ naSp p.1} := by
  have h1 : Continuous fun p : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin nq) ℝ) ×
      (Fin d → ℝ) => p.1.1 *ᵥ p.2 := by fun_prop
  have h2 : Continuous fun p : (Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin nq) ℝ) ×
      (Fin d → ℝ) => p.1.2.transpose *ᵥ p.2 := by fun_prop
  exact ((isClosed_singleton.preimage h1).inter
    (isClosed_singleton (x := (0 : Fin nq → ℝ)) |>.preimage h2)).measurableSet

/-- **a frame of the orthogonal complement of the range of `P` and the columns of `Z`**, measurable
in both (choice of `Sat6Frame`'s frame) -/
noncomputable def naM (na : ℕ) (x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin nq) ℝ) :
    Matrix (Fin d) (Fin na) ℝ :=
  Matrix.of fun i k => (Sat6.exists_measurable_frame
    (F := naSp (d := d) (nq := nq)) measurableSet_naSp na).choose x k i

lemma measurable_naM (na : ℕ) : Measurable (naM (d := d) (nq := nq) na) :=
  Measurable.of_eval_matrix _ fun i k => (measurable_pi_apply i).comp ((measurable_pi_apply k).comp
    (Sat6.exists_measurable_frame (F := naSp (d := d) (nq := nq)) measurableSet_naSp
      na).choose_spec.1)

lemma span_naM {na : ℕ} {x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin nq) ℝ}
    (h : Module.finrank ℝ (naSp x) = na) : LinearMap.range (naM na x).mulVecLin = naSp x := by
  rw [Matrix.range_mulVecLin]
  exact (Sat6.exists_measurable_frame (F := naSp (d := d) (nq := nq)) measurableSet_naSp
    na).choose_spec.2.1 x h

lemma inj_naM {na : ℕ} {x : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin nq) ℝ}
    (h : Module.finrank ℝ (naSp x) = na) : Function.Injective (naM na x).mulVec := by
  have h5 := LinearMap.finrank_range_add_finrank_ker (naM na x).mulVecLin
  rw [span_naM h, h, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h5
  have h6 : Module.finrank ℝ (LinearMap.ker (naM na x).mulVecLin) = 0 := by omega
  exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 h6)

variable {k : ℕ} {F : Matrix (Fin d) (Fin k) ℝ} {Z : Matrix (Fin d) (Fin nq) ℝ}

/-- the complement is the orthogonal complement of `colS F + colS Z` -/
lemma mem_naSp_projM (hF : IsUnit (F.transpose * F).det) {v : Fin d → ℝ} :
    v ∈ naSp (projM F, Z) ↔ (WithLp.toLp 2 v : En d) ∈ (colS (Matrix.fromCols F Z))ᗮ := by
  rw [colS_fromCols, ← Submodule.inf_orthogonal, Submodule.mem_inf, mem_naSp]
  refine and_congr ?_ ?_
  · rw [← Submodule.starProjection_apply_eq_zero_iff, starProjection_colS hF]
    exact ⟨fun h => congrArg (WithLp.toLp 2) h, fun h => congrArg WithLp.ofLp h⟩
  · rw [Submodule.mem_orthogonal]
    constructor
    · intro h u hu
      obtain ⟨c, rfl⟩ := mem_colS.1 hu
      have h' : Z.transpose *ᵥ v = 0 := h
      rw [inner_toLp_eq_dot, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        h', zero_dotProduct]
    · intro h
      show Z.transpose *ᵥ v = 0
      funext i
      have h1 := h _ (mem_colS.2 ⟨Pi.single i 1, rfl⟩)
      rw [inner_toLp_eq_dot, Matrix.mulVec_single_one] at h1
      rw [Pi.zero_apply, ← h1]
      simp [Matrix.mulVec, dotProduct]

lemma finrank_naSp (hF : IsUnit (F.transpose * F).det)
    (hFZ : IsUnit ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z).det) {na : ℕ}
    (hdim : k + nq + na = d) : Module.finrank ℝ (naSp (projM F, Z)) = na := by
  have h1 : (naSp (projM F, Z)).map (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap =
      (colS (Matrix.fromCols F Z))ᗮ := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩; exact (mem_naSp_projM hF).1 hw
    · intro hv; exact ⟨WithLp.ofLp v, (mem_naSp_projM hF).2 hv, rfl⟩
  have h2 := (colS (Matrix.fromCols F Z)).finrank_add_finrank_orthogonal
  rw [← h1, LinearEquiv.finrank_map_eq, finrank_colS (inj_of_gram_unit hFZ), Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, finrank_euclideanSpace_fin] at h2
  omega

/-- **the flat splitting with one bound from the bound of the sum `D̃ + Q'`** (tex 4153-4168) -/
theorem splitBd_naM (hF : IsUnit (F.transpose * F).det)
    (hFZ : IsUnit ((Matrix.fromCols F Z).transpose * Matrix.fromCols F Z).det) {na : ℕ}
    (hdim : k + nq + na = d) {κ₁ : ℝ} (hκ : 0 ≤ κ₁)
    (h : ∀ x ∈ colS F, ∀ q ∈ colS Z, ‖q‖ ≤ κ₁ * ‖x + q‖) :
    SplitBd F (naM na (projM F, Z)) Z (2 + 2 * κ₁) := by
  intro x hx q hq n hn
  have hn' : n ∈ (colS (Matrix.fromCols F Z))ᗮ := by
    obtain ⟨c, rfl⟩ := mem_colS.1 hn
    refine (mem_naSp_projM hF).1 ?_
    rw [← span_naM (finrank_naSp hF hFZ hdim)]
    exact ⟨c, rfl⟩
  have hxq : x + q ∈ colS (Matrix.fromCols F Z) := by
    rw [colS_fromCols]; exact Submodule.add_mem_sup hx hq
  have h0 : ⟪x + q, n⟫_ℝ = 0 := (Submodule.mem_orthogonal _ _).1 hn' _ hxq
  have h1 := norm_add_sq_real (x + q) n
  rw [h0, mul_zero, add_zero] at h1
  have h2 : ‖x + q‖ ≤ ‖x + q + n‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
      rw [h1]; nlinarith [sq_nonneg ‖n‖])
  have h3 : ‖n‖ ≤ ‖x + q + n‖ :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by
      rw [h1]; nlinarith [sq_nonneg ‖x + q‖])
  have h4 := h x hx q hq
  have h5 : ‖x‖ ≤ ‖x + q‖ + ‖q‖ := by
    have := norm_sub_le (x + q) q
    rwa [add_sub_cancel_right] at this
  have h6 := mul_le_mul_of_nonneg_left h2 hκ
  linarith

end Frame

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k} {k : ℕ} {C : ℝ}

/-- the index of the mixed stage `ℓ` is `ℓ + 1` -/
lemma iM_lenIdx (I : StratumInputs 𝔐 μ) {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    iM I.G.V.N (Sat10Mix.lenIdx I ℓ) = ℓ + 1 := by
  have h1 := Sat10Mix.lenIdx_succ I hℓ
  unfold StratumInputs.rkP at h1
  obtain ⟨n, hn⟩ := I.even_dimB
  unfold iM
  omega

/-! ## 2. The complement `𝒩_a` of a label -/

section Na
variable {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (na : ℕ)

/-- the frame of `Q'` as a function of the ergodic label and the larger coset -/
noncomputable def zqE {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ}
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (c : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) :
    Matrix (Fin K.d) (Fin (dq - 1)) ℝ := (QpM (Dq c.1) c.2).submatrix (finCongr hd) id

/-- **the absolute complement `𝒩_a`** (tex 4158-4167): the orthogonal complement of `D̃ + Q'`, a
function of the ergodic label, the larger coset and the plane `D̃` -/
noncomputable def naE {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ}
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    (x : (Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) × Matrix (Fin K.d) (Fin K.d) ℝ) :
    Matrix (Fin K.d) (Fin na) ℝ := naM na (x.2, zqE hd Dq x.1)

theorem measurable_naE (Pc : CaseParam.PCoord I (Lbl I) dw dq)
    {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
    (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
    (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ) :
    Measurable (naE hd na (DmL Pc.D lq hlq Bq)) := by
  suffices hz : Measurable (zqE hd (DmL Pc.D lq hlq Bq)) from
    (measurable_naM na).comp (measurable_snd.prodMk (hz.comp measurable_fst))
  have hι : Measurable fun c : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => (Pc.D c.1).ιQ :=
    Pc.measurable_ιQ.comp measurable_fst
  have h2 : Measurable fun c : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => (Pc.D c.1).ιQ *ᵥ
      lq c.1 c.2 := CoordData.measurable_mulVec_gen hι hlq
  have h3 : Measurable fun c : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) =>
      (Pc.D c.1).ιQ.transpose *ᵥ ((Pc.D c.1).ιQ *ᵥ lq c.1 c.2) :=
    CoordData.measurable_mulVec_gen (mtr hι) h2
  have h4 := mmul hι (measurable_perpF'.comp h3)
  exact Measurable.of_eval_matrix _ fun i k => h4.eval_matrix (i := finCongr hd i) (j := k)

end Na

/-! ## 3. The three statements at the label of a source -/

/-- **the good sources of the visit `j`** (D; a theorem at almost every source of the stage,
`Sat16Mix.ae_visFlag`): `SrcGood` and `VisFlag` -/
def srcV (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (top : Prop)
    (k j : ℕ) : Set (unitAreaLocus A) :=
  {ω | ω ∈ SrcGood Dl Dq top Wst lab j ∧ VisFlag I FI Fl k lab Dl (secAtJ I.G j ω) ∧
    RowFl I FI Fl k lab Dl j ω}

section Src
variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

lemma rowCast_sub' (u v : Fin I.G.V.dV → ℝ) :
    rowCast I.G hd (u - v) = rowCast I.G hd u - rowCast I.G hd v := (rowCastL I.G hd).map_sub u v

/-- the constant of the flat splitting -/
noncomputable def splC (I : StratumInputs 𝔐 μ) (C : ℝ) : ℝ := 2 + 2 * (1 + lowK I C)

lemma one_le_splC (C : ℝ) : 1 ≤ splC I C := by
  have := one_le_lowK I C
  unfold splC; linarith

/-- the vectors of `D̃` at a point -/
lemma mem_dtAt {q : I.G.Mt} {v : Fin I.G.V.dV → ℝ} (h : v ∈ Sat13Mix.dtAt lab Dl Dq q) :
    ∃ (t : ℝ) (u : Fin (dw + 1) → ℝ) (c : ℝ), v = t • (I.G.dev q).1 +
      Mw (Dl (lab (I.G.pr q))) q *ᵥ u + c • mixU (Dq (lab (I.G.pr q))) q := by
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨x, hx, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨t, u, c, rfl⟩

/-- **the flat splitting `V = D̃ ⊕ Q' ⊕ 𝒩_a` at a retained source, with one bound** (tex
4153-4168) -/
theorem splitBd_src {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) (V : VisFlag I FI Fl k lab Dl (secAtJ I.G j ω))
    (L : LowAt I FI Fl k C (secAtJ I.G j ω)) {na : ℕ} (hna : p + 1 + 1 + (dq - 1) + na = K.d) :
    SplitBd (Ft hd D Wf Dl Dq (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
      (ofP D Wf Dl Dq hd (naE hd na Dq) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
      (ZqF D Wf Dl Dq hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) (splC I C) := by
  have h1 := one_le_lowK I C
  refine splitBd_naM (gram_Ft hd h hp) (gram_FZ hd h hp) hna (by linarith) fun x hx q hq => ?_
  rw [← colS_Ft_early hd h hp] at hx
  rw [colS_ZqF_early hd h hp] at hq
  obtain ⟨_, ⟨v, hv, rfl⟩, rfl⟩ := hx
  obtain ⟨w, hw, rfl⟩ := hq
  obtain ⟨t, u, c, rfl⟩ := mem_dtAt hv
  obtain ⟨w1, w2, w3⟩ := (PtGeo.mem_Q' h.2.2.2.1 w).1 hw
  have h2 := low_split h.2.2.2.1 V L t c u w1 w2 w3
  rw [← norm_toEn hd, ← norm_toEn hd, map_add (toEn I.G hd) _ w] at h2
  exact h2

/-- the frame of `𝒩_a` is independent -/
theorem inj_naE {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) {na : ℕ} (hna : p + 1 + 1 + (dq - 1) + na = K.d) :
    Function.Injective (ofP D Wf Dl Dq hd (naE hd na Dq)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).mulVec :=
  inj_naM (finrank_naSp (gram_Ft hd h hp) (gram_FZ hd h hp) hna)

/-- **`v̂ + z₀` is away from the plane of the plaque** (tex 4412-4416: "All these frames are
uniformly transverse on our restrictions") -/
theorem far_src {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) (V : VisFlag I FI Fl k lab Dl (secAtJ I.G j ω))
    (L : LowAt I FI Fl k C (secAtJ I.G j ω)) (c : Fin (p + 1) → ℝ) :
    (1 + lowK I C)⁻¹ ≤ eucl (mvU I (atl D Wf) D.lbl Dl Dq hd
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 -
        coneMatK I.G (atl D Wf) hd (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c) := by
  have hK := one_le_lowK I C
  obtain ⟨h1, h2, h3⟩ := early_data (D := D) (Wf := Wf) h hp
  obtain ⟨h4, h5⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  set a := (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with ha
  -- the vectors of the cone are in `span(x, W)`
  have h6 : coneV I.G (atl D Wf) a.2 (WithLp.toLp 2 c) ∈
      Submodule.span ℝ {(I.G.dev (secAtJ I.G j ω)).1} ⊔
        LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin := by
    have hcone := h4.range_cone hp h5
    have hw : Mw (Dl (D.lbl a.2)) (lbase D Wf a) = planeAt lab Dl (secAtJ I.G j ω) := by
      show _ = Mw (Dl (lab _)) _
      rw [h1]; exact Mw_congr _ (congrArg Prod.fst h2)
    rw [hw] at hcone
    have hle : LinearMap.range (coneV I.G (atl D Wf) a.2) ≤ Sat13Mix.dtAt lab Dl Dq
        (secAtJ I.G j ω) := by
      rw [← dtL_early (D := D) (Wf := Wf) h hp]; exact le_sup_left
    have hG : PtGeo Dl Dq top Wst lab (secAtJ I.G j ω) := h.2.2.2.1
    -- both planes contain the row and `W`, and have the same dimension
    have hsub : Submodule.span ℝ {(I.G.dev (secAtJ I.G j ω)).1} ⊔
        LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin ≤
          LinearMap.range (coneV I.G (atl D Wf) a.2) :=
      sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 h3) (by rw [hcone]; exact le_sup_right)
    have hmem : (I.G.dev (lbase D Wf a)).1 ∈ Submodule.span ℝ {(I.G.dev (secAtJ I.G j ω)).1} ⊔
        LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin := by
      rw [hcone] at h3
      obtain ⟨x, hx, _, ⟨u, rfl⟩, hxu⟩ := Submodule.mem_sup.1 h3
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
      have hrow : (I.G.dev (lbase D Wf a)).2 = (I.G.dev (secAtJ I.G j ω)).2 :=
        I.G.comp_fiber _ _ (congrArg Prod.fst h2)
      have hcb : I.G.comp (lbase D Wf a) ∈ I.G.completeC := by rw [comp_lbase h5]; exact h5
      have hWy : I.G.V.Ωf (planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) (I.G.dev (secAtJ I.G j ω)).2 = 0 :=
        MixGeo.Mw_y hG u
      have ht : t = 1 := by
        have h6 := congrArg (fun v => I.G.V.Ωf v (I.G.dev (secAtJ I.G j ω)).2) hxu
        have h7 := area_one hcb
        rw [hrow] at h7
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h7,
          Matrix.mulVecLin_apply, hWy, area_one hG.hc, smul_eq_mul] at h6
        linarith
      rw [ht, one_smul] at hxu
      rw [eq_sub_of_add_eq hxu]
      exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (Submodule.mem_sup_right ⟨u, rfl⟩)
    have : LinearMap.range (coneV I.G (atl D Wf) a.2) ≤
        Submodule.span ℝ {(I.G.dev (secAtJ I.G j ω)).1} ⊔
          LinearMap.range (planeAt lab Dl (secAtJ I.G j ω)).mulVecLin := by
      rw [hcone]
      exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hmem) le_sup_right
    exact this ⟨_, rfl⟩
  obtain ⟨x, hx, _, ⟨u, rfl⟩, hxu⟩ := Submodule.mem_sup.1 h6
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have h7 := low_far h.2.2.2.1 V L (-t) 1 (-u)
  rw [abs_one] at h7
  have e : mvU I (atl D Wf) D.lbl Dl Dq hd a - coneMatK I.G (atl D Wf) hd a *ᵥ c =
      rowCast I.G hd (-t • (I.G.dev (secAtJ I.G j ω)).1 +
        Mw (Dl (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω) *ᵥ (-u) +
          (1 : ℝ) • mixU (Dq (lab (I.G.pr (secAtJ I.G j ω)))) (secAtJ I.G j ω)) := by
    rw [coneMatK_mulVec7, ← hxu]
    have e1 : mvU I (atl D Wf) D.lbl Dl Dq hd a =
        rowCast I.G hd (mixAt lab Dl Dq (secAtJ I.G j ω)) :=
      congrArg (rowCast I.G hd) (vecU_early h hp)
    rw [e1]
    rw [← rowCast_sub']
    congr 1
    rw [Matrix.mulVec_neg, one_smul, neg_smul]
    show mixU _ _ - (_ + Mw _ _ *ᵥ u) = _
    abel
  rw [e, eucl_rowCast7, inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

end Src

/-! ## 4. The bounds of `p̂` -/

section Pin
variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {top : Prop} {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- the constant of the bounds of `p̂` -/
noncomputable def pinC (I : StratumInputs 𝔐 μ) (C : ℝ) : ℝ :=
  max (1 + pairB I * C * C) (lowK I C)

lemma pinC_nonneg (C : ℝ) : 0 ≤ pinC I C :=
  (zero_le_one.trans (one_le_lowK I C)).trans (le_max_right _ _)

variable (Pc : CaseParam.PCoord I (Lbl I) dw dq)
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)

/-- `ev` at the label and the larger coset of a point is `v̂` there -/
lemma ev_pt {q : I.G.Mt} (hc : I.G.comp q ∈ I.G.completeC) :
    ev Pc lq (lab (I.G.pr q), (Pc.D (lab (I.G.pr q))).qc q) =
      Sat13Com.hatV lab Pc.D (DmL Pc.D lq hlq Bq) q := by
  have hcp : I.G.comp (I.G.Φ (I.G.comp q) 0) = I.G.comp q := I.G.comp_Φ _ hc _
  show unitS _ • (Pc.D (lab (I.G.pr q))).e (I.G.Φ (I.G.comp q) 0) = _
  rw [(Pc.D (lab (I.G.pr q))).const_e _ _ hcp]
  rfl

/-- **`α = |v̂|` at the label of a source** -/
theorem αS_src {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1) (i : ℕ) :
    ofC D Wf Pc.D (αS Pc lq i) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 =
      eucl (Sat13Com.hatV lab Pc.D (DmL Pc.D lq hlq Bq) (secAtJ I.G j ω)) := by
  obtain ⟨h1, h2, -⟩ := early_data (D := D) (Wf := Wf) h hp
  have hsec : secC D Wf Pc.D (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 =
      (lab (I.G.pr (secAtJ I.G j ω)), (Pc.D (lab (I.G.pr (secAtJ I.G j ω)))).qc
        (secAtJ I.G j ω)) := by
    unfold secC; rw [h1, h2]
  rw [ofC, hsec]
  exact congrArg eucl (ev_pt Pc hlq Bq h.1.2)

/-- **the bounds of `p̂` at a retained source** (tex 4137–4140) -/
theorem pinBd_src {j : ℕ} {ω : unitAreaLocus A}
    (h : ω ∈ SrcGood Pc.D (DmL Pc.D lq hlq Bq) top Wst lab j) (hp : p = dw + 1)
    (V : VisFlag I FI Fl k lab Pc.D (secAtJ I.G j ω)) (L : LowAt I FI Fl k C (secAtJ I.G j ω)) :
    PinBd lab Pc.D (secAtJ I.G j ω) ((rowCastL I.G hd).symm (ofC D Wf Pc.D (phS Pc lq hd)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)) (pinC I C) := by
  obtain ⟨h1, h2, -⟩ := early_data (D := D) (Wf := Wf) h hp
  set q := secAtJ I.G j ω with hq
  set η := lab (I.G.pr q) with hη
  have H : PtGeo Pc.D (DmL Pc.D lq hlq Bq) top Wst lab q := h.2.2.2.1
  have hsec : secC D Wf Pc.D (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = (η, (Pc.D η).qc q) := by
    unfold secC; rw [h1, h2]
  set v := Sat13Com.hatV lab Pc.D (DmL Pc.D lq hlq Bq) q with hv
  have hev : ev Pc lq (η, (Pc.D η).qc q) = v := ev_pt Pc hlq Bq h.1.2
  have hcp : I.G.comp (I.G.Φ (I.G.comp q) 0) = I.G.comp q := I.G.comp_Φ _ h.1.2 _
  have hy : (I.G.dev (I.G.Φ (I.G.comp q) 0)).2 = (I.G.dev q).2 := I.G.comp_fiber _ _ hcp
  have he0 : eucl ((Pc.D η).e q) ≠ 0 := Sat11Mix.eucl_ne_zero (e_ne H)
  have hu0 := unitS_pos (relQ (DmL Pc.D lq hlq Bq η) ((Pc.D η).qc q))
  have hve : v = unitS (relQ (DmL Pc.D lq hlq Bq η) ((Pc.D η).qc q)) • (Pc.D η).e q := rfl
  have hvn : eucl v = unitS (relQ (DmL Pc.D lq hlq Bq η) ((Pc.D η).qc q)) *
      eucl ((Pc.D η).e q) := by rw [hve, Sat11Mix.eucl_smul, abs_of_pos hu0]
  set eh := (eucl ((Pc.D η).e q))⁻¹ • (Pc.D η).e q with heh
  have hun : (eucl v)⁻¹ • v = eh := by
    rw [hvn, hve, smul_smul, heh, mul_inv, mul_comm _ (unitS _), ← mul_assoc,
      mul_inv_cancel₀ hu0.ne', one_mul]
  -- `Ω(e, ·)` at the coset row is that at the row
  have hperp : ∀ c, I.G.V.Ωf ((Pc.D η).e q) ((Pc.D η).Z q *ᵥ c) = 0 := by
    intro c
    rw [CoordData.Z_mulVec]
    have hW : ∀ u, I.G.V.Ωf ((Pc.D η).e q) (Mw (Pc.D η) q *ᵥ u) = 0 := fun u =>
      H.iso _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)) _
        (Submodule.mem_sup_left ⟨u, rfl⟩)
    have h1 := hW (Fin.cons (c (Sum.inl (Sum.inl ()))) fun k => c (Sum.inl (Sum.inr k)))
    rw [Mw_mulVec] at h1
    simp only [Fin.cons_zero, Fin.cons_succ] at h1
    rw [map_add, map_add, h1, map_smul, I.G.V.Ωf_self, I.Ωf_anti _ (_ *ᵥ _),
      MixGeo.form_K (H.qK _)]
    simp
  have hcos : I.G.V.Ωf ((Pc.D η).e q) ((Pc.D η).qc q).2 =
      I.G.V.Ωf ((Pc.D η).e q) (I.G.dev q).1 := by
    show I.G.V.Ωf _ ((Pc.D η).Mm q *ᵥ (I.G.dev q).1) = _
    rw [CoordData.Mm, Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, ← Matrix.mulVec_mulVec,
      hperp, sub_zero]
  set r := I.G.V.Ωf eh (I.G.dev q).1 with hr
  have hph : (rowCastL I.G hd).symm (ofC D Wf Pc.D (phS Pc lq hd)
      (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) = eh + r • (I.G.dev q).2 := by
    rw [ofC, hsec]
    show (rowCastL I.G hd).symm (rowCastL I.G hd ((eucl (ev Pc lq (η, (Pc.D η).qc q)))⁻¹ •
      (ev Pc lq (η, (Pc.D η).qc q) + I.G.V.Ωf (ev Pc lq (η, (Pc.D η).qc q)) ((Pc.D η).qc q).2 •
        (I.G.dev (I.G.Φ (I.G.comp q) 0)).2))) = _
    rw [LinearEquiv.symm_apply_apply, hev, hy, smul_add, hun, smul_smul]
    congr 2
    rw [hr, ← hun, map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
    rw [hve, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hcos]
  have hen : eucl eh = 1 := by
    rw [heh, Sat11Mix.eucl_smul, abs_of_nonneg (inv_nonneg.2 (eucl_nonneg _)), inv_mul_cancel₀ he0]
  have hB := pairB_nonneg I
  have hC := L.nonneg
  constructor
  · rw [hph]
    refine le_trans ((eucl_add_le _ _).trans ?_) (le_max_left _ _)
    rw [hen, Sat11Mix.eucl_smul]
    have hr1 : |r| ≤ pairB I * C := by
      refine (pairB_le I _ _).trans ?_
      rw [hen, mul_one]
      exact mul_le_mul_of_nonneg_left L.rowx hB
    have := mul_le_mul hr1 L.rowy (eucl_nonneg _) (by positivity)
    linarith
  · intro z hz u
    have hMy : Mw (Pc.D η) q *ᵥ (Pi.single 0 r) = r • (I.G.dev q).2 := by
      rw [Mw_mulVec]
      have h0 : (fun k : Fin dw => (Pi.single 0 r : Fin (dw + 1) → ℝ) k.succ) = 0 := by
        funext k; simp
      rw [h0]; simp
    have h3 := low_pin H V L hz (Pi.single 0 r + u)
    refine h3.trans ?_
    have e : eh + (z + Mw (Pc.D η) q *ᵥ (Pi.single 0 r + u)) =
        eh + r • (I.G.dev q).2 + (z + planeAt lab Pc.D q *ᵥ u) := by
      rw [Matrix.mulVec_add, hMy]
      show _ = _ + (z + Mw (Pc.D η) q *ᵥ u)
      abel
    rw [hph, ← e]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (eucl_nonneg _)

end Pin

end Sat16Mix
end RationalBilliards
