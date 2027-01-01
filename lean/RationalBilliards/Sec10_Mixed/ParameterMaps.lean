/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PairsOnSheet

/-!
# The parameter maps of the rows of a mixed patch

For a label of a mixed patch and a cube coordinate: the plane `Q = ℝ z₀ ⊕ Q'` of a plaque label
with an orthonormal basis (`QL`, `qB`), and `mixPr`: the parameter `(b, z)` of a row,
`b = -log Ω(x, y')` and `z` the orthogonal projection to `Q` of the displacement `e^{-b} X' - X`
between the two terminal points (tex 4339–4341, "the alternatives are vectors `a z₀ + z'`",
4333–4344); it is a Borel function (`mixRowPar`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat17Mix

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  StageIncV3
  Sat10Inc StratumCharts MixedCase Sat12Mix CaseQFree CoordData Sat11Mix GeomAtlas Sat8Rel Centered
  MixedCoset StageTestsV4 StageGoodBlocks StageDiscV7 StageGraphObjs Sat9Mix DiscreteAssembly
  StageMixedV6 StageMixRelV9 MixedForecast StageMixedV7 StageMixedV8 Sat14Mix Sat15Mix Sat16Mix
  StratumDisc2 Sat15Rel

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-! ## 1. The plane `Q` of a plaque label and its coordinates -/

section Pln

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- the square matrix whose range is `Q = ℝ z₀ ⊕ Q'` -/
noncomputable def qS (a : ℕ × (atl D Wf).𝒜) : Matrix (Fin K.d) (Fin K.d) ℝ :=
  sumM (Matrix.of fun i (_ : Fin 1) => zL D Wf Dl Dq hd a i) (ZqF D Wf Dl Dq hd a)

/-- **the plane `Q = ℝ z₀ ⊕ Q'` of a plaque label** (D; tex 4155, 4196) -/
noncomputable def QL (a : ℕ × (atl D Wf).𝒜) : Submodule ℝ (En K.d) :=
  LinearMap.range (mCLM (qS D Wf Dl Dq hd a)).toLinearMap

lemma colSp_eq_colS {d k : ℕ} (F : Matrix (Fin d) (Fin k) ℝ) : colSp F = colS F := by
  ext v
  rw [mem_colSp, mem_colS]
  constructor
  · rintro ⟨u, hu⟩; exact ⟨u, by first | exact (congrArg (WithLp.toLp 2) hu).symm | exact congrArg (WithLp.toLp 2) hu⟩
  · rintro ⟨u, hu⟩; exact ⟨u, by first | exact (congrArg WithLp.ofLp hu).symm | exact congrArg WithLp.ofLp hu⟩

lemma QL_eq (a : ℕ × (atl D Wf).𝒜) : QL D Wf Dl Dq hd a =
    Submodule.span ℝ {(WithLp.toLp 2 (zL D Wf Dl Dq hd a) : En K.d)} ⊔ colS (ZqF D Wf Dl Dq hd a) := by
  rw [QL, qS, range_sumM, colSp_eq_colS, colSp_eq_colS]
  congr 1
  rw [colS]
  congr 1
  ext v
  simp only [mem_range, mem_singleton_iff]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

/-- the vectors of `Q` come from the frame `ι_Q` of the ergodic label -/
lemma mem_QL {a : ℕ × (atl D Wf).𝒜} {v : En K.d} (h : v ∈ QL D Wf Dl Dq hd a) :
    ∃ c : Fin dq → ℝ, v = toEn I.G hd ((Dl (D.lbl a.2)).ιQ *ᵥ c) := by
  rw [QL_eq] at h
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
  obtain ⟨c, rfl⟩ := mem_colS.1 hw
  refine ⟨t • (unitS (relQ (Dq (D.lbl a.2)) (secC D Wf Dl a).2) •
    (Dq (D.lbl a.2)).lq (secC D Wf Dl a).2) + perpF' (qCov (Dq (D.lbl a.2)) (secC D Wf Dl a).2) *ᵥ c, ?_⟩
  rw [Matrix.mulVec_add, map_add, Matrix.mulVec_smul, Matrix.mulVec_smul, map_smul]
  congr 1
  rw [Matrix.mulVec_mulVec]
  rfl

lemma finrank_QL_le (a : ℕ × (atl D Wf).𝒜) : Module.finrank ℝ (QL D Wf Dl Dq hd a) ≤ dq := by
  set L : (Fin dq → ℝ) →ₗ[ℝ] En K.d :=
    (toEn I.G hd).toLinearMap ∘ₗ (Dl (D.lbl a.2)).ιQ.mulVecLin with hL
  have h1 : QL D Wf Dl Dq hd a ≤ LinearMap.range L := fun v hv => by
    obtain ⟨c, rfl⟩ := mem_QL D Wf Dl Dq hd hv
    exact ⟨c, rfl⟩
  calc _ ≤ Module.finrank ℝ (LinearMap.range L) := Submodule.finrank_mono h1
    _ ≤ Module.finrank ℝ (Fin dq → ℝ) := LinearMap.finrank_range_le L
    _ = dq := by simp

/-- an orthonormal basis of `Q` -/
noncomputable def qB (a : ℕ × (atl D Wf).𝒜) :
    OrthonormalBasis (Fin (Module.finrank ℝ (QL D Wf Dl Dq hd a))) ℝ (QL D Wf Dl Dq hd a) :=
  stdOrthonormalBasis ℝ _

/-- the inclusion of `Q` in the coordinates of the basis `qB` -/
noncomputable def qInc (a : ℕ × (atl D Wf).𝒜) : (Fin dq → ℝ) →L[ℝ] En K.d :=
  ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin dq => ℝ)
    (Fin.castLE (finrank_QL_le D Wf Dl Dq hd a) i)).smulRight
      ((qB D Wf Dl Dq hd a i : QL D Wf Dl Dq hd a) : En K.d)

lemma qInc_apply (a : ℕ × (atl D Wf).𝒜) (ξ : Fin dq → ℝ) : qInc D Wf Dl Dq hd a ξ =
    ∑ i, ξ (Fin.castLE (finrank_QL_le D Wf Dl Dq hd a) i) •
      ((qB D Wf Dl Dq hd a i : QL D Wf Dl Dq hd a) : En K.d) := by
  simp [qInc]

lemma qInc_mem (a : ℕ × (atl D Wf).𝒜) (ξ : Fin dq → ℝ) :
    qInc D Wf Dl Dq hd a ξ ∈ QL D Wf Dl Dq hd a := by
  rw [qInc_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (qB D Wf Dl Dq hd a i).2

lemma norm_qInc_le (a : ℕ × (atl D Wf).𝒜) : ‖qInc D Wf Dl Dq hd a‖ ≤ dq := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun ξ => ?_
  rw [qInc_apply]
  calc _ ≤ ∑ i, ‖ξ (Fin.castLE (finrank_QL_le D Wf Dl Dq hd a) i) •
        ((qB D Wf Dl Dq hd a i : QL D Wf Dl Dq hd a) : En K.d)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℝ (QL D Wf Dl Dq hd a)), ‖ξ‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖((qB D Wf Dl Dq hd a i : QL D Wf Dl Dq hd a) : En K.d)‖ = 1 :=
          (qB D Wf Dl Dq hd a).norm_eq_one i
        rw [norm_smul, h1, mul_one]
        exact norm_le_pi_norm ξ _
    _ = (Module.finrank ℝ (QL D Wf Dl Dq hd a) : ℝ) * ‖ξ‖ := by simp
    _ ≤ _ := by gcongr; exact finrank_QL_le D Wf Dl Dq hd a

variable (Fm : I.RelModelIn)

open Classical in
/-- the coordinates of `Q` in the basis `qB`, on the relative directions of the list model -/
noncomputable def qCrd (a : ℕ × (atl D Wf).𝒜) :
    EuclideanSpace ℝ (Fin Fm.dk) →L[ℝ] (Fin dq → ℝ) :=
  ContinuousLinearMap.pi fun i => if h : i.1 < Module.finrank ℝ (QL D Wf Dl Dq hd a) then
    (innerSL ℝ ((qB D Wf Dl Dq hd a ⟨i.1, h⟩ : QL D Wf Dl Dq hd a) : En K.d)).comp
      (incL Fm hd).toContinuousLinearMap else 0

lemma norm_qCrd_le (a : ℕ × (atl D Wf).𝒜) (z : EuclideanSpace ℝ (Fin Fm.dk)) :
    ‖qCrd D Wf Dl Dq hd Fm a z‖ ≤ ‖z‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  rw [qCrd, ContinuousLinearMap.pi_apply]
  split_ifs with h
  · show ‖⟪((qB D Wf Dl Dq hd a ⟨i.1, h⟩ : QL D Wf Dl Dq hd a) : En K.d), incL Fm hd z⟫_ℝ‖ ≤ ‖z‖
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 : ‖((qB D Wf Dl Dq hd a ⟨i.1, h⟩ : QL D Wf Dl Dq hd a) : En K.d)‖ = 1 :=
      (qB D Wf Dl Dq hd a).norm_eq_one _
    rw [(incL Fm hd).norm_map, h1, one_mul]
  · rw [zero_apply, norm_zero]; exact norm_nonneg _

/-- **the coordinates and the inclusion are inverse on `Q`** -/
theorem qInc_qCrd {a : ℕ × (atl D Wf).𝒜} {z : En K.d} (h : z ∈ QL D Wf Dl Dq hd a)
    (hK : z ∈ StageGraphObjs.Kc I.G hd) :
    qInc D Wf Dl Dq hd a (qCrd D Wf Dl Dq hd Fm a (prL Fm hd z)) = z := by
  have h4 := (qB D Wf Dl Dq hd a).sum_repr ⟨z, h⟩
  have h5 := congrArg (fun u : QL D Wf Dl Dq hd a => (u : En K.d)) h4
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h5
  rw [qInc_apply]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h5
  congr 1
  rw [qCrd, ContinuousLinearMap.pi_apply]
  have hi : (Fin.castLE (finrank_QL_le D Wf Dl Dq hd a) i).1 <
      Module.finrank ℝ (QL D Wf Dl Dq hd a) := i.2
  rw [dite_eq_left hi]
  show ⟪((qB D Wf Dl Dq hd a i : QL D Wf Dl Dq hd a) : En K.d), incL Fm hd (prL Fm hd z)⟫_ℝ = _
  rw [incL_prL Fm hd hK, OrthonormalBasis.repr_apply_apply]
  rfl

end Pln

/-! ## 2. The parameter of a row -/

section Par

variable {D : AtlasData I.G lab Wst p}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {GD : GeomData I} {hlab : Measurable lab}
  {Pc : CaseParam.PCoord I (Lbl I) dw dq}
  {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  {hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2}
  {Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
  {UseFr : Prop} {ρb cz ct : ℝ} {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)] {Gd : Set (unitAreaLocus A)}
  {Rs : ℕ → Set (unitAreaLocus A)} {j₀ : ℕ}
  (Q : MixPatchIn D Wf GD hlab Pc hlq Bq hd UseFr ρb cz ct ν S Gd Rs j₀) (Fm : I.RelModelIn)

variable (Pc) in
lemma measurable_qS : Measurable (qS D Wf Pc.D (DmL Pc.D lq hlq Bq) hd) :=
  measurable_sumM (Measurable.of_eval_matrix _ fun i' _ => (measurable_pi_apply i').comp
    (measurable_zL D Wf Pc hlq Bq hd)) (measurable_ZqF D Wf Pc hlq Bq hd)

/-- the source of a row, read from the patch label and the cube coordinate -/
noncomputable def rowSrc (a : ℕ × ELab I p) (t : Fin (p + 1) → ℝ) : unitAreaLocus A :=
  zrP Q.R a.1 (a, t)

/-- **the time parameter of a row**: `b = -log Ω(x, y')` (D; tex 4343–4349) -/
noncomputable def rowB (a : ℕ × ELab I p) (b : ℕ × (atl D Wf).𝒜) (t : Fin (p + 1) → ℝ) : ℝ :=
  -Real.log (omCLM (omK I.G hd) (cubeRow (Q.X₀p a) (Q.Wrp a) t)
    (toEn I.G hd (labRow I.G (atl D Wf) b)))

/-- **the displacement of the terminal points of a row**: `e^{-b} X' - X` (D; tex 4256–4258,
4829–4830) -/
noncomputable def rowD (i : Fin Q.Kp) (a : ℕ × ELab I p) (b : ℕ × (atl D Wf).𝒜)
    (t : Fin (p + 1) → ℝ) : En K.d :=
  Real.exp (-rowB Q a b t) • toEn I.G hd (rows I.G 0 (prP Q i 0 a.1 (rowSrc Q a t, b))).1 -
    toEn I.G hd (rows I.G 0 (rowSrc Q a t)).1

/-- the orthogonal projection of the displacement to `Q` -/
noncomputable def rowZq (i : Fin Q.Kp) (a : ℕ × ELab I p) (b : ℕ × (atl D Wf).𝒜)
    (t : Fin (p + 1) → ℝ) : En K.d :=
  mCLM (prW (qS D Wf Pc.D (DmL Pc.D lq hlq Bq) hd (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a)))
    (rowD Q i a b t)

lemma rowZq_eq (i : Fin Q.Kp) (a : ℕ × ELab I p) (b : ℕ × (atl D Wf).𝒜) (t : Fin (p + 1) → ℝ) :
    rowZq Q i a b t = (QL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd
      (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) a)).starProjection (rowD Q i a b t) := mCLM_prW _ _

lemma measurable_rowSrc : Measurable fun q : (ℕ × ELab I p) × (Fin (p + 1) → ℝ) =>
    rowSrc Q q.1 q.2 :=
  measurable_diagN (F := fun j (q : (ℕ × ELab I p) × (Fin (p + 1) → ℝ)) => zrP Q.R j q)
    (fun j => measurable_zrP Q.R j) (measurable_fst.comp measurable_fst)

lemma measurable_rowsZ : Measurable fun ω : unitAreaLocus A => toEn I.G hd (rows I.G 0 ω).1 :=
  MixPatchIn.measurable_toEn.comp (I.G.dev_cont.measurable.comp ((measurable_secAtJ I.G 0))).fst

lemma measurable_rowB : Measurable fun q : ((ℕ × ELab I p) × (ℕ × (atl D Wf).𝒜)) ×
    (Fin (p + 1) → ℝ) => rowB Q q.1.1 q.1.2 q.2 := by
  have h1 : Continuous fun q : En K.d × En K.d => omCLM (omK I.G hd) q.1 q.2 := by fun_prop
  have h2 : Measurable fun q : ((ℕ × ELab I p) × (ℕ × (atl D Wf).𝒜)) × (Fin (p + 1) → ℝ) =>
      cubeRow (Q.X₀p q.1.1) (Q.Wrp q.1.1) q.2 := by
    unfold cubeRow
    refine (Q.hX₀p.comp (measurable_fst.comp measurable_fst)).add
      (Finset.measurable_sum _ fun k _ => ?_)
    exact ((measurable_pi_apply k).comp measurable_snd).smul
      ((Q.hWrp k).comp (measurable_fst.comp measurable_fst))
  have h3 : Measurable fun q : ((ℕ × ELab I p) × (ℕ × (atl D Wf).𝒜)) × (Fin (p + 1) → ℝ) =>
      toEn I.G hd (labRow I.G (atl D Wf) q.1.2) :=
    MixPatchIn.measurable_toEn.comp ((measurable_labRow I.G (atl D Wf)).comp
      (measurable_snd.comp measurable_fst))
  exact (Real.measurable_log.comp (h1.measurable.comp (h2.prodMk h3))).neg

attribute [local irreducible] rowSrc rowB prP in
lemma measurable_rowD (i : Fin Q.Kp) : Measurable fun q : ((ℕ × ELab I p) × (ℕ × (atl D Wf).𝒜)) ×
    (Fin (p + 1) → ℝ) => rowD Q i q.1.1 q.1.2 q.2 := by
  have hs : Measurable fun q : ((ℕ × ELab I p) × (ℕ × (atl D Wf).𝒜)) × (Fin (p + 1) → ℝ) =>
      rowSrc Q q.1.1 q.2 :=
    (measurable_rowSrc Q).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  refine (Measurable.smul (Real.measurable_exp.comp (measurable_rowB Q).neg)
    (measurable_rowsZ.comp ?_)).sub (measurable_rowsZ.comp hs)
  exact measurable_diagN (F := fun j (q : ((ℕ × ELab I p) × (ℕ × (atl D Wf).𝒜)) ×
      (Fin (p + 1) → ℝ)) => prP Q i 0 j (rowSrc Q q.1.1 q.2, q.1.2))
    (fun j => (measurable_prP Q i 0 j).comp (hs.prodMk (measurable_snd.comp measurable_fst)))
    (measurable_fst.comp (measurable_fst.comp measurable_fst))

/-- **the parameter of a row in the list model** (D): the time and the displacement in `Q` -/
noncomputable def mixPr (i : Fin Q.Kp) (l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜))
    (t : Fin (p + 1) → ℝ) : ℝ × EuclideanSpace ℝ (Fin Fm.dk) :=
  (rowB Q l.1.2 l.2 t, prL Fm hd (rowZq Q i l.1.2 l.2 t))

attribute [local irreducible] rowD rowB prL prW qS in
lemma measurable_mixPr (i : Fin Q.Kp) : Measurable fun q : ((ℤ × (ℕ × ELab I p)) ×
    (ℕ × (atl D Wf).𝒜)) × (Fin (p + 1) → ℝ) => mixPr Q Fm i q.1 q.2 := by
  have h0 : Measurable fun q : ((ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)) × (Fin (p + 1) → ℝ) =>
      ((q.1.1.2, q.1.2), q.2) :=
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd
  refine ((measurable_rowB Q).comp h0).prodMk ((prL Fm hd).continuous.measurable.comp ?_)
  refine measurable_mCLM (measurable_prW ((measurable_qS Pc (hlq := hlq) (Bq := Bq)).comp
    ((measurable_glE D Wf Pc hlq Bq GD).comp (measurable_fst.comp (measurable_fst.comp h0)))))
    ((measurable_rowD Q i).comp h0)

/-- the transport of a law by `a_j` -/
noncomputable def fwdM (_ : StratumInputs 𝔐 μ) (j : ℕ) (η : Measure (unitAreaLocus A)) : Measure (unitAreaLocus A) :=
  η.map fun y => SL2.aSL (j : ℝ) • y

open Classical in
/-- the ergodic label of the terminal point of a row: the transported label of the source (D; tex
4281–4283); a point mass where that is not a probability measure -/
noncomputable def rowLbl (l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)) :
    ProbabilityMeasure (unitAreaLocus A) :=
  ⟨if fwdM I l.1.2.1 (D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2).2) univ = 1 then
      fwdM I l.1.2.1 (D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2).2)
    else Measure.dirac (rowSrc Q l.1.2 0), by
    split_ifs with h
    · exact ⟨h⟩
    · exact Measure.dirac.isProbabilityMeasure⟩

lemma measurable_rowLbl : Measurable (rowLbl Q) := by
  classical
  have h1 : Measurable fun l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜) =>
      fwdM I l.1.2.1 (D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2).2) := by
    have h2 : Measurable fun l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜) =>
        D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2).2 :=
      D.measurable_lbl.comp (measurable_snd.comp ((measurable_glE D Wf Pc hlq Bq GD).comp
        (measurable_snd.comp measurable_fst)))
    exact measurable_diagN (F := fun j (l : (ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)) =>
      fwdM I j (D.lbl (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2).2))
      (fun j => (Measure.measurable_map _ (continuous_const_smul _).measurable).comp h2)
      (measurable_fst.comp (measurable_snd.comp measurable_fst))
  refine Measurable.subtype_mk (Measurable.ite ((Measure.measurable_coe MeasurableSet.univ).comp h1
    (measurableSet_singleton 1)) h1 (Measure.measurable_dirac.comp ((measurable_rowSrc Q).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_const))))

/-- **the rows of a patch in the list model of Lemma 7.6** (D; tex 2320–2351, 4339–4343): label,
parameter and coordinates of `Q` of a row; `R` (C) the size of the compact set of parameters -/
noncomputable def mixRowPar (i : Fin Q.Kp) (R : ℝ) :
    Sat10Rel.RowPar Fm ((ℤ × (ℕ × ELab I p)) × (ℕ × (atl D Wf).𝒜)) p dq where
  B := Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R
  hB := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  lbl := rowLbl Q
  hlbl := measurable_rowLbl Q
  par := mixPr Q Fm i
  hpar := measurable_mixPr Q Fm i
  crd := fun l => qCrd D Wf Pc.D (DmL Pc.D lq hlq Bq) hd Fm
    (glE D Wf Pc.D (DmL Pc.D lq hlq Bq) l.1.2)
  hcrd := fun _ _ => norm_qCrd_le _ _ _ _ _ _ _ _

end Par

end Sat17Mix
end RationalBilliards
