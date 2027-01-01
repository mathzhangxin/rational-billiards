/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.GridFromCoding
import RationalBilliards.Sec10_Mixed.PlaqueLabelGeometry
import RationalBilliards.Sec10_Mixed.UnitVectorFixed
import RationalBilliards.Sec10_Mixed.RowsOfForecast

/-!
# The setting of a pair of labels of the mixed stage

Paper, tex 4100–4141, 4153–4161, 4279–4289, 4349–4352, 4432–4433.

* `zL`: the unit vector `z₀` of a plaque label, `SL`: a frame of `S(η) + ℝ z₀`; both are
  **constructed** from the data of the ergodic label and measurable (`measurable_zL`,
  `measurable_SL`);
* `SameEnl`: two labels on one enlarged section: same ergodic label, component and plane `D̃`; that
  they have the same second row, `z₀`, `S + ℝ z₀`, `α`, `p̂`, `𝒩_a` is proved;
* `pairFacts`: the setting `PairFacts` of a pair of labels, from the facts `LabGeo` of the source
  label, the definition of `α p̂` (`α p̂ + z₀ ≡ v̂ + z₀` modulo `W`), the frame of `Q'` and the
  section cube;
* `PinL.perp`, `iE_src`: `p̂ ⟂ D̃` and `Ê_ℓ ⟂ D̃`; `exists_graph`: the partner plane is the graph;
* `rowFacts`: the setting `RowFacts` of the row test at `ℓ = 0`.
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

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ} {dw dq : ℕ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-! ## 1. Coordinates -/

section Coord

variable {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

lemma norm_toEn (v : Fin I.G.V.dV → ℝ) : ‖toEn I.G hd v‖ = eucl v := by
  rw [toEn_apply, ← eucl_eq_norm]; exact eucl_rowCast7 I.G hd v

lemma inner_toEn (u v : Fin I.G.V.dV → ℝ) : ⟪toEn I.G hd u, toEn I.G hd v⟫_ℝ = u ⬝ᵥ v := by
  rw [toEn_apply, toEn_apply, EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, star_trivial, dotProduct_comm, rowCast_eq_comp, rowCast_eq_comp]
  exact Equiv.sum_comp (finCongr hd) fun i => u i * v i

end Coord

/-! ## 1b. A measurable frame of the orthogonal complement of a vector -/

section Perp
variable {n : ℕ}

/-- `i` is the first index with a nonzero entry -/
def IsPiv (v : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : Prop := v i ≠ 0 ∧ ∀ j < i, v j = 0

/-- the frame `e_k - (v_k/v_i) e_i`, `k ≠ i`, of `v^⊥` for `v_i ≠ 0` -/
noncomputable def pvFr (i : Fin (n + 1)) (v : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun r k => (if r = i.succAbove k then 1 else 0) -
    (if r = i then v (i.succAbove k) / v i else 0)

open Classical in
/-- **a frame of the orthogonal complement of a vector**, a measurable function of the vector: the
frame `pvFr` at the first nonzero entry (`0` for the zero vector) -/
noncomputable def perpFr (v : Fin (n + 1) → ℝ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  ∑ i, if IsPiv v i then pvFr i v else 0

lemma exists_isPiv {v : Fin (n + 1) → ℝ} (h : v ≠ 0) : ∃ i, IsPiv v i := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have hne : (Finset.univ.filter fun i => v i ≠ 0).Nonempty := ⟨i, by simpa using hi⟩
  refine ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun j hj => ?_⟩
  by_contra hn
  exact absurd (Finset.min'_le _ j (by simpa using hn)) (not_le.2 hj)

lemma isPiv_unique {v : Fin (n + 1) → ℝ} {i j : Fin (n + 1)} (hi : IsPiv v i) (hj : IsPiv v j) :
    i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd (hj.2 i h) hi.1
  · exact h
  · exact absurd (hi.2 j h) hj.1

lemma perpFr_eq {v : Fin (n + 1) → ℝ} {i : Fin (n + 1)} (h : IsPiv v i) : perpFr v = pvFr i v := by
  classical
  rw [perpFr, Finset.sum_eq_single i]
  · simp [h]
  · intro j _ hj
    simp [show ¬ IsPiv v j from fun h' => hj (isPiv_unique h' h)]
  · simp

lemma pvFr_mulVec (i : Fin (n + 1)) (v : Fin (n + 1) → ℝ) (u : Fin n → ℝ) :
    pvFr i v *ᵥ u = i.insertNth (-((∑ k, v (i.succAbove k) * u k) / v i)) u := by
  funext r
  refine Fin.succAboveCases i ?_ (fun k => ?_) r
  · simp only [pvFr, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.insertNth_apply_same,
    ↓reduceIte,
      (Fin.succAbove_ne i _).symm]
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp only [pvFr, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.insertNth_apply_succAbove,
      Fin.succAbove_ne, ↓reduceIte, sub_zero, Fin.succAbove_right_inj]
    simp

/-- the frame is orthogonal to the vector -/
theorem perpFr_perp (v : Fin (n + 1) → ℝ) (u : Fin n → ℝ) : v ⬝ᵥ (perpFr v *ᵥ u) = 0 := by
  by_cases hv : v = 0
  · rw [hv, zero_dotProduct]
  obtain ⟨i, hi⟩ := exists_isPiv hv
  rw [perpFr_eq hi, pvFr_mulVec, dotProduct, Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  field_simp [hi.1]
  ring

/-- **every vector of `v^⊥` is in the range of the frame** -/
theorem exists_perpFr {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) {c : Fin (n + 1) → ℝ} (h : v ⬝ᵥ c = 0) :
    perpFr v *ᵥ (fun k => c ((exists_isPiv hv).choose.succAbove k)) = c := by
  set i := (exists_isPiv hv).choose with hidef
  have hi : IsPiv v i := (exists_isPiv hv).choose_spec
  rw [perpFr_eq hi, pvFr_mulVec]
  funext r
  rw [dotProduct, Fin.sum_univ_succAbove _ i] at h
  refine Fin.succAboveCases i ?_ (fun k => ?_) r
  · rw [Fin.insertNth_apply_same, neg_eq_iff_add_eq_zero, div_add' _ _ _ hi.1, div_eq_zero_iff]
    left; linarith
  · rw [Fin.insertNth_apply_succAbove]

/-- the columns of the frame are independent -/
theorem perpFr_injective {v : Fin (n + 1) → ℝ} (hv : v ≠ 0) :
    Function.Injective (perpFr v).mulVec := by
  obtain ⟨i, hi⟩ := exists_isPiv hv
  intro a b h
  simp only [perpFr_eq hi, pvFr_mulVec] at h
  funext k
  have := congrFun h (i.succAbove k)
  simpa only [Fin.insertNth_apply_succAbove] using this

theorem measurable_perpFr : Measurable (perpFr (n := n)) := by
  classical
  unfold perpFr
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · have : {v : Fin (n + 1) → ℝ | IsPiv v i} = {v | v i = 0}ᶜ ∩ ⋂ j, ⋂
    (_ : j < i), {v | v j = 0} := by
      ext v; simp [IsPiv]
    rw [this]
    exact (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl.inter
      (MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
        measurableSet_eq_fun (measurable_pi_apply j) measurable_const)
  · refine Measurable.of_eval_matrix _ fun r k => ?_
    simp only [pvFr, Matrix.of_apply]
    have h1 : Measurable fun v : Fin (n + 1) → ℝ =>
        if r = i then v (i.succAbove k) / v i else 0 := by
      split_ifs
      · exact (measurable_pi_apply _).div (measurable_pi_apply _)
      · exact measurable_const
    exact measurable_const.sub h1

/-- the frame for a vector with any number `d` of entries -/
noncomputable def perpF' : {d : ℕ} → (Fin d → ℝ) → Matrix (Fin d) (Fin (d - 1)) ℝ
  | 0, _ => 0
  | _ + 1, v => perpFr v

theorem perpF'_perp : ∀ {d : ℕ} (v : Fin d → ℝ) (u : Fin (d - 1) → ℝ), v ⬝ᵥ (perpF' v *ᵥ u) = 0
  | 0, v, _ => by simp [dotProduct]
  | _ + 1, v, u => perpFr_perp v u

theorem exists_perpF' : ∀ {d : ℕ} {v : Fin d → ℝ} (_ : v ≠ 0) {c : Fin d → ℝ} (_ : v ⬝ᵥ c = 0),
    ∃ u, perpF' v *ᵥ u = c
  | 0, v, hv, _, _ => absurd (Subsingleton.elim v 0) hv
  | _ + 1, _, hv, _, h => ⟨_, exists_perpFr hv h⟩

theorem perpF'_injective : ∀ {d : ℕ} {v : Fin d → ℝ} (_ : v ≠ 0),
    Function.Injective (perpF' v).mulVec
  | 0, v, hv => absurd (Subsingleton.elim v 0) hv
  | _ + 1, _, hv => perpFr_injective hv

theorem measurable_perpF' : ∀ {d : ℕ}, Measurable (perpF' (d := d))
  | 0 => measurable_const
  | _ + 1 => measurable_perpFr

end Perp

/-! ## 2. The vectors of a plaque label -/

section Vec

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- **the unit vector `z₀` of a plaque label** (D, tex 4110–4112): the `Q`-part of the mixed line of
its ergodic label on its larger coset, divided by its length -/
noncomputable def zL (a : ℕ × (atl D Wf).𝒜) : Fin K.d → ℝ :=
  rowCast I.G hd (zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2)

/-- the component in `K` along `y` of the `k`-th vector of the frame `A` of `W` -/
noncomputable def sCol (D₁ : I.CoordData dw dq) (q : I.G.Mt) (k : Fin dw) : Fin I.G.V.dV → ℝ :=
  (D₁.A q).col k + I.G.V.Ωf ((D₁.A q).col k) (I.G.dev q).1 • (I.G.dev q).2

/-- **a frame of `S(η) + ℝ z₀`** of a plaque label (D, tex 4432–4433), used for `ℓ = 0`, where `W =
span(y, S)` -/
noncomputable def SL (a : ℕ × (atl D Wf).𝒜) : Matrix (Fin K.d) (Fin (dw + 1)) ℝ :=
  Matrix.of fun i => Fin.snoc (α := fun _ => ℝ)
    (fun k => rowCast I.G hd (sCol (Dl (D.lbl a.2)) (lbase D Wf a) k) i) (zL D Wf Dl Dq hd a i)

/-- the covector of `Q` whose kernel is `Q' = Q ⊖ ℝ z₀`: `c ↦ ⟨ι_Q lq, ι_Q c⟩` -/
noncomputable def qCov {D₁ : I.CoordData dw dq} (D₂ : CDQ.CoordDataQ D₁ dq')
    (c : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : Fin dq → ℝ := D₁.ιQ.transpose *ᵥ Sat11Mix.relQ D₂ c

/-- **the frame of `Q' = Q ⊖ ℝ z₀` of a plaque label** (D, tex 4155), constructed from the line. -/
noncomputable def QpM {D₁ : I.CoordData dw dq} (D₂ : CDQ.CoordDataQ D₁ dq')
    (c : I.G.Cmp × (Fin I.G.V.dV → ℝ)) : Matrix (Fin I.G.V.dV) (Fin (dq - 1)) ℝ :=
  D₁.ιQ * perpF' (qCov D₂ c)

/-- the same in the coordinates of the tests -/
noncomputable def ZqF (a : ℕ × (atl D Wf).𝒜) : Matrix (Fin K.d) (Fin (dq - 1)) ℝ :=
  (QpM (Dq (D.lbl a.2)) (secC D Wf Dl a).2).submatrix (finCongr hd) id

end Vec

section Meas

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Pc : CaseParam.PCoord I (Lbl I) dw dq) {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

lemma measurable_lblP : Measurable fun a : ℕ × (atl D Wf).𝒜 => D.lbl a.2 :=
  D.measurable_lbl.comp measurable_snd

lemma measurable_lbase : Measurable (lbase D Wf) :=
  (atl D Wf).measurable_plaqueEv.comp (measurable_snd.prodMk measurable_const)

lemma measurable_secC : Measurable (secC D Wf Pc.D) :=
  (measurable_lblP D Wf).prodMk
    (Pc.measurable_qcP.comp ((measurable_lblP D Wf).prodMk (measurable_lbase D Wf)))

lemma measurable_zL : Measurable (zL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd) := by
  have h2 : Measurable fun a : ℕ × (atl D Wf).𝒜 => (Pc.D (D.lbl a.2)).ιQ *ᵥ
      lq (D.lbl a.2) (secC D Wf Pc.D a).2 :=
    CoordData.measurable_mulVec_gen (Pc.measurable_ιQ.comp (measurable_lblP D Wf))
      (hlq.comp (measurable_secC D Wf Pc))
  exact (measurable_rowCast I.G hd).comp ((measurable_unitS.comp h2).smul h2)

lemma measurable_ZqF : Measurable (ZqF D Wf Pc.D (DmL Pc.D lq hlq Bq) hd) := by
  have hι : Measurable fun a : ℕ × (atl D Wf).𝒜 => (Pc.D (D.lbl a.2)).ιQ :=
    Pc.measurable_ιQ.comp (measurable_lblP D Wf)
  have h2 : Measurable fun a : ℕ × (atl D Wf).𝒜 => (Pc.D (D.lbl a.2)).ιQ *ᵥ
      lq (D.lbl a.2) (secC D Wf Pc.D a).2 :=
    CoordData.measurable_mulVec_gen hι (hlq.comp (measurable_secC D Wf Pc))
  have h3 : Measurable fun a : ℕ × (atl D Wf).𝒜 => (Pc.D (D.lbl a.2)).ιQ.transpose *ᵥ
      ((Pc.D (D.lbl a.2)).ιQ *ᵥ lq (D.lbl a.2) (secC D Wf Pc.D a).2) :=
    CoordData.measurable_mulVec_gen (mtr hι) h2
  have h4 := mmul hι (measurable_perpF'.comp h3)
  exact Measurable.of_eval_matrix _ fun i k => h4.eval_matrix (i := finCongr hd i) (j := k)

lemma measurable_SL : Measurable (SL D Wf Pc.D (DmL Pc.D lq hlq Bq) hd) := by
  have hq : Measurable fun a : ℕ × (atl D Wf).𝒜 => (D.lbl a.2, lbase D Wf a) :=
    (measurable_lblP D Wf).prodMk (measurable_lbase D Wf)
  have hA := Pc.measurable_A.comp hq
  have hdev := I.G.dev_cont.measurable.comp (measurable_lbase D Wf)
  refine Measurable.of_eval_matrix _ fun i k => ?_
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp only [SL, Matrix.of_apply, Fin.snoc_last]
    exact (measurable_pi_apply i).comp (measurable_zL D Wf Pc hlq Bq hd)
  · simp only [SL, Matrix.of_apply, Fin.snoc_castSucc]
    refine (measurable_pi_apply i).comp ((measurable_rowCast I.G hd).comp ?_)
    have hc : Measurable fun a : ℕ × (atl D Wf).𝒜 =>
        ((Pc.D (D.lbl a.2)).A (lbase D Wf a)).col k :=
      measurable_pi_iff.2 fun i => hA.eval_matrix
    have hO : Continuous fun x : (Fin I.G.V.dV → ℝ) × (Fin I.G.V.dV → ℝ) => I.G.V.Ωf x.1 x.2 := by
      simp only [VModel.Ωf_apply]
      have hP : Continuous I.G.V.absP := LinearMap.continuous_of_finiteDimensional _
      fun_prop
    exact hc.add ((hO.measurable.comp (hc.prodMk (measurable_fst.comp hdev))).smul
      (measurable_snd.comp hdev))

end Meas

/-! ## 3. Two labels on one enlarged section -/

section Same

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- the plane of the graph tests is the plane `D̃` of the label -/
theorem colS_mixFt (a : ℕ × (atl D Wf).𝒜) :
    colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a) =
      (dtL D Wf Dl Dq a).map (toEn I.G hd).toLinearMap := by
  have h := mixPlane_eq I (atl D Wf) hd (vecU I (atl D Wf) D.lbl Dl Dq) a
  have h2 := congrArg (Submodule.map (WithLp.linearEquiv 2 ℝ (Fin K.d → ℝ)).symm.toLinearMap) h
  rw [← Submodule.map_comp, ← Submodule.map_comp] at h2
  refine Eq.trans ?_ (h2.trans rfl)
  have e : (WithLp.linearEquiv 2 ℝ (Fin K.d → ℝ)).symm.toLinearMap ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin K.d → ℝ)).toLinearMap = LinearMap.id := by
    ext v; rfl
  rw [e, Submodule.map_id]
  rfl

/-- **Two plaque labels on one enlarged section** (D, tex 4281–4288): the same ergodic label, the
same component and the same enlarged plane `D̃`. that the second rows, `z₀`, the frames of
`S + ℝ z₀`, `α`, `p̂`, `𝒩_a` are the same is proved (`SameEnl.row`, `SameEnl.secC_eq`). -/
structure SameEnl (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (Dl : Lbl I → I.CoordData dw dq)
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') (a a' : ℕ × (atl D Wf).𝒜) : Prop where
  /-- (D) the same ergodic label -/
  hlbl : D.lbl a.2 = D.lbl a'.2
  /-- (D) the same component -/
  cmp : D.cmpOf a.2 = D.cmpOf a'.2
  /-- (D) the same enlarged plane -/
  plane : dtL D Wf Dl Dq a = dtL D Wf Dl Dq a'

/-- labels of one component have the same second row (tex 2209: the component determines `y`) -/
theorem SameEnl.row {a a' : ℕ × (atl D Wf).𝒜} (H : SameEnl D Wf Dl Dq a a')
    (hc : D.cmpOf a'.2 ∈ I.G.completeC) : labRow I.G (atl D Wf) a = labRow I.G (atl D Wf) a' :=
  I.G.comp_fiber _ _ ((comp_lbase (H.cmp ▸ hc)).trans (H.cmp.trans (comp_lbase hc).symm))

/-- they have the same larger coset -/
theorem SameEnl.secC_eq {a a' : ℕ × (atl D Wf).𝒜} (H : SameEnl D Wf Dl Dq a a')
    (hG : LabGeo D Wf Dl Dq top a') (hp : p = dw + 1) (hc : D.cmpOf a'.2 ∈ I.G.completeC) :
    secC D Wf Dl a = secC D Wf Dl a' := hG.secC_eq hp hc H.hlbl H.cmp H.plane

end Same

/-! ## 4. The setting of a pair -/

section Pair

variable {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- **`D ∩ K = S(η)`** (tex 4102), at a point with the facts: a vector of `K` in `ℝ x + W` is in
`S(η)` -/
theorem MixGeo.mem_stab {D₁ : I.CoordData dw dq} {D₂ : CDQ.CoordDataQ D₁ dq'}
    {W : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {η : Measure (unitAreaLocus A)}
    {q : I.G.Mt} (H : MixGeo D₁ D₂ W top η q) {k : Fin I.G.V.dV → ℝ} (hk : k ∈ I.G.V.K) {t : ℝ}
    {u : Fin (dw + 1) → ℝ} (h : k = t • (I.G.dev q).1 + Mw D₁ q *ᵥ u) : k ∈ I.relStab η := by
  obtain ⟨s, hs, z, hz⟩ := H.qS k hk
  obtain ⟨u', hu'⟩ := H.stab hs
  have ht : t = 0 := by
    have h1 := MixGeo.form_K hk (I.G.dev q).2
    rw [h] at h1
    simpa [H.Mw_y, area_one H.hc] using h1
  have h2 : D₁.Z q *ᵥ cz 0 z 0 = D₁.Z q *ᵥ cz 0 0 (u - u') := by
    rw [Z_cz, Z_cz, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_smul, zero_add, add_zero, zero_add,
      Matrix.mulVec_sub]
    have h3 : Mw D₁ q *ᵥ u' = s := hu'
    rw [ht, zero_smul, zero_add] at h
    rw [h3, ← h, hz, add_sub_cancel_left, zero_add]
  have h3 := congrArg (D₁.Lm q *ᵥ ·) h2
  simp only [D₁.Lm_Z_mulVec H.fr.1] at h3
  have h4 := (cz_injective h3).2.1
  rw [hz, h4, Matrix.mulVec_zero, add_zero]
  exact hs

/-- `dim D̃ = ℓ + s + 3` -/
theorem LabGeo.finrank_colS {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1)
    (hc : D.cmpOf a.2 ∈ I.G.completeC) :
    Module.finrank ℝ (colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a)) =
      dw + 3 := by
  rw [colS_mixFt hd, LinearEquiv.finrank_map_eq, dtL, H.range_cone hp hc]
  exact Sat13Mix.finrank_dtAt (lab := fun _ => D.lbl a.2) (Dq := Dq) H.hc H.fr.1 H.fr.2.1
    (Mw_injective _ H.fr.1)

/-- the frame of `D̃` of a label with the facts is independent -/
theorem LabGeo.inj_mixFt {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1)
    (hc : D.cmpOf a.2 ∈ I.G.completeC) :
    IsUnit ((mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a).transpose *
      mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a).det := by
  refine gram_unit ?_
  set F := mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a with hF
  have h1 : Module.finrank ℝ (dtL D Wf Dl Dq a) = dw + 3 := by
    rw [dtL, H.range_cone hp hc]
    exact Sat13Mix.finrank_dtAt (lab := fun _ => D.lbl a.2) (Dq := Dq) H.hc H.fr.1 H.fr.2.1
      (Mw_injective _ H.fr.1)
  have h2 : Module.finrank ℝ (colS F) = dw + 3 := by
    rw [hF, colS_mixFt hd, LinearEquiv.finrank_map_eq]; exact h1
  have h3 : LinearMap.range F.mulVecLin =
      (colS F).map (WithLp.linearEquiv 2 ℝ (Fin K.d → ℝ)).toLinearMap := by
    ext v
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, toLp_mem_colS F c, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨c, rfl⟩ := mem_colS.1 hw
      exact ⟨c, rfl⟩
  have h4 : Module.finrank ℝ (LinearMap.range F.mulVecLin) = dw + 3 := by
    rw [h3, LinearEquiv.finrank_map_eq]; exact h2
  have h5 := LinearMap.finrank_range_add_finrank_ker F.mulVecLin
  rw [h4, Module.finrank_fin_fun] at h5
  have h6 : LinearMap.ker F.mulVecLin = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  exact LinearMap.ker_eq_bot.1 h6

/-- (D, tex 4137–4139) **the definition of `α p̂` at a label**: `α p̂ + z₀` is the vector `v̂ + z₀`
of the label modulo `W = span(y, S, Ê_ℓ)` ("write the flat transport of `v̂_Y` as `α p̂` modulo
`Ê_ℓ`"), and `p̂` is orthogonal to the first row (tex 4351: "the mixed vector is perpendicular to
both
rows"; a choice of `p̂` modulo `y`) -/
def PinL (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (a : ℕ × (atl D Wf).𝒜) (pv : Fin K.d → ℝ)
    (α : ℝ) : Prop :=
  (∃ u, α • pv + zL D Wf Dl Dq hd a = rowCast I.G hd (vecU I (atl D Wf) D.lbl Dl Dq a +
    Mw (Dl (D.lbl a.2)) (lbase D Wf a) *ᵥ u)) ∧
  I.G.V.Ωf ((rowCastL I.G hd).symm pv) (I.G.dev (lbase D Wf a)).1 = 0

/-- **`Q' = Q ⊖ ℝ z₀`** at a label with the facts (tex 4155): the frame of `Q'` is orthogonal to
`z₀` and spans `Q` together with it -/
theorem LabGeo.frQ {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) :
    (∀ u, zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2 ⬝ᵥ
      (QpM (Dq (D.lbl a.2)) (secC D Wf Dl a).2 *ᵥ u) = 0) ∧
    ∀ z, ∃ (t : ℝ) (u : Fin (dq - 1) → ℝ), (Dl (D.lbl a.2)).ιQ *ᵥ z =
      t • zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2 + QpM (Dq (D.lbl a.2))
        (secC D Wf Dl a).2 *ᵥ u := by
  set D₁ := Dl (D.lbl a.2) with hD₁
  set c := (secC D Wf Dl a).2 with hc
  set v := qCov (Dq (D.lbl a.2)) c with hv
  set r := Sat11Mix.relQ (Dq (D.lbl a.2)) c with hr
  have hr0 : r ≠ 0 := H.rel
  have hdot : ∀ e : Fin dq → ℝ, r ⬝ᵥ (D₁.ιQ *ᵥ e) = v ⬝ᵥ e := fun e => by
    rw [hv, qCov, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hrr : v ⬝ᵥ (Dq (D.lbl a.2)).lq c ≠ 0 := by
    rw [← hdot]
    exact fun h => hr0 (dotProduct_self_eq_zero.1 h)
  have hv0 : v ≠ 0 := fun h => hrr (by rw [h, zero_dotProduct])
  constructor
  · intro u
    rw [zU, smul_dotProduct, QpM, ← Matrix.mulVec_mulVec]
    change _ • (r ⬝ᵥ (D₁.ιQ *ᵥ _)) = 0
    rw [hdot, perpF'_perp, smul_zero]
  · intro z
    set t := v ⬝ᵥ z / v ⬝ᵥ (Dq (D.lbl a.2)).lq c with ht
    obtain ⟨u, hu⟩ := exists_perpF' hv0 (c := z - t • (Dq (D.lbl a.2)).lq c) (by
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, ht, div_mul_cancel₀ _ hrr, sub_self])
    refine ⟨t * (unitS r)⁻¹, u, ?_⟩
    rw [QpM, ← Matrix.mulVec_mulVec]
    change _ = _ + D₁.ιQ *ᵥ (perpF' v *ᵥ u)
    rw [hu, Matrix.mulVec_sub, Matrix.mulVec_smul]
    change _ = (t * (unitS r)⁻¹) • (unitS r • r) + (_ - t • r)
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (unitS_pos r).ne', mul_one]
    abel

/-- (D, tex 4279, 4131–4132) **the cube `x₀, w` is a cube of the enlarged section of the label**:
its
origin and directions span `D̃`, the directions are orthogonal to `y` -/
def CubeAt (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (Dl : Lbl I → I.CoordData dw dq) (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (a : ℕ × (atl D Wf).𝒜) {q : ℕ} (x₀ : En K.d)
    (w : Fin q → En K.d) : Prop :=
  Submodule.span ℝ (insert x₀ (range w)) =
      colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a) ∧
    ∀ k, WithLp.ofLp (w k) ⬝ᵥ omK I.G hd *ᵥ rowCast I.G hd (labRow I.G (atl D Wf) a) = 0

variable {hd} in
/-- a vector of the plane `D̃` in the coordinates of the tests -/
lemma mem_colS_mixFt {a : ℕ × (atl D Wf).𝒜} {v : En K.d} :
    v ∈ colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a) ↔
      ∃ u ∈ dtL D Wf Dl Dq a, toEn I.G hd u = v := by
  rw [colS_mixFt hd]; exact Submodule.mem_map

/-- the vectors of `D̃` in the frame at the base point -/
theorem LabGeo.mem_dtL {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1)
    (hc : D.cmpOf a.2 ∈ I.G.completeC) {v : Fin I.G.V.dV → ℝ} :
    v ∈ dtL D Wf Dl Dq a ↔ ∃ (t : ℝ) (u : Fin (dw + 1) → ℝ) (c : ℝ),
      v = t • (I.G.dev (lbase D Wf a)).1 + Mw (Dl (D.lbl a.2)) (lbase D Wf a) *ᵥ u +
        c • vecU I (atl D Wf) D.lbl Dl Dq a := by
  rw [dtL, H.range_cone hp hc]
  constructor
  · intro hv
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨x, hx, _, ⟨u, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨t, u, c, rfl⟩
  · rintro ⟨t, u, c, rfl⟩
    exact Submodule.add_mem_sup (Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ⟨u, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- the origin of a cube with one row pairing to one with `y` pairs to one with `y` -/
lemma CubeAt.origin {a : ℕ × (atl D Wf).𝒜} {q : ℕ} {x₀ : En K.d} {w : Fin (q + 1) → En K.d}
    (H : CubeAt D Wf Dl Dq hd a x₀ w) {t : Fin (q + 1) → ℝ} {v : Fin I.G.V.dV → ℝ}
    (hv : cubeRow x₀ w t = toEn I.G hd v) (h1 : I.G.V.Ωf v (labRow I.G (atl D Wf) a) = 1) :
    omCLM (omK I.G hd) x₀ (toEn I.G hd (labRow I.G (atl D Wf) a)) = 1 := by
  set Y := toEn I.G hd (labRow I.G (atl D Wf) a) with hY
  have h2 : omCLM (omK I.G hd) (cubeRow x₀ w t) Y = omCLM (omK I.G hd) x₀ Y +
      ∑ k, t k * omCLM (omK I.G hd) (w k) Y := by simp [cubeRow, map_sum]
  have h3 : ∀ k, omCLM (omK I.G hd) (w k) Y = 0 := fun k => by
    rw [omCLM_apply]; exact H.2 k
  rw [hv, hY, form_toEn, h1] at h2
  simp only [← hY, h3, mul_zero, Finset.sum_const_zero, add_zero] at h2
  exact h2.symm

/-- **`α ≠ 0`** (tex 4113–4115, 4144–4148): `v̂` is not in `W + K` -/
theorem PinL.ne_zero {a : ℕ × (atl D Wf).𝒜} {pv : Fin K.d → ℝ} {α : ℝ}
    (hP : PinL D Wf Dl Dq hd a pv α) (H : LabGeo D Wf Dl Dq top a) : α ≠ 0 := by
  set b := lbase D Wf a with hb
  set z := zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2 with hz
  rintro rfl
  obtain ⟨⟨u, hu⟩, -⟩ := hP
  rw [zero_smul, zero_add] at hu
  have h2 : z = mixU (Dq (D.lbl a.2)) b + Mw (Dl (D.lbl a.2)) b *ᵥ u :=
    (rowCastL I.G hd).injective hu
  have h3 : unitS (relQ (Dq (D.lbl a.2)) ((Dl (D.lbl a.2)).qc b)) • (Dl (D.lbl a.2)).e b +
      Mw (Dl (D.lbl a.2)) b *ᵥ u = 0 := by
    rw [MixGeo.mixU_split] at h2
    have h4 : z = zU (Dq (D.lbl a.2)) ((Dl (D.lbl a.2)).qc b) := rfl
    rw [← h4] at h2
    have h5 := sub_eq_zero.2 h2.symm
    rw [← h5]; abel
  have h4 : (Dl (D.lbl a.2)).Z b *ᵥ cz (unitS (relQ (Dq (D.lbl a.2)) ((Dl (D.lbl a.2)).qc b))) 0 u
      = (Dl (D.lbl a.2)).Z b *ᵥ cz 0 0 0 := by
    rw [Z_cz, Z_cz]; simpa using h3
  have h5 := congrArg (fun v => (Dl (D.lbl a.2)).Lm b *ᵥ v) h4
  have h6 := ((Dl (D.lbl a.2)).Lm_Z_mulVec H.fr.1 _).symm.trans
    (h5.trans ((Dl (D.lbl a.2)).Lm_Z_mulVec H.fr.1 _))
  exact (unitS_pos _).ne' (cz_injective h6).1

/-- the first direction of a cube that spans `D̃` is not zero -/
theorem CubeAt.w_ne {a : ℕ × (atl D Wf).𝒜} {x₀ : En K.d} {w : Fin (p + 1) → En K.d}
    (hC : CubeAt D Wf Dl Dq hd a x₀ w) (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1)
    (hc : D.cmpOf a.2 ∈ I.G.completeC) : w 0 ≠ 0 := by
  intro h0
  have h1 : Module.finrank ℝ (colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a)) =
      p + 1 + 1 := by
    rw [H.finrank_colS hd hp hc, hp]
  rw [← hC.1] at h1
  have h3 : Submodule.span ℝ (insert x₀ (range w)) ≤
      Submodule.span ℝ (range (Fin.cons x₀ (fun k : Fin p => w k.succ) : Fin
        (p + 1) → En K.d)) := by
    refine Submodule.span_le.2 ?_
    rintro v (rfl | ⟨k, rfl⟩)
    · exact Submodule.subset_span ⟨0, rfl⟩
    · refine Fin.cases ?_ (fun k => ?_) k
      · rw [h0]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨k.succ, rfl⟩
  have h4 := (Submodule.finrank_mono h3).trans (finrank_range_le_card _)
  rw [h1, Fintype.card_fin] at h4
  omega

/-- **`p̂` is orthogonal to `D̃`** (tex 4218, 4252, 4351), from the isotropy of `span(y, S,
Ê_{ℓ+1})` and
the choice of `p̂` orthogonal to the first row -/
theorem PinL.perp {a : ℕ × (atl D Wf).𝒜} {pv : Fin K.d → ℝ} {α : ℝ}
    (hP : PinL D Wf Dl Dq hd a pv α) (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1)
    (hc : D.cmpOf a.2 ∈ I.G.completeC) {v : En K.d}
    (hv : v ∈ colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a)) :
    omCLM (omK I.G hd) (WithLp.toLp 2 pv) v = 0 := by
  have hα := hP.ne_zero hd H
  obtain ⟨w, hw, rfl⟩ := mem_colS_mixFt.1 hv
  obtain ⟨t₂, u₂, c₂, rfl⟩ := (H.mem_dtL hp hc).1 hw
  obtain ⟨⟨u, hu⟩, hx⟩ := hP
  set pv' := (rowCastL I.G hd).symm pv with hpv
  have e1 : (WithLp.toLp 2 pv : En K.d) = toEn I.G hd pv' := by
    show _ = WithLp.toLp 2 (rowCastL I.G hd pv')
    rw [hpv, LinearEquiv.apply_symm_apply]
  have h4 : α • pv' + zU (Dq (D.lbl a.2)) ((Dl (D.lbl a.2)).qc (lbase D Wf a)) =
      vecU I (atl D Wf) D.lbl Dl Dq a + Mw (Dl (D.lbl a.2)) (lbase D Wf a) *ᵥ u := by
    apply (rowCastL I.G hd).injective
    rw [map_add, map_smul, hpv, LinearEquiv.apply_symm_apply]
    exact hu
  have h5 : α • pv' = Mw (Dl (D.lbl a.2)) (lbase D Wf a) *ᵥ u +
      unitS (relQ (Dq (D.lbl a.2)) ((Dl (D.lbl a.2)).qc (lbase D Wf a))) •
        (Dl (D.lbl a.2)).e (lbase D Wf a) + 0 := by
    have h6 := eq_sub_of_add_eq h4
    have e2 : vecU I (atl D Wf) D.lbl Dl Dq a = mixU (Dq (D.lbl a.2)) (lbase D Wf a) := rfl
    rw [h6, e2, MixGeo.mixU_split]; abel
  have h7 := MixGeo.perp_all H (I.G.V.K.zero_mem) h5
    (x' := (I.G.dev (lbase D Wf a)).1) (t₁ := 1) (c₁ := 0) (u₁ := 0) one_ne_zero (by simp)
      (by rw [map_smul, LinearMap.smul_apply, hx, smul_zero]) t₂ c₂ u₂
  rw [map_smul, LinearMap.smul_apply] at h7
  rw [e1, form_toEn]
  exact (smul_eq_zero.1 h7).resolve_left hα

/-- **`Ê_ℓ ⟂ D̃`** (tex 4218: "both terms kill `Ê_ℓ`"): a subspace of `D̃` that is orthogonal to
both rows
of one point of the enlarged section is orthogonal to `D̃` -/
theorem LabGeo.perp_sub {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1)
    (hc : D.cmpOf a.2 ∈ I.G.completeC) {Eh : Submodule ℝ (En K.d)}
    (hE : Eh ≤ colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a))
    {x' : Fin I.G.V.dV → ℝ}
    (hx' : toEn I.G hd x' ∈ colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a))
    (h1 : I.G.V.Ωf x' (labRow I.G (atl D Wf) a) = 1)
    (hB : ∀ e, toEn I.G hd e ∈ Eh → I.G.V.Ωf e x' = 0 ∧ I.G.V.Ωf e (labRow I.G (atl D Wf) a) = 0) :
    ∀ e ∈ Eh, ∀ v ∈ colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a),
      omCLM (omK I.G hd) e v = 0 := by
  intro e' he' v hv
  obtain ⟨e, he, rfl⟩ := mem_colS_mixFt.1 (hE he')
  obtain ⟨w, hw, rfl⟩ := mem_colS_mixFt.1 hv
  obtain ⟨t, u, c, h2⟩ := (H.mem_dtL hp hc).1 he
  obtain ⟨t₂, u₂, c₂, rfl⟩ := (H.mem_dtL hp hc).1 hw
  obtain ⟨x'', hx'', hxx⟩ := mem_colS_mixFt.1 hx'
  obtain rfl : x'' = x' := (toEn I.G hd).injective hxx
  obtain ⟨t₁, u₁, c₁, h3⟩ := (H.mem_dtL hp hc).1 hx''
  obtain ⟨h4, h5⟩ := hB e he'
  have hyb : labRow I.G (atl D Wf) a = (I.G.dev (lbase D Wf a)).2 := rfl
  have hvb : vecU I (atl D Wf) D.lbl Dl Dq a = mixU (Dq (D.lbl a.2)) (lbase D Wf a) := rfl
  have hty : ∀ {w : Fin I.G.V.dV → ℝ} {t c : ℝ} {u : Fin (dw + 1) → ℝ},
      w = t • (I.G.dev (lbase D Wf a)).1 + Mw (Dl (D.lbl a.2)) (lbase D Wf a) *ᵥ u +
        c • vecU I (atl D Wf) D.lbl Dl Dq a → I.G.V.Ωf w (labRow I.G (atl D Wf) a) = t := by
    rintro w t c u rfl
    rw [hyb, hvb, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, MixGeo.Mw_y H, MixGeo.mixU_y H, area_one H.hc]
    simp
  have ht : t = 0 := (hty h2).symm.trans h5
  have ht₁ : t₁ = 1 := (hty h3).symm.trans h1
  have h6 : e = Mw (Dl (D.lbl a.2)) (lbase D Wf a) *ᵥ u +
      (c * unitS (relQ (Dq (D.lbl a.2)) ((Dl (D.lbl a.2)).qc (lbase D Wf a)))) •
        (Dl (D.lbl a.2)).e (lbase D Wf a) +
      c • zU (Dq (D.lbl a.2)) ((Dl (D.lbl a.2)).qc (lbase D Wf a)) := by
    rw [h2, ht, hvb, MixGeo.mixU_split, smul_add, smul_smul, zero_smul, zero_add, add_assoc]
  rw [form_toEn]
  exact MixGeo.perp_all H (I.G.V.K.smul_mem c (MixGeo.zU_mem H _)) h6
    (by rw [ht₁]; exact one_ne_zero)
    h3 h4 t₂ c₂ u₂

/-- **The setting of a pair of labels** (tex 4100–4141, 4153–4161), from the facts of the source
label `a`, the definition of `α p̂`, the frame of `Q'` and the section cube with one row -/
theorem pairFacts {na : ℕ} {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) (hp : p = dw + 1)
    (hc : D.cmpOf a.2 ∈ I.G.completeC) {pv : Fin K.d → ℝ} {α : ℝ}
    (hP : PinL D Wf Dl Dq hd a pv α) {x₀ : En K.d}
    {w : Fin (p + 1) → En K.d} (hC : CubeAt D Wf Dl Dq hd a x₀ w) {t : Fin (p + 1) → ℝ}
    {v : Fin I.G.V.dV → ℝ} (hv : cubeRow x₀ w t = toEn I.G hd v)
    (h1 : I.G.V.Ωf v (labRow I.G (atl D Wf) a) = 1)
    (F' : Matrix (Fin K.d) (Fin (p + 1 + 1)) ℝ) (N : Matrix (Fin K.d) (Fin na) ℝ) (da : ℝ) :
    PairFacts (geoOf (omK I.G hd) (coneMatK I.G (atl D Wf) hd a)
      (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a) F' N
      (ZqF D Wf Dl Dq hd a) (rowCast I.G hd (labRow I.G (atl D Wf) a)) pv
      (zL D Wf Dl Dq hd a) da)
      (dotCLM (mixFv I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a))
      (WithLp.toLp 2 (coneMatK I.G (atl D Wf) hd a *ᵥ Fin.cons 1 0)) x₀ w α := by
  set b := lbase D Wf a with hb
  set z := zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2 with hz
  have hz₀ : (WithLp.toLp 2 (zL D Wf Dl Dq hd a) : En K.d) = toEn I.G hd z := rfl
  have hzK : z ∈ I.G.V.K := MixGeo.zU_mem H _
  have hyb : labRow I.G (atl D Wf) a = (I.G.dev b).2 := rfl
  have hvb : vecU I (atl D Wf) D.lbl Dl Dq a = mixU (Dq (D.lbl a.2)) b := rfl
  have hrad : ∀ {u : En K.d}, (∀ e, omCLM (omK I.G hd) u e = 0) ↔
      ∃ k ∈ I.G.V.K, toEn I.G hd k = u := by
    intro u
    constructor
    · intro h
      obtain ⟨k, rfl⟩ := (toEn I.G hd).surjective u
      exact ⟨k, (I.G.V.mem_K_iff k).2 fun e => by rw [← form_toEn I.G hd]; exact h _, rfl⟩
    · rintro ⟨k, hk, rfl⟩ e
      obtain ⟨e', rfl⟩ := (toEn I.G hd).surjective e
      rw [form_toEn]; exact MixGeo.form_K hk _
  have hQ := H.frQ
  have hQp : ∀ {e : En K.d}, e ∈ colS (ZqF D Wf Dl Dq hd a) ↔
      ∃ u, e = toEn I.G hd (QpM (Dq (D.lbl a.2)) (secC D Wf Dl a).2 *ᵥ u) := by
    intro e; rw [mem_colS]; rfl
  have hD0 : colS (coneMatK I.G (atl D Wf) hd a) =
      (LinearMap.range (coneV I.G (atl D Wf) a.2)).map (toEn I.G hd).toLinearMap := by
    have e1 : ∀ c : Fin (p + 1) → ℝ, coneMatK I.G (atl D Wf) hd a *ᵥ c =
        rowCast I.G hd (coneV I.G (atl D Wf) a.2 (WithLp.toLp 2 c)) := fun c => by
      have e2 : (WithLp.toLp 2 c : Ep p) = ∑ k, c k • EuclideanSpace.single k (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      rw [e2, map_sum]
      funext i
      simp [coneMatK, coneMat, Matrix.mulVec, dotProduct, rowCast, Finset.sum_apply, mul_comm]
    ext e
    rw [mem_colS, Submodule.mem_map]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨WithLp.toLp 2 c, rfl⟩, by rw [e1]; rfl⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨WithLp.ofLp c, by rw [e1]; rfl⟩
  -- `D ∩ K = S`
  have hSp : ∀ e : En K.d, e ∈ colS (coneMatK I.G (atl D Wf) hd a) →
      (∀ u, omCLM (omK I.G hd) e u = 0) → ∃ k ∈ I.relStab (D.lbl a.2), toEn I.G hd k = e := by
    intro e he hr
    obtain ⟨k, hk, rfl⟩ := hrad.1 hr
    rw [hD0, H.range_cone hp hc] at he
    obtain ⟨k', hk', hkk⟩ := Submodule.mem_map.1 he
    have : k' = k := (toEn I.G hd).injective hkk
    subst this
    obtain ⟨x, hx, _, ⟨u, rfl⟩, h2⟩ := Submodule.mem_sup.1 hk'
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact ⟨_, MixGeo.mem_stab H hk h2.symm, rfl⟩
  have hmem := fun {v} => H.mem_dtL (v := v) hp hc
  refine
    { hx := ?_
      hα0 := ?_
      hmv := ?_
      hz₀ := ?_
      hzQ := ?_
      hK := ?_
      hzS := ?_
      hx₀ := ?_
      hw := ?_
      hip := fun v hv => hP.perp hd H hp hc hv
      hw₀ := hC.w_ne hd H hp hc
      hx₀y := hC.origin hd hv h1
      hwy := fun k => by
        change omCLM _ _ _ = _
        rw [omCLM_apply]; exact hC.2 k }
  · -- `φ(x) = 1`
    have hx : coneMatK I.G (atl D Wf) hd a *ᵥ Fin.cons 1 0 = rowCast I.G hd (I.G.dev b).1 := by
      have h0 : (I.G.dev b).1 = coneV I.G (atl D Wf) a.2 (cone1 0) :=
        dev_plaqueEv_fst I.G (P := atl D Wf) (a := a.2) hc 0
      rw [h0]
      have e2 : (cone1 (0 : Fin p → ℝ) : Ep p) = EuclideanSpace.single 0 1 := by
        ext i
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [cone1]
      rw [e2]
      funext i
      simp [coneMatK, coneMat, Matrix.mulVec, dotProduct, rowCast, Fin.sum_univ_succ]
    have hm : toEn I.G hd (I.G.dev b).1 ∈
        colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a) :=
      mem_colS_mixFt.2 ⟨_, hmem.2 ⟨1, 0, 0, by simp [hb]⟩, rfl⟩
    obtain ⟨c, h2⟩ := mem_colS.1 hm
    have h3 : rowCast I.G hd (I.G.dev b).1 =
        mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a *ᵥ c := congrArg WithLp.ofLp h2
    rw [dotCLM_apply, WithLp.ofLp_toLp, mixFv, hx, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, h3, projM_frame (H.inj_mixFt hd hp hc), ← h3, omK_apply, hyb]
    exact area_one H.hc
  · exact hP.ne_zero hd H
  · obtain ⟨⟨u, hu⟩, -⟩ := hP
    refine mem_colS_mixFt.2 ⟨_, hmem.2 ⟨0, u, 1, ?_⟩, congrArg (WithLp.toLp 2) hu.symm⟩
    rw [zero_smul, zero_add, one_smul]; exact add_comm _ _
  · change ‖(WithLp.toLp 2 (zL D Wf Dl Dq hd a) : En K.d)‖ = 1
    rw [hz₀, norm_toEn]; exact MixGeo.eucl_zU H
  · intro e he
    obtain ⟨u, rfl⟩ := hQp.1 he
    change ⟪(WithLp.toLp 2 (zL D Wf Dl Dq hd a) : En K.d), _⟫_ℝ = 0
    rw [hz₀, inner_toEn]; exact hQ.1 u
  · -- `K = S ⊕ ℝ z₀ ⊕ Q'`
    apply le_antisymm
    · refine sup_le inf_le_right (sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 ?_) ?_)
      · exact PairGeo.mem_rad.2 (hrad.2 ⟨z, hzK, rfl⟩)
      · intro e he
        obtain ⟨u, rfl⟩ := hQp.1 he
        refine PairGeo.mem_rad.2 (hrad.2 ⟨_, ?_, rfl⟩)
        rw [QpM, ← Matrix.mulVec_mulVec]; exact H.qK _
    · intro e he
      obtain ⟨k, hk, rfl⟩ := hrad.1 (PairGeo.mem_rad.1 he)
      obtain ⟨s, hs, c, rfl⟩ := H.qS k hk
      obtain ⟨t, u, hu⟩ := hQ.2 c
      rw [map_add, hu, map_add]
      refine Submodule.add_mem_sup ⟨?_, ?_⟩ (Submodule.add_mem_sup ?_ ?_)
      · change _ ∈ colS (coneMatK I.G (atl D Wf) hd a)
        rw [hD0, H.range_cone hp hc]
        exact ⟨s, Submodule.mem_sup_right (H.stab hs), rfl⟩
      · exact PairGeo.mem_rad.2 (hrad.2 ⟨s, I.relStab_le_K _ hs, rfl⟩)
      · rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
      · exact hQp.2 ⟨u, rfl⟩
  · rintro e ⟨h2, h3⟩
    obtain ⟨k, hk, rfl⟩ := hSp e h2 (PairGeo.mem_rad.1 h3)
    change ⟪(WithLp.toLp 2 (zL D Wf Dl Dq hd a) : En K.d), _⟫_ℝ = 0
    rw [hz₀, inner_toEn]; exact MixGeo.zU_perp H _ hk
  · exact hC.1.le (Submodule.subset_span (mem_insert _ _))
  · exact fun k => hC.1.le (Submodule.subset_span (mem_insert_of_mem _ ⟨k, rfl⟩))

/-! ## 5. The setting of the row test at `ℓ = 0` -/

/-- **The objects of a source label for the row test at `ℓ = 0`** (D, tex 4349–4352): the
intersection form, the plane `D̃`, the plane `S(η)`, `z₀`, `v̂ + z₀` -/
noncomputable def rowSet (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (Dl : Lbl I → I.CoordData dw dq)
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq') {K : DiscreteConstants} (hd : K.d = I.G.V.dV)
    (a : ℕ × (atl D Wf).𝒜) : RowSet K.d where
  Ω := omCLM (omK I.G hd)
  Dp := colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a)
  S := (I.relStab (D.lbl a.2)).map (toEn I.G hd).toLinearMap
  z₀ := WithLp.toLp 2 (zL D Wf Dl Dq hd a)
  M := WithLp.toLp 2 (mvU I (atl D Wf) D.lbl Dl Dq hd a)

/-- the columns of `SL` that belong to `S(η)`: `s = Σ c_k sCol_k` for `s ∈ S(η) ⊂ W` -/
theorem MixGeo.stab_sCol {D₁ : I.CoordData dw dq} {D₂ : CDQ.CoordDataQ D₁ dq'}
    {W : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {η : Measure (unitAreaLocus A)}
    {q : I.G.Mt} (H : MixGeo D₁ D₂ W top η q) {s : Fin I.G.V.dV → ℝ} (hs : s ∈ I.relStab η) :
    ∃ c : Fin dw → ℝ, s = ∑ k, c k • sCol D₁ q k := by
  obtain ⟨u, hu⟩ := H.stab hs
  have hu' : s = u 0 • (I.G.dev q).2 + ∑ k, u (Fin.succ k) • (D₁.A q).col k := by
    rw [← hu, Matrix.mulVecLin_apply, Mw_mulVec]
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hanti : I.G.V.Ωf (I.G.dev q).2 (I.G.dev q).1 = -1 := by
    rw [StratumInputs.Ωf_anti I, area_one H.hc]
  have h1 : u 0 = ∑ k, u (Fin.succ k) * I.G.V.Ωf ((D₁.A q).col k) (I.G.dev q).1 := by
    have h2 := MixGeo.form_K (I.relStab_le_K η hs) (I.G.dev q).1
    rw [hu'] at h2
    simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul, hanti] at h2
    linarith
  refine ⟨fun k => u (Fin.succ k), ?_⟩
  simp only [sCol, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, ← h1]
  rw [hu', add_comm]

/-- **The setting of the row test** (tex 4349–4352: "The radical of the form on `D̃` is then `S +
ℝ(α
p̂ + z₀)` … the mixed vector is perpendicular to both rows and the restricted form has rank two"),
from the facts of the source label at `ℓ = 0` and the section cube with one row -/
theorem rowFacts {q : ℕ} {a : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) (htop : top)
    (hp : p = dw + 1) (hc : D.cmpOf a.2 ∈ I.G.completeC) {x₀ : En K.d} {w : Fin (q + 1) → En K.d}
    (hC : CubeAt D Wf Dl Dq hd a x₀ w) {t : Fin (q + 1) → ℝ} {v : Fin I.G.V.dV → ℝ}
    (hv : cubeRow x₀ w t = toEn I.G hd v) (h1 : I.G.V.Ωf v (labRow I.G (atl D Wf) a) = 1) :
    RowFacts (rowSet D Wf Dl Dq hd a).Ω (rowSet D Wf Dl Dq hd a).Dp (rowSet D Wf Dl Dq hd a).S
      (rowCast I.G hd (labRow I.G (atl D Wf) a)) (rowSet D Wf Dl Dq hd a).z₀
      ((rowSet D Wf Dl Dq hd a).mx (rowCast I.G hd (labRow I.G (atl D Wf) a)) x₀)
      (SL D Wf Dl Dq hd a) x₀ w := by
  set b := lbase D Wf a with hb
  set Y := toEn I.G hd (I.G.dev b).2 with hY
  set M := toEn I.G hd (vecU I (atl D Wf) D.lbl Dl Dq a) with hM
  set O := omCLM (omK I.G hd) with hO
  have hxY : O x₀ Y = 1 := hC.origin hd hv h1
  have hΩ : ∀ v, O v v = 0 := fun v => by
    obtain ⟨v', rfl⟩ := (toEn I.G hd).surjective v
    rw [hO, form_toEn, I.G.V.Ωf_self]
  have hYx : O Y x₀ = -1 := by rw [antisymm hΩ, hxY]
  have hMY : O M Y = 0 := by rw [hO, form_toEn]; exact MixGeo.mixU_y H
  have hSK : ∀ s ∈ I.relStab (D.lbl a.2), ∀ e, O (toEn I.G hd s) e = 0 := fun s hs e => by
    obtain ⟨e', rfl⟩ := (toEn I.G hd).surjective e
    rw [hO, form_toEn]; exact MixGeo.form_K (I.relStab_le_K _ hs) _
  have hmem := fun {v} => H.mem_dtL (v := v) hp hc
  have hx₀ : x₀ ∈ colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a) :=
    hC.1.le (Submodule.subset_span (mem_insert _ _))
  have hyD : Y ∈ colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a) := by
    refine mem_colS_mixFt.2 ⟨_, hmem.2 ⟨0, Pi.single 0 1, 0, ?_⟩, rfl⟩
    have h0 : (fun k : Fin dw => (Pi.single 0 1 : Fin (dw + 1) → ℝ) k.succ) = 0 := by
      funext k; simp
    rw [Mw_mulVec, h0, Matrix.mulVec_zero]
    simp [hb]
  refine
    { hΩ := hΩ
      hS := ?_
      hz := ?_
      hzS := ?_
      hSZ := ?_
      hD := ?_
      hy := hyD
      hxy := hxY
      hwy := fun k => by
        change O _ _ = _
        rw [hO, omCLM_apply]; exact hC.2 k
      hmx := ?_
      hmy := ?_ }
  · rintro _ ⟨s, hs, rfl⟩ e
    exact hSK s hs e
  · change ‖toEn I.G hd (zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2)‖ = 1
    rw [norm_toEn]; exact MixGeo.eucl_zU H
  · rintro _ ⟨s, hs, rfl⟩
    change ⟪toEn I.G hd (zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2), toEn I.G hd s⟫_ℝ = 0
    rw [inner_toEn]; exact MixGeo.zU_perp H _ hs
  · intro e he
    obtain ⟨_, ⟨s, hs, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 he
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
    obtain ⟨c, hcs⟩ := MixGeo.stab_sCol H hs
    refine ⟨Fin.snoc (α := fun _ => ℝ) c t, ?_⟩
    funext i
    have e1 : WithLp.ofLp (toEn I.G hd s) i = ∑ k, c k * rowCast I.G hd
        (sCol (Dl (D.lbl a.2)) (lbase D Wf a) k) i := by
      rw [hcs]
      simp [toEn_apply, rowCast, Finset.sum_apply]
    change WithLp.ofLp (toEn I.G hd s) i + t * zL D Wf Dl Dq hd a i = _
    rw [e1]
    simp [SL, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]
  · -- the decomposition of a vector of `D̃`
    intro e he
    have he2 := Submodule.sub_mem _ he (Submodule.smul_mem _ (O e Y) hx₀)
    obtain ⟨e', he', hee⟩ := mem_colS_mixFt.1 he2
    obtain ⟨t', u, c, hdec⟩ := hmem.1 he'
    have ht : t' = 0 := by
      have h3 : O (toEn I.G hd e') Y = 0 := by
        rw [hee, map_sub, map_smul]
        simp [hxY]
      rw [hO, form_toEn, hdec, map_add, map_add, map_smul, map_smul] at h3
      have h4 : I.G.V.Ωf (Mw (Dl (D.lbl a.2)) (lbase D Wf a) *ᵥ u) (I.G.dev b).2 = 0 :=
        MixGeo.Mw_y H u
      have h5 : I.G.V.Ωf (vecU I (atl D Wf) D.lbl Dl Dq a) (I.G.dev b).2 = 0 := MixGeo.mixU_y H
      have h6 : I.G.V.Ωf (I.G.dev (lbase D Wf a)).1 (I.G.dev b).2 = 1 := area_one H.hc
      simpa [h4, h5, h6] using h3
    obtain ⟨s, hs, y', hy', hsy⟩ := Submodule.mem_sup.1 (H.top0 htop ⟨u, rfl⟩)
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy'
    refine ⟨O e Y, r - c * O M x₀, c, toEn I.G hd s, ⟨s, hs, rfl⟩, ?_⟩
    have h7 : Mw (Dl (D.lbl a.2)) (lbase D Wf a) *ᵥ u = s + r • (I.G.dev b).2 := hsy.symm
    have h8 : e = O e Y • x₀ + toEn I.G hd e' := by rw [hee]; abel
    have h9 : toEn I.G hd e' = toEn I.G hd s + r • Y + c • M := by
      rw [hdec, ht, zero_smul, zero_add, h7, map_add, map_add, map_smul, map_smul]
    change e = O e Y • x₀ + (r - c * O M x₀) • Y + toEn I.G hd s + c • (M + O M x₀ • Y)
    conv_lhs => rw [h8, h9]
    module
  · change O (M + O M x₀ • Y) x₀ = 0
    rw [map_add, map_smul]
    simp [hYx]
  · change O (M + O M x₀ • Y) Y = 0
    rw [map_add, map_smul]
    simp [hMY, hΩ]

end Pair

/-! ## 6. The functions of the enlarged section, and the sources with the facts -/

section Src

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Dl : Lbl I → I.CoordData dw dq) {dq' : ℕ} (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV) (top : Prop)

/-- a function of the ergodic label and the larger coset, read at a plaque label: `p̂` and `α`
("the transported quotient vector and `α` are constant on the enlarged source section", tex
4286–4288) -/
noncomputable def ofC {β : Type*} (f : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) → β) (a : ℕ ×
  (atl D Wf).𝒜) : β :=
  f (secC D Wf Dl a)

/-- a function of the ergodic label, the larger coset and the plane `D̃` (by its projector), read
at a
plaque label: `𝒩_a` ("from a patch of `D̄` alone", tex 4158–4159) -/
noncomputable def ofP {β : Type*}
    (f : (Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) × Matrix (Fin K.d) (Fin K.d) ℝ → β)
    (a : ℕ × (atl D Wf).𝒜) : β :=
  f (secC D Wf Dl a, projM (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a))

/-- **The sources with the facts of the mixed case at the visit `j`** (D): the earlier point is on
the good locus, its label is a probability measure, the facts `MixGeo` hold at it, the mixed vector
is transported to that of the terminal point, and `S`, `z₀` are those of the label of the source.
Almost every source of the stage is one, at every visit -/
def SrcGood (Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (j : ℕ) : Set (unitAreaLocus A) :=
  {ω | ω ∈ goodAt I.G j ∧ ω ∈ I.G.good ∧ lab (I.G.pr (secAtJ I.G j ω)) univ = 1 ∧
    PtGeo Dl Dq top Wst lab (secAtJ I.G j ω) ∧ TermVec lab Dl Dq j ω ∧ ZFix lab Dl Dq j ω}

variable {D Wf Dl Dq top}

/-- the plaque label of a source is the code of its earlier point -/
lemma early_eq {j : ℕ} {ω : unitAreaLocus A} (hg : ω ∈ goodAt I.G j) :
    (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = (j, D.codeOf (secAtJ I.G j ω)) := by
  have h1 : (atl D Wf).earlyPt j ω = D.rd (secAtJ I.G j ω) := by
    classical
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  show (j, ((atl D Wf).earlyPt j ω).1) = _
  rw [h1, D.rd_of_complete (q := secAtJ I.G j ω) hg.2]
  rfl

/-- the facts at the plaque label of a good source -/
theorem labGeo_early {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) :
    LabGeo D Wf Dl Dq top (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 ∧
      D.cmpOf (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 ∈ I.G.completeC := by
  have e := early_eq (D := D) (Wf := Wf) h.1
  constructor
  · rw [e]; exact labGeo_codeOf h.2.2.2.1 hp j
  · have : D.cmpOf (D.codeOf (secAtJ I.G j ω)) ∈ I.G.completeC := by
      rw [D.cmpOf_codeOf]; exact h.1.2
    rw [e]; exact this

variable {hd}

/-- **the setting of a pair at a label on the enlarged section of a good source** (tex 4281–4288):
`a` the label read in a patch, `x₀, w` the cube of the patch -/
theorem pairFacts_src {na j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) {a : ℕ × (atl D Wf).𝒜} (hs : SameEnl D Wf Dl Dq a
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) {pv : Fin K.d → ℝ} {α : ℝ}
    (hP : LabGeo D Wf Dl Dq top a → D.cmpOf a.2 ∈ I.G.completeC → PinL D Wf Dl Dq hd a pv α)
    {x₀ : En K.d} {w : Fin (p + 1) → En K.d} (hC : CubeAt D Wf Dl Dq hd a x₀ w)
    {t : Fin (p + 1) → ℝ} (hr : cubeRow x₀ w t = WithLp.toLp 2 (rowCast I.G hd (rows I.G j ω).1))
    (F' : Matrix (Fin K.d) (Fin (p + 1 + 1)) ℝ) (N : Matrix (Fin K.d) (Fin na) ℝ) (da : ℝ) :
    PairFacts (geoOf (omK I.G hd) (coneMatK I.G (atl D Wf) hd a)
      (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a) F' N
      (ZqF D Wf Dl Dq hd a) (rowCast I.G hd (labRow I.G (atl D Wf) a)) pv
      (zL D Wf Dl Dq hd a) da)
      (dotCLM (mixFv I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a))
      (WithLp.toLp 2 (coneMatK I.G (atl D Wf) hd a *ᵥ Fin.cons 1 0)) x₀ w α ∧
    labRow I.G (atl D Wf) a = (rows I.G j ω).2 := by
  obtain ⟨h1, h2⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  have h3 := h1.of_secC (hs.secC_eq h1 hp h2)
  have h4 : D.cmpOf a.2 ∈ I.G.completeC := hs.cmp ▸ h2
  have h5 : labRow I.G (atl D Wf) a = (rows I.G j ω).2 :=
    (hs.row h2).trans (MixRel22.labRow_earlyPt_of_good I.G (atl D Wf) h.1)
  exact ⟨pairFacts hd h3 hp h4 (hP h3 h4) hC hr (by rw [h5]; exact I.G.dev_area _) F' N da, h5⟩

/-- **`Ê_ℓ ⟂ D̃` at a label on the enlarged section of a good source** (tex 4218), for a plane `Ê ⊂
D̃`
whose absolute part is orthogonal to the two rows of the source -/
theorem iE_src {q j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) {a : ℕ × (atl D Wf).𝒜} (hs : SameEnl D Wf Dl Dq a
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
    {x₀ : En K.d} {w : Fin (q + 1) → En K.d} (hC : CubeAt D Wf Dl Dq hd a x₀ w)
    {t : Fin (q + 1) → ℝ} (hr : cubeRow x₀ w t = WithLp.toLp 2 (rowCast I.G hd (rows I.G j ω).1))
    {Eh : Submodule ℝ (En K.d)}
    (hE : Eh ≤ colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a))
    (hB : ∀ e, toEn I.G hd e ∈ Eh → I.G.V.Ωf e (rows I.G j ω).1 = 0 ∧
      I.G.V.Ωf e (rows I.G j ω).2 = 0) :
    ∀ e ∈ Eh, ∀ v ∈ colS (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Dl Dq hd) a),
      omCLM (omK I.G hd) e v = 0 := by
  obtain ⟨h1, h2⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  have h3 := h1.of_secC (hs.secC_eq h1 hp h2)
  have h4 : D.cmpOf a.2 ∈ I.G.completeC := hs.cmp ▸ h2
  have h5 : labRow I.G (atl D Wf) a = (rows I.G j ω).2 :=
    (hs.row h2).trans (MixRel22.labRow_earlyPt_of_good I.G (atl D Wf) h.1)
  refine h3.perp_sub hd hp h4 hE (x' := (rows I.G j ω).1) ?_ (by rw [h5]; exact I.G.dev_area _)
    (by rw [h5]; exact hB)
  have h6 : cubeRow x₀ w t ∈ Submodule.span ℝ (insert x₀ (range w)) := by
    unfold cubeRow
    exact Submodule.add_mem _ (Submodule.subset_span (mem_insert _ _)) (Submodule.sum_mem _
      fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_insert_of_mem _ ⟨k, rfl⟩)))
  rw [hC.1, hr] at h6
  exact h6

/-- **`α p̂ + z₀` is the mixed vector of the source modulo `W`** (tex 4137), at a label on the
enlarged
section of a good source, from the definition of `α p̂` at the label -/
theorem isM_src {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) {a : ℕ × (atl D Wf).𝒜} (hs : SameEnl D Wf Dl Dq a
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) {pv : Fin K.d → ℝ} {α : ℝ}
    (hP : LabGeo D Wf Dl Dq top a → D.cmpOf a.2 ∈ I.G.completeC → PinL D Wf Dl Dq hd a pv α) :
    ∃ u, α • (WithLp.toLp 2 pv : En K.d) + WithLp.toLp 2 (zL D Wf Dl Dq hd a) =
      toEn I.G hd (mixAt lab Dl Dq (secAtJ I.G j ω) + planeAt lab Dl (secAtJ I.G j ω) *ᵥ u) := by
  obtain ⟨h1, h2⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  have hcs := hs.secC_eq h1 hp h2
  have h3 := h1.of_secC hcs
  have h4 : D.cmpOf a.2 ∈ I.G.completeC := hs.cmp ▸ h2
  obtain ⟨⟨u, hu⟩, -⟩ := hP h3 h4
  refine ⟨u, (congrArg (WithLp.toLp 2) hu).trans ?_⟩
  have e := early_eq (D := D) (Wf := Wf) h.1
  have hl : D.lbl a.2 = lab (I.G.pr (secAtJ I.G j ω)) := by
    rw [hs.hlbl, e]; exact D.lbl_codeOf h.1.2
  have hq : (Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (lbase D Wf a) =
      (Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω) := by
    have h5 : (Dl (D.lbl a.2)).qc (lbase D Wf a) =
        (Dl (D.lbl (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2)).qc
          (lbase D Wf (StageChartsV2.PlaqueAtlasT.earlyPt
            (atl D Wf) j ω).1) := congrArg Prod.snd hcs
    have hl' : D.lbl (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 =
        lab (I.G.pr (secAtJ I.G j ω)) := by rw [← hs.hlbl, hl]
    rw [hl, hl'] at h5
    rw [h5, e]; exact qc_codeOf h.2.2.2.1 hp j
  have h5 : vecU I (atl D Wf) D.lbl Dl Dq a = mixAt lab Dl Dq (secAtJ I.G j ω) := by
    show mixU (Dq (D.lbl _)) (lbase D Wf _) = mixU (Dq (lab _)) _
    rw [hl]; exact mixU_congr _ hq
  have h6 : Mw (Dl (D.lbl a.2)) (lbase D Wf a) = planeAt lab Dl (secAtJ I.G j ω) := by
    show _ = Mw (Dl (lab _)) _
    rw [hl]; exact Mw_congr _ (congrArg Prod.fst hq)
  rw [h5, h6]; rfl

/-! ### The graph of a partner plane -/

/-- **a vector of the partner plane is on the graph** `u + h₀ u`, `u ∈ D̃` (tex 4157–4185) -/
theorem exists_graph {d k k₀ na nq : ℕ} {J : Matrix (Fin d) (Fin d) ℝ}
    {D0 : Matrix (Fin d) (Fin k₀) ℝ} {F F' : Matrix (Fin d) (Fin k) ℝ}
    {N : Matrix (Fin d) (Fin na) ℝ} {Z : Matrix (Fin d) (Fin nq) ℝ} {y pv z₀ : Fin d → ℝ} {dd α : ℝ}
    (hF : IsUnit (F.transpose * F).det) (htr : trM F F' N Z) (hd0 : dd ≠ 0) (hα : α ≠ 0) {y' : En d}
    (hy : y' ∈ colS F') : ∃ u ∈ colS F, y' = u + graphMap (geoOf J D0 F F' N Z y pv z₀ (dd * α)).H₀
      (mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) α dd u := by
  obtain ⟨h1, h2, h3, h4⟩ := htr
  obtain ⟨u, hu, m, hm, hum⟩ := Submodule.mem_sup.1 (h3.sup_eq_top ▸ Submodule.mem_top (x := y'))
  obtain ⟨c, rfl⟩ := mem_colS.1 hu
  have h5 := gInc_mem h1 h2 h3.sup_eq_top h4.disjoint c
  have hne : dd * α ≠ 0 := mul_ne_zero hd0 hα
  have e1 : graphMap (geoOf J D0 F F' N Z y pv z₀ (dd * α)).H₀
      (mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) α dd =
      mCLM (graphMat F (gH F F' N Z)) + mCLM (graphMat F (gD F F' N Z)) := by
    rw [graphMap]
    change (dd * α) • mCLM ((dd * α)⁻¹ • _) + dd • mCLM (dd⁻¹ • _) = _
    rw [mCLM_smul, mCLM_smul, smul_smul, smul_smul, mul_inv_cancel₀ hne,
      mul_inv_cancel₀ hd0, one_smul, one_smul]
  have e2 : graphMap (geoOf J D0 F F' N Z y pv z₀ (dd * α)).H₀
      (mCLM (dd⁻¹ • graphMat F (gD F F' N Z))) α dd (WithLp.toLp 2 (F *ᵥ c)) =
        WithLp.toLp 2 (gInc F F' (Matrix.fromCols N Z) *ᵥ c) := by
    rw [e1]
    change mCLM _ _ + mCLM _ _ = _
    rw [mCLM_apply, mCLM_apply, WithLp.ofLp_toLp, graphMat_mulVec _ hF, graphMat_mulVec _ hF,
      ← WithLp.toLp_add, ← Matrix.add_mulVec, gH_add_gD]
  refine ⟨_, hu, ?_⟩
  rw [e2]
  have h6 : (WithLp.toLp 2 (F *ᵥ c) : En d) + WithLp.toLp 2 (gInc F F' (Matrix.fromCols N Z) *ᵥ c) ∈
      colS F' := by
    refine mem_colS.2 ⟨(annM F (Matrix.fromCols N Z) * F')⁻¹ *ᵥ
      ((annM F (Matrix.fromCols N Z) * F) *ᵥ c), ?_⟩
    have e3 : gInc F F' (Matrix.fromCols N Z) = F' * (annM F (Matrix.fromCols N Z) * F')⁻¹ *
      (annM F (Matrix.fromCols N Z) * F) - F := rfl
    rw [← WithLp.toLp_add, e3, Matrix.sub_mulVec, add_sub_cancel, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h7 : m - WithLp.toLp 2 (gInc F F' (Matrix.fromCols N Z) *ᵥ c) = 0 := by
    refine Submodule.disjoint_def.1 h4.disjoint _ ?_ (Submodule.sub_mem _ hm h5)
    have := Submodule.sub_mem _ hy h6
    rwa [← hum, add_sub_add_left_eq_sub] at this
  rw [← hum, sub_eq_zero.1 h7]

/-- **the setting of the row test at a label on the enlarged section of a good source** -/
theorem rowFacts_src {q j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (htop : top) (hp : p = dw + 1) {a : ℕ × (atl D Wf).𝒜} (hs : SameEnl D Wf Dl Dq a
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1)
    {x₀ : En K.d} {w : Fin (q + 1) → En K.d} (hC : CubeAt D Wf Dl Dq hd a x₀ w)
    {t : Fin (q + 1) → ℝ} (hr : cubeRow x₀ w t = WithLp.toLp 2 (rowCast I.G hd (rows I.G j ω).1)) :
    RowFacts (rowSet D Wf Dl Dq hd a).Ω (rowSet D Wf Dl Dq hd a).Dp (rowSet D Wf Dl Dq hd a).S
      (rowCast I.G hd (labRow I.G (atl D Wf) a)) (rowSet D Wf Dl Dq hd a).z₀
      ((rowSet D Wf Dl Dq hd a).mx (rowCast I.G hd (labRow I.G (atl D Wf) a)) x₀)
      (SL D Wf Dl Dq hd a) x₀ w := by
  obtain ⟨h1, h2⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  have h3 := h1.of_secC (hs.secC_eq h1 hp h2)
  have h4 : D.cmpOf a.2 ∈ I.G.completeC := hs.cmp ▸ h2
  have h5 : labRow I.G (atl D Wf) a = (rows I.G j ω).2 :=
    (hs.row h2).trans (MixRel22.labRow_earlyPt_of_good I.G (atl D Wf) h.1)
  exact rowFacts hd h3 htop hp h4 hC hr (by rw [h5]; exact I.G.dev_area _)

/-- (tex 4137–4140) **the bounds of `p̂` at one retained visit**: "using bounded smooth flat
sections in flag patches, with `p = π p̂` bounded away from `E_ℓ`": `up` the bound of `p̂`, `low`
its distance from `W + K`.  The two other clauses of `Sat13Mix.AlphaPin` are proved
(`alphaPin_src`). -/
structure PinBd (lab : unitAreaLocus A → Measure (unitAreaLocus A))
    (Dl : Lbl I → I.CoordData dw dq) (q : I.G.Mt) (p : Fin I.G.V.dV → ℝ) (C : ℝ) : Prop where
  /-- (C) `p̂` is bounded -/
  up : eucl p ≤ C
  /-- ("At retained earlier hits all lifted slopes are bounded", tex 4140) `p̂` is away from
  `W + K` -/
  low : ∀ k ∈ I.G.V.K, ∀ u, 1 ≤ C * eucl (p + (k + planeAt lab Dl q *ᵥ u))

/-- **The definition of `α p̂` at a good source** (tex 4137–4140), from the definition at its label
-/
theorem alphaPin_src {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) {pv : Fin K.d → ℝ} {α C : ℝ}
    (hP : LabGeo D Wf Dl Dq top (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 →
      D.cmpOf (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 ∈ I.G.completeC →
      PinL D Wf Dl Dq hd (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 pv α)
    (hB : PinBd lab Dl (secAtJ I.G j ω) ((rowCastL I.G hd).symm pv) C) :
    Sat13Mix.AlphaPin lab Dl Dq (secAtJ I.G j ω) ((rowCastL I.G hd).symm pv) α C := by
  obtain ⟨h1, h2⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  have h3 := hP h1 h2
  have h0 := h3.ne_zero hd h1
  obtain ⟨⟨u, hu⟩, -⟩ := h3
  have e := early_eq (D := D) (Wf := Wf) h.1
  refine ⟨h0, ⟨_, MixGeo.zU_mem h1
    (secC D Wf Dl (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).2, u, ?_⟩, hB.up, hB.low⟩
  have hl : D.lbl (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 =
      lab (I.G.pr (secAtJ I.G j ω)) := by
    rw [e]; exact D.lbl_codeOf h.1.2
  have hq : (Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc
      (lbase D Wf (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) =
        (Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω) := by
    rw [e]; exact qc_codeOf h.2.2.2.1 hp j
  have h4 : α • (rowCastL I.G hd).symm pv + zU (Dq (D.lbl
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2))
        (secC D Wf Dl (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1).2 =
      vecU I (atl D Wf) D.lbl Dl Dq (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 +
        Mw (Dl (D.lbl (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2))
          (lbase D Wf (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) *ᵥ u := by
    apply (rowCastL I.G hd).injective
    rw [map_add, map_smul, LinearEquiv.apply_symm_apply]
    exact hu
  refine h4.trans ?_
  have h5 : vecU I (atl D Wf) D.lbl Dl Dq
      (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = mixAt lab Dl Dq (secAtJ I.G j ω) := by
    show mixU (Dq (D.lbl _)) (lbase D Wf _) = mixU (Dq (lab _)) _
    rw [hl]; exact mixU_congr _ hq
  have h6 : Mw (Dl (D.lbl (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2))
      (lbase D Wf (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) =
        planeAt lab Dl (secAtJ I.G j ω) := by
    show _ = Mw (Dl (lab _)) _
    rw [hl]; exact Mw_congr _ (congrArg Prod.fst hq)
  rw [h5, h6]

/-- **the dimension of `D̃ + Q'`** (tex 4160: "This projection is injective, since `D̃ ∩ K = S`";
tex 4102–4104), at a point with the facts: `(ℓ + s + 3) + (dim Q - 1)`. -/
theorem PtGeo.finrank_dbAt {q : I.G.Mt} (H : PtGeo Dl Dq top Wst lab q) :
    Module.finrank ℝ (Sat13Mix.dbAt lab Dl Dq q) = dw + 3 + (dq - 1) := by
  set η := lab (I.G.pr q) with hη
  set c := (Dl η).qc q with hc
  set z := zU (Dq η) c with hz
  set v := qCov (Dq η) c with hv
  set r := Sat11Mix.relQ (Dq η) c with hr
  have hr0 : r ≠ 0 := H.rel
  have hdot : ∀ e : Fin dq → ℝ, r ⬝ᵥ ((Dl η).ιQ *ᵥ e) = v ⬝ᵥ e := fun e => by
    rw [hv, qCov, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hv0 : v ≠ 0 := fun h => hr0 (dotProduct_self_eq_zero.1 (by
    have := hdot ((Dq η).lq c)
    rw [h, zero_dotProduct] at this
    exact this))
  have hzd : ∀ e : Fin dq → ℝ, z ⬝ᵥ ((Dl η).ιQ *ᵥ e) = unitS r * (v ⬝ᵥ e) := fun e => by
    rw [← hdot, hz, zU, smul_dotProduct, smul_eq_mul]
  -- the frame of `Q'`
  set R := LinearMap.range (QpM (Dq η) c).mulVecLin with hR
  have hιi : ∀ e, (Dl η).ιQ *ᵥ e = 0 → e = 0 := fun e he => by
    have h1 : (Dl η).Z q *ᵥ cz 0 e 0 = (Dl η).Z q *ᵥ cz 0 0 0 := by rw [Z_cz, Z_cz]; simpa using he
    have h2 := congrArg (fun w => (Dl η).Lm q *ᵥ w) h1
    exact (cz_injective (((Dl η).Lm_Z_mulVec H.fr.1 _).symm.trans
      (h2.trans ((Dl η).Lm_Z_mulVec H.fr.1 _)))).2.1
  have hRd : Module.finrank ℝ R = dq - 1 := by
    rw [hR, LinearMap.finrank_range_of_inj, Module.finrank_fin_fun]
    refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    have h1 : (Dl η).ιQ *ᵥ (perpF' v *ᵥ u) = 0 := by rw [Matrix.mulVec_mulVec]; exact hu
    exact perpF'_injective hv0 ((hιi _ h1).trans (Matrix.mulVec_zero _).symm)
  have hdb : Sat13Mix.dbAt lab Dl Dq q = Sat13Mix.dtAt lab Dl Dq q ⊔ R := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rintro w ⟨hwK, hw0⟩
      obtain ⟨s, hs, e, rfl⟩ := H.qS w hwK
      have h1 : z ⬝ᵥ s = 0 := MixGeo.zU_perp H c hs
      have h2 : v ⬝ᵥ e = 0 := by
        have h3 : z ⬝ᵥ (s + (Dl η).ιQ *ᵥ e) = 0 := hw0
        rw [dotProduct_add, h1, zero_add, hzd] at h3
        exact (mul_eq_zero.1 h3).resolve_left (unitS_pos _).ne'
      obtain ⟨u, hu⟩ := exists_perpF' hv0 h2
      refine Submodule.add_mem_sup (Submodule.mem_sup_left (Submodule.mem_sup_right (H.stab hs)))
        ⟨u, ?_⟩
      show QpM (Dq η) c *ᵥ u = _
      rw [QpM, ← Matrix.mulVec_mulVec]
      exact congrArg _ hu
    · refine le_trans ?_ le_sup_right
      rintro _ ⟨u, rfl⟩
      refine ⟨?_, ?_⟩
      · show QpM (Dq η) c *ᵥ u ∈ _
        rw [QpM, ← Matrix.mulVec_mulVec]; exact H.qK _
      · show z ⬝ᵥ (QpM (Dq η) c *ᵥ u) = 0
        rw [QpM, ← Matrix.mulVec_mulVec, hzd, perpF'_perp, mul_zero]
  have hdis : Sat13Mix.dtAt lab Dl Dq q ⊓ R = ⊥ := by
    rw [eq_bot_iff]
    rintro w ⟨h1, u, hu⟩
    have hu' : w = (Dl η).ιQ *ᵥ (perpF' v *ᵥ u) := by
      rw [Matrix.mulVec_mulVec]; exact hu.symm
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 h1
    obtain ⟨x', hx', _, ⟨u', rfl⟩, h2⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h3 : w = t • (I.G.dev q).1 + Mw (Dl η) q *ᵥ u' + b • mixU (Dq η) q := by
      rw [← hxy, ← h2]; rfl
    have hwK : w ∈ I.G.V.K := hu' ▸ H.qK _
    have ht : t = 0 := by
      have h4 := MixGeo.form_K hwK (I.G.dev q).2
      rw [h3] at h4
      have e1 : I.G.V.Ωf (Mw (Dl η) q *ᵥ u') (I.G.dev q).2 = 0 := MixGeo.Mw_y H u'
      have e2 : I.G.V.Ωf (mixU (Dq η) q) (I.G.dev q).2 = 0 := MixGeo.mixU_y H
      simpa [e1, e2, area_one H.hc] using h4
    have h5 : (Dl η).Z q *ᵥ cz 0 (perpF' v *ᵥ u) 0 = (Dl η).Z q *ᵥ
        cz (b * unitS r) (b • unitS r • (Dq η).lq c) u' := by
      rw [Z_cz, Z_cz, Matrix.mulVec_zero, zero_smul, zero_add, add_zero, ← hu', h3, ht, zero_smul,
        zero_add, MixGeo.mixU_split, MixGeo.zU_eq, smul_add, smul_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul]
      change Mw (Dl η) q *ᵥ u' + ((b * unitS r) • (Dl η).e q +
        b • unitS r • (Dl η).ιQ *ᵥ (Dq η).lq c) = _
      abel
    have h6 := congrArg (fun w => (Dl η).Lm q *ᵥ w) h5
    obtain ⟨h7, h8, -⟩ := cz_injective (((Dl η).Lm_Z_mulVec H.fr.1 _).symm.trans
      (h6.trans ((Dl η).Lm_Z_mulVec H.fr.1 _)))
    have hb : b = 0 := (mul_eq_zero.1 h7.symm).resolve_right (unitS_pos _).ne'
    rw [hu', h8, hb, zero_smul, Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  have h9 := Submodule.finrank_sup_add_finrank_inf_eq (Sat13Mix.dtAt lab Dl Dq q) R
  rw [hdis, finrank_bot, add_zero, hRd, Sat13Mix.finrank_dtAt (lab := lab) (Dq := Dq) H.hc H.fr.1
    H.fr.2.1 (Mw_injective _ H.fr.1)] at h9
  rw [hdb, h9]

/-- at `ℓ = 0` the columns `sCol` lie in `S(η)` and do not depend on the point of the section -/
theorem MixGeo.sCol_mem {D₁ : I.CoordData dw dq} {D₂ : CDQ.CoordDataQ D₁ dq'}
    {W : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {η : Measure (unitAreaLocus A)}
    {q : I.G.Mt} (H : MixGeo D₁ D₂ W top η q) (ht : top) (k : Fin dw) :
    ∃ r : ℝ, (D₁.A q).col k = sCol D₁ q k + r • (I.G.dev q).2 ∧ sCol D₁ q k ∈ I.relStab η := by
  have h1 : (D₁.A q).col k ∈ LinearMap.range (Mw D₁ q).mulVecLin := by
    refine ⟨Pi.single k.succ 1, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
    rfl
  obtain ⟨s, hs, y', hy', hsy⟩ := Submodule.mem_sup.1 (H.top0 ht h1)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy'
  have h2 : I.G.V.Ωf ((D₁.A q).col k) (I.G.dev q).1 = -r := by
    rw [← hsy, map_add, LinearMap.add_apply, MixGeo.form_K (I.relStab_le_K η hs), map_smul,
      LinearMap.smul_apply, StratumInputs.Ωf_anti I, area_one H.hc]
    simp
  have h3 : sCol D₁ q k = s := by
    rw [sCol, h2, ← hsy, neg_smul]; abel
  exact ⟨r, by rw [h3]; exact hsy.symm, h3 ▸ hs⟩

/-- **the frames of `S + ℝ z₀` of two labels on one enlarged section are the same** (`ℓ = 0`; tex
4281–4288, 4432–4433) -/
theorem SL_eq {a a' : ℕ × (atl D Wf).𝒜} (H : LabGeo D Wf Dl Dq top a) (ht : top)
    (h : secC D Wf Dl a = secC D Wf Dl a') :
    SL D Wf Dl Dq hd a = SL D Wf Dl Dq hd a' := by
  have h1 : D.lbl a.2 = D.lbl a'.2 := congrArg Prod.fst h
  have h2 : zL D Wf Dl Dq hd a = zL D Wf Dl Dq hd a' := by
    unfold zL; rw [h1, h]
  have hq : (Dl (D.lbl a.2)).qc (lbase D Wf a) = (Dl (D.lbl a.2)).qc (lbase D Wf a') := by
    have := congrArg Prod.snd h
    simpa only [secC, ← h1] using this
  have hcp : I.G.comp (lbase D Wf a) = I.G.comp (lbase D Wf a') := congrArg Prod.fst hq
  have h3 : ∀ k, sCol (Dl (D.lbl a.2)) (lbase D Wf a) k =
      sCol (Dl (D.lbl a'.2)) (lbase D Wf a') k := fun k => by
    rw [← h1]
    have H' := MixGeo.congr H hq
    obtain ⟨r, e1, m1⟩ := MixGeo.sCol_mem H ht k
    obtain ⟨r', e2, m2⟩ := MixGeo.sCol_mem H' ht k
    rw [← (Dl (D.lbl a.2)).const_A _ _ hcp, ← I.G.comp_fiber _ _ hcp, e1] at e2
    -- both `K`-parts of the same vector
    have h4 : (r - r') • (I.G.dev (lbase D Wf a)).2 =
        sCol (Dl (D.lbl a.2)) (lbase D Wf a') k - sCol (Dl (D.lbl a.2)) (lbase D Wf a) k := by
      have := e2
      rw [sub_smul, sub_eq_sub_iff_add_eq_add, add_comm, this, add_comm]
    have h5 : r - r' = 0 := by
      have h6 := MixGeo.form_K (Submodule.sub_mem _ (I.relStab_le_K _ m2) (I.relStab_le_K _ m1))
        (I.G.dev (lbase D Wf a)).1
      rw [← h4, map_smul, LinearMap.smul_apply, StratumInputs.Ωf_anti I, area_one H.hc] at h6
      have h7 : r' - r = 0 := by simpa using h6
      linarith
    rw [h5, zero_smul] at h4
    exact (sub_eq_zero.1 h4.symm).symm
  unfold SL
  rw [h2]
  simp only [h3]

end Src

section SrcMeas

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
  (Pc : CaseParam.PCoord I (Lbl I) dw dq) {lq : Lbl I → I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ}
  (hlq : Measurable fun x : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) => lq x.1 x.2)
  (Bq : Lbl I → Matrix (Fin dq) (Fin (dq - 1)) ℝ)
  {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

lemma measurable_ofC {β : Type*} [MeasurableSpace β]
    {f : Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ)) → β} (hf : Measurable f) :
    Measurable (ofC D Wf Pc.D f) := hf.comp (measurable_secC D Wf Pc)

lemma measurable_mixFtU :
    Measurable (mixFt I.G (atl D Wf) hd (mvU I (atl D Wf) D.lbl Pc.D (DmL Pc.D lq hlq Bq) hd)) := by
  refine Measurable.of_eval_matrix _ fun r k => ?_
  refine Fin.lastCases ?_ (fun i => ?_) k
  · simp only [mixFt, StageMixedV7.snocCol, Matrix.of_apply, Fin.snoc_last]
    exact (measurable_pi_apply r).comp (measurable_mvU (atl D Wf) Pc hlq hd D.measurable_lbl)
  · simp only [mixFt, StageMixedV7.snocCol, Matrix.of_apply, Fin.snoc_castSucc]
    exact (measurable_coneMatK I.G (atl D Wf) hd).eval_matrix

lemma measurable_ofP {β : Type*} [MeasurableSpace β]
    {f : (Lbl I × (I.G.Cmp × (Fin I.G.V.dV → ℝ))) × Matrix (Fin K.d) (Fin K.d) ℝ → β}
    (hf : Measurable f) :
    Measurable (ofP D Wf Pc.D (DmL Pc.D lq hlq Bq) hd f) :=
  hf.comp ((measurable_secC D Wf Pc).prodMk
    (measurable_projM.comp (measurable_mixFtU D Wf Pc hlq Bq hd)))

end SrcMeas

/-! ## 7. The retained set for the incidence estimate -/

open Classical in
/-- the density constant of the enlarged plaques over a compact set (it exists,
`Sat10Inc.exists_outerConstE`; tex 2280–2305) -/
noncomputable def outC {D : AtlasData I.G lab Wst p} (E : EnlIn D) (C : Set
  (unitAreaLocus A)) : ℝ≥0∞ :=
  if h : ∃ c₀ : ℝ≥0∞, c₀ ≠ ∞ ∧ OuterConstE E C c₀ then h.choose else 0

lemma outC_spec (I7 : Sec7Inputs I.G) (GD : GeomData I) (hι : SecIotaBdd I.G)
    {D : AtlasData I.G lab Wst p} (E : EnlIn D) {C : Set (unitAreaLocus A)} (hC : IsCompact C) :
    OuterConstE E C (outC E C) := by
  have h := exists_outerConstE I7 GD hι E hC
  rw [outC, dite_eq_left h]; exact h.choose_spec.2

open Classical in
/-- the bound of the terminal first rows over a compact set (it exists, `Sat10Inc.exists_termBound`;
tex 3658–3663) -/
noncomputable def rowBd (I : StratumInputs 𝔐 μ) (C' : Set (unitAreaLocus A)) : ℝ :=
  if h : ∃ R : ℝ, 0 ≤ R ∧ ∀ ω ∈ C', ω ∈ μ.support → ‖toE I.G.V.dV (rows I.G 0 ω).1‖ ≤ R then
    h.choose else 0

lemma rowBd_spec (GD : GeomData I) {C' : Set (unitAreaLocus A)} (hC : IsCompact C') :
    ∀ ω ∈ C', ω ∈ μ.support → ‖toE I.G.V.dV (rows I.G 0 ω).1‖ ≤ rowBd I C' := by
  have h := exists_termBound GD hC
  rw [rowBd, dite_eq_left h]; exact h.choose_spec.2

/-- **Data for the data `Sat11Mix.EnlRet` of the retained set** (tex 3651–3673, 4111–4132,
4408–4416) when the retained sources are good (`SrcGood`): gone are `hP`, `hfr` (C), `hTv`, and the
constants `c₀, hc₀` and `R, hR` (G), which are constructed for the compact sets `C`, `C'` (`outC`,
`rowBd`).  Classes: `hLc` (C), `hC` (C), `hcpt` (C), `hC'` (C), `hsrc` (C), `hδ0` (C), `hfar` (C),
`hCinc` (C). -/
structure EnlRet0 (D : AtlasData I.G lab Wst p)
    (Dl : Measure (unitAreaLocus A) → I.CoordData dw dq) {dq' : ℕ}
    (Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq')
    (hme : Measurable (eMix lab Dl Dq)) (Ret : ℕ → ℕ → Set (unitAreaLocus A)) (C₁ Cinc : ℝ) where
  Lc : ℝ
  hLc : 0 < Lc
  C : Set (unitAreaLocus A)
  hC : IsCompact C
  hcpt : ∀ N j, ∀ ω ∈ Ret N j, SL2.aSL (-(j : ℝ)) • ω ∈ C
  C' : Set (unitAreaLocus A)
  hC' : IsCompact C'
  hsrc : ∀ N j, ∀ ω ∈ Ret N j, ω ∈ C'
  δ : ℝ
  hδ0 : 0 < δ
  hfar : ∀ N j, ∀ ω ∈ Ret N j, Sat12Mix.TermFar lab Dl Dq δ ω
  hCinc : outC (enlMix D Dl Dq hme hLc) C *
    ENNReal.ofReal ((Lc / D.L) ^ p * (Lc * (1 + 1)⁻¹))⁻¹ *
    ((p + 1 + 1 : ℕ) : ℝ≥0∞) * volume (Metric.closedBall (0 : Ep (p + 1)) (rowBd I C')) *
      ENNReal.ofReal (δ⁻¹ * C₁) ≤ ENNReal.ofReal Cinc

/-- the retained set `EnlRet` from good retained sources -/
noncomputable def EnlRet0.toRet (I7 : Sec7Inputs I.G) (GD : GeomData I) (hι : SecIotaBdd I.G)
    {D : AtlasData I.G lab Wst p}
    {Dl : Measure (unitAreaLocus A) → I.CoordData dw dq} {dq' : ℕ}
    {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'}
    {hme : Measurable (eMix lab Dl Dq)} {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {C₁ Cinc : ℝ}
    (E : EnlRet0 D Dl Dq hme Ret C₁ Cinc) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {top : Prop} (hg : ∀ N j, ∀ ω ∈ Ret N j, ω ∈ SrcGood Dl Dq top Wst lab j) :
    EnlRet D Wf Dl Dq hme Ret C₁ Cinc :=
  { E with
    hsrc := fun N j ω hω => ⟨(hg N j ω hω).2.1, E.hsrc N j ω hω⟩
    hP := fun N j ω hω => (hg N j ω hω).2.2.1
    hfr := fun N j ω hω => (hg N j ω hω).2.2.2.1.fr
    hTv := fun N j ω hω => (hg N j ω hω).2.2.2.2.1
    c₀ := outC (enlMix D Dl Dq hme E.hLc) E.C
    hc₀ := outC_spec I7 GD hι _ E.hC
    R := rowBd I E.C'
    hR := rowBd_spec GD E.hC' }

end Sat14Mix
end RationalBilliards
