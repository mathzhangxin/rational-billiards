/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.CosetSections
import RationalBilliards.Sec07_Leaves.NullSetsCountingLift

/-!
# Plaques along planes that depend on the larger coset

Tex 4111–4132: the enlarged plane is `D̃ = span(D, v̂ + z₀)`; "By Lemma 7.14 there is section
volume in `D̃` at fixed `y` and fixed enlarged coset"; the line depends on the enlarged coset of
the point.  The atlas `GeomAtlas.AtlasData` has planes that depend on the component and the label
only.  Here:

* `EnlIn`: a direction `e q` in section coordinates for every point `q` of the marked cover (Borel;
  for the paper the section vector of `v̂ + z₀` at the larger coset of `q`) and the side `L` of the
  enlarged cubes;
* `EnlIn.frE`, `rd`: the frame of the stage plane completed by the normalized residual of `e q`,
  and the reading of a point by the grid cubes of this frame.  The label of a plaque records its
  component, base point, frame, ergodic label and direction, so its cube is a function of the label
  (`EnlIn.ev`);
* `EnlFacts`: what is needed of a label `η`: section volume along `W_η + ℝ e` on almost every
  larger coset (`CosetSec.SecAtQ`, Lemmas 7.14 and 7.16), the direction is a function of the larger
  coset, and it is not in the stage plane;
* `EnlFacts.rectS`: **Lemma 7.4 for the enlarged plaques**, on the counting lift of the label;
The disintegration of the earlier laws along the enlarged sections (tex 3658–3673, 4408–4416) is
`Sat10IncEnlLaw.exists_outerConstE`; the box charts are in `Sat10IncEnlBox`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts StratumDisc2 StageChartsV2 PlaqueLabel

/-! ## Completing a frame -/

section Frame

variable {n p : ℕ}

/-- the residual of `e` with respect to the frame `f` -/
noncomputable def resid (f : Fin p → Fin n → ℝ) (e : Fin n → ℝ) : Fin n → ℝ :=
  e - ∑ k, (f k ⬝ᵥ e) • f k

/-- the inverse Euclidean length of the residual (`0` if the residual is `0`) -/
noncomputable def rinv (f : Fin p → Fin n → ℝ) (e : Fin n → ℝ) : ℝ :=
  (Real.sqrt (resid f e ⬝ᵥ resid f e))⁻¹

/-- the frame completed by the normalized residual -/
noncomputable def frPlus (f : Fin p → Fin n → ℝ) (e : Fin n → ℝ) : Fin (p + 1) → Fin n → ℝ :=
  Fin.snoc (α := fun _ => Fin n → ℝ) f (rinv f e • resid f e)

@[simp] lemma frPlus_castSucc (f : Fin p → Fin n → ℝ) (e : Fin n → ℝ) (k : Fin p) :
    frPlus f e k.castSucc = f k := by simp [frPlus]

@[simp] lemma frPlus_last (f : Fin p → Fin n → ℝ) (e : Fin n → ℝ) :
    frPlus f e (Fin.last p) = rinv f e • resid f e := by simp [frPlus]

lemma dot_resid {f : Fin p → Fin n → ℝ} (horth : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0)
    (e : Fin n → ℝ) (k : Fin p) : f k ⬝ᵥ resid f e = 0 := by
  rw [resid, dotProduct_sub, dot_lc horth, sub_self]

lemma resid_ne_zero {f : Fin p → Fin n → ℝ} {e : Fin n → ℝ}
    (he : e ∉ Submodule.span ℝ (range f)) : resid f e ≠ 0 := by
  intro h
  apply he
  rw [resid, sub_eq_zero] at h
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

lemma sqrt_resid_pos {f : Fin p → Fin n → ℝ} {e : Fin n → ℝ} (h : resid f e ≠ 0) :
    0 < Real.sqrt (resid f e ⬝ᵥ resid f e) := by
  refine Real.sqrt_pos.2 (lt_of_le_of_ne (dotProduct_self_nonneg _) fun h0 => h ?_)
  exact dotProduct_self_eq_zero.1 h0.symm

theorem frPlus_orth {f : Fin p → Fin n → ℝ}
    (horth : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0) {e : Fin n → ℝ} (h : resid f e ≠ 0) :
    ∀ k l, frPlus f e k ⬝ᵥ frPlus f e l = if k = l then 1 else 0 := by
  have h0 := sqrt_resid_pos h
  have h1 : resid f e ⬝ᵥ resid f e = Real.sqrt (resid f e ⬝ᵥ resid f e) ^ 2 :=
    (Real.sq_sqrt (dotProduct_self_nonneg _)).symm
  intro k l
  refine Fin.lastCases ?_ (fun k => ?_) k <;> refine Fin.lastCases ?_ (fun l => ?_) l
  · simp only [frPlus_last, smul_dotProduct, dotProduct_smul, smul_eq_mul, ite_true, rinv]
    rw [h1]
    field_simp
    simp
  · simp only [frPlus_last, frPlus_castSucc, smul_dotProduct, smul_eq_mul]
    rw [dotProduct_comm, dot_resid horth, mul_zero, ite_eq_right (Fin.castSucc_lt_last l).ne']
  · simp only [frPlus_last, frPlus_castSucc, dotProduct_smul, smul_eq_mul]
    rw [dot_resid horth, mul_zero, ite_eq_right (Fin.castSucc_lt_last k).ne]
  · simp only [frPlus_castSucc, horth, Fin.castSucc_inj]

/-- the completed frame spans the plane enlarged by `e` -/
theorem frPlus_mem {f : Fin p → Fin n → ℝ} {e : Fin n → ℝ} {W : Submodule ℝ (Fin n → ℝ)}
    (hf : ∀ k, f k ∈ W) (k : Fin (p + 1)) : frPlus f e k ∈ W ⊔ Submodule.span ℝ {e} := by
  refine Fin.lastCases ?_ (fun k => ?_) k
  · rw [frPlus_last]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self e)) (Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.mem_sup_left (hf k))))
  · rw [frPlus_castSucc]; exact Submodule.mem_sup_left (hf k)

lemma measurable_resid {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Fin p → Fin n → ℝ}
    {e : Ω → Fin n → ℝ} (hf : Measurable f) (he : Measurable e) :
    Measurable fun x => resid (f x) (e x) := by
  have hfk : ∀ k j, Measurable fun x => f x k j := fun k j =>
    (measurable_pi_apply j).comp ((measurable_pi_apply k).comp hf)
  have hej : ∀ j, Measurable fun x => e x j := fun j => (measurable_pi_apply j).comp he
  refine measurable_pi_iff.2 fun i => ?_
  have h : (fun x => resid (f x) (e x) i) =
      fun x => e x i - ∑ k, (∑ j, f x k j * e x j) * f x k i := by
    funext x; simp [resid, dotProduct]
  rw [h]
  exact (hej i).sub (Finset.measurable_fun_sum _ fun k _ =>
    (Finset.measurable_fun_sum _ fun j _ => (hfk k j).mul (hej j)).mul (hfk k i))

lemma measurable_rinv {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Fin p → Fin n → ℝ}
    {e : Ω → Fin n → ℝ} (hf : Measurable f) (he : Measurable e) :
    Measurable fun x => rinv (f x) (e x) := by
  have h : Continuous fun v : Fin n → ℝ => Real.sqrt (v ⬝ᵥ v) :=
    Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id)
  have h1 : Measurable fun x => Real.sqrt (resid (f x) (e x) ⬝ᵥ resid (f x) (e x)) :=
    h.measurable.comp (measurable_resid hf he)
  exact h1.inv

lemma measurable_frPlus {Ω : Type*} [MeasurableSpace Ω] {f : Ω → Fin p → Fin n → ℝ}
    {e : Ω → Fin n → ℝ} (hf : Measurable f) (he : Measurable e) :
    Measurable fun x => frPlus (f x) (e x) := by
  refine measurable_pi_iff.2 fun k => ?_
  refine Fin.lastCases ?_ (fun k => ?_) k
  · simp only [frPlus_last]
    exact (measurable_rinv hf he).smul (measurable_resid hf he)
  · simp only [frPlus_castSucc]
    exact (measurable_pi_apply k).comp hf

/-! Joint measurability of the cube coordinates in the frame. -/

lemma measurable_zf_joint {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Fin p → Fin n → ℝ}
    {w : Ω → Fin n → ℝ} (hF : Measurable F) (hw : Measurable w) (L : ℝ) :
    Measurable fun x => zf (F x) L (w x) := by
  refine measurable_pi_iff.2 fun k => measurable_fract.comp ?_
  have hc : Continuous fun y : (Fin p → Fin n → ℝ) × (Fin n → ℝ) => y.1 k ⬝ᵥ y.2 :=
    ((continuous_apply k).comp continuous_fst).dotProduct continuous_snd
  exact (hc.measurable.comp (hF.prodMk hw)).div_const _

lemma measurable_sh_joint {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Fin p → Fin n → ℝ}
    {t : Ω → Fin p → ℝ} (hF : Measurable F) (ht : Measurable t) (L : ℝ) :
    Measurable fun x => sh (F x) L (t x) := by
  have h : Continuous fun y : (Fin p → Fin n → ℝ) × (Fin p → ℝ) => sh y.1 L y.2 := by
    unfold sh; fun_prop
  exact h.measurable.comp (hF.prodMk ht)

lemma measurable_w0f_joint {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Fin p → Fin n → ℝ}
    {w : Ω → Fin n → ℝ} (hF : Measurable F) (hw : Measurable w) (L : ℝ) :
    Measurable fun x => w0f (F x) L (w x) :=
  hw.sub (measurable_sh_joint hF (measurable_zf_joint hF hw L) L)

lemma w0f_add_sh (F : Fin p → Fin n → ℝ) (L : ℝ) (w : Fin n → ℝ) :
    w0f F L w + sh F L (zf F L w) = w := by simp [w0f, sh]

end Frame

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-! ## The enlarged plaques -/

section Enl

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **The data of the enlarged plaques** over the atlas `D` of the stage planes: the added
direction in section coordinates (D; tex 4111–4117) and the side of the enlarged cubes (D; tex
2942) -/
structure EnlIn (D : AtlasData I.G lab Wst p) where
  e : I.G.Mt → Fin (I.G.V.dV - 1) → ℝ
  he : Measurable e
  L : ℝ
  hL : 0 < L

/-- the labels of the enlarged plaques: code of the component, base point of the cube, frame, code
of the ergodic label, direction -/
abbrev ELab (I : StratumInputs 𝔐 μ) (p : ℕ) : Type :=
  ℝ × (Fin (I.G.V.dV - 1) → ℝ) × (Fin (p + 1) → Fin (I.G.V.dV - 1) → ℝ) × ℝ ×
    (Fin (I.G.V.dV - 1) → ℝ)

namespace EnlIn

variable {D : AtlasData I.G lab Wst p} (E : EnlIn D)

/-- the frame of the enlarged plane at a point -/
noncomputable def frE (q : I.G.Mt) : Fin (p + 1) → Fin (I.G.V.dV - 1) → ℝ :=
  frPlus (D.frq q) (E.e q)

lemma measurable_frE : Measurable E.frE := measurable_frPlus D.measurable_frq E.he

/-- the reading of a point: the label of its enlarged plaque and its cube coordinate -/
noncomputable def rd (q : I.G.Mt) : ELab I p × (Fin (p + 1) → ℝ) :=
  ((cmpCode I.G D.hstd (I.G.comp q),
    w0f (E.frE q) E.L (D.wq q), E.frE q, D.LC.code (lab (I.G.pr q)),
    E.e q), zf (E.frE q) E.L (D.wq q))

lemma measurable_rd : Measurable E.rd := by
  have h1 := E.measurable_frE
  have h2 := D.measurable_wq
  exact (((measurable_cmpCode I.G D.hstd).comp I.G.measurable_comp).prodMk
    ((measurable_w0f_joint h1 h2 E.L).prodMk (h1.prodMk ((D.LC.hcode.comp
      (D.hlab.comp I.G.pr_cont.measurable)).prodMk E.he)))).prodMk (measurable_zf_joint h1 h2 E.L)

/-- the component of a label -/
noncomputable def cmpL (v : ELab I p) : I.G.Cmp := cmpDec I.G D.hstd D.b₀ v.1

/-- the point of the enlarged plaque `v` with cube coordinate `z` -/
noncomputable def ev (y : ELab I p × (Fin (p + 1) → ℝ)) : I.G.Mt :=
  I.G.Φ (cmpDec I.G D.hstd D.b₀ y.1.1) (y.1.2.1 + sh y.1.2.2.1 E.L y.2)

lemma measurable_ev : Measurable E.ev := by
  refine D.hj.comp (((measurable_cmpDec I.G D.hstd D.b₀).comp
    (measurable_fst.comp measurable_fst)).prodMk ?_)
  have h1 : Measurable fun y : ELab I p × (Fin (p + 1) → ℝ) => y.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have h2 : Measurable fun y : ELab I p × (Fin (p + 1) → ℝ) => y.1.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact h1.add (measurable_sh_joint h2 measurable_snd E.L)

lemma Φ_wq (D : AtlasData I.G lab Wst p) {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) :
    I.G.Φ (I.G.comp q) (D.wq q) = q := (winv_spec I.G D.b₀ hq).2

/-- a complete point is the point of its enlarged plaque with its cube coordinate -/
theorem ev_rd {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) : E.ev (E.rd q) = q := by
  show I.G.Φ (cmpDec I.G D.hstd D.b₀ (cmpCode I.G D.hstd (I.G.comp q)))
    (w0f (E.frE q) E.L (D.wq q) + sh (E.frE q) E.L (zf (E.frE q) E.L (D.wq q))) = q
  rw [cmpDec_cmpCode, w0f_add_sh, Φ_wq D hq]

end EnlIn

/-- **What the enlarged plaques need of a label `η`** (tex 4111–4124): a probability measure that
labels itself; section volume along the enlarged planes on almost every larger coset (Lemmas 7.14
and 7.16), for some coordinate data and a direction `ε` that is a function of the larger coset and
agrees with `E.e` at almost every point; the direction is not in the stage plane, whose dimension
is `p` -/
def EnlFacts {D : AtlasData I.G lab Wst p} (E : EnlIn D) (η : Measure (unitAreaLocus A)) : Prop :=
  IsProbabilityMeasure η ∧ (∀ᵐ x ∂η, lab x = η) ∧
    ∃ (dw dq : ℕ) (Dl : I.CoordData dw dq)
      (ε : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ),
      CosetSec.SecAtQ Dl (CosetSec.Wsup (Wst η) ε) η ∧
      ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC →
        E.e q = ε (Dl.qc q) ∧ E.e q ∉ Wst η (I.G.comp q) ∧
          Module.finrank ℝ (Wst η (I.G.comp q)) = p

/-- **Lemma 7.4 for the enlarged plaques** (tex 2280–2305, 4117–4126): on the counting lift of the
label, given the enlarged plaque the cube coordinate is uniform -/
theorem EnlFacts.rectS (I7 : Sec7Inputs I.G) {D : AtlasData I.G lab Wst p} {E : EnlIn D}
    {η : Measure (unitAreaLocus A)} (h : EnlFacts E η) : RectS (liftC I.G η) E.rd := by
  obtain ⟨hη, hlabη, dw, dq, Dl, ε, hsec, hpts⟩ := h
  refine rectS_lift I7 η E.hL.ne' E.measurable_rd fun β κ' hβ hdis => ?_
  have := I.isLocallyFiniteMeasure_lift I7 η
  -- one conull set of points of the lift
  have hall : ∀ᵐ q ∂(I.G.lift η), lab (I.G.pr q) = η ∧ (I.G.comp q ∈ I.G.completeC →
      E.e q = ε (Dl.qc q) ∧ E.e q ∉ Wst η (I.G.comp q) ∧
        Module.finrank ℝ (Wst η (I.G.comp q)) = p) :=
    (StratumCharts.ae_lift_of_ae I.G η hlabη).and hpts
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
  have hleafN : ∀ᵐ b ∂β, κ' b N = 0 := by
    rw [hdis.measure_eq _ hNm] at hN0
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf _ hNm)).1 hN0
  filter_upwards [hsec β κ' hβ hdis, hleafN, Cover.ae_isLocallyFiniteMeasure_leaf I7 η hdis] with
    b h1 h2 h4 hb _
  obtain ⟨νa, θa, hd, hflat⟩ := h1 hb
  have h4' : IsLocallyFiniteMeasure (I.G.secLeaf κ' b) := by
    have := h4
    exact Cover.secLeaf_isLocallyFiniteMeasure I7 hb
  have hθN : ∀ᵐ a ∂νa, θa a (I.G.Φ b ⁻¹' N) = 0 := by
    have h5 : I.G.secLeaf κ' b (I.G.Φ b ⁻¹' N) = 0 := by
      rw [← Measure.map_apply (I.G.measurable_Φ b) hNm, I.G.map_secLeaf I7 hdis hb]; exact h2
    rw [hd.measure_eq _ (I.G.measurable_Φ b hNm)] at h5
    exact (lintegral_eq_zero_iff (hd.measurable_leaf _ (I.G.measurable_Φ b hNm))).1 h5
  refine ⟨_, inferInstance, νa, θa, hd.measurable_leaf, hd.measure_eq, ?_⟩
  filter_upwards [hflat, hθN, F77.ae_isLocallyFiniteMeasure_leaf' hd] with a ha1 ha2 ha3 ha0
  -- almost every point of the leaf is good and in the larger coset `a`
  have hcos : ∀ᵐ w ∂(θa a), CosetSec.qpS Dl b w = a := by
    have h6 := hd.fiber a {a}ᶜ (measurableSet_singleton a).compl (by simp)
    exact ae_iff.2 h6
  have hgood : ∀ᵐ w ∂(θa a), lab (I.G.pr (I.G.Φ b w)) = η ∧
      E.e (I.G.Φ b w) = ε (b, a) ∧ ε (b, a) ∉ Wst η b ∧ Module.finrank ℝ (Wst η b) = p := by
    filter_upwards [hcos, measure_eq_zero_iff_ae_notMem.1 ha2] with w hw1 hw2
    have h7 := not_not.1 fun h => hw2 (hNsub h)
    have hc : I.G.comp (I.G.Φ b w) = b := I.G.comp_Φ b hb w
    obtain ⟨h8, h9, h10⟩ := h7.2 (by rw [hc]; exact hb)
    rw [hc] at h9 h10
    have h11 : E.e (I.G.Φ b w) = ε (b, a) := by
      rw [h8, CosetSec.qc_Φ Dl hb w, hw1]
    exact ⟨h7.1, h11, h11 ▸ h9, h10⟩
  have hne : (ae (θa a)).NeBot := ae_neBot.2 ha0
  obtain ⟨w₁, -, -, hnot, hdim⟩ := hgood.exists
  have hspan := D.F.span η b hdim
  have hres : resid (D.F.fr η b) (ε (b, a)) ≠ 0 := resid_ne_zero (by rw [hspan]; exact hnot)
  have horth := frPlus_orth (D.F.orth η b) hres
  refine ⟨inferInstance, frPlus (D.F.fr η b) (ε (b, a)),
    fun w0 => (cmpCode I.G D.hstd b, w0, frPlus (D.F.fr η b) (ε (b, a)), D.LC.code η, ε (b, a)),
    horth, measurable_const.prodMk (measurable_id.prodMk measurable_const), fun t => ?_, ?_⟩
  · refine ha1.map_add_eq ?_
    show sh _ E.L t ∈ Wst η b ⊔ Submodule.span ℝ {ε (b, a)}
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_)
    exact frPlus_mem (fun k => by rw [← hspan]; exact Submodule.subset_span ⟨k, rfl⟩) k
  · filter_upwards [hgood] with w ⟨hw1, hw2, _⟩
    have hc : I.G.comp (I.G.Φ b w) = b := I.G.comp_Φ b hb w
    have hcq : I.G.comp (I.G.Φ b w) ∈ I.G.completeC := by rw [hc]; exact hb
    have hwq : D.wq (I.G.Φ b w) = w := D.wq_eq hcq (by rw [hc])
    have hfr : E.frE (I.G.Φ b w) = frPlus (D.F.fr η b) (ε (b, a)) := by
      simp only [EnlIn.frE, AtlasData.frq, hw1, hc, hw2]
    simp only [EnlIn.rd, hfr, hwq, hc, hw1, hw2]

end Enl

end Sat10Inc
end RationalBilliards
