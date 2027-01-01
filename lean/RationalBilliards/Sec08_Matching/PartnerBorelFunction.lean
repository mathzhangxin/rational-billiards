/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.ProjectionBorel

/-!
# The corrected partner as one Borel function of the pair and the source

Paper, tex 3063–3150.  The partner of tex 3126–3141 solved explicitly in matrices:

* `relFr`: a frame of `Q`; `PYB`: the projection `P_Y` of the pair and the matrix `T`;
  `hBm`: the graph operator `h = (H + Δ) π_D`;
* `vB`: `x + v₀ = (1 - T⁻¹ P_Y T h)⁻¹ x`; `PhiB`: the cube coordinate of
  `(x + v₀) / Ω(x + v₀, y')` on the partner's plaque;
* `measurable_PhiB`: it is Borel in (label of the source, cube coordinate, label of the partner);
* `corrOps_B`, `exists_PYB_le`, `exists_partner_B`: it is the partner of `Partner`.
-/

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat15Com

open MixedCase Dynamics Moduli Thm18 GeomAtlas Sat11Com StratumCharts StageChartsV2 Sat14Disc
open StageTestsV4 StageCodingV3 Sat10Len Sat13Disc Sat10Rel Sat14Com
open Thm18.Cover Thm18.Cover.FlatBundle

section Mat

variable (V : VModel) {q : ℕ}

/-- a frame of `Q = K ∩ S^⊥` -/
noncomputable def relFr (F : Matrix (Fin V.dV) (Fin q) ℝ) : Matrix (Fin V.dV) (Fin V.r) ℝ :=
  LinearMap.toMatrix' (V.adapt.symm.toLinearMap ∘ₗ LinearMap.inr ℝ (Fin V.N → ℝ) (Fin V.r → ℝ)) *
    (1 - pM (sM V F))

/-- the columns of a label frame after the first: a frame of the directions of the plaque -/
def tailM {p : ℕ} (F : Matrix (Fin V.dV) (Fin (p + 1)) ℝ) : Matrix (Fin V.dV) (Fin p) ℝ :=
  Matrix.of fun i k => F i k.succ

/-- the row `Ω(·, w)` -/
noncomputable def omR (w : Fin V.dV → ℝ) : Fin V.dV → ℝ := fun i => V.Ωf (Pi.single i 1) w

/-- the matrix of `π_D` in the coefficients of the frame -/
noncomputable def coFm (F : Matrix (Fin V.dV) (Fin q) ℝ) : Matrix (Fin q) (Fin V.dV) ℝ :=
  (annL V F F)⁻¹ * ((absM V F).transpose * LinearMap.toMatrix' V.absP +
    (pM (sM V F) * relM V F).transpose * LinearMap.toMatrix' (relP V))

variable {V}

lemma omR_dot (v w : Fin V.dV → ℝ) : omR V w ⬝ᵥ v = V.Ωf v w := by
  have h1 : v = ∑ i, v i • (Pi.single i 1 : Fin V.dV → ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h1]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

lemma omR_eq (w : Fin V.dV → ℝ) : omR V w =
    ((LinearMap.toMatrix' V.absP).transpose * V.J * LinearMap.toMatrix' V.absP) *ᵥ w := by
  refine eq_of_dot fun e => ?_
  rw [dotProduct_comm, omR_dot, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    vecMul_transpose, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

lemma coFm_mulVec (F : Matrix (Fin V.dV) (Fin q) ℝ) (v : Fin V.dV → ℝ) :
    coFm V F *ᵥ v = coF F v := by
  show _ = (annL V F F)⁻¹ *ᵥ (fun i => annB V F (Pi.single i 1) v)
  rw [coFm, ← mulVec_mulVec]
  congr 1
  refine eq_of_dot fun e => ?_
  have h1 : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin q) ℝ) (w : Fin n → ℝ),
      e ⬝ᵥ (M.transpose *ᵥ w) = (M *ᵥ e) ⬝ᵥ w := fun M w => by
    rw [dotProduct_mulVec, vecMul_transpose]
  rw [← annB_single, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, h1, h1,
    LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, absM_mulVec, ← mulVec_mulVec,
    relM_mulVec, ← prS_eq]
  rfl

lemma relP_relFr (F : Matrix (Fin V.dV) (Fin q) ℝ) (c : Fin V.r → ℝ) :
    V.absP (relFr V F *ᵥ c) = 0 ∧ relP V (relFr V F *ᵥ c) = c - prR (sM V F) c := by
  have h1 : relFr V F *ᵥ c = V.adapt.symm (0, c - prR (sM V F) c) := by
    rw [relFr, ← mulVec_mulVec, one_sub_pM, LinearMap.toMatrix'_mulVec]; rfl
  rw [h1]
  constructor
  · show (V.adapt (V.adapt.symm _)).1 = 0
    rw [LinearEquiv.apply_symm_apply]
  · show (V.adapt (V.adapt.symm _)).2 = _
    rw [LinearEquiv.apply_symm_apply]

/-- `relFr` is a frame of `Q` -/
lemma range_relFr (F : Matrix (Fin V.dV) (Fin q) ℝ) (w : Fin V.dV → ℝ) :
    w ∈ relQ V F ↔ ∃ c, relFr V F *ᵥ c = w := by
  have hS : ∀ c, V.absP (F *ᵥ c) = 0 → ∃ e, relP V (F *ᵥ c) = sM V F *ᵥ e := fun c hc => by
    have h1 : absM V F *ᵥ c = 0 := by rw [absM_mulVec]; exact hc
    obtain ⟨c', hc'⟩ := (ker_eq_range (absM V F) c).1 h1
    exact ⟨c', by rw [sM, ← mulVec_mulVec, ← hc', relM_mulVec]⟩
  have hS' : ∀ e, ∃ c, V.absP (F *ᵥ c) = 0 ∧ relP V (F *ᵥ c) = sM V F *ᵥ e := fun e =>
    ⟨(1 - pM (absM V F).transpose) *ᵥ e, by
      rw [← absM_mulVec]; exact (ker_eq_range (absM V F) _).2 ⟨e, rfl⟩, by
      rw [sM, ← mulVec_mulVec, relM_mulVec]⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨relP V w, ?_⟩
    obtain ⟨a1, a2⟩ := relP_relFr F (relP V w)
    have h3 : prR (sM V F) (relP V w) = 0 := by
      obtain ⟨⟨e, he⟩, -⟩ := prR_split (sM V F) (relP V w)
      obtain ⟨c, hc, hc'⟩ := hS' e
      have h4 : prR (sM V F) (relP V w) ⬝ᵥ relP V w = 0 := by rw [he, ← hc']; exact h2 c hc
      have h5 : prR (sM V F) (relP V w) ⬝ᵥ (relP V w - prR (sM V F) (relP V w)) = 0 := by
        nth_rewrite 1 [he]; exact perp_pM _ _
      rw [dotProduct_sub, h4, zero_sub, neg_eq_zero] at h5
      exact dotProduct_self_eq_zero.1 h5
    rw [h3, sub_zero] at a2
    refine sub_eq_zero.1 (eq_zero_of_parts V ?_ ?_)
    · rw [map_sub, a1, h1, sub_zero]
    · rw [map_sub, a2, sub_self]
  · rintro ⟨c, rfl⟩
    obtain ⟨a1, a2⟩ := relP_relFr F c
    refine ⟨a1, fun c' hc' => ?_⟩
    obtain ⟨e, he⟩ := hS c' hc'
    rw [a2, he]
    exact perp_pM _ _

lemma tailM_mulVec {p : ℕ} (F : Matrix (Fin V.dV) (Fin (p + 1)) ℝ) (c : Fin p → ℝ) :
    tailM V F *ᵥ c = F *ᵥ (Fin.cons 0 c : Fin (p + 1) → ℝ) := by
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, mul_zero, zero_add,
      Fin.cons_succ]
  rfl

lemma frame_split {p : ℕ} (F : Matrix (Fin V.dV) (Fin (p + 1)) ℝ) (c : Fin (p + 1) → ℝ) :
    F *ᵥ c = c 0 • F.col 0 + tailM V F *ᵥ fun i => c i.succ := by
  ext i
  simp only [mulVec, dotProduct, Fin.sum_univ_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_comm (F i 0)]
  rfl

variable (V)

/-- **the projection `P_Y`** of the pair `(D, T)` (D; tex 3084–3091), `F` the frame of `D` -/
noncomputable def PYB {p : ℕ} (T : Matrix (Fin V.dV) (Fin V.dV) ℝ)
    (F : Matrix (Fin V.dV) (Fin (p + 1)) ℝ) (y : Fin V.dV → ℝ) : Matrix (Fin V.dV) (Fin V.dV) ℝ :=
  pyM (relFr V F) (T * tailM V F) (T *ᵥ F.col 0) (omR V (T *ᵥ y))

/-- **the graph operator** `h = (H + Δ) π_D` (D; tex 3063–3071) -/
noncomputable def hBm (F F' : Matrix (Fin V.dV) (Fin q) ℝ) : Matrix (Fin V.dV) (Fin V.dV) ℝ :=
  gIncN V F F' * coFm V F

/-- `x + v₀ = (1 - T⁻¹ P_Y T h)⁻¹ x` (tex 3126–3131), `T' = T⁻¹` -/
noncomputable def vB {p : ℕ} (T T' : Matrix (Fin V.dV) (Fin V.dV) ℝ)
    (F F' : Matrix (Fin V.dV) (Fin (p + 1)) ℝ) (x y : Fin V.dV → ℝ) : Fin V.dV → ℝ :=
  (1 - T' * (PYB V T F y * (T * hBm V F F')))⁻¹ *ᵥ x

/-- the cube coordinate of `v / Ω(v, y')` on the plaque with frame `F'` (tex 3132–3141) -/
noncomputable def cubeB {p : ℕ} (F' : Matrix (Fin V.dV) (Fin (p + 1)) ℝ) (y' v : Fin V.dV → ℝ) :
    Fin p → ℝ :=
  (((tailM V F').transpose * tailM V F')⁻¹ * (tailM V F').transpose) *ᵥ
    ((V.Ωf v y')⁻¹ • v - F'.col 0)

variable {V}

section Meas

variable {Z : Type*} [MeasurableSpace Z] {p : ℕ}

lemma meas_mulVec {a b : ℕ} {M : Z → Matrix (Fin a) (Fin b) ℝ} {v : Z → Fin b → ℝ}
    (hM : Measurable M) (hv : Measurable v) : Measurable fun z => M z *ᵥ v z := by
  have h : Continuous fun q : Matrix (Fin a) (Fin b) ℝ × (Fin b → ℝ) => q.1 *ᵥ q.2 :=
    continuous_fst.matrix_mulVec continuous_snd
  exact h.measurable.comp (hM.prodMk hv)

lemma meas_oneSub {a : ℕ} {M : Z → Matrix (Fin a) (Fin a) ℝ} (hM : Measurable M) :
    Measurable fun z => 1 - M z := measurable_msub.comp (measurable_const.prodMk hM)

lemma measurable_relFr : Measurable (relFr V (q := q)) := by
  unfold relFr
  exact meas_mul measurable_const (meas_oneSub (measurable_pM.comp (measurable_sM V)))

lemma measurable_tailM : Measurable (tailM V (p := p)) :=
  measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun k =>
    (measurable_pi_apply k.succ).comp (measurable_pi_apply i)

lemma measurable_col0 : Measurable fun F : Matrix (Fin V.dV) (Fin (p + 1)) ℝ => F.col 0 :=
  measurable_pi_iff.2 fun i => (measurable_pi_apply (0 : Fin (p + 1))).comp (measurable_pi_apply i)

lemma measurable_omR : Measurable (omR V) := by
  rw [funext (omR_eq (V := V))]
  exact meas_mulVec measurable_const measurable_id

lemma measurable_coFm : Measurable (coFm V (q := q)) := by
  unfold coFm
  refine meas_mul (measurable_matrix_inv (measurable_annL V measurable_id measurable_id)) ?_
  refine measurable_madd.comp (Measurable.prodMk ?_ ?_)
  · exact meas_mul (meas_tr (measurable_absM V)) measurable_const
  · exact meas_mul (meas_tr (meas_mul (measurable_pM.comp (measurable_sM V)) (measurable_relM V)))
      measurable_const

lemma measurable_PYB {T : Z → Matrix (Fin V.dV) (Fin V.dV) ℝ}
    {F : Z → Matrix (Fin V.dV) (Fin (p + 1)) ℝ} {y : Z → Fin V.dV → ℝ} (hT : Measurable T)
    (hF : Measurable F) (hy : Measurable y) : Measurable fun z => PYB V (T z) (F z) (y z) :=
  measurable_pyM (measurable_relFr.comp hF) (meas_mul hT (measurable_tailM.comp hF))
    (meas_mulVec hT (measurable_col0.comp hF)) (measurable_omR.comp (meas_mulVec hT hy))

lemma measurable_vB {T T' : Z → Matrix (Fin V.dV) (Fin V.dV) ℝ}
    {F F' : Z → Matrix (Fin V.dV) (Fin (p + 1)) ℝ} {x y : Z → Fin V.dV → ℝ} (hT : Measurable T)
    (hT' : Measurable T') (hF : Measurable F) (hF' : Measurable F') (hx : Measurable x)
    (hy : Measurable y) :
    Measurable fun z => vB V (T z) (T' z) (F z) (F' z) (x z) (y z) := by
  have h1 : Measurable fun z => hBm V (F z) (F' z) :=
    meas_mul (measurable_gIncN V hF hF') (measurable_coFm.comp hF)
  exact meas_mulVec (measurable_matrix_inv (meas_oneSub (meas_mul hT'
    (meas_mul (measurable_PYB hT hF hy) (meas_mul hT h1))))) hx

lemma measurable_cubeB {F' : Z → Matrix (Fin V.dV) (Fin (p + 1)) ℝ} {y' v : Z → Fin V.dV → ℝ}
    (hF' : Measurable F') (hy' : Measurable y') (hv : Measurable v) :
    Measurable fun z => cubeB V (F' z) (y' z) (v z) := by
  have ht := measurable_tailM.comp hF'
  have h1 : Measurable fun z => V.Ωf (v z) (y' z) := by
    have h : Continuous fun q : (Fin V.dV → ℝ) × (Fin V.dV → ℝ) => omR V q.2 ⬝ᵥ q.1 := by
      have : Continuous (omR V) := by
        rw [funext (omR_eq (V := V))]; exact continuous_const.matrix_mulVec continuous_id
      exact (this.comp continuous_snd).dotProduct continuous_fst
    have h2 := h.measurable.comp (hv.prodMk hy')
    simpa only [Function.comp_def, omR_dot] using h2
  exact meas_mulVec (meas_mul (measurable_matrix_inv (meas_mul (meas_tr ht) ht)) (meas_tr ht))
    ((h1.inv.smul hv).sub (measurable_col0.comp hF'))

end Meas

end Mat

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Atlas

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p)

/-- the matrix of the visit, read at the projected source: at a point of the section it is `trMat`
-/
noncomputable def gB (G : Cover (g := g) (κ := κ) μ) (j : ℕ) (q : G.Mt) : G.Γ :=
  G.deckElt (SL2.aSL (j : ℝ)) (G.pr q)

lemma gB_eq {q : G.Mt} (hq : G.pr q ∈ G.good) (hs : G.sec (G.pr q) = q) (j : ℕ) :
    gB G j q = Sat13Rel.trMat G j q := by
  have h1 := G.deckElt_spec (SL2.aSL (j : ℝ)) hq
  rw [hs] at h1
  have h2 : G.pr (SL2.aSL (j : ℝ) • q) = SL2.aSL (j : ℝ) • G.pr q := G.pr_smul _ _
  exact (mk_unique (by rw [h2]; exact (G.smul_mem_good_iff _ _).2 hq) (by rw [h2]; exact h1)).symm

/-- **the corrected partner** of the source `(a, x)` on the plaque `a'` at the visit `j` (D; tex
3126–3141), in the cube coordinate of `a'` -/
noncomputable def PhiB (j : ℕ) (a a' : ℕ × P.𝒜) (x : Fin p → ℝ) : Fin p → ℝ :=
  cubeB G.V (labFrame G P a') (labRow G P a')
    (vB G.V (flatHom G (gB G j (P.plaqueEv (a.2, x)))⁻¹) (flatHom G (gB G j (P.plaqueEv (a.2, x))))
      (labFrame G P a) (labFrame G P a') (rowX P a.2 x) (labRow G P a))

/-- **the partner is one Borel function** of the source and the label of the partner (the field
`hΦg`
of `Sat14Disc.DiscPatchIn`) -/
theorem measurable_PhiB (j : ℕ) :
    Measurable fun z : ((ℕ × P.𝒜) × (Fin p → ℝ)) × (ℕ × P.𝒜) => PhiB P j z.1.1 z.2 z.1.2 := by
  have hev : Measurable fun z : ((ℕ × P.𝒜) × (Fin p → ℝ)) × (ℕ × P.𝒜) =>
      P.plaqueEv (z.1.1.2, z.1.2) := P.measurable_plaqueEv.comp
    ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_snd.comp measurable_fst))
  have hx : Measurable fun z : ((ℕ × P.𝒜) × (Fin p → ℝ)) × (ℕ × P.𝒜) => rowX P z.1.1.2 z.1.2 :=
    measurable_fst.comp (G.dev_cont.measurable.comp hev)
  have hg : ∀ f : G.Γ → Matrix (Fin G.V.dV) (Fin G.V.dV) ℝ,
      Measurable fun z : ((ℕ × P.𝒜) × (Fin p → ℝ)) × (ℕ × P.𝒜) =>
        f (gB G j (P.plaqueEv (z.1.1.2, z.1.2))) := fun f =>
    (measurable_from_top (f := f)).comp ((G.measurable_deckElt _).comp
      (G.pr_cont.measurable.comp hev))
  have h1 : Measurable fun z : ((ℕ × P.𝒜) × (Fin p → ℝ)) × (ℕ × P.𝒜) => z.1.1 :=
    measurable_fst.comp measurable_fst
  have h2 : Measurable fun z : ((ℕ × P.𝒜) × (Fin p → ℝ)) × (ℕ × P.𝒜) => z.2 := measurable_snd
  have hF := (measurable_labFrame G P).comp h1
  have hF' := (measurable_labFrame G P).comp h2
  have hy := (measurable_labRow G P).comp h1
  have hy' := (measurable_labRow G P).comp h2
  exact measurable_cubeB hF' hy' (measurable_vB (hg fun γ => flatHom G γ⁻¹) (hg fun γ => flatHom G
      γ)
    hF hF' hx hy)

variable {P}

lemma rowX_frame {a : ℕ × P.𝒜} (z : Fin p → ℝ) (ha : P.cmp a.2 ∈ G.completeC) :
    rowX P a.2 z = (labFrame G P a).col 0 + tailM G.V (labFrame G P a) *ᵥ z := by
  have hco : ∀ i, (labFrame G P a).col (Fin.succ i) =
      G.secι (P.cmp a.2) (P.Lsec a.2 (Pi.single i 1)) := fun i => by
    show rowX P a.2 (Pi.single i 1) - rowX P a.2 0 = _
    rw [rowX_affine ha (Pi.single i 1)]; abel
  have h1 : z = ∑ i, z i • (Pi.single i 1 : Fin p → ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have h2 : tailM G.V (labFrame G P a) *ᵥ z = ∑ i, z i • (labFrame G P a).col (Fin.succ i) := by
    ext i; simp [tailM, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [rowX_affine ha z, h2]
  congr 1
  conv_lhs => rw [h1, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hco, map_smul, map_smul]

lemma omega_tail {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (z : Fin p → ℝ) :
    G.V.Ωf (tailM G.V (labFrame G P a) *ᵥ z) (labRow G P a) = 0 := by
  have h1 := rowX_frame (P := P) (a := a) z ha
  have h2 : G.V.Ωf (rowX P a.2 z) (labRow G P a) = 1 := by
    rw [labRow, snd_const ha 0 z]; exact G.dev_area _
  have h3 : G.V.Ωf ((labFrame G P a).col 0) (labRow G P a) = 1 := G.dev_area _
  rw [h1, map_add, LinearMap.add_apply, h3] at h2
  linarith

lemma tail_inj {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) {c : Fin p → ℝ}
    (h : tailM G.V (labFrame G P a) *ᵥ c = 0) : c = 0 := by
  rw [tailM_mulVec] at h
  have h1 := labFrame_injective G P ha _ h
  funext i
  have := congrFun h1 i.succ
  simpa using this

/-- the data of `P_Y` at a label and a matrix -/
theorem pyOK_lab {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (γ : G.Γ) :
    PyOK (relFr G.V (labFrame G P a)) (flatHom G γ⁻¹ * tailM G.V (labFrame G P a))
      (flatHom G γ⁻¹ *ᵥ (labFrame G P a).col 0) (omR G.V (flatHom G γ⁻¹ *ᵥ labRow G P a)) where
  one := by
    rw [omR_dot, flatHom_mulVec, flatHom_mulVec, G.ρ_symp]; exact G.dev_area _
  hM c := by
    rw [omR_dot, ← mulVec_mulVec, flatHom_mulVec, flatHom_mulVec, G.ρ_symp]; exact omega_tail ha c
  hB c := by
    rw [omR_dot]
    exact (G.V.mem_K_iff _).1 (relQ_le_K _ ((range_relFr _ _).2 ⟨c, rfl⟩)) _
  inj c e h := by
    have h1 : relFr G.V (labFrame G P a) *ᵥ e ∈ relQ G.V (labFrame G P a) :=
      (range_relFr _ _).2 ⟨e, rfl⟩
    rw [← h, ← mulVec_mulVec, flatHom_mulVec] at h1
    have h2 := G.ρ_K γ _ (relQ_le_K _ h1)
    rw [rho_cancel] at h2
    rw [← h2] at h1
    refine tail_inj ha ?_
    rw [tailM_mulVec] at h1 ⊢
    exact eq_zero_of_parts G.V h1.1 (dotProduct_self_eq_zero.1 (h1.2 _ h1.1))

/-- **the operators of the correction in matrices** (`CorrOps`) -/
theorem corrOps_B {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC)
    (hh : GraphOp P a.2 a'.2 (annN G.V (labFrame G P a))
      (hBm G.V (labFrame G P a) (labFrame G P a')).mulVecLin) (γ : G.Γ) :
    CorrOps P a.2 a'.2 (annN G.V (labFrame G P a)) (relQ G.V (labFrame G P a)) γ
      (PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a)).mulVecLin
      (hBm G.V (labFrame G P a) (labFrame G P a')).mulVecLin := by
  have H := pyOK_lab (P := P) ha γ
  refine ⟨hh.compl, relQ_le_annN _, hh.hN, hh.h0, hh.graph, H.proj, fun v => (H.ker v).trans ?_,
    fun v => ?_, fun v hv => ?_⟩
  · rw [planeX_eq_labFrame P ha]
    constructor
    · rintro ⟨t, c, rfl⟩
      refine ⟨Fin.cons t c, ?_⟩
      rw [mulVecLin_apply, frame_split, ← mulVec_smul, ← mulVec_mulVec, ← mulVec_add,
        flatHom_mulVec, rho_cancel]
      simp
    · rintro ⟨c, hc⟩
      refine ⟨c 0, fun i => c i.succ, ?_⟩
      rw [← mulVec_smul, ← mulVec_mulVec, ← mulVec_add, ← frame_split, flatHom_mulVec]
      rw [mulVecLin_apply] at hc
      rw [hc, rho_cancel']
  · have h1 := H.im v
    rw [omR_dot] at h1
    rw [← flatHom_mulVec]
    exact h1
  · obtain ⟨c, rfl⟩ := (range_relFr _ _).1 hv
    exact H.fix c

end Atlas

/-- **the bound of `P_Y`, uniform over the pairs** (tex 3088); `c₀` the angle -/
theorem exists_PYB_le (G : Cover (g := g) (κ := κ) μ) {L : Set G.Mt} (hL : IsCompact L) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) : ∃ CP : ℝ, 0 ≤ CP ∧
      ∀ {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)
        (a : ℕ × P.𝒜) (x : Fin p → ℝ) (j : ℕ), P.cmp a.2 ∈ G.completeC →
        G.pr (P.plaqueEv (a.2, x)) ∈ G.good →
        G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))) ∈ L →
        (∀ u, G.ρ (Sat13Rel.trMat G j (P.plaqueEv (a.2, x))) u ∈ planeX P a.2 →
          G.V.Ωf u (G.dev (G.sec (SL2.aSL (j : ℝ) • G.pr (P.plaqueEv (a.2, x))))).2 = 0 →
          ∀ w ∈ relQ G.V (labFrame G P a), eucl w ≤ c₀ * eucl (u + w)) →
        ∀ v, ‖PYB G.V (flatHom G (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))⁻¹) (labFrame G P a)
          (labRow G P a) *ᵥ v‖ ≤ CP * ‖v‖ := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hL.exists_bound_of_continuousOn G.dev_cont.continuousOn
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  set d₁ : ℝ := (G.V.dV : ℝ) + 1 with hd₁
  have hd₁0 : 0 < d₁ := by positivity
  set M := max 0 M₀ with hM
  have hM0 : 0 ≤ M := le_max_left _ _
  refine ⟨(1 + c₀) * (1 + B * M * (d₁ * M)) * d₁, by positivity,
    fun {Wf p} P a x j ha hpg hpL hang v => ?_⟩
  set q := P.plaqueEv (a.2, x) with hq
  set γ := Sat13Rel.trMat G j q with hγ
  set z := G.sec (SL2.aSL (j : ℝ) • G.pr q) with hz
  obtain ⟨hx, hy⟩ := rows_term hpg j
  have hyr : labRow G P a = (G.dev q).2 := snd_const ha 0 x
  have hdz := (hM₀ z hpL).trans (le_max_right 0 _)
  have H := pyOK_lab (P := P) ha γ
  have hx1 : eucl (G.ρ γ⁻¹ (G.dev q).1) ≤ Real.exp (-(j : ℝ)) * (d₁ * M) := by
    rw [hx, eucl_smul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((eucl_le_norm _).trans (mul_le_mul_of_nonneg_left
      ((norm_fst_le _).trans hdz) hd₁0.le)) (Real.exp_pos _).le
  have hφ : ∀ v, |omR G.V (flatHom G γ⁻¹ *ᵥ labRow G P a) ⬝ᵥ v| ≤
      Real.exp (j : ℝ) * (B * M * eucl v) := fun v => by
    rw [omR_dot, flatHom_mulVec, hyr, hy, map_smul, smul_eq_mul, abs_mul, abs_of_pos (Real.exp_pos
        _)]
    refine mul_le_mul_of_nonneg_left ((hΩ _ _).trans ?_) (Real.exp_pos _).le
    calc B * ‖v‖ * ‖(G.dev z).2‖ ≤ B * eucl v * M := by
          have := norm_le_eucl v
          have := (norm_snd_le (G.dev z)).trans hdz
          have := eucl_nonneg v
          gcongr
      _ = _ := by ring
  have h1 := H.le hc₀ (fun c e => by
      refine hang _ ?_ ?_ _ ((range_relFr _ _).2 ⟨e, rfl⟩)
      · rw [← mulVec_mulVec, flatHom_mulVec, rho_cancel, planeX_eq_labFrame P ha, tailM_mulVec]
        exact ⟨_, rfl⟩
      · have h2 := H.hM c
        rw [omR_dot, flatHom_mulVec G γ⁻¹ (labRow G P a), hyr, hy, map_smul, smul_eq_mul] at h2
        exact (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne')
    (x₂ := G.ρ γ⁻¹ (G.dev q).1) (c₂ := x) (by
      rw [show (G.dev q).1 = rowX P a.2 x from rfl, rowX_frame x ha, map_add, ← flatHom_mulVec,
        ← flatHom_mulVec, mulVec_mulVec]) v
  have h3 : eucl (v - (omR G.V (flatHom G γ⁻¹ *ᵥ labRow G P a) ⬝ᵥ v) • G.ρ γ⁻¹ (G.dev q).1) ≤
      (1 + B * M * (d₁ * M)) * eucl v := by
    refine (eucl_sub_le _ _).trans ?_
    rw [eucl_smul]
    have := eucl_nonneg v
    calc _ ≤ eucl v + Real.exp (j : ℝ) * (B * M * eucl v) * (Real.exp (-(j : ℝ)) * (d₁ * M)) :=
          add_le_add le_rfl (mul_le_mul (hφ v) hx1 (eucl_nonneg _) (by positivity))
      _ = eucl v + (Real.exp (j : ℝ) * Real.exp (-(j : ℝ))) * (B * M * (d₁ * M) * eucl v) := by ring
      _ = _ := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
  calc _ ≤ eucl (PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a) *ᵥ v) := norm_le_eucl _
    _ ≤ (1 + c₀) * ((1 + B * M * (d₁ * M)) * eucl v) :=
        h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    _ ≤ (1 + c₀) * ((1 + B * M * (d₁ * M)) * (d₁ * ‖v‖)) := by
        have := eucl_le_norm v
        gcongr
    _ = _ := by ring

/-- **`PhiB` is the corrected partner** (tex 3126–3141): from the operators and the two numbers at
each
source -/
theorem exists_partner_B (G : Cover (g := g) (κ := κ) μ) {K : Set G.Mt} (hK : IsCompact K) :
    ∃ r₀ > 0, ∃ θ > 0, ∀ {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
      (P : PlaqueAtlas G Wf p) (a a' : ℕ × P.𝒜), P.cmp a.2 ∈ G.completeC →
      P.cmp a'.2 ∈ G.completeC → ‖labRow G P a' - labRow G P a‖ ≤ r₀ →
      GraphOp P a.2 a'.2 (annN G.V (labFrame G P a))
        (hBm G.V (labFrame G P a) (labFrame G P a')).mulVecLin →
      ∀ (j : ℕ) (Dom : Set (Fin p → ℝ)) (κ₀ σ : ℝ), 0 ≤ κ₀ → 0 ≤ σ → σ * κ₀ ≤ θ →
        (∀ x ∈ Dom, P.plaqueEv (a.2, x) ∈ K ∧ G.pr (P.plaqueEv (a.2, x)) ∈ G.good ∧
          G.sec (G.pr (P.plaqueEv (a.2, x))) = P.plaqueEv (a.2, x) ∧
          CorrBd P a.2 (Sat13Rel.trMat G j (P.plaqueEv (a.2, x))) j
            (PYB G.V (flatHom G (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))⁻¹) (labFrame G P a)
              (labRow G P a)).mulVecLin
            (hBm G.V (labFrame G P a) (labFrame G P a')).mulVecLin κ₀ σ) →
        Partner P j a.2 a'.2 Dom (PhiB P j a a') κ₀ σ := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM0 : 0 < M := by linarith
  refine ⟨1 / (4 * (B * M)), by positivity, 1 / 2, by norm_num, ?_⟩
  intro Wf p P a a' ha ha' hr hh j Dom κ₀ σ hκ hσ hs1 hx
  refine ⟨annN G.V (labFrame G P a), relQ G.V (labFrame G P a), fun γ => (PYB G.V (flatHom G γ⁻¹)
    (labFrame G P a) (labRow G P a)).mulVecLin,
    (hBm G.V (labFrame G P a) (labFrame G P a')).mulVecLin, fun x hxD => ?_⟩
  obtain ⟨hxK, hpg, hps, H2⟩ := hx x hxD
  have H1 := corrOps_B ha hh (Sat13Rel.trMat G j (P.plaqueEv (a.2, x)))
  refine ⟨H1, H2, ?_⟩
  obtain ⟨w, hw, hΦ⟩ := exists_partner ha ha' H1 H2 hσ hs1 x
  have HO := H1.toOp H2 ha x
  have hX : ‖rowX P a.2 x‖ ≤ M :=
    (norm_fst_le _).trans ((hM₀ _ hxK).trans (le_max_right 1 _))
  obtain ⟨c1, c2, -⟩ := corr_facts HO hσ hκ hs1 hX hw
  have hyr : labRow G P a = (G.dev (P.plaqueEv (a.2, x))).2 := snd_const ha 0 x
  obtain ⟨z, h3⟩ := hΦ (by
    set y' := (G.dev (P.plaqueEv (a'.2, 0))).2 with hy'
    have e1 : ‖y' - labRow G P a‖ ≤ 1 / (4 * (B * M)) := hr
    have e2 : G.V.Ωf (rowX P a.2 x) (labRow G P a) = 1 := by rw [hyr]; exact G.dev_area _
    have e3 : G.V.Ωf (rowX P a.2 x + w) y' = 1 + G.V.Ωf (rowX P a.2 x + w) (y' - labRow G P a) := by
      rw [map_sub, map_add, LinearMap.add_apply, LinearMap.add_apply, e2, hyr, c1]; ring
    have e4 : ‖rowX P a.2 x + w‖ ≤ 2 * M := by
      have := norm_add_le (rowX P a.2 x) w
      have : σ * κ₀ * (2 * M) ≤ 1 / 2 * (2 * M) := by gcongr
      linarith
    have e5 : |G.V.Ωf (rowX P a.2 x + w) (y' - labRow G P a)| ≤ B * (2 * M) * (1 / (4 * (B * M))) :=
      (hΩ _ _).trans (by
        have := norm_nonneg (y' - labRow G P a)
        gcongr)
    have e6 : B * (2 * M) * (1 / (4 * (B * M))) = 1 / 2 := by field_simp; norm_num
    rw [e6] at e5
    have e7 := (abs_le.1 e5).1
    rw [e3]
    linarith)
  refine ⟨w, hw, ?_⟩
  suffices h : PhiB P j a a' x = z by rw [h]; exact h3
  -- the first solution
  set γ := Sat13Rel.trMat G j (P.plaqueEv (a.2, x)) with hγ
  set Km := flatHom G γ * (PYB G.V (flatHom G γ⁻¹) (labFrame G P a) (labRow G P a) *
    (flatHom G γ⁻¹ * hBm G.V (labFrame G P a) (labFrame G P a'))) with hKm
  have hKa : ∀ c, Km *ᵥ c = G.ρ γ ((PYB G.V (flatHom G γ⁻¹) (labFrame G P a)
      (labRow G P a)).mulVecLin (G.ρ γ⁻¹ ((hBm G.V (labFrame G P a)
        (labFrame G P a')).mulVecLin c))) := fun c => by
    rw [hKm, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, flatHom_mulVec, flatHom_mulVec]; rfl
  have hu : IsUnit (1 - Km).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
    have h4 : c - Km *ᵥ c = 0 := by
      have : (1 - Km) *ᵥ c = 0 := hc
      rwa [sub_mulVec, one_mulVec] at this
    have h5 := HO.norm_le hσ c
    rw [← hKa, ← sub_eq_zero.1 h4] at h5
    have h6 : σ * κ₀ * ‖c‖ ≤ 1 / 2 * ‖c‖ := mul_le_mul_of_nonneg_right hs1 (norm_nonneg _)
    exact norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
  have hv : vB G.V (flatHom G γ⁻¹) (flatHom G γ) (labFrame G P a) (labFrame G P a') (rowX P a.2 x)
      (labRow G P a) = rowX P a.2 x + w := by
    have h4 : (1 - Km) *ᵥ (rowX P a.2 x + w) = rowX P a.2 x := by
      have h5 : w = Km *ᵥ (rowX P a.2 x + w) := by rw [hKa]; exact hw
      rw [sub_mulVec, one_mulVec, ← h5, add_sub_cancel_right]
    show (1 - Km)⁻¹ *ᵥ _ = _
    conv_lhs => rw [← h4]
    rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, one_mulVec]
  have ht : IsUnit ((tailM G.V (labFrame G P a')).transpose * tailM G.V (labFrame G P a')).det := by
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    refine (injective_iff_map_eq_zero (Matrix.mulVecLin _)).2 fun c hc => ?_
    have h4 : ((tailM G.V (labFrame G P a')).transpose * tailM G.V (labFrame G P a')) *ᵥ c = 0 := hc
    have h5 : c ⬝ᵥ ((tailM G.V (labFrame G P a')).transpose *ᵥ
        (tailM G.V (labFrame G P a') *ᵥ c)) = 0 := by rw [mulVec_mulVec, h4, dotProduct_zero]
    rw [dotProduct_mulVec, vecMul_transpose] at h5
    exact tail_inj ha' (dotProduct_self_eq_zero.1 h5)
  have h7 : (G.V.Ωf (rowX P a.2 x + w) (labRow G P a'))⁻¹ • (rowX P a.2 x + w) -
      (labFrame G P a').col 0 = tailM G.V (labFrame G P a') *ᵥ z := by
    have h8 := rowX_frame (P := P) (a := a') z ha'
    rw [h3, snd_const ha' z 0] at h8
    have h9 : labRow G P a' = (G.dev (P.plaqueEv (a'.2, 0))).2 := rfl
    rw [h9, h8, add_sub_cancel_left]
  rw [PhiB, gB_eq hpg hps, ← hγ, hv, cubeB, h7, mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ht, one_mulVec]

end Sat15Com
end RationalBilliards
