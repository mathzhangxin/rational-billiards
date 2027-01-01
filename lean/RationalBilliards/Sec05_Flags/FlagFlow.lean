/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.LabelsAlongFlow

/-!
# The stage planes along the diagonal flow (Lemma 5.7, second sentence)

"More generally, they agree if a diagonal move first brings the second center onto that component.
The comparison is by flat transport, with arbitrary finite diagonal time" (tex 1886–1889,
1899–1913): `range_relPl_eq_of_diag`. So the planes of the stages are carried by the flow to the
planes at the earlier points, and the section volume of a stage holds at the labels of all earlier
times.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace FlagFlow

open Dynamics Moduli RelPlanes

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Rescale

variable {G : Cover (g := g) (κ := κ) μ}

private lemma snocCol_smul_mulVec {d i : ℕ} (E : Matrix (Fin d) (Fin i) ℝ) (y : Fin d → ℝ)
    {c : ℝ} (hc : c ≠ 0) (w : Fin (i + 1) → ℝ) :
    MixedCase.snocCol E (c • y) *ᵥ
        (Fin.snoc (α := fun _ => ℝ) (fun k => w k.castSucc) (w (Fin.last i) / c)) =
      MixedCase.snocCol E y *ᵥ w := by
  funext a
  simp only [MixedCase.snocCol, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
    Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last, Pi.smul_apply, smul_eq_mul]
  congr 1
  field_simp

/-- **The bounds of Lemma 5.7 at one center do not see the scale of the second row** -/
theorem relPlaneBounds_of_smul {p : G.Mt} {Ret : Set ℕ} {i : ℕ}
    {E : Matrix (Fin (G.V.N + G.V.r)) (Fin i) ℝ} {y : Fin (G.V.N + G.V.r) → ℝ} {Λ Γm Γp c : ℝ}
    (hc : c ≠ 0) (h : Cover.RelPlaneBounds p Ret E (c • y) Λ Γm Γp) :
    Cover.RelPlaneBounds p Ret E y Λ Γm Γp := by
  refine ⟨?_, h.hext, h.hF, h.hslope, ?_⟩
  · refine (gramDet_pos_iff _).2 fun w1 w2 hw => ?_
    have h1 := (gramDet_pos_iff _).1 h.hP
      (a₁ := Fin.snoc (α := fun _ => ℝ) (fun k => w1 k.castSucc) (w1 (Fin.last i) / c))
      (a₂ := Fin.snoc (α := fun _ => ℝ) (fun k => w2 k.castSucc) (w2 (Fin.last i) / c))
      (by rw [snocCol_smul_mulVec E y hc, snocCol_smul_mulVec E y hc]; exact hw)
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k
    · have h2 := congrFun h1 (Fin.last i)
      simp only [Fin.snoc_last] at h2
      exact (div_left_inj₀ hc).1 h2
    · have h2 := congrFun h1 k.castSucc
      simpa only [Fin.snoc_castSucc] using h2
  · intro ε hε
    filter_upwards [h.hy ε hε] with L hL hLR
    have h1 := hL hLR
    simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at h1
    have hc2 : 0 < c * c := mul_self_pos.2 hc
    have h3 : c * c * ((G.hLr (SL2.aSL (-(L : ℝ)) • p) *ᵥ y) ⬝ᵥ
        (G.hLr (SL2.aSL (-(L : ℝ)) • p) *ᵥ y)) ≤
        c * c * (Real.exp (2 * (-1 + ε) * L) * ((G.hLr p *ᵥ y) ⬝ᵥ (G.hLr p *ᵥ y))) := by
      linarith
    exact le_of_mul_le_mul_left h3 hc2

end Rescale

section Diag

variable (I : StratumInputs 𝔐 μ) {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}

/-- **Lemma 5.7 for two centers whose second rows are proportional** (tex 1884–1933;
`Cover.relPlanes_eq_of_bounds` after rescaling the second row).  Hypotheses: `hgap` (Theorem 3.1,
as `L57Inputs.gap`); `hp`, `hp'` (centers of the conull set of Lemma 5.7); `hy` (D: the second rows
are proportional, as after a diagonal move); `R`, `hRn` (G: the return charts with common returns
to `Kc n`, "Thus the estimates at the second original center apply with the same matrix in the
common marking", tex 1911–1913). -/
theorem range_relPl_eq_of_charts
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {i : ℕ}
    (hi : i ≤ (I.G.V.N - 2) / 2) {p p' : I.G.Mt} (hp : I.Good57 FI Fl Kc Γm Γp p)
    (hp' : I.Good57 FI Fl Kc Γm Γp p') {c : ℝ} (hc : c ≠ 0)
    (hy : (I.G.dev p').2 = c • (I.G.dev p).2) (R : I.G.RelSecondRowCharts p p') (n : ℕ)
    (hRn : ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p') :
    LinearMap.range (I.relPl FI Fl i p').mulVecLin =
      LinearMap.range (I.relPl FI Fl i p).mulVecLin := by
  have hyA : I.yA p' = c • I.yA p := by
    rw [StratumInputs.yA, StratumInputs.yA, hy]
    exact I.acL.map_smul c _
  have h2N := I.two_le_N p
  have hiN : i + 2 ≤ I.G.V.N + I.G.V.r := by omega
  have hb' := hp'.2.2.2 i hi n
  rw [hyA] at hb'
  obtain ⟨d, hd, hdd⟩ := Cover.relPlanes_eq_of_bounds R (fun j => (hRn j).1)
    (fun j => (hRn j).2) hiN (I.yA p) (I.EA FI Fl i p) (I.EA FI Fl i p') (hgap i hi)
    (hp.2.2.2 i hi n) (relPlaneBounds_of_smul hc hb')
  have hsp : Submodule.span ℝ {I.yA p'} = Submodule.span ℝ {I.yA p} := by
    rw [hyA]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) _
  have h1 : LinearMap.range (I.acM * I.relPl FI Fl i p').mulVecLin =
      LinearMap.range (I.acM * I.relPl FI Fl i p).mulVecLin := by
    rw [← StratumInputs.snoc_EA, ← StratumInputs.snoc_EA, CD2.range_snocCol,
      CD2.range_snocCol, hsp, ← CD2.range_snocCol, hdd]
    ext v
    rw [mem_range_mul_unit_iff hd v, CD2.range_snocCol]
  rw [StratumInputs.range_acM_mul, StratumInputs.range_acM_mul] at h1
  exact Submodule.map_injective_of_injective I.acL_injective h1

/-- **The return charts of Lemma 5.7 after a diagonal move** (G; tex 1899–1913): for two
centers `p`, `p'` of the conull set (`Good57`) such that `a_{-t} p'` lies on the component of
`p`, return charts `RelSecondRowCharts p p'` along common late returns of both centers to one
compact set `Kc n`.  Paper: "More generally, they agree if a diagonal move first brings the
second center onto that component" (tex 1886–1888); "Let the second center be `a_sZ'` with `Z'`
on the component of `Z`. … Applying `a_s` at that end also keeps the endpoints in a compact set,
depending on `s`. Thus the estimates at the second original center apply with the same matrix in
the common marking, up to bounded endpoint comparisons. No regularity at `Z'` is required."
(tex 1899–1913).  At `t = 0` this is the chart input `hR` of `StratumInputs.posData_exists`
(`hR_of_hRd`). -/
def DiagCharts (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) : Prop :=
  ∀ (t : ℝ) (p p' : I.G.Mt), I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
    I.G.comp (SL2.aSL (-t) • p') = I.G.comp p →
    ∃ R : I.G.RelSecondRowCharts p p', ∃ n, ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p'

/-- `a_{-t}` and `τ_t⁻¹` on components -/
theorem comp_aSL_neg (t : ℝ) (q : I.G.Mt) :
    I.G.comp (SL2.aSL (-t) • q) = (I.G.τa t).symm (I.G.comp q) := by
  have h := I.G.comp_a t (SL2.aSL (-t) • q)
  rw [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul] at h
  rw [h, MeasurableEquiv.symm_apply_apply]

/-- the second row of a center brought onto a component by a diagonal move -/
theorem dev_snd_of_comp_aSL {t : ℝ} {p p' : I.G.Mt}
    (hc : I.G.comp (SL2.aSL (-t) • p') = I.G.comp p) :
    (I.G.dev p').2 = Real.exp (-t) • (I.G.dev p).2 := by
  have h1 := I.G.comp_fiber _ _ hc
  rw [I.G.dev_aSL] at h1
  simp only [neg_neg] at h1
  rw [← h1, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- **Lemma 5.7, second sentence** (tex 1886–1889: "More generally, they agree if a diagonal move
first brings the second center onto that component. The comparison is by flat transport, with
arbitrary finite diagonal time."): the relative planes `ℝy + Ê_i` at two centers of the conull set
with `comp(a_{-t} p') = comp p` coincide in the marked `V` (flat transport is the identity there).
Hypotheses: `hRd` (G, `DiagCharts`); `hgap` (Theorem 3.1); `hp`, `hp'` (the conull set of Lemma
5.7); `hc` (D: the diagonal move brings `p'` onto the component of `p`). -/
theorem range_relPl_eq_of_diag
    (hRd : DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {i : ℕ}
    (hi : i ≤ (I.G.V.N - 2) / 2) (t : ℝ) {p p' : I.G.Mt} (hp : I.Good57 FI Fl Kc Γm Γp p)
    (hp' : I.Good57 FI Fl Kc Γm Γp p') (hc : I.G.comp (SL2.aSL (-t) • p') = I.G.comp p) :
    LinearMap.range (I.relPl FI Fl i p').mulVecLin =
      LinearMap.range (I.relPl FI Fl i p).mulVecLin := by
  obtain ⟨R, n, hRn⟩ := hRd t p p' hp hp' hc
  exact range_relPl_eq_of_charts I hgap hi hp hp' (Real.exp_pos _).ne'
    (dev_snd_of_comp_aSL I hc) R n hRn

/-- the diagonal charts at time `0` are the charts of Lemma 5.7 on a common component -/
theorem hR_of_hRd
    (hRd : DiagCharts I FI Fl Kc Γm Γp)
    (p p' : I.G.Mt) (hp : I.Good57 FI Fl Kc Γm Γp p) (hp' : I.Good57 FI Fl Kc Γm Γp p')
    (hc : I.G.comp p = I.G.comp p') :
    ∃ R : I.G.RelSecondRowCharts p p', ∃ n, ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p' :=
  hRd 0 p p' hp hp' (by rw [neg_zero, SL2.aSL_zero, one_smul, hc])

end Diag

section Zero

variable (I : StratumInputs 𝔐 μ)

/-- `a_t R_v = R_{e^t v} a_t` for `v ∈ K`, everywhere (on incomplete components both sides are
the identity, since `a_t` preserves completeness in both directions) -/
theorem Rwc_aSL (t : ℝ) {v : Fin I.G.V.dV → ℝ} (hv : v ∈ I.G.V.K) (p : I.G.Mt) :
    I.G.Rwc (Real.exp t • v) (SL2.aSL t • p) = SL2.aSL t • I.G.Rwc v p := by
  by_cases hp : I.G.comp p ∈ I.G.completeC
  · have hp' : I.G.comp (SL2.aSL t • p) ∈ I.G.completeC := by
      rw [I.G.comp_a]; exact I.G.complete_τa t _ hp
    rw [I.G.Rwc_of_complete hp', I.G.Rwc_of_complete hp, I.G.Rw_aSL hp hv]
  · have hp' : I.G.comp (SL2.aSL t • p) ∉ I.G.completeC := by
      intro h
      apply hp
      have h1 := I.G.complete_τa (-t) _ h
      rwa [← I.G.comp_a, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero,
        one_smul] at h1
    rw [I.G.Rwc_of_not_complete hp', I.G.Rwc_of_not_complete hp]

/-- the stabilizer of `(a_t)_* η` contains `e^t` times the stabilizer of `η` -/
theorem smul_mem_relStabGroup_map (t : ℝ) {η : Measure (unitAreaLocus A)}
    {v : Fin I.G.V.dV → ℝ} (hv : v ∈ I.relStabGroup η) :
    Real.exp t • v ∈ I.relStabGroup (η.map fun y => SL2.aSL t • y) := by
  obtain ⟨hvK, hvm⟩ := hv
  have hwK : Real.exp t • v ∈ I.G.V.K := I.G.V.K.smul_mem _ hvK
  refine ⟨hwK, ?_⟩
  have ha : Measurable fun p : I.G.Mt => SL2.aSL t • p := (I.G.continuous_smul_const _).measurable
  rw [I.G.lift_map_smul, Measure.map_map (I.measurable_Rwc hwK) ha]
  have e : (I.G.Rwc (Real.exp t • v) ∘ fun p => SL2.aSL t • p) =
      (fun p => SL2.aSL t • p) ∘ I.G.Rwc v := funext fun p => Rwc_aSL I t hvK p
  rw [e, ← Measure.map_map ha (I.measurable_Rwc hvK), hvm]

/-- `S(η) ⊆ S((a_t)_* η)` -/
theorem relStab_le_map (t : ℝ) (η : Measure (unitAreaLocus A)) :
    I.relStab η ≤ I.relStab (η.map fun y => SL2.aSL t • y) := by
  intro v hv s
  have h := smul_mem_relStabGroup_map I t (hv (Real.exp (-t) * s))
  rwa [smul_smul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h

/-- **The relative stabilizer is carried by the diagonal flow** (Definition 7.4 and
`a_s R_w a_{-s} = R_{e^s w}`, tex 2262–2264): `S((a_t)_* η) = S(η)`. -/
theorem relStab_map_aSL (t : ℝ) (η : Measure (unitAreaLocus A)) :
    I.relStab (η.map fun y => SL2.aSL t • y) = I.relStab η := by
  refine le_antisymm ?_ (relStab_le_map I t η)
  have h := relStab_le_map I (-t) (η.map fun y => SL2.aSL t • y)
  have hm : ∀ s : ℝ, Measurable fun y : unitAreaLocus A => SL2.aSL s • y :=
    fun s => measurable_smul_unitArea _
  rwa [Measure.map_map (hm _) (hm _),
    show ((fun y : unitAreaLocus A => SL2.aSL (-t) • y) ∘ fun y => SL2.aSL t • y) = id from
      funext fun y => by
        simp only [Function.comp_apply, id, ← mul_smul, SL2.aSL_mul, neg_add_cancel,
          SL2.aSL_zero, one_smul], Measure.map_id] at h

/-- **Transport of section subspaces**: if the developed images satisfy
`ι_{τ_t b}(W') ⊆ ι_b(W)` then `W' ⊆ L_{t,b}(W)`. -/
theorem le_map_flatLmap (t : ℝ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    {W W' : Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (h : W'.map (I.G.secι (I.G.τa t b)) ≤ W.map (I.G.secι b)) :
    W' ≤ W.map (BoxFlow.flatLmap I t b) := by
  intro w' hw'
  obtain ⟨w, hw, hww⟩ := h ⟨w', hw', rfl⟩
  refine ⟨Real.exp (-t) • w, W.smul_mem _ hw, ?_⟩
  apply (I.G.sec_spec (I.G.complete_τa t b hb)).1
  rw [BoxFlow.secι_flatLmap t hb, map_smul, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul, hww]

end Zero

section Stages

variable (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **The negative generic stages are exactly the `ι_b`-preimage of the `Ω`-orthogonal of the
relative plane at the reading center** (the converse of
`StratumInputs.secι_mem_omegaPerp_of_gWneg`; `K` is the radical of `Ω`). -/
theorem gWneg_eq_comap (Gd : unitAreaLocus A → Prop) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hg : I.BaseGood FI Fl ((I.genI (I.RdGood FI Fl Gd)).basePt b))
    (η : Measure (unitAreaLocus A)) {j : ℕ} (hj : j ≤ (I.G.V.N - 2) / 2) :
    I.gWneg FI Fl Gd j η b = (I.omegaPerp
      (LinearMap.range (I.relPl FI Fl j (I.rdC (I.RdGood FI Fl Gd) b)).mulVecLin)).comap
        (I.G.secι b) := by
  set R := I.RdGood FI Fl Gd
  set q := I.rdC R b
  refine le_antisymm (fun w hw => I.secι_mem_omegaPerp_of_gWneg FI Fl Gd hb hg η hj hw)
    fun w hw => ?_
  rw [(I.gStages_eq_spans FI Fl Gd hb hg η).2 j hj]
  rintro _ ⟨u, rfl⟩
  have hK : ∀ k ∈ I.G.V.K, I.G.V.Ωf (I.G.secι b w) k = 0 := fun k hk => by
    rw [StratumInputs.Ωf_anti I, (I.G.V.mem_K_iff k).1 hk, neg_zero]
  have hdiff : I.ptLift FI Fl j q *ᵥ u - (I.genI R).absMap (I.canonFrames FI Fl) j b u ∈
      I.G.V.K := by
    show I.G.V.absP _ = 0
    rw [map_sub, ← I.genI_liftMap_eq FI Fl R hg.1]
    simp only [StratumInputs.liftMap, StratumInputs.absMap, StratumInputs.harmLin,
      LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Matrix.mulVecLin_apply]
    rw [I.G.absP_ρ, I.G.absP_ρ, StratumInputs.harmVec, VModel.absP_vec, VModel.absP_incl,
      sub_self]
  have h1 : I.G.V.Ωf (I.G.secι b w) (I.ptLift FI Fl j q *ᵥ u) = 0 := by
    have h2 := hw (I.relPl FI Fl j q *ᵥ Fin.snoc (α := fun _ => ℝ) u 0) ⟨_, rfl⟩
    rw [StratumInputs.relPl, CD2.snocCol_mulVec, Fin.snoc_last, zero_smul, add_zero] at h2
    simpa only [Fin.snoc_castSucc] using h2
  have h3 := hK _ hdiff
  rw [map_sub, h1, zero_sub, neg_eq_zero] at h3
  exact h3

variable {I FI Fl Kc Γm Γp}

/-- the reading center at a component with a good reading point is a center of the conull set
of Lemma 5.7 on that component -/
theorem good57_rdC {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hg : I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
      ((I.genI (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl))).basePt b)) :
    I.Good57 FI Fl Kc Γm Γp (I.rdC (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)) b) ∧
      I.G.comp (I.rdC (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)) b) = b := by
  refine ⟨hg.2 _ ?_, I.G.comp_Φ b hb _⟩
  rw [I.genI_basePt]; rfl

/-- **The relative planes at the reading centers of `b` and `τ_t b` agree** (Lemma 5.7, second
sentence, `range_relPl_eq_of_diag`) -/
theorem range_relPl_rdC_τa
    (hRd : DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {i : ℕ}
    (hi : i ≤ (I.G.V.N - 2) / 2) (t : ℝ) {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    (hg : I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
      ((I.genI (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl))).basePt b))
    (hg' : I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
      ((I.genI (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl))).basePt (I.G.τa t b))) :
    LinearMap.range (I.relPl FI Fl i
        (I.rdC (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)) (I.G.τa t b))).mulVecLin =
      LinearMap.range (I.relPl FI Fl i
        (I.rdC (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)) b)).mulVecLin := by
  obtain ⟨h1, h2⟩ := good57_rdC hb hg
  obtain ⟨h1', h2'⟩ := good57_rdC (I.G.complete_τa t b hb) hg'
  refine range_relPl_eq_of_diag I hRd hgap hi t h1 h1' ?_
  rw [comp_aSL_neg I, h2', MeasurableEquiv.symm_apply_apply, h2]

/-- **The positive (and neutral) generic stages along the diagonal flow** (tex 2466–2469,
`W_ℓ = span(y, Ê_ℓ, S)`; Lemma 5.7 second sentence and `S((a_t)_*η) = S(η)`): at a complete
component whose reading points at `b` and at `τ_t b` are good,
`W_ℓ((a_t)_* η)(τ_t b) ⊆ L_{t,b} W_ℓ(η)(b)`. -/
theorem gWpos_map_aSL_le
    (hRd : DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {ℓ : ℕ}
    (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (t : ℝ) (η : Measure (unitAreaLocus A)) {b : I.G.Cmp}
    (hb : b ∈ I.G.completeC)
    (hg : I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
      ((I.genI (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl))).basePt b))
    (hg' : I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
      ((I.genI (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl))).basePt (I.G.τa t b))) :
    I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (η.map fun y => SL2.aSL t • y) (I.G.τa t b) ≤
      (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η b).map (BoxFlow.flatLmap I t b) := by
  refine le_map_flatLmap I t hb (le_of_eq ?_)
  rw [I.map_gWpos_eq FI Fl _ (I.G.complete_τa t b hb) hg'.1 _ hℓ,
    I.map_gWpos_eq FI Fl _ hb hg.1 _ hℓ, relStab_map_aSL,
    range_relPl_rdC_τa hRd hgap hℓ t hb hg hg']

/-- **The negative generic stages along the diagonal flow** (tex 2492–2499,
`W = π⁻¹F_k^⊥ ∩ y^⊥ = (ℝy + Ê_k)^{⊥_Ω}`; Lemma 5.7 second sentence) -/
theorem gWneg_map_aSL_le
    (hRd : DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {k : ℕ}
    (hk : k ≤ (I.G.V.N - 2) / 2) (t : ℝ) (η : Measure (unitAreaLocus A)) {b : I.G.Cmp}
    (hb : b ∈ I.G.completeC)
    (hg : I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
      ((I.genI (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl))).basePt b))
    (hg' : I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl)
      ((I.genI (I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl))).basePt (I.G.τa t b))) :
    I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (η.map fun y => SL2.aSL t • y) (I.G.τa t b) ≤
      (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η b).map (BoxFlow.flatLmap I t b) := by
  have hb' := I.G.complete_τa t b hb
  refine le_map_flatLmap I t hb ?_
  rintro _ ⟨w', hw', rfl⟩
  have hw'' : w' ∈ I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (η.map fun y => SL2.aSL t • y)
      (I.G.τa t b) := hw'
  rw [gWneg_eq_comap I FI Fl _ hb' hg'.1 _ hk, Submodule.mem_comap,
    range_relPl_rdC_τa hRd hgap hk t hb hg hg'] at hw''
  have hy : I.G.V.Ωf (I.G.secι (I.G.τa t b) w') (I.G.secY b) = 0 := by
    have h1 := (I.G.sec_spec hb').2.2.1 w'
    rw [BoxFlow.secY_τa t hb, map_smul, smul_eq_zero] at h1
    exact h1.resolve_left (Real.exp_pos _).ne'
  have hmem : I.G.secCoord b (I.G.secι (I.G.τa t b) w') ∈
      I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η b := by
    rw [gWneg_eq_comap I FI Fl _ hb hg.1 η hk, Submodule.mem_comap, I.G.secι_secCoord hb hy]
    exact hw''
  exact ⟨_, hmem, I.G.secι_secCoord hb hy⟩

end Stages

section SecFlow

variable {I : StratumInputs 𝔐 μ}

private lemma measurable_flatT' (t : ℝ) (b : I.G.Cmp) :
    Measurable fun w => BoxFlow.flatLmap I t b w + BoxFlow.flatC I t b :=
  ((BoxFlow.flatLmap I t b).continuous_of_finiteDimensional.add continuous_const).measurable

/-- **The section hypothesis is carried by the diagonal flow, with the inclusion of stage subspaces
required only on almost every complete component with nonzero leaf**. -/
theorem secAt_map_aSL_ae (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (t : ℝ) {W W' : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    (hW : ∀ (β' : Measure I.G.Cmp) (κ'' : I.G.Cmp → Measure I.G.Mt), SigmaFinite β' →
      IsFiberDisintegration (I.G.lift (η.map fun y => SL2.aSL t • y)) I.G.comp β' κ'' →
      ∀ᵐ b' ∂β', b' ∈ I.G.completeC → κ'' b' ≠ 0 →
        W' b' ≤ (W ((I.G.τa t).symm b')).map (BoxFlow.flatLmap I t ((I.G.τa t).symm b')))
    (hsec : I.SecAt W η) : I.SecAt W' (η.map fun y => SL2.aSL t • y) := by
  intro β' κ'' hσ hdis
  set e := I.G.τa t
  have hσ' : SigmaFinite (β'.map e.symm) := e.symm.sigmaFinite_map
  have h1 := hsec _ _ hσ' (BoxFlow.isFiberDisintegration_pull t η hdis)
  rw [← MeasurableEquiv.map_ae] at h1
  have h2 := Cover.ae_isLocallyFiniteMeasure_leaf I7 (η.map fun y => SL2.aSL t • y) hdis
  filter_upwards [h1, h2, hW β' κ'' hσ hdis] with b' hb'1 hb'loc hWb hb'c
  by_cases hκ0 : κ'' b' = 0
  · have e0 : I.G.secLeaf κ'' b' = 0 := by simp [Cover.secLeaf, hκ0]
    rw [e0]
    exact flatAlong_of_map_add_eq _ _ fun v _ => Measure.map_zero _
  set b := e.symm b'
  have hbc : b ∈ I.G.completeC := by
    have h3 : b = I.G.comp (SL2.aSL (-t) • I.G.Φ b' 0) := by
      rw [comp_aSL_neg I, I.G.comp_Φ b' hb'c]
    rw [h3, I.G.comp_a]
    exact I.G.complete_τa _ _ (by rw [I.G.comp_Φ b' hb'c]; exact hb'c)
  have hflat := hb'1 hbc
  have := Cover.secLeaf_isLocallyFiniteMeasure (κ' := κ'') I7 hb'c
  refine flatAlong_of_map_add_eq _ _ fun v' hv' => ?_
  obtain ⟨v, hv, rfl⟩ := hWb hb'c hκ0 hv'
  rw [BoxFlow.secLeaf_pull_map I7 t hb'c]
  set θb := I.G.secLeaf (fun b => (κ'' (I.G.τa t b)).map fun q => SL2.aSL (-t) • q) b
  have hTm := measurable_flatT' (I := I) t b
  rw [Measure.map_map (measurable_add_const _) hTm]
  have e1 : ((· + BoxFlow.flatLmap I t b v) ∘ fun w => BoxFlow.flatLmap I t b w +
      BoxFlow.flatC I t b) =
      (fun w => BoxFlow.flatLmap I t b w + BoxFlow.flatC I t b) ∘ (· + v) := by
    funext w
    simp only [Function.comp_apply, map_add]
    abel
  rw [e1, ← Measure.map_map hTm (measurable_add_const _), hflat.map_add_eq hv]

end SecFlow

section StageFlow

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}

/-- **Both reading points are good on almost every component**: if the reading predicate holds
almost surely for `η` and for `(a_t)_* η`, then for every disintegration of the counting lift of
`(a_t)_* η`, almost every complete component `b'` with nonzero leaf has good reading points at
`b'` and at `τ_t⁻¹ b'`. -/
theorem ae_rdGood_pair (I7 : Sec7Inputs I.G) (Gd : unitAreaLocus A → Prop)
    (η : Measure (unitAreaLocus A)) (t : ℝ)
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl Gd x)
    (hRη' : ∀ᵐ x ∂(η.map fun y => SL2.aSL t • y), I.RdGood FI Fl Gd x)
    {β' : Measure I.G.Cmp} {κ'' : I.G.Cmp → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift (η.map fun y => SL2.aSL t • y)) I.G.comp β' κ'') :
    ∀ᵐ b' ∂β', b' ∈ I.G.completeC → κ'' b' ≠ 0 →
      (I.G.τa t).symm b' ∈ I.G.completeC ∧
      I.RdGood FI Fl Gd ((I.genI (I.RdGood FI Fl Gd)).basePt ((I.G.τa t).symm b')) ∧
      I.RdGood FI Fl Gd ((I.genI (I.RdGood FI Fl Gd)).basePt
        (I.G.τa t ((I.G.τa t).symm b'))) := by
  have h1 := I.ae_gStages_good I7 FI Fl Gd _ hRη' hdis
  have h2 := I.ae_gStages_good I7 FI Fl Gd η hRη (BoxFlow.isFiberDisintegration_pull t η hdis)
  rw [← MeasurableEquiv.map_ae] at h2
  filter_upwards [h1, h2] with b' hb'1 hb'2 hb'c hκ
  set e := I.G.τa t
  have heb : e (e.symm b') = b' := MeasurableEquiv.apply_symm_apply _ _
  have hbc : e.symm b' ∈ I.G.completeC := by
    have h3 : e.symm b' = I.G.comp (SL2.aSL (-t) • I.G.Φ b' 0) := by
      rw [comp_aSL_neg I, I.G.comp_Φ b' hb'c]
    rw [h3, I.G.comp_a]
    exact I.G.complete_τa _ _ (by rw [I.G.comp_Φ b' hb'c]; exact hb'c)
  have hκ' : (κ'' (e (e.symm b'))).map (fun q => SL2.aSL (-t) • q) ≠ 0 := by
    rw [heb]
    intro h0
    exact hκ ((Measure.map_eq_zero_iff
      (I.G.continuous_smul_const _).measurable.aemeasurable).1 h0)
  refine ⟨hbc, hb'2 hbc hκ', ?_⟩
  rw [heb]
  exact hb'1 hb'c hκ

/-- **`SecAt` along the diagonal flow at the positive (and neutral) stages** (tex 2457–2490, Lemma
7.7 "The first row receives the common factor `e^{j}`", Lemma 5.7 second sentence, Definition 7.4):
flat volume of `η` along `W_ℓ(η) = span(y, Ê_ℓ, S(η))` gives flat volume of `(a_t)_* η` along
`W_ℓ((a_t)_* η)`, for `ℓ ≤ dim B / 2`.  Hypotheses: `I7` (G); `hRd` (G, `DiagCharts`, tex
1899–1913); `hgap` (Theorem 3.1); `η` finite (D: a label); `hRη` (the reading predicate holds
`η`-a.s., as in `StratumInputs.posData_exists`); `hRη'` (the same for `(a_t)_* η`: Proposition 5.3
(ii) "uniformly over the earlier measures `ρ_s`", Lemma 5.6 "Uniformly in `j`", the conull set of
Lemma 5.7; see `ae_rdGood_of_inputs`); `hsec`. -/
theorem secAt_gWpos_map_aSL (I7 : Sec7Inputs I.G)
    (hRd : DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {ℓ : ℕ}
    (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] (t : ℝ)
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hRη' : ∀ᵐ x ∂(η.map fun y => SL2.aSL t • y), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hsec : I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η) :
    I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (η.map fun y => SL2.aSL t • y))
      (η.map fun y => SL2.aSL t • y) := by
  refine secAt_map_aSL_ae I7 η t (fun β' κ'' _ hdis => ?_) hsec
  filter_upwards [ae_rdGood_pair I7 _ η t hRη hRη' hdis] with b' hb' hb'c hκ
  obtain ⟨hbc, hg, hg'⟩ := hb' hb'c hκ
  have h := gWpos_map_aSL_le hRd hgap hℓ t η hbc hg hg'
  rwa [MeasurableEquiv.apply_symm_apply] at h

/-- **`SecAt` along the diagonal flow at the negative stages** (tex 2492–2499,
`W = π⁻¹F_k^⊥ ∩ y^⊥`; Lemma 7.7, Lemma 5.7 second sentence), for `k ≤ dim B / 2`.
Hypotheses as in `secAt_gWpos_map_aSL`. -/
theorem secAt_gWneg_map_aSL (I7 : Sec7Inputs I.G)
    (hRd : DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {k : ℕ}
    (hk : k ≤ (I.G.V.N - 2) / 2) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η] (t : ℝ)
    (hRη : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hRη' : ∀ᵐ x ∂(η.map fun y => SL2.aSL t • y), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hsec : I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η) :
    I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (η.map fun y => SL2.aSL t • y))
      (η.map fun y => SL2.aSL t • y) := by
  refine secAt_map_aSL_ae I7 η t (fun β' κ'' _ hdis => ?_) hsec
  filter_upwards [ae_rdGood_pair I7 _ η t hRη hRη' hdis] with b' hb' hb'c hκ
  obtain ⟨hbc, hg, hg'⟩ := hb' hb'c hκ
  have h := gWneg_map_aSL_le hRd hgap hk t η hbc hg hg'
  rwa [MeasurableEquiv.apply_symm_apply] at h

end StageFlow

section CanonFlow

/-- **Two sections of a map with a common measurable left inverse and the same image measure
agree almost everywhere** (graphs of measurable sections; the target has a measurable
diagonal). -/
theorem ae_eq_of_map_eq_of_leftInv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq β] {m : Measure α} {s₁ s₂ : α → β} {r : β → α} (hs₁ : Measurable s₁)
    (hs₂ : Measurable s₂) (hr : Measurable r) (h₁ : ∀ a, r (s₁ a) = a) (h₂ : ∀ a, r (s₂ a) = a)
    (hmap : m.map s₁ = m.map s₂) : ∀ᵐ a ∂m, s₁ a = s₂ a := by
  set E := {z : β | z = s₂ (r z)}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_id (hs₂.comp hr)
  have h0 : m.map s₂ Eᶜ = 0 := by
    rw [Measure.map_apply hs₂ hE.compl]
    have e : s₂ ⁻¹' Eᶜ = ∅ := by
      ext a
      simp only [E, mem_preimage, mem_compl_iff, mem_ofPred_eq, h₂, not_true_eq_false,
        mem_empty_iff_false]
    rw [e, measure_empty]
  rw [← hmap, Measure.map_apply hs₁ hE.compl] at h0
  rw [ae_iff]
  refine measure_mono_null (fun a ha => ?_) h0
  simp only [mem_ofPred_eq] at ha
  simp only [E, mem_preimage, mem_compl_iff, mem_ofPred_eq, h₁]
  exact ha

variable (I : StratumInputs 𝔐 μ)

/-- **The canonical flags of `ν` and of `(a_t)_* ν` are related by the diagonal flow**
(Proposition 5.3 (i): "Any `U`-invariant lift of `ρ` to complete flags of `B` equals `(F_i)`
almost surely … The flags at negative times are the flat transports of these flags"): if `Fl`
is the canonical flag of `ν` and `Fl'` that of `(a_t)_* ν`, then `Fl'(a_t ω) = a_t Fl(ω)` for
almost every base point `ω`.  Proof: `a_t` normalizes `U` (`u_s a_t = a_t u_{e^{-2t}s}`), so the
`a_t`-transport of the graph measure of `Fl` is a `U`-invariant lift of `(a_t)_* ν`; uniqueness
for `(a_t)_* ν` identifies it with the graph measure of `Fl'`; graphs of sections with the same
image measure agree almost everywhere. -/
theorem canonFlag_map_aSL (FI : FlatInputs I.G) (ν : Measure (unitAreaLocus A))
    [IsProbabilityMeasure ν] (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    {Fl Fl' : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
    (hFl : I.IsCanonFlag FI ν Fl) (t : ℝ)
    (hFl' : I.IsCanonFlag FI (ν.map fun y => SL2.aSL t • y) Fl') (k : ℕ)
    (hk : k ≤ I.G.V.N - 2) :
    ∀ᵐ ω ∂(ν.map (Cover.FlatBundle.τB FI)), Fl' k hk (SL2.aSL t • ω) = SL2.aSL t • Fl k hk ω := by
  obtain ⟨hm, hπ, hFU, -, -, -⟩ := hFl
  obtain ⟨hm', hπ', -, -, hun', -⟩ := hFl'
  have hτ := Cover.FlatBundle.measurable_τB FI
  have hsB : ∀ h : SL(2, ℝ), Measurable fun ω : Cover.FlatBundle FI 0 => h • ω :=
    fun h => (continuous_const_smul h).measurable
  have hsS : ∀ h : SL(2, ℝ), Measurable fun z : Cover.FlatBundle.bSub FI k => h • z :=
    fun h => (((continuous_const_smul h).comp continuous_subtypeVal).subtype_mk _).measurable
  have hpr : Measurable fun z : Cover.FlatBundle.bSub FI k => Cover.FlatBundle.piB FI k z.1 :=
    ((Cover.FlatBundle.continuous_piB FI k).comp continuous_subtypeVal).measurable
  set ρB := ν.map (Cover.FlatBundle.τB FI) with hρB
  -- the base measure of `(a_t)_* ν`
  have hρ' : (ν.map fun y => SL2.aSL t • y).map (Cover.FlatBundle.τB FI) =
      ρB.map fun ω => SL2.aSL t • ω := by
    rw [Measure.map_map hτ (measurable_smul_unitArea _), hρB,
      Measure.map_map (hsB _) hτ]
    exact Measure.map_congr (hgood.mono fun x hx => Cover.FlatBundle.τB_smul FI _ hx)
  set lam := (ρB.map (Fl k hk)).map fun z => SL2.aSL t • z with hlam
  have hlamU : ∀ s : ℝ, lam.map (fun z => SL2.uSL s • z) = lam := by
    intro s
    rw [hlam, Measure.map_map (hsS _) (hsS _)]
    have e : ((fun z : Cover.FlatBundle.bSub FI k => SL2.uSL s • z) ∘
        fun z => SL2.aSL t • z) = (fun z => SL2.aSL t • z) ∘
          fun z => SL2.uSL (Real.exp (-2 * t) * s) • z := funext fun z => by
      simp only [Function.comp_apply, ← mul_smul, BackwardMoments.uSL_mul_aSL']
    rw [e, ← Measure.map_map (hsS _) (hsS _), hFU k hk]
  have hlamπ : lam.map (fun z => Cover.FlatBundle.piB FI k z.1) =
      (ν.map fun y => SL2.aSL t • y).map (Cover.FlatBundle.τB FI) := by
    rw [hρ', hlam, Measure.map_map hpr (hsS _)]
    have e : ((fun z : Cover.FlatBundle.bSub FI k => Cover.FlatBundle.piB FI k z.1) ∘
        fun z => SL2.aSL t • z) = (fun ω => SL2.aSL t • ω) ∘
          fun z => Cover.FlatBundle.piB FI k z.1 := funext fun z => by
      simp only [Function.comp_apply, SubMulAction.val_smul, Cover.FlatBundle.piB_smul]
    rw [e, ← Measure.map_map (hsB _) hpr, Measure.map_map hpr (hm k hk)]
    have e2 : ((fun z : Cover.FlatBundle.bSub FI k => Cover.FlatBundle.piB FI k z.1) ∘
        Fl k hk) = id := funext fun ω => hπ k hk ω
    rw [e2, Measure.map_id]
  have hlam1 : IsProbabilityMeasure lam := by
    rw [hlam]; infer_instance
  have huniq := hun' k hk lam hlam1 hlamU hlamπ
  rw [hρ'] at huniq
  have hmap : ρB.map (fun ω => Fl' k hk (SL2.aSL t • ω)) =
      ρB.map (fun ω => SL2.aSL t • Fl k hk ω) := by
    have e1 : (fun ω => Fl' k hk (SL2.aSL t • ω)) = Fl' k hk ∘ fun ω => SL2.aSL t • ω := rfl
    have e2 : (fun ω => SL2.aSL t • Fl k hk ω) = (fun z => SL2.aSL t • z) ∘ Fl k hk := rfl
    rw [e1, e2, ← Measure.map_map (hm' k hk) (hsB _), ← Measure.map_map (hsS _) (hm k hk),
      ← huniq]
  refine ae_eq_of_map_eq_of_leftInv ((hm' k hk).comp (hsB _)) ((hsS _).comp (hm k hk))
    ((hsB (SL2.aSL (-t))).comp hpr) (fun ω => ?_) (fun ω => ?_) hmap
  · show SL2.aSL (-t) • Cover.FlatBundle.piB FI k (Fl' k hk (SL2.aSL t • ω)).1 = ω
    rw [hπ' k hk, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  · show SL2.aSL (-t) • Cover.FlatBundle.piB FI k (SL2.aSL t • Fl k hk ω).1 = ω
    rw [SubMulAction.val_smul, Cover.FlatBundle.piB_smul, hπ k hk, ← mul_smul, SL2.aSL_mul,
      neg_add_cancel, SL2.aSL_zero, one_smul]

end CanonFlow

section Reading

variable (I : StratumInputs 𝔐 μ)

/-- **The reading predicate holds almost surely for any measure with the inputs of Lemma 5.7**
(`ae_baseGood` and `ae_gd57`, for an arbitrary probability measure `ν'`, e.g. an earlier law
`(a_{-j})_* ν`, whose canonical flag is `Fl`). -/
theorem ae_rdGood_of_inputs (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (FI : FlatInputs I.G) [𝔐.CoverFacts]
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1) (ν' : Measure (unitAreaLocus A))
    [IsProbabilityMeasure ν'] (hgood : ∀ᵐ x ∂ν', x ∈ I.G.good) (hFl : I.IsCanonFlag FI ν' Fl)
    (hyν : ∀ᵐ x ∂ν', ∀ p : I.G.Mt, I.G.pr p = x → I.G.YperpEventually p)
    (H : I.L57Inputs FI Fl Kc Γm Γp ν') :
    ∀ᵐ x ∂ν', I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x := by
  have hBG := I.ae_baseGood hg hκ x₀ FI ν' hgood Fl hFl
  filter_upwards [hBG, I.ae_gd57 FI Fl Kc Γm Γp hrow ν' hBG hyν H] with x h1 h2
  exact ⟨h1, h2⟩

end Reading

end FlagFlow
end Thm18
end RationalBilliards
