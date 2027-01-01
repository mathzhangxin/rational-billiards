/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.StageDataFromProjections
import RationalBilliards.Sec07_Leaves.CaseIndependentOfFrame
import RationalBilliards.Sec05_Flags.FlagFlow
import RationalBilliards.Sec08_Matching.LabelCode

/-!
# Canonical planes of the stages

Lemma 5.7 on the normalized components: two generic centres with the same normalized component have
the same relative plane (`range_relPl_eq_of_cn`, tex 1884–1889, 2675–2677). With it the stage
planes are read, at almost every centre of almost every label, from projection fields that are
measurable in the label and the point (`ae_secPlane_PposSec`, `ae_secPlane_PnegSec`), and the sets
of labels in the three cases of a stage are null measurable.
-/

open MeasureTheory Set Filter
open scoped Matrix MatrixGroups ENNReal

namespace RationalBilliards
namespace Thm18
namespace CanonPlanes

open Dynamics Moduli StratumInputs StratumInputs.CoordData CanonStage CanonData GeomCoords
open FlatGr CanonFr CanonStageData CaseQFree CD2

set_option linter.unusedSectionVars false

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}

section Normalized

variable {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}

/-- the diagonal move bringing a center onto the component of another center with the same
normalized component -/
lemma comp_aSL_of_cn_eq {q q' : I.G.Mt} (hc : cn I q = cn I q') :
    I.G.comp (SL2.aSL (-(nrm I q - nrm I q')) • q') = I.G.comp q := by
  have e : SL2.aSL (-(nrm I q - nrm I q')) • q' = SL2.aSL (-nrm I q) • Z0 I q' := by
    rw [Z0, ← mul_smul, SL2.aSL_mul]
    congr 2
    ring
  rw [e, I.G.comp_a]
  change I.G.τa (-nrm I q) (cn I q') = _
  rw [← hc]
  change I.G.τa (-nrm I q) (I.G.comp (SL2.aSL (nrm I q) • q)) = _
  rw [← I.G.comp_a, ← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]

/-- **Lemma 5.7 on the normalized components** (tex 1884–1889, 2675–2677: "the spaces `W`, `W⁺` …
are common to the regular centers over the normalized component"): two centers of the conull set of
Lemma 5.7 with the same normalized component have the same relative plane `ℝy + Ê_i`.  This is the
second sentence of Lemma 5.7 (`FlagFlow.range_relPl_eq_of_diag`) with the diagonal time
`nrm q − nrm q'`.  Hypotheses: `hRd` (G: `DiagCharts`, the return charts after a diagonal move, tex
1899–1913); `hgap` (Theorem 3.1); `hq`, `hq'` (the conull set of Lemma 5.7). -/
theorem range_relPl_eq_of_cn (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1)) {i : ℕ}
    (hi : i ≤ (I.G.V.N - 2) / 2) {q q' : I.G.Mt} (hq : I.Good57 FI Fl Kc Γm Γp q)
    (hq' : I.Good57 FI Fl Kc Γm Γp q') (hc : cn I q = cn I q') :
    LinearMap.range (I.relPl FI Fl i q).mulVecLin =
      LinearMap.range (I.relPl FI Fl i q').mulVecLin :=
  (FlagFlow.range_relPl_eq_of_diag I hRd hgap hi _ hq hq' (comp_aSL_of_cn_eq hc)).symm

/-- the normalized component of a center on a complete component is complete -/
lemma cn_mem_completeC {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) :
    cn I q ∈ I.G.completeC := by
  change I.G.comp (SL2.aSL (nrm I q) • q) ∈ I.G.completeC
  rw [I.G.comp_a]
  exact I.G.complete_τa _ _ hq

variable (FI Fl Kc Γm Γp) in
/-- **The good centers of a label**: a measurable `lift η`-conull set of centers of the conull
set of Lemma 5.7 on complete components (hence with complete normalized component), from the
reading predicate and Lemma 7.2 almost surely (`hRd`, `hcompl`: E). -/
theorem exists_goodSet (η : Measure (unitAreaLocus A))
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcompl : ∀ᵐ x ∂η, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC) :
    ∃ G : Set I.G.Mt, MeasurableSet G ∧ I.G.lift η Gᶜ = 0 ∧
      ∀ q ∈ G, I.Good57 FI Fl Kc Γm Γp q ∧ I.G.comp q ∈ I.G.completeC ∧
        cn I q ∈ I.G.completeC := by
  have h : ∀ᵐ q ∂(I.G.lift η), I.Good57 FI Fl Kc Γm Γp q ∧ I.G.comp q ∈ I.G.completeC :=
    I.ae_lift_of_ae η ((hRd.and hcompl).mono fun x hx p hp => ⟨hx.1.2 p hp, hx.2 p hp⟩)
  refine ⟨(toMeasurable (I.G.lift η) {q | ¬ (I.Good57 FI Fl Kc Γm Γp q ∧
    I.G.comp q ∈ I.G.completeC)})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
  · rw [compl_compl, measure_toMeasurable]; exact ae_iff.1 h
  · intro q hq
    have hq' : I.Good57 FI Fl Kc Γm Γp q ∧ I.G.comp q ∈ I.G.completeC := by
      by_contra hn
      exact hq (subset_toMeasurable _ _ hn)
    exact ⟨hq'.1, hq'.2, cn_mem_completeC hq'.2⟩

end Normalized

section Positive

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **The stage direction of a positive stage lies in `W_{ℓ+1}`** at almost every center of a
complete component ("`e` the positive lift of `Ê_{ℓ+1}/Ê_ℓ`", tex 2466–2482, read at the reading
center and carried to every center by Lemma 5.7; the argument of `StratumInputs.posData_exists`).
Hypotheses: `I7`, `hR` (G); `hgap` (Theorem 3.1); `hRd` (the reading predicate `η`-a.s.); `hs`,
`hℓ` (D). -/
theorem ae_gEpos_mem (I7 : Sec7Inputs I.G)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {s : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.secι (I.G.comp p) (I.gEpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η (I.G.comp p)) ∈
        LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', -, -, hκ'⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  filter_upwards [I.ae_of_reading_rdC I7 Fl η hκ' hR hgap hRd (i := ℓ + 1) (by omega)
    (fun b U => I.G.secι b (I.gEpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η b) ∈ I.relStab η ⊔ U)
    (fun b hb hg => by
      rw [← I.map_gWpos_eq FI Fl _ hb hg.1 η (j := ℓ + 1) (by omega)]
      refine Submodule.mem_map_of_mem ?_
      rw [(I.gStage_spec FI Fl _).2.1]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))] with p hp hc
  rw [I.range_WposF FI Fl hs (ℓ + 1) p]
  exact hp hc

/-- a frame of a complement of `S` with the three properties of `ιQr_spec` is a `QFrame` -/
lemma qFrame_of_spec {η : Measure (unitAreaLocus A)} {d : ℕ}
    {ι : Matrix (Fin I.G.V.dV) (Fin d) ℝ}
    (h : Function.Injective (Matrix.mulVecLin ι) ∧ (∀ q, ι *ᵥ q ∈ I.G.V.K) ∧
      LinearMap.range (Matrix.mulVecLin ι) ⊓ I.relStab η = ⊥) : QFrame I η ι := by
  obtain ⟨hinj, hK, hS⟩ := h
  refine ⟨hK, fun q hq => ?_⟩
  have h1 : ι *ᵥ q ∈ LinearMap.range (Matrix.mulVecLin ι) ⊓ I.relStab η := ⟨⟨q, rfl⟩, hq⟩
  rw [hS] at h1
  exact hinj (by
    change ι *ᵥ q = ι *ᵥ 0
    rw [Matrix.mulVec_zero]
    exact h1)

variable [PolishSpace (unitAreaLocus A)]

/-- **The canonical positive family consists of the paper's frame-free coordinate data**
(`PosDataQ`, CaseQFree) at the label of almost every point: the frames `(y, A)` of
`W_ℓ = span(y, S, Ê_ℓ)`, `e ∈ W_{ℓ+1} \ W_ℓ` and `hlink` for the stage direction `gEpos ℓ`
((7.3), tex 2457–2482), and the Borel frame `ιQM` of a complement of `S(lab z)` in `K`
(Definition 7.4).  The inputs of `coordProps_posFamilyZ` are all derived here: the
cn-constancy `hG` from Lemma 5.7 on the normalized components (`range_relPl_eq_of_cn`), the
nesting from Proposition 5.3 (`range_relPl_le`), the stage direction from the reading
(`ae_gEpos_mem`).

Hypotheses: `I7`, `GD` (G); `hFl` (D); `hRd` (G: `DiagCharts`, Lemma 5.7 after a diagonal move, tex
1886–1913); `hgap` (Theorem 3.1); `hlab`, `hlab1` (D: a measurable labelling by sub-probability
measures); `hRν`, `hcν` (the reading predicate and Lemma 7.2 almost surely for almost every label);
`hℓ` (D: a positive stage `ℓ < n`). -/
theorem posDataQ_posFamilyZ (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hFl : ∀ k hk, Measurable (Fl k hk)) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hlab1 : ∀ z, lab z univ ≤ 1) (ν : Measure (unitAreaLocus A)) [IsFiniteMeasure ν]
    (hRν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s →
      PosDataQ FI Fl Kc Γm Γp s ℓ (lab z) ((posFamilyZ I7 hlab hlab1 ν FI GD hFl s ℓ).D z) := by
  have hR := FlagFlow.hR_of_hRd I hRd
  have hfin : ∀ z, IsFiniteMeasure (lab z) := fun z =>
    ⟨(hlab1 z).trans_lt ENNReal.one_lt_top⟩
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have h := coordProps_posFamilyZ I7 hlab hlab1 ν FI GD hFl s ℓ (by omega)
    (esec := fun η => I.gEpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) ?_ ?_ ?_
  · filter_upwards [h] with z hz hs
    obtain ⟨h1, h2⟩ := hz hs
    exact ⟨qFrame_of_spec h2, h1⟩
  · filter_upwards [hRν, hcν] with z hz hc hs
    obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp (lab z) hz hc
    refine ⟨G, hGm, hG0, fun q hq => ⟨(hG q hq).1.1.1, (hG q hq).2.2⟩, ?_⟩
    intro q hq q' hq' hcn
    rw [I.range_WposF FI Fl hs ℓ q, I.range_WposF FI Fl hs ℓ q',
      I.range_WposF FI Fl hs (ℓ + 1) q, I.range_WposF FI Fl hs (ℓ + 1) q',
      range_relPl_eq_of_cn hRd hgap (i := ℓ) hℓ.le (hG q hq).1 (hG q' hq').1 hcn,
      range_relPl_eq_of_cn hRd hgap (i := ℓ + 1) hℓ (hG q hq).1 (hG q' hq').1 hcn]
    exact ⟨rfl, rfl⟩
  · filter_upwards [hRν] with z hz hs
    have hgood : ∀ᵐ p ∂(I.G.lift (lab z)), I.Good57 FI Fl Kc Γm Γp p :=
      I.ae_lift_of_ae (lab z) (hz.mono fun x hx p hp => hx.2 p hp)
    filter_upwards [hgood] with p hp
    rw [I.range_WposF FI Fl hs ℓ p, I.range_WposF FI Fl hs (ℓ + 1) p]
    exact sup_le_sup_left (I.range_relPl_le FI Fl hp.1.2.1 hℓ) _
  · filter_upwards [hRν] with z hz hs
    exact ae_gEpos_mem FI Fl Kc Γm Γp I7 hR hgap (lab z) hz hs hℓ

end Positive

section Negative

variable (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- the point field of projections onto the negative stage plane `(ℝy + Ê_k)^{⊥_Ω}` (frame
`WnegF m k`; label-free) -/
noncomputable def ptWneg (m k : ℕ) (p : I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  projOf (I.WnegF FI Fl m k p)

lemma measurable_ptWneg (hFl : ∀ k hk, Measurable (Fl k hk)) (m k : ℕ) :
    Measurable (ptWneg (I := I) FI Fl m k) :=
  measurable_projOf (I.measurable_WnegF FI Fl hFl m k)

/-- **the Borel family of canonical negative coordinate data along the points** (the named
`DnegC`): at the point `z`, the canonical data (`coordOfProj` of the component projections
`cnProj` over the counting lift of `lab z`) of the point fields of projections onto
`W_k^- = (ℝy + Ê_k)^{⊥_Ω}` and `W_{k-1}^-` (tex 2492–2499); `Q = 0`.  Frames constant on
components and jointly Borel in `(z, p)` (`CaseParam.PCoord`). -/
noncomputable def negFamilyZ (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hFl : ∀ k hk, Measurable (Fl k hk)) {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) (k : ℕ) : CaseParam.PCoord I (unitAreaLocus A) (I.dwn k) 0 :=
  pcoordOf I I7 GD hlab (I.dwn k) 0 (fun _ => ptWneg FI Fl (I.dwn k + 1) k)
    (fun _ => ptWneg FI Fl (I.dwn k + 2) (k - 1))
    ((measurable_ptWneg FI Fl hFl _ _).comp measurable_snd)
    ((measurable_ptWneg FI Fl hFl _ _).comp measurable_snd) (fun _ => 0) measurable_const

/-- **The stage direction of a negative stage lies in `W_{k-1}^-`** at almost every center of a
complete component (the argument of `StratumInputs.negData_exists`; tex 2492–2499).
Hypotheses as in `ae_gEpos_mem`, with `1 ≤ k ≤ n`. -/
theorem ae_gEneg_mem (I7 : Sec7Inputs I.G)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.G.secι (I.G.comp p) (I.gEneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η (I.G.comp p)) ∈
        LinearMap.range (I.WnegF FI Fl (I.dwn k + 2) (k - 1) p).mulVecLin := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', -, -, hκ'⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  have hgood : ∀ᵐ p ∂(I.G.lift η), I.Good57 FI Fl Kc Γm Γp p :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hx.2 p hp)
  have hdV := I.dV_eq
  have hm2 : I.dwn (j + 1) + 2 + (j + 1) = I.G.V.dV := by unfold dwn; omega
  filter_upwards [I.ae_of_reading_rdC I7 Fl η hκ' hR hgap hRd (i := j) (by omega)
    (fun b U => I.G.secι b (I.gEneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) (j + 1) η b) ∈
      I.omegaPerp U)
    (fun b hb hg => by
      refine I.secι_mem_omegaPerp_of_gWneg FI Fl _ hb hg.1 η (j := j) (by omega) ?_
      have h := (I.gStage_spec FI Fl (I.Gd57 FI Kc Γm Γp Fl)).2.2.2 (j + 1) (by omega) η b
      change I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) j η b = _ at h
      rw [h]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)),
    hgood] with p hp hgp hc
  rw [Nat.add_sub_cancel, (I.WnegF_spec FI Fl (k := j) (by omega) hm2 hgp.1.1).1]
  exact hp hc

/-- **The canonical negative family consists of the paper's coordinate data** (`NegData`) at
the label of almost every point.  Inputs as in `posDataQ_posFamilyZ` (the negative planes are
label-free; their cn-constancy is Lemma 5.7 on the normalized components, `WnegF_spec`), with
`1 ≤ k ≤ n` (D). -/
theorem negData_negFamilyZ (I7 : Sec7Inputs I.G) (GD : GeomData I)
    (hFl : ∀ k hk, Measurable (Fl k hk)) (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hlab1 : ∀ z, lab z univ ≤ 1) (ν : Measure (unitAreaLocus A))
    (hRν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, I.NegData FI Kc Γm Γp Fl k (lab z) ((negFamilyZ FI Fl I7 GD hFl hlab k).D z) := by
  have hR := FlagFlow.hR_of_hRd I hRd
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hdV := I.dV_eq
  have hm1 : I.dwn (j + 1) + 1 + (j + 1 + 1) = I.G.V.dV := by unfold dwn; omega
  have hm2 : I.dwn (j + 1) + 2 + (j + 1) = I.G.V.dV := by unfold dwn; omega
  have hWs : ∀ p, I.G.pr p ∈ I.G.good →
      LinearMap.range (I.WnegF FI Fl (I.dwn (j + 1) + 1) (j + 1) p).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl (j + 1) p).mulVecLin) ∧
        0 < gramDet (I.WnegF FI Fl (I.dwn (j + 1) + 1) (j + 1) p) := fun p hp =>
    I.WnegF_spec FI Fl (by omega) hm1 hp
  have hWps : ∀ p, I.G.pr p ∈ I.G.good →
      LinearMap.range (I.WnegF FI Fl (I.dwn (j + 1) + 2) j p).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl j p).mulVecLin) ∧
        0 < gramDet (I.WnegF FI Fl (I.dwn (j + 1) + 2) j p) := fun p hp =>
    I.WnegF_spec FI Fl (by omega) hm2 hp
  filter_upwards [hRν, hcν] with z hz hc
  have : IsFiniteMeasure (lab z) := ⟨(hlab1 z).trans_lt ENNReal.one_lt_top⟩
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp (lab z) hz hc
  have hGae : ∀ᵐ q ∂(I.G.lift (lab z)), q ∈ G := ae_iff.2 hG0
  have hpr : ∀ q ∈ G, I.G.pr q ∈ I.G.good := fun q hq => (hG q hq).1.1.1
  refine coordProps_pcoordOf (L := lab) I7 GD hlab
    ((measurable_ptWneg FI Fl hFl _ _).comp measurable_snd)
    ((measurable_ptWneg FI Fl hFl _ _).comp measurable_snd) measurable_const z hGm hG0
    ?_ ?_ ?_ ?_ ?_ (ae_gEneg_mem FI Fl Kc Γm Γp I7 hR hgap (lab z) hz hk1 hkn)
  · intro q hq q' hq' hcn
    refine projI_eq_of_range_eq (hWs q (hpr q hq)).2.ne' (hWs q' (hpr q' hq')).2.ne' ?_
    rw [(hWs q (hpr q hq)).1, (hWs q' (hpr q' hq')).1,
      range_relPl_eq_of_cn hRd hgap (i := j + 1) hkn (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq q' hq' hcn
    rw [Nat.add_sub_cancel]
    refine projI_eq_of_range_eq (hWps q (hpr q hq)).2.ne' (hWps q' (hpr q' hq')).2.ne' ?_
    rw [(hWps q (hpr q hq)).1, (hWps q' (hpr q' hq')).1,
      range_relPl_eq_of_cn hRd hgap (i := j) (by omega) (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq
    exact isOrthProj_projI (hWs q (hpr q hq)).2.ne'
  · intro q hq
    rw [Nat.add_sub_cancel]
    exact isOrthProj_projI (hWps q (hpr q hq)).2.ne'
  · filter_upwards [hGae] with p hp
    rw [Nat.add_sub_cancel]
    refine ⟨(hG p hp).2.2, rfl, rfl, (hWs p (hpr p hp)).2, (hWps p (hpr p hp)).2, ?_, ?_⟩
    · rw [(hWs p (hpr p hp)).1]
      exact I.dev_snd_mem_omegaPerp FI Fl (j + 1) (hpr p hp)
    · rw [(hWs p (hpr p hp)).1, (hWps p (hpr p hp)).1]
      exact I.omegaPerp_anti (I.range_relPl_le FI Fl (hG p hp).1.1.2.1 (by omega))

end Negative

section Labels

/-- the labelling truncated to sub-probability measures (`0` where the mass exceeds `1`); it
agrees with the labelling at almost every point when the labels are almost surely
sub-probability measures -/
noncomputable def labT {Y : Type*} (lab : Y → Measure (unitAreaLocus A)) (z : Y) :
    Measure (unitAreaLocus A) :=
  haveI := Classical.dec (lab z univ ≤ 1)
  if lab z univ ≤ 1 then lab z else 0

lemma measurable_labT {Y : Type*} [MeasurableSpace Y] {lab : Y → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) : Measurable (labT lab) := by
  classical
  have hS : MeasurableSet {z | lab z univ ≤ 1} :=
    measurableSet_le ((Measure.measurable_coe MeasurableSet.univ).comp hlab) measurable_const
  exact Measurable.ite hS hlab measurable_const

lemma labT_univ_le {Y : Type*} (lab : Y → Measure (unitAreaLocus A)) (z : Y) :
    labT lab z univ ≤ 1 := by
  unfold labT
  split_ifs with h
  · exact h
  · simp

lemma ae_labT_eq {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {ν : Measure (unitAreaLocus A)}
    (hlab1 : ∀ᵐ z ∂ν, lab z univ ≤ 1) : ∀ᵐ z ∂ν, labT lab z = lab z := by
  filter_upwards [hlab1] with z hz
  simp [labT, hz]

end Labels

section Reduction

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (GD : GeomData I)
  (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
  (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
  (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
  {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
  (hbind : ν = ν.bind lab) (hlab1 : ∀ᵐ z ∂ν, lab z univ ≤ 1)
  (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
  (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)

include I7 GD hFl hRd hgap hlab hbind hlab1 hRν hcomplν

/-- the reading predicate and Lemma 7.2 almost surely for the truncated labels of almost every
point (from `ν = ∫ lab dν`) -/
private lemma ae_labT_good :
    (∀ᵐ z ∂ν, ∀ᵐ x ∂(labT lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) ∧
      ∀ᵐ z ∂ν, ∀ᵐ x ∂(labT lab z), ∀ p : I.G.Mt, I.G.pr p = x →
        I.G.comp p ∈ I.G.completeC := by
  have hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) :=
    hlab1.mono fun _ hz => ⟨hz.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨Gd, -, hGd0, hGdη⟩ := CaseMeas.exists_goodLabels hlab hbind hprob (hRν.and hcomplν)
  have h : ∀ᵐ z ∂ν, ∀ᵐ x ∂(labT lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x ∧
      ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC := by
    filter_upwards [hGd0, ae_labT_eq hlab1] with z hz he
    rw [he]
    exact (hGdη _ hz).2
  exact ⟨h.mono fun z hz => hz.mono fun x hx => hx.1, h.mono fun z hz => hz.mono fun x hx => hx.2⟩

/-- `dim S = s` is null measurable for the law of the labels (`nullMeasurableSet_finrank_eq`
for the truncated labelling, whose law is the law of the labels) -/
private lemma hLs_of_labT (s : ℕ) :
    NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s} (ν.map lab) := by
  have h := LabelNullMeasS.nullMeasurableSet_finrank_eq I I7 (measurable_labT hlab)
    (labT_univ_le lab) ν s
  rwa [Measure.map_congr (ae_labT_eq hlab1)] at h

/-- **`hCF` of `hcase_disc_pos_of_choiceFree`, proved** (no `hfam`): the canonical positive family
`posFamilyZ` (along the points, parameters `Λ = ` the points, `q = id`) consists of `PosDataQ` data
at the label of almost every point (`posDataQ_posFamilyZ`), so `CaseQFree.hCF_disc_pos_of_familyQ`
applies.  Hypotheses: `I7`, `GD` (G); `hFl` (D); `hRd` (G: `DiagCharts`, Lemma 5.7 after a diagonal
move, tex 1886–1913; it contains the chart input `hR` of Lemma 5.7, `FlagFlow.hR_of_hRd`); `hgap`
(Theorem 3.1); `ν`, `lab`, `hbind` (D: labels, Definition 2.4); `hlab1` (D: the labels are almost
surely probability measures, `IsLabel`); `hRν`, `hcomplν` (as in `hcase_disc_pos_of_choiceFree`);
`hℓ` (D). -/
theorem hCF_disc_pos_canon {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s ∧
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.DiscC (D.zetaU η)) η)}
      (ν.map lab) := by
  have := countablyGenerated_cmp GD
  have : StandardBorelSpace (unitAreaLocus A) := inferInstance
  have hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) :=
    hlab1.mono fun _ hz => ⟨hz.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨hRT, hcT⟩ := ae_labT_good I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν
    hcomplν
  have hP := posDataQ_posFamilyZ FI Fl Kc Γm Γp I7 GD hFl hRd hgap (measurable_labT hlab)
    (labT_univ_le lab) ν hRT hcT (s := s) hℓ
  have hfam : ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s →
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z)) (lab z) →
      (∃ l ∈ (univ : Set (unitAreaLocus A)), id l = z) ∧ ∀ l ∈ (univ : Set (unitAreaLocus A)),
        id l = z → PosDataQ FI Fl Kc Γm Γp s ℓ (lab z)
          ((posFamilyZ I7 (measurable_labT hlab) (labT_univ_le lab) ν FI GD hFl s ℓ).D l) := by
    filter_upwards [hP, ae_labT_eq hlab1] with z hz he hs _
    rw [he] at hz
    refine ⟨⟨z, mem_univ _, rfl⟩, fun l _ hl => ?_⟩
    subst hl
    exact hz hs
  exact hCF_disc_pos_of_familyQ I7 FI Fl hFl Kc Γm Γp (FlagFlow.hR_of_hRd I hRd) hgap hlab hbind
    hprob hRν hcomplν (q := id) measurable_id MeasurableSet.univ (s := s) hℓ
    (posFamilyZ I7 (measurable_labT hlab) (labT_univ_le lab) ν FI GD hFl s ℓ)
    (hLs_of_labT I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν hcomplν s) hfam

/-- **`hCF` of `hcase_mix_pos_of_choiceFree`, proved** (as `hCF_disc_pos_canon`, mixed case). -/
theorem hCF_mix_pos_canon {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    NullMeasurableSet {η | Module.finrank ℝ (I.relStab η) = s ∧
      (I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
        ∀ D, I.PosData FI Kc Γm Γp Fl s ℓ η D → I.CaseAt (I.MixC (D.zetaU η)) η)}
      (ν.map lab) := by
  have := countablyGenerated_cmp GD
  have : StandardBorelSpace (unitAreaLocus A) := inferInstance
  have hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) :=
    hlab1.mono fun _ hz => ⟨hz.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨hRT, hcT⟩ := ae_labT_good I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν
    hcomplν
  have hP := posDataQ_posFamilyZ FI Fl Kc Γm Γp I7 GD hFl hRd hgap (measurable_labT hlab)
    (labT_univ_le lab) ν hRT hcT (s := s) hℓ
  have hfam : ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s →
      I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z)) (lab z) →
      (∃ l ∈ (univ : Set (unitAreaLocus A)), id l = z) ∧ ∀ l ∈ (univ : Set (unitAreaLocus A)),
        id l = z → PosDataQ FI Fl Kc Γm Γp s ℓ (lab z)
          ((posFamilyZ I7 (measurable_labT hlab) (labT_univ_le lab) ν FI GD hFl s ℓ).D l) := by
    filter_upwards [hP, ae_labT_eq hlab1] with z hz he hs _
    rw [he] at hz
    refine ⟨⟨z, mem_univ _, rfl⟩, fun l _ hl => ?_⟩
    subst hl
    exact hz hs
  exact hCF_mix_pos_of_familyQ I7 FI Fl hFl Kc Γm Γp (FlagFlow.hR_of_hRd I hRd) hgap hlab hbind
    hprob hRν hcomplν (q := id) measurable_id MeasurableSet.univ (s := s) hℓ
    (posFamilyZ I7 (measurable_labT hlab) (labT_univ_le lab) ν FI GD hFl s ℓ)
    (hLs_of_labT I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν hcomplν s) hfam

/-- **`hCF` of `hcase_neg_of_choiceFree`, proved** (negative stage `k`, `1 ≤ k ≤ n`): the
canonical negative family `negFamilyZ` consists of `NegData` data at the label of almost every
point (`negData_negFamilyZ`). -/
theorem hCF_neg_canon {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) :
    NullMeasurableSet {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η →
      ∀ D, I.NegData FI Kc Γm Γp Fl k η D → I.CaseAt (I.DiscC (D.zetaU η)) η} (ν.map lab) := by
  have := countablyGenerated_cmp GD
  have : StandardBorelSpace (unitAreaLocus A) := inferInstance
  have hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) :=
    hlab1.mono fun _ hz => ⟨hz.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨hRT, hcT⟩ := ae_labT_good I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν
    hcomplν
  have hP := negData_negFamilyZ FI Fl Kc Γm Γp I7 GD hFl hRd hgap (measurable_labT hlab)
    (labT_univ_le lab) ν hRT hcT hk1 hkn
  have hfam : ∀ᵐ z ∂ν, I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (lab z)) (lab z) →
      (∃ l ∈ (univ : Set (unitAreaLocus A)), id l = z) ∧ ∀ l ∈ (univ : Set (unitAreaLocus A)),
        id l = z → I.NegData FI Kc Γm Γp Fl k (lab z)
          ((negFamilyZ FI Fl I7 GD hFl (measurable_labT hlab) k).D l) := by
    filter_upwards [hP, ae_labT_eq hlab1] with z hz he _
    rw [he] at hz
    refine ⟨⟨z, mem_univ _, rfl⟩, fun l _ hl => ?_⟩
    subst hl
    exact hz
  exact hCF_neg_of_familyQ I7 FI Fl hFl Kc Γm Γp (FlagFlow.hR_of_hRd I hRd) hgap hlab hbind
    hprob hRν hcomplν (q := id) measurable_id MeasurableSet.univ hk1 hkn
    (negFamilyZ FI Fl I7 GD hFl (measurable_labT hlab) k) hfam

/-- **The case implication of the paper's positive data is null measurable** (discrete case), from
the inputs of `hCF_disc_pos_canon` alone: `CaseMeas.hcase_disc_pos_of_choiceFree` with
`hCF := hCF_disc_pos_canon`. -/
theorem hcase_disc_pos_canon {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    NullMeasurableSet {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
      I.CaseAt (I.DiscC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η} (ν.map lab) :=
  CaseMeas.hcase_disc_pos_of_choiceFree FI Fl Kc Γm Γp I7 hFl (FlagFlow.hR_of_hRd I hRd) hgap ν
    lab hlab hbind (hlab1.mono fun _ hz => ⟨hz.trans_lt ENNReal.one_lt_top⟩) hRν hcomplν hℓ
    (hLs_of_labT I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν hcomplν s)
    (hCF_disc_pos_canon I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν hcomplν hℓ)

/-- **The case implication of the paper's positive data is null measurable** (mixed case). -/
theorem hcase_mix_pos_canon {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    NullMeasurableSet {η | I.SecAt (I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η) η →
      I.CaseAt (I.MixC ((I.Dpos FI Kc Γm Γp Fl s ℓ η).zetaU η)) η} (ν.map lab) :=
  CaseMeas.hcase_mix_pos_of_choiceFree FI Fl Kc Γm Γp I7 hFl (FlagFlow.hR_of_hRd I hRd) hgap ν
    lab hlab hbind (hlab1.mono fun _ hz => ⟨hz.trans_lt ENNReal.one_lt_top⟩) hRν hcomplν hℓ
    (hLs_of_labT I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν hcomplν s)
    (hCF_mix_pos_canon I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν hcomplν hℓ)

/-- **The case implication of the paper's negative data is null measurable**. -/
theorem hcase_neg_canon {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ (I.G.V.N - 2) / 2) :
    NullMeasurableSet {η | I.SecAt (I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η) η →
      I.CaseAt (I.DiscC ((I.Dneg FI Kc Γm Γp Fl k η).zetaU η)) η} (ν.map lab) :=
  CaseMeas.hcase_neg_of_choiceFree FI Fl Kc Γm Γp I7 hFl (FlagFlow.hR_of_hRd I hRd) hgap ν
    lab hlab hbind (hlab1.mono fun _ hz => ⟨hz.trans_lt ENNReal.one_lt_top⟩) hRν hcomplν hk1 hkn
    (hCF_neg_canon I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν hcomplν hk1 hkn)

end Reduction

section PlusFrames

variable [PolishSpace (unitAreaLocus A)] (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

variable (I) in
/-- a fixed frame of `K` (a basis of `K`, `dim K = r`), as a matrix -/
noncomputable def KM : Matrix (Fin I.G.V.dV) (Fin I.G.V.r) ℝ :=
  Matrix.of fun i j => ((Module.finBasisOfFinrankEq ℝ I.G.V.K I.finrank_K j : I.G.V.K) :
    Fin I.G.V.dV → ℝ) i

lemma KM_mulVec (c : Fin I.G.V.r → ℝ) :
    KM I *ᵥ c = (((Module.finBasisOfFinrankEq ℝ I.G.V.K I.finrank_K).equivFun.symm c :
      I.G.V.K) : Fin I.G.V.dV → ℝ) := by
  rw [Module.Basis.equivFun_symm_apply, Submodule.coe_sum]
  funext i
  simp only [Matrix.mulVec, dotProduct, KM, Matrix.of_apply, Finset.sum_apply,
    Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

lemma KM_mulVec_mem (c : Fin I.G.V.r → ℝ) : KM I *ᵥ c ∈ I.G.V.K := by
  rw [KM_mulVec]
  exact Submodule.coe_mem _

lemma KM_injective : Function.Injective (KM I).mulVec := by
  intro c c' h
  rw [KM_mulVec, KM_mulVec] at h
  exact (Module.finBasisOfFinrankEq ℝ I.G.V.K I.finrank_K).equivFun.symm.injective
    (Subtype.ext h)

lemma range_KM : LinearMap.range (KM I).mulVecLin = I.G.V.K := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact KM_mulVec_mem c
  · intro x hx
    refine ⟨(Module.finBasisOfFinrankEq ℝ I.G.V.K I.finrank_K).equivFun ⟨x, hx⟩, ?_⟩
    change KM I *ᵥ _ = x
    rw [KM_mulVec, LinearEquiv.symm_apply_apply]

/-- **the frame `[K | Ê_ℓ | y]` of `W⁺ = K + ℝy + Ê_ℓ`** (the plane killed by the projection
`Mm` of the coordinate data of the stage `ℓ - 1`, tex 2470) -/
noncomputable def WplusF (ℓ : ℕ) (p : I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin (I.G.V.r + ℓ + 1)) ℝ :=
  I.WposG FI Fl (KM I) ℓ p

lemma measurable_WplusF (hFl : ∀ k hk, Measurable (Fl k hk)) (ℓ : ℕ) :
    Measurable (WplusF FI Fl ℓ) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [WplusF, WposG, MixedCase.snocCol_last]
    exact (measurable_pi_apply i).comp (measurable_snd.comp I.G.dev_cont.measurable)
  · simp only [WplusF, WposG, MixedCase.snocCol_castSucc, appendCols, Matrix.of_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact measurable_const
    · simp only [Fin.append_right]
      exact (I.measurable_ptLift FI Fl hFl ℓ).eval_matrix

lemma range_WplusF (ℓ : ℕ) (p : I.G.Mt) :
    LinearMap.range (WplusF FI Fl ℓ p).mulVecLin =
      I.G.V.K ⊔ LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin := by
  rw [WplusF, range_WposG, range_KM]

/-- the frame `[K | Ê_ℓ | y]` has full rank over the good locus (`K ∩ (ℝy + Ê_ℓ) = 0`,
`relPl_absP_injective`) -/
lemma gramDet_WplusF_pos {ℓ : ℕ} (hℓ : ℓ ≤ I.G.V.N - 2) {p : I.G.Mt}
    (hp : I.G.pr p ∈ I.G.good) : 0 < gramDet (WplusF FI Fl ℓ p) := by
  refine (gramDet_pos_iff _).2 fun c c' hcc => ?_
  rw [← sub_eq_zero, ← Matrix.mulVec_sub, WplusF, WposG_mulVec] at hcc
  set d := c - c'
  have hS := KM_mulVec_mem (I := I) (fun j => d (Fin.castAdd ℓ j).castSucc)
  have habs := congrArg I.G.V.absP hcc
  rw [map_add, map_zero, show I.G.V.absP _ = 0 from hS, zero_add] at habs
  have h2 := I.relPl_absP_injective FI Fl ℓ hℓ hp _ habs
  rw [h2, Matrix.mulVec_zero, add_zero] at hcc
  have h1 := KM_injective (I := I) (hcc.trans (Matrix.mulVec_zero _).symm)
  rw [← sub_eq_zero]
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · have := congrFun h2 (Fin.last ℓ)
    simp only [Fin.snoc_last, Pi.zero_apply] at this
    exact this
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact congrFun h1 j
    · have := congrFun h2 j.castSucc
      simp only [Fin.snoc_castSucc, Pi.zero_apply] at this
      exact this

/-- **The frame of frame-free positive data at almost every center** (StageFrames' `hF` at the
center, and the range equality needed by `pfOfCn_eq_Mm`): `Z = [y | A | e | ι_Q]` is injective
(`Full`, `ae_full_posQ`), its range is `W⁺ = K + ℝy + Ê_{ℓ+1}` (`W_{ℓ+1} ⊂ range Z` by the
dimension count of (7.3), `K = S ⊕ ι_Q(Q)` by `exists_decomp_K`), and `W⁺ ⊂ y^{⊥_Ω}` (`K` is the
radical of `Ω`, `y ∈ (ℝy + Ê_{ℓ+1})^{⊥_Ω}`: `dev_snd_mem_omegaPerp`). Hypotheses: `hℓ`, `hs`, `hD`
(D); `hbase` (the base points are good, `BaseGood`). -/
theorem ae_frame_posQ {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) {η : Measure (unitAreaLocus A)}
    (hs : Module.finrank ℝ (I.relStab η) = s) {D : I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hD : PosDataQ FI Fl Kc Γm Γp s ℓ η D)
    (hbase : ∀ᵐ p ∂(I.G.lift η), I.BaseGood FI Fl (I.G.pr p)) :
    ∀ᵐ p ∂(I.G.lift η), D.Full p ∧ (∀ c, I.G.V.Ωf (D.Z p *ᵥ c) (I.G.dev p).2 = 0) ∧
      LinearMap.range (D.Z p).mulVecLin = LinearMap.range (WplusF FI Fl (ℓ + 1) p).mulVecLin := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [ae_full_posQ FI Fl Kc Γm Γp hℓ hs hD hbase, hD.2, hbase] with p hfull hp hpb
  obtain ⟨⟨hA1, hA2, hA3, he1, he2⟩, -⟩ := hp
  set R1 := LinearMap.range (I.relPl FI Fl (ℓ + 1) p).mulVecLin with hR1
  have hWp : LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin = I.relStab η ⊔ R1 :=
    I.range_WposF FI Fl hs (ℓ + 1) p
  have hy : (I.G.dev p).2 ∈ LinearMap.range (I.WposF FI Fl η s ℓ p).mulVecLin := by
    rw [I.range_WposF FI Fl hs, relPl, range_snocCol]
    exact Submodule.mem_sup_right (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hn : LinearMap.range (I.WposF FI Fl η s ℓ p).mulVecLin ≤
      LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin := by
    rw [I.range_WposF FI Fl hs, hWp]
    exact sup_le_sup_left (I.range_relPl_le FI Fl hpb.2.1 hℓ) _
  have hgW := I.gramDet_WposF_pos FI Fl hs (ℓ := ℓ + 1) (by omega) hpb.1
  have hWK : LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin ≤ I.G.V.K ⊔ R1 := by
    rw [hWp]; exact sup_le_sup_right (I.relStab_le_K η) _
  -- `range Z ≤ K ⊔ R1`
  have hle : LinearMap.range (D.Z p).mulVecLin ≤ I.G.V.K ⊔ R1 := by
    rintro _ ⟨c, rfl⟩
    change D.Z p *ᵥ c ∈ _
    rw [D.Z_mulVec]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (hWK (hn hy))
    · exact hWK (hn (hA1 _))
    · exact Submodule.smul_mem _ _ (hWK he1)
    · exact Submodule.mem_sup_left (hD.1.1 _)
  -- `W_{ℓ+1} ≤ range Z`
  have hWZ : LinearMap.range (I.WposF FI Fl η s (ℓ + 1) p).mulVecLin ≤
      LinearMap.range (D.Z p).mulVecLin := by
    intro w hw
    obtain ⟨a, v, t, hwv⟩ := RelPlanes.exists_coeffs_of_dim hgW (I.dev_snd_ne_zero p) hy hA1 hA2
      hA3 he2 hn he1 w hw
    refine ⟨Sum.elim (Sum.elim (fun _ => a) v) (Sum.elim (fun _ => t) 0), ?_⟩
    change D.Z p *ᵥ _ = w
    rw [hwv, D.Z_mulVec]
    have h0 : (D.ιQ *ᵥ fun _ => (0 : ℝ)) = 0 := Matrix.mulVec_zero _
    simp [h0]
  have hge : I.G.V.K ⊔ R1 ≤ LinearMap.range (D.Z p).mulVecLin := by
    refine sup_le (fun x hx => ?_) (le_trans (by rw [hWp]; exact le_sup_right) hWZ)
    obtain ⟨u, hu, q, rfl⟩ := exists_decomp_K hs hD.1 hx
    refine add_mem (hWZ (by rw [hWp]; exact Submodule.mem_sup_left hu)) ⟨Sum.elim 0 (Sum.elim 0 q),
      ?_⟩
    change D.Z p *ᵥ _ = _
    rw [D.Z_mulVec]
    have h0' : (D.A p *ᵥ fun _ => (0 : ℝ)) = 0 := Matrix.mulVec_zero _
    simp [h0']
  have heq : LinearMap.range (D.Z p).mulVecLin = I.G.V.K ⊔ R1 := le_antisymm hle hge
  refine ⟨hfull, fun c => ?_, by rw [heq, range_WplusF]⟩
  have hker : I.G.V.K ⊔ R1 ≤ LinearMap.ker (I.G.V.Ωf.flip (I.G.dev p).2) := by
    refine sup_le (fun k hk => ?_) (fun f hf => ?_)
    · change I.G.V.Ωf k (I.G.dev p).2 = 0
      exact (I.G.V.mem_K_iff k).1 hk _
    · change I.G.V.Ωf f (I.G.dev p).2 = 0
      rw [StratumInputs.Ωf_anti I, I.dev_snd_mem_omegaPerp FI Fl (ℓ + 1) hpb.1 f hf, neg_zero]
  exact hker (hle ⟨c, rfl⟩)

end PlusFrames

section Frames

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (GD : GeomData I)
  (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- the point field of projections onto `W⁺ = K + ℝy + Ê_{ℓ+1}` (label-free) -/
noncomputable def ptWplus (ℓ : ℕ) (p : I.G.Mt) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  projOf (WplusF FI Fl (ℓ + 1) p)

variable (ν : Measure (unitAreaLocus A)) in
/-- **the canonical component projection onto `W⁺`** of the stage `ℓ` (label-free, through
`cnProjν`): `pfOfCn (1 − PplusC)` is the projection `Pf` of `StageFrames` -/
noncomputable def PplusC (ℓ : ℕ) : I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  cnProjν I I7 GD ν (ptWplus FI Fl ℓ)

include hFl in
lemma measurable_PplusC (ν : Measure (unitAreaLocus A)) (ℓ : ℕ) :
    Measurable (PplusC I7 GD FI Fl ν ℓ) :=
  measurable_cnProjν I7 GD ν (measurable_projOf (measurable_WplusF FI Fl hFl (ℓ + 1)))

include hFl in
/-- **The component projection onto `W⁺` reads the point field** at almost every center of almost
every label (`ae_cnProjν_eq`; the cn-constancy of `W⁺` is Lemma 5.7 on the normalized components).
Hypotheses: `hRd` (G); `hgap`; `hlab`, `hbind` (D: labels); `hRν`, `hcomplν` (reading predicate and
Lemma 7.2 `ν`-a.s.); `hℓ` (D). -/
theorem ae_PplusC_eq (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, ∀ᵐ q ∂(I.G.lift (lab z)), PplusC I7 GD FI Fl ν ℓ (cn I q) = ptWplus FI Fl ℓ q := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp ν hRν hcomplν
  have hpos : ∀ q ∈ G, 0 < gramDet (WplusF FI Fl (ℓ + 1) q) := fun q hq =>
    gramDet_WplusF_pos FI Fl (by omega) (hG q hq).1.1.1
  have hmix : ∀ E, MeasurableSet E → ν E = ∫⁻ z, lab z E ∂ν := fun E hE => by
    conv_lhs => rw [hbind]
    exact Measure.bind_apply hE hlab.aemeasurable
  refine ae_cnProjν_eq I7 GD hlab hmix (measurable_projOf (measurable_WplusF FI Fl hFl (ℓ + 1)))
    hGm hG0 (fun q hq q' hq' hc => ?_) (fun q hq => isOrthProj_projI (hpos q hq).ne')
  refine projI_eq_of_range_eq (hpos q hq).ne' (hpos q' hq').ne' ?_
  rw [range_WplusF, range_WplusF,
    range_relPl_eq_of_cn hRd hgap (i := ℓ + 1) hℓ (hG q hq).1 (hG q' hq').1 hc]

include hFl in
/-- **`StageFrames` for any normalization-invariant family of frame-free positive data**
(`GeomCoords.StageFrames`, through `CanonStage.stageFrames_of_center`), with the canonical
projection `Pf = pfOfCn (1 − PplusC)`: the frame facts (`Full`, `W⁺ ⊂ y^{⊥_Ω}`) are
`ae_frame_posQ`, and `Pf = Mm` is `pfOfCn_eq_Mm` with `range Z = W⁺` (`ae_frame_posQ`) and
`ae_PplusC_eq`.  Hypotheses: `hRd` (G); `hgap`; `hlab`, `hbind`, `hlab1`, `hatom` (D: labels);
`hRν`, `hcomplν`; `hℓ` (D); `hDA`, `hDe` (D: the data are functions of the normalized component,
e.g. `ofCn`); `hD` (the data of the labels of `S` are `PosDataQ`). -/
theorem stageFrames_posQ (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hlab1 : ∀ᵐ z ∂ν, lab z univ ≤ 1)
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) {S : Set (Measure (unitAreaLocus A))}
    (hatom : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), lab x = lab z)
    {D : Measure (unitAreaLocus A) → I.CoordData (s + ℓ) (I.G.V.r - s)}
    (hDA : ∀ η q, (D η).A (Z0 I q) = (D η).A q) (hDe : ∀ η q, (D η).e (Z0 I q) = (D η).e q)
    (hD : ∀ᵐ z ∂ν, lab z ∈ S → Module.finrank ℝ (I.relStab (lab z)) = s ∧
      PosDataQ FI Fl Kc Γm Γp s ℓ (lab z) (D (lab z))) :
    StageFrames ν lab S D (pfOfCn fun b => 1 - PplusC I7 GD FI Fl ν ℓ b) := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) :=
    hlab1.mono fun _ hz => ⟨hz.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨Gd, -, hGd0, hGdη⟩ := CaseMeas.exists_goodLabels hlab hbind hprob (hRν.and hcomplν)
  refine stageFrames_of_center
    (measurable_pfOfCn (measurable_const.sub (measurable_PplusC I7 GD FI Fl hFl ν ℓ)))
    (fun _ _ h => pfOfCn_const _ h) (pfOfCn_Z0 _) hDA hDe hatom
    (hprob.mono fun _ h _ => h) ?_ ?_
  · filter_upwards [hGd0, hD] with z hz hDz hS
    obtain ⟨hfin, hRc⟩ := hGdη _ hz
    obtain ⟨hs, hDQ⟩ := hDz hS
    have hbase : ∀ᵐ p ∂(I.G.lift (lab z)), I.BaseGood FI Fl (I.G.pr p) :=
      I.ae_lift_of_ae (lab z) (hRc.mono fun x hx p hp => hp ▸ hx.1.1)
    have hcp : ∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC :=
      I.ae_lift_of_ae (lab z) (hRc.mono fun x hx p hp => hx.2 p hp)
    filter_upwards [ae_frame_posQ FI Fl Kc Γm Γp hℓ hs hDQ hbase, hcp] with p hp hc
    exact ⟨hc, hp.1, hp.2.1⟩
  · filter_upwards [hGd0, hD, ae_PplusC_eq I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hRν hcomplν
      hℓ] with z hz hDz hP hS
    obtain ⟨hfin, hRc⟩ := hGdη _ hz
    obtain ⟨hs, hDQ⟩ := hDz hS
    have hbase : ∀ᵐ p ∂(I.G.lift (lab z)), I.BaseGood FI Fl (I.G.pr p) :=
      I.ae_lift_of_ae (lab z) (hRc.mono fun x hx p hp => hp ▸ hx.1.1)
    filter_upwards [ae_frame_posQ FI Fl Kc Γm Γp hℓ hs hDQ hbase, hP, hbase] with p hp hPp hb
    exact pfOfCn_eq_Mm _ hPp (gramDet_WplusF_pos FI Fl (by omega) hb.1) hp.1 hp.2.2

end Frames

section ParamStab

open LabelNullMeas LabelMeas LabelNullMeasS

variable {Λ : Type*} [MeasurableSpace Λ] {f : Λ → Measure (unitAreaLocus A)}

/-- `LabelNullMeasS.measurable_lintegral_count` with an arbitrary measurable parameter space
(the proof is the same: Borel counting function, finite kernel `f`) -/
theorem measurable_lintegral_count_param (I7 : Sec7Inputs I.G) (hf : Measurable f)
    (hf1 : ∀ l, f l univ ≤ 1) {E : Set ((Fin I.G.V.dV → ℝ) × I.G.Mt)} (hE : MeasurableSet E) :
    Measurable fun q : Λ × (Fin I.G.V.dV → ℝ) =>
      ∫⁻ x, (({p | I.G.pr p = x ∧ (q.2, p) ∈ E}).encard : ℝ≥0∞) ∂(f q.1) := by
  have := I7.standardBorel
  have := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := A)
  obtain ⟨V, hVm, hVc, hVi⟩ := exists_injCover I I7
  have hc := measurable_encard_fiber (Λ := Fin I.G.V.dV → ℝ) I.G.pr_cont.measurable V hVm hVc
    hVi hE
  let κk : ProbabilityTheory.Kernel (Λ × (Fin I.G.V.dV → ℝ)) (unitAreaLocus A) :=
    ⟨fun q => f q.1, hf.comp measurable_fst⟩
  have : ProbabilityTheory.IsFiniteKernel κk := ⟨⟨1, ENNReal.one_lt_top, fun q => hf1 q.1⟩⟩
  exact Measurable.lintegral_kernel_prod_right' (κ := κk)
    (f := fun r : (Λ × (Fin I.G.V.dV → ℝ)) × unitAreaLocus A =>
      (({p | I.G.pr p = r.2 ∧ (r.1.2, p) ∈ E}).encard : ℝ≥0∞))
    (hc.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))

/-- `LabelNullMeasS.measurableSet_relStabGroup` with an arbitrary parameter space -/
theorem measurableSet_relStabGroup_param (I7 : Sec7Inputs I.G) (hf : Measurable f)
    (hf1 : ∀ l, f l univ ≤ 1) :
    MeasurableSet {q : Λ × (Fin I.G.V.dV → ℝ) | q.2 ∈ I.relStabGroup (f q.1)} := by
  have hset : {q : Λ × (Fin I.G.V.dV → ℝ) | q.2 ∈ I.relStabGroup (f q.1)} =
      (univ ×ˢ (I.G.V.K : Set (Fin I.G.V.dV → ℝ))) ∩ ⋂ U : piBasis I.G.Mt,
        {q | ∫⁻ x, (({p | I.G.pr p = x ∧ (q.2, p) ∈ Rj I ⁻¹' (U : Set I.G.Mt)}).encard : ℝ≥0∞)
            ∂(f q.1) =
          ∫⁻ x, (({p | I.G.pr p = x ∧ p ∈ (U : Set I.G.Mt)}).encard : ℝ≥0∞) ∂(f q.1)} := by
    ext ⟨z, w⟩
    have : IsFiniteMeasure (f z) := ⟨(hf1 z).trans_lt ENNReal.one_lt_top⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, true_and, mem_iInter,
      SetLike.mem_coe]
    change (w ∈ I.G.V.K ∧ (I.G.lift (f z)).map (I.G.Rwc w) = I.G.lift (f z)) ↔ _
    constructor
    · rintro ⟨hw, h⟩
      refine ⟨hw, fun U => ?_⟩
      have hU := (isOpen_of_mem_piBasis _ U.2).measurableSet
      rw [← lift_preimage_Rwc I _ hw hU, ← lift_eq_lintegral I _ hU]
      exact (map_Rwc_eq_iff I I7 (f z) hw).1 h U U.2
    · rintro ⟨hw, h⟩
      refine ⟨hw, (map_Rwc_eq_iff I I7 (f z) hw).2 fun U hU => ?_⟩
      have hUm := (isOpen_of_mem_piBasis _ hU).measurableSet
      rw [lift_preimage_Rwc I _ hw hUm, lift_eq_lintegral I _ hUm]
      exact h ⟨U, hU⟩
  rw [hset]
  refine (MeasurableSet.univ.prod I.G.V.K.isClosed_of_finiteDimensional.measurableSet).inter
    (MeasurableSet.iInter fun U => measurableSet_eq_fun ?_ ?_)
  · exact measurable_lintegral_count_param I7 hf hf1
      ((measurable_Rj I) (isOpen_of_mem_piBasis _ U.2).measurableSet)
  · have h2 := measurable_lintegral_count_param I7 hf hf1
      (MeasurableSet.univ.prod (isOpen_of_mem_piBasis _ U.2).measurableSet)
    simp only [mem_prod, mem_univ, true_and] at h2
    exact h2

/-- **The relative stabilizer is jointly measurable in an arbitrary parameter**:
`{(l, v) | v ∈ S(f l)}` is Borel (`LabelNullMeasS.measurableSet_relStab`, "Its vector part is
obtained by requiring all rational multiples to belong", tex 2308–2309). -/
theorem measurableSet_relStab_param (I7 : Sec7Inputs I.G) (hf : Measurable f)
    (hf1 : ∀ l, f l univ ≤ 1) :
    MeasurableSet {q : Λ × (Fin I.G.V.dV → ℝ) | q.2 ∈ I.relStab (f q.1)} := by
  have hset : {q : Λ × (Fin I.G.V.dV → ℝ) | q.2 ∈ I.relStab (f q.1)} =
      ⋂ r : ℚ, (fun q : Λ × (Fin I.G.V.dV → ℝ) => (q.1, (r : ℝ) • q.2)) ⁻¹'
        {q | q.2 ∈ I.relStabGroup (f q.1)} := by
    ext ⟨z, v⟩
    have : IsFiniteMeasure (f z) := ⟨(hf1 z).trans_lt ENNReal.one_lt_top⟩
    simp only [mem_ofPred_eq, mem_iInter, mem_preimage]
    exact mem_lineal_iff_rat (I.isClosed_relStabGroup I7 (f z))
  rw [hset]
  exact MeasurableSet.iInter fun r => measurable_fst.prodMk
    (measurable_snd.const_smul (r : ℝ)) (measurableSet_relStabGroup_param I7 hf hf1)

end ParamStab

section Giry

open MeasFrames

/-- the decoding of the labels (`LabelCode`, proved in `Sec08_Matching/LabelCode.lean`), truncated
to
sub-probability measures -/
noncomputable def decT (_I : StratumInputs 𝔐 μ) (x : ℝ) : Measure (unitAreaLocus A) :=
  labT (GeomAtlas.labelCode_unitAreaLocus (g := g) (κ := κ) (A := A)).dec x

/-- the code of the labels -/
noncomputable def codeL (_I : StratumInputs 𝔐 μ) (η : Measure (unitAreaLocus A)) : ℝ :=
  (GeomAtlas.labelCode_unitAreaLocus (g := g) (κ := κ) (A := A)).code η

lemma measurable_codeL : Measurable (codeL I) :=
  (GeomAtlas.labelCode_unitAreaLocus (g := g) (κ := κ) (A := A)).hcode

lemma measurable_decT : Measurable (decT I) :=
  measurable_labT (GeomAtlas.labelCode_unitAreaLocus (g := g) (κ := κ) (A := A)).hdec

lemma decT_codeL (η : Measure (unitAreaLocus A)) [IsProbabilityMeasure η] :
    decT I (codeL I η) = η := by
  have h := (GeomAtlas.labelCode_unitAreaLocus (g := g) (κ := κ) (A := A)).dec_code η
    inferInstance
  simp only [decT, codeL, labT, h, measure_univ, le_refl, ↓reduceIte]

lemma measurableSet_relStab_decT (I7 : Sec7Inputs I.G) :
    MeasurableSet {q : ℝ × (Fin I.G.V.dV → ℝ) | q.2 ∈ I.relStab (decT I q.1)} :=
  measurableSet_relStab_param I7 measurable_decT (labT_univ_le _)

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (ρ : Measure ℝ) [IsFiniteMeasure ρ]

/-- **a frame of `S(η)` Borel in the label `η`** (Giry σ-algebra): the Borel frame of
`S(dec x)` on `ℝ` (`MeasFrames.frM` for the finite measure `ρ` on codes), read at the code of
`η`.  It spans `S(η)` at `ρ`-almost every code (`ae_SfrC`). -/
noncomputable def SfrC (s : ℕ) (η : Measure (unitAreaLocus A)) :
    Matrix (Fin I.G.V.dV) (Fin s) ℝ :=
  frM (S := fun x => I.relStab (decT I x)) (measurableSet_relStab_decT I7) ρ s (codeL I η)

lemma measurable_SfrC (s : ℕ) : Measurable (SfrC I7 ρ s) :=
  (measurable_frM _ ρ s).comp measurable_codeL

/-- **a frame of `Q = K ⊖ S(η)` Borel in the label** (`MeasFrames.cfrM` read at the code) -/
noncomputable def ιQC (s : ℕ) (η : Measure (unitAreaLocus A)) :
    Matrix (Fin I.G.V.dV) (Fin (I.G.V.r - s)) ℝ :=
  cfrM (S := fun x => I.relStab (decT I x)) (measurableSet_relStab_decT I7) ρ I.G.V.K
    (I.G.V.r - s) (codeL I η)

lemma measurable_ιQC (s : ℕ) : Measurable (ιQC I7 ρ s) :=
  (measurable_cfrM _ ρ _ _).comp measurable_codeL

/-- for `ν`-a.e. point `z` whose label is a probability measure, the Borel frames read at the
label (codes distributed by `ρ = (code ∘ lab)_* ν`) frame `S(lab z)` and a complement of it in
`K` -/
theorem ae_SfrC {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) (hρ : ρ = ν.map (fun z => codeL I (lab z)))
    (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z)) :
    ∀ᵐ z ∂ν, ∀ s, Module.finrank ℝ (I.relStab (lab z)) = s →
      (LinearMap.range (SfrC I7 ρ s (lab z)).mulVecLin = I.relStab (lab z) ∧
        Function.Injective (SfrC I7 ρ s (lab z)).mulVec) ∧
      (Function.Injective (ιQC I7 ρ s (lab z)).mulVec ∧
        (∀ c, ιQC I7 ρ s (lab z) *ᵥ c ∈ I.G.V.K) ∧
        LinearMap.range (ιQC I7 ρ s (lab z)).mulVecLin ⊓ I.relStab (lab z) = ⊥) := by
  have hm : Measurable fun z => codeL I (lab z) := (measurable_codeL (I := I)).comp hlab
  have h1 := ae_frM (S := fun x => I.relStab (decT I x)) (measurableSet_relStab_decT I7) ρ
  have h2 := ae_cfrM (S := fun x => I.relStab (decT I x)) (measurableSet_relStab_decT I7) ρ
    I.G.V.K
  subst hρ
  filter_upwards [ae_of_ae_map hm.aemeasurable h1, ae_of_ae_map hm.aemeasurable h2, hP]
    with z hz1 hz2 hPz s hs
  have he : decT I (codeL I (lab z)) = lab z := decT_codeL (I := I) (lab z)
  have hs' : Module.finrank ℝ (I.relStab (decT I (codeL I (lab z)))) = s := by rw [he]; exact hs
  obtain ⟨h1, h2⟩ := hz1 s hs'
  obtain ⟨h3, h4, h5⟩ := hz2 _ (I.relStab_le_K _) (by rw [I.finrank_K, hs'])
  rw [he] at h1 h5
  exact ⟨⟨h1, h2⟩, h3, h4, h5⟩

variable (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk))

/-- the positive stage frame `[S(η) | Ê_ℓ | y]` from the Borel frame of `S(η)`, jointly Borel in
`(η, p)` -/
noncomputable def WposFC (s ℓ : ℕ) (x : Measure (unitAreaLocus A) × I.G.Mt) :
    Matrix (Fin I.G.V.dV) (Fin (s + ℓ + 1)) ℝ :=
  I.WposG FI Fl (SfrC I7 ρ s x.1) ℓ x.2

include hFl in
lemma measurable_WposFC (s ℓ : ℕ) : Measurable (WposFC I7 ρ FI Fl s ℓ) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [WposFC, WposG, MixedCase.snocCol_last]
    exact (measurable_pi_apply i).comp
      (measurable_snd.comp (I.G.dev_cont.measurable.comp measurable_snd))
  · simp only [WposFC, WposG, MixedCase.snocCol_castSucc, appendCols, Matrix.of_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.append_left]
      exact ((measurable_SfrC I7 ρ s).comp measurable_fst).eval_matrix
    · simp only [Fin.append_right]
      exact ((I.measurable_ptLift FI Fl hFl ℓ).comp measurable_snd).eval_matrix

/-- **`DposC`: the canonical positive coordinate data indexed by the labels themselves**, a
Borel family over the Giry space (`CaseParam.PCoord I (Measure _)`: frames constant on
components and jointly Borel in `(η, p)`): at the label `η`, the canonical data
(`coordOfProj` of `cnProj` over `lift η`) of the projections onto `[S(η) | Ê_ℓ | y]` and
`[S(η) | Ê_{ℓ+1} | y]` (Borel frame `SfrC` of `S(η)`), with the Borel `Q` frame `ιQC`. -/
noncomputable def DposC (s ℓ : ℕ) :
    CaseParam.PCoord I (Measure (unitAreaLocus A)) (s + ℓ) (I.G.V.r - s) :=
  pcoordOf I I7 GD measurable_id (s + ℓ) (I.G.V.r - s)
    (fun η p => projOf (WposFC I7 ρ FI Fl s ℓ (η, p)))
    (fun η p => projOf (WposFC I7 ρ FI Fl s (ℓ + 1) (η, p)))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s ℓ))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s (ℓ + 1)))
    (ιQC I7 ρ s) (measurable_ιQC I7 ρ s)

/-- **`DposC` gives the paper's frame-free coordinate data at the label of almost every point**
(`PosDataQ`; with `ρ` the law of the codes of the labels).  Hypotheses: `hRd` (G); `hgap`; `hlab`,
`hP`, `hρ` (D: labels, probability measures a.s., `IsLabel`); `hRν`, `hcν` (reading predicate and
Lemma 7.2 for almost every label); `hℓ` (D). -/
theorem posDataQ_DposC (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) (hρ : ρ = ν.map (fun z => codeL I (lab z)))
    (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hRν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s →
      PosDataQ FI Fl Kc Γm Γp s ℓ (lab z) ((DposC I7 ρ GD FI Fl hFl s ℓ).D (lab z)) := by
  have hR := FlagFlow.hR_of_hRd I hRd
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [ae_SfrC I7 ρ hlab hρ hP, hP, hRν, hcν] with z hz hPz hRz hcz hs
  obtain ⟨⟨hSr, hSi⟩, hQ⟩ := hz s hs
  have : IsFiniteMeasure (id (lab z)) := by change IsFiniteMeasure (lab z); infer_instance
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp (lab z) hRz hcz
  have hGae : ∀ᵐ q ∂(I.G.lift (lab z)), q ∈ G := ae_iff.2 hG0
  have hr : ∀ k p, LinearMap.range (WposFC I7 ρ FI Fl s k (lab z, p)).mulVecLin =
      LinearMap.range (I.WposF FI Fl (lab z) s k p).mulVecLin := fun k p => by
    rw [WposFC, range_WposG, hSr, I.range_WposF FI Fl hs]
  have hfC : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G,
      0 < gramDet (WposFC I7 ρ FI Fl s k (lab z, q)) := fun k hk q hq =>
    I.gramDet_WposG_pos FI Fl hSr hSi hk (hG q hq).1.1.1
  have hfP : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G, 0 < gramDet (I.WposF FI Fl (lab z) s k q) :=
    fun k hk q hq => gramDet_pos_of_range_eq (hfC k hk q hq) (hr k q)
  have he : ∀ k, k ≤ I.G.V.N - 2 → ∀ q ∈ G, projOf (WposFC I7 ρ FI Fl s k (lab z, q)) =
      projOf (I.WposF FI Fl (lab z) s k q) := fun k hk q hq =>
    projI_eq_of_range_eq (hfC k hk q hq).ne' (hfP k hk q hq).ne' (hr k q)
  refine ⟨qFrame_of_spec hQ, coordProps_pcoordOf (L := id) I7 GD measurable_id
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s ℓ))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s (ℓ + 1)))
    (measurable_ιQC I7 ρ s) (lab z) hGm hG0 ?_ ?_ ?_ ?_ ?_
    (ae_gEpos_mem FI Fl Kc Γm Γp I7 hR hgap (lab z) hRz hs hℓ)⟩
  · intro q hq q' hq' hcn
    rw [he ℓ (by omega) q hq, he ℓ (by omega) q' hq']
    refine projI_eq_of_range_eq (hfP ℓ (by omega) q hq).ne' (hfP ℓ (by omega) q' hq').ne' ?_
    rw [I.range_WposF FI Fl hs ℓ q, I.range_WposF FI Fl hs ℓ q',
      range_relPl_eq_of_cn hRd hgap (i := ℓ) hℓ.le (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq q' hq' hcn
    rw [he (ℓ + 1) (by omega) q hq, he (ℓ + 1) (by omega) q' hq']
    refine projI_eq_of_range_eq (hfP (ℓ + 1) (by omega) q hq).ne'
      (hfP (ℓ + 1) (by omega) q' hq').ne' ?_
    rw [I.range_WposF FI Fl hs (ℓ + 1) q, I.range_WposF FI Fl hs (ℓ + 1) q',
      range_relPl_eq_of_cn hRd hgap (i := ℓ + 1) hℓ (hG q hq).1 (hG q' hq').1 hcn]
  · intro q hq
    exact isOrthProj_projI (hfC ℓ (by omega) q hq).ne'
  · intro q hq
    exact isOrthProj_projI (hfC (ℓ + 1) (by omega) q hq).ne'
  · filter_upwards [hGae] with p hp
    refine ⟨(hG p hp).2.2, he ℓ (by omega) p hp, he (ℓ + 1) (by omega) p hp,
      hfP ℓ (by omega) p hp, hfP (ℓ + 1) (by omega) p hp, ?_, ?_⟩
    · rw [I.range_WposF FI Fl hs, relPl, range_snocCol]
      exact Submodule.mem_sup_right (Submodule.mem_sup_right
        (Submodule.mem_span_singleton_self _))
    · rw [I.range_WposF FI Fl hs, I.range_WposF FI Fl hs]
      exact sup_le_sup_left (I.range_relPl_le FI Fl (hG p hp).1.1.2.1 hℓ) _

include hFl in
/-- **`StageFrames` for the Giry-indexed canonical data `DposC`** (jointly Borel in the label and
the center) with the canonical projection `pfOfCn (1 − PplusC)`, on any set `S` of labels of
dimension `s`.  Hypotheses: `hRd` (G); `hgap`; `hlab`, `hbind`, `hP`, `hρ`, `hatom` (D: labels);
`hRν`, `hcomplν`; `hℓ`, `hSs` (D). -/
theorem stageFrames_DposC (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hρ : ρ = ν.map (fun z => codeL I (lab z)))
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ < (I.G.V.N - 2) / 2) {S : Set (Measure (unitAreaLocus A))}
    (hSs : ∀ η ∈ S, Module.finrank ℝ (I.relStab η) = s)
    (hatom : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ x ∂(lab z), lab x = lab z) :
    StageFrames ν lab S (DposC I7 ρ GD FI Fl hFl s ℓ).D
      (pfOfCn fun b => 1 - PplusC I7 GD FI Fl ν ℓ b) := by
  have hlab1 : ∀ᵐ z ∂ν, lab z univ ≤ 1 := hP.mono fun _ h => by rw [measure_univ]
  have hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) :=
    hlab1.mono fun _ hz => ⟨hz.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨Gd, -, hGd0, hGdη⟩ := CaseMeas.exists_goodLabels hlab hbind hprob (hRν.and hcomplν)
  have hRl : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x :=
    hGd0.mono fun z hz => ((hGdη _ hz).2).mono fun _ h => h.1
  have hcl : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.comp p ∈ I.G.completeC :=
    hGd0.mono fun z hz => ((hGdη _ hz).2).mono fun _ h => h.2
  refine stageFrames_posQ I7 GD FI Fl hFl Kc Γm Γp hRd hgap hlab hbind hlab1 hRν hcomplν hℓ hatom
    (fun _ q => by simp only [DposC, pcoordOf, coordOfProj, ofCn, cn_Z0])
    (fun _ q => by simp only [DposC, pcoordOf, coordOfProj, ofCn, cn_Z0]) ?_
  filter_upwards [posDataQ_DposC I7 ρ GD FI Fl hFl Kc Γm Γp hRd hgap hlab hρ hP hRl hcl (s := s)
    hℓ] with z hz hS
  exact ⟨hSs _ hS, hz (hSs _ hS)⟩

end Giry

section SecPlanes

/-- **the canonical section-coordinate frame of a projection** `P` at a component `b`: the
normalized Gram–Schmidt vectors (`onFr`) of `secInv b · colFrame p P` (section coordinates of
the chosen columns of `P`) -/
noncomputable def secFr (p : ℕ) (b : I.G.Cmp) (P : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) :
    Fin p → Fin (I.G.V.dV - 1) → ℝ :=
  onFr (secInv I b * colFrame p P)

lemma measurable_secFr (GD : GeomData I) (p : ℕ) :
    Measurable fun x : I.G.Cmp × Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ => secFr p x.1 x.2 :=
  measurable_onFr.comp (measurable_matrix_mul ((measurable_secInv GD).comp measurable_fst)
    ((measurable_colFrame p).comp measurable_snd))

/-- **The range lemma of the section-coordinate frame**: at a complete component, for an
orthogonal projection `P` of trace `p` whose range lies in `y^{⊥_Ω}`, the canonical frame spans
the section coordinates of the range of `P`: `span (secFr p b P) = ι_b⁻¹(range P)`. -/
theorem span_secFr {p : ℕ} {b : I.G.Cmp} (hb : b ∈ I.G.completeC)
    {P : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hP : IsOrthProj P) (ht : P.trace = p)
    (hy : ∀ v ∈ LinearMap.range P.mulVecLin, I.G.V.Ωf v (I.G.secY b) = 0) :
    Submodule.span ℝ (range (secFr p b P)) =
      (LinearMap.range P.mulVecLin).comap (I.G.secι b) := by
  set C := colFrame p P with hC
  have hCr : LinearMap.range C.mulVecLin = LinearMap.range P.mulVecLin := range_colFrame' hP ht
  have hCi : Function.Injective C.mulVec := colFrame_injective hP ht
  have hCy : ∀ c, I.G.V.Ωf (C *ᵥ c) (I.G.secY b) = 0 := fun c =>
    hy _ (hCr ▸ (⟨c, rfl⟩ : C *ᵥ c ∈ LinearMap.range C.mulVecLin))
  have hM : ∀ c, (secInv I b * C) *ᵥ c = secInv I b *ᵥ (C *ᵥ c) := fun c =>
    (Matrix.mulVec_mulVec _ _ _).symm
  have hinj : Function.Injective (secInv I b * C).mulVec := by
    intro c c' h
    rw [hM, hM] at h
    apply hCi
    rw [← secMat_secInv hb (hCy c), ← secMat_secInv hb (hCy c'), h]
  rw [secFr, span_onFr ((gramDet_pos_iff _).2 hinj)]
  ext w
  constructor
  · rintro ⟨c, rfl⟩
    change I.G.secι b ((secInv I b * C) *ᵥ c) ∈ LinearMap.range P.mulVecLin
    rw [hM, ← secMat_mulVec hb, secMat_secInv hb (hCy c), ← hCr]
    exact ⟨c, rfl⟩
  · intro hw
    change I.G.secι b w ∈ LinearMap.range P.mulVecLin at hw
    rw [← hCr] at hw
    obtain ⟨c, hc⟩ := hw
    refine ⟨c, ?_⟩
    change (secInv I b * C) *ᵥ c = w
    rw [hM]
    have hc' : C *ᵥ c = I.G.secι b w := hc
    rw [hc', ← secMat_mulVec hb, Matrix.mulVec_mulVec, secInv_mul hb, Matrix.one_mulVec]

/-- **the canonical stage planes in section coordinates** of a field of projections `Pst`
(the span of the canonical frame; by `span_secFr` the section coordinates of `range Pst`) -/
noncomputable def secPlane (p : ℕ) (Pst : Measure (unitAreaLocus A) × I.G.Cmp →
    Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (η : Measure (unitAreaLocus A)) (b : I.G.Cmp) :
    Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ) :=
  Submodule.span ℝ (range (secFr p b (Pst (η, b))))

/-- **the exact measurable `StageFrame` of the canonical section-coordinate planes** of any
measurable projection field (no null set; `GeomAtlas.StageFrame`) -/
noncomputable def stageFrameSec (GD : GeomData I) (p : ℕ) (hp : p ≤ I.G.V.dV - 1)
    (Pst : Measure (unitAreaLocus A) × I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (hm : Measurable Pst) : GeomAtlas.StageFrame I.G (secPlane p Pst) p where
  fr η b := secFr p b (Pst (η, b))
  hfr := by
    have h := (measurable_secFr GD p).comp (measurable_snd.prodMk hm)
    simp only [Function.comp_def] at h
    exact h
  orth η b k l := onFr_orth hp _ k l
  span _ _ _ := rfl

/-- the second row of a center is the second row of its complete component -/
lemma secY_comp {p : I.G.Mt} (hc : I.G.comp p ∈ I.G.completeC) :
    I.G.secY (I.G.comp p) = (I.G.dev p).2 := by
  have h : (I.G.dev (I.G.Φ (I.G.comp p) 0)).2 = I.G.secY (I.G.comp p) :=
    congrArg Prod.snd ((I.G.sec_spec hc).2.2.2 0)
  rw [← h]
  exact I.G.comp_fiber _ _ (I.G.comp_Φ _ hc 0)

/-- a component projection read at the normalized component, as a function of the component -/
noncomputable def onComp {Y : Type*} (P0 : Y × I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (x : Y × I.G.Cmp) : Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  P0 (x.1, cn I (I.G.Φ x.2 0))

lemma measurable_onComp (GD : GeomData I) {Y : Type*} [MeasurableSpace Y]
    {P0 : Y × I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ} (hP0 : Measurable P0) :
    Measurable (onComp (I := I) P0) :=
  hP0.comp (measurable_fst.prodMk ((measurable_cn (I := I)).comp
    (GD.jointΦ.comp (measurable_snd.prodMk measurable_const))))

lemma onComp_comp {Y : Type*} (P0 : Y × I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ)
    (l : Y) {p : I.G.Mt} (hc : I.G.comp p ∈ I.G.completeC) :
    onComp (I := I) P0 (l, I.G.comp p) = P0 (l, cn I p) := by
  simp only [onComp, cn_eq_of_comp (I.G.comp_Φ _ hc 0)]

variable [PolishSpace (unitAreaLocus A)] (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- `W⁺`-type planes `K + ℝy + Ê_j` lie in `y^{⊥_Ω}` at a good center -/
lemma omega_y_of_mem {p : I.G.Mt} (hp : I.G.pr p ∈ I.G.good) (j : ℕ) {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ I.G.V.K ⊔ LinearMap.range (I.relPl FI Fl j p).mulVecLin) :
    I.G.V.Ωf v (I.G.dev p).2 = 0 := by
  have hker : I.G.V.K ⊔ LinearMap.range (I.relPl FI Fl j p).mulVecLin ≤
      LinearMap.ker (I.G.V.Ωf.flip (I.G.dev p).2) := by
    refine sup_le (fun k hk => ?_) (fun f hf => ?_)
    · exact (I.G.V.mem_K_iff k).1 hk _
    · change I.G.V.Ωf f (I.G.dev p).2 = 0
      rw [StratumInputs.Ωf_anti I, I.dev_snd_mem_omegaPerp FI Fl j hp f hf, neg_zero]
  exact hker hv

/-- **The generic positive stages are the section coordinates of the paper's planes** at almost
every center of a complete component (`map_gWpos_eq` at the reading center, carried to every
center by Lemma 5.7, `ae_of_reading_rdC`): `gWpos ℓ η (comp p) = ι⁻¹(S(η) ⊔ (ℝy + Ê_ℓ)(p))`. -/
theorem ae_gWpos_eq_comap (I7 : Sec7Inputs I.G)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {ℓ : ℕ}
    (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η (I.G.comp p) =
        (I.relStab η ⊔ LinearMap.range (I.relPl FI Fl ℓ p).mulVecLin).comap
          (I.G.secι (I.G.comp p)) := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', -, -, hκ'⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  exact I.ae_of_reading_rdC I7 Fl η hκ' hR hgap hRd hℓ
    (fun b U => I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η b = (I.relStab η ⊔ U).comap (I.G.secι b))
    (fun b hb hg => by
      rw [← I.map_gWpos_eq FI Fl _ hb hg.1 η hℓ,
        Submodule.comap_map_eq_of_injective (I.G.sec_spec hb).1])

/-- **The generic negative stages are the section coordinates of the paper's planes** at almost
every center of a complete component (`FlagFlow.gWneg_eq_comap` at the reading center, Lemma 5.7):
`gWneg k η (comp p) = ι⁻¹((ℝy + Ê_k)(p)^{⊥_Ω})`. -/
theorem ae_gWneg_eq_comap (I7 : Sec7Inputs I.G)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {k : ℕ}
    (hk : k ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η (I.G.comp p) =
        (I.omegaPerp (LinearMap.range (I.relPl FI Fl k p).mulVecLin)).comap
          (I.G.secι (I.G.comp p)) := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, κ', -, -, hκ'⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  exact I.ae_of_reading_rdC I7 Fl η hκ' hR hgap hRd hk
    (fun b U => I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η b = (I.omegaPerp U).comap (I.G.secι b))
    (fun b hb hg => FlagFlow.gWneg_eq_comap I FI Fl _ hb hg.1 η hk)

/-- **a.e. equality of the canonical section-coordinate planes with `gWpos`**: if a projection
field `Pst` read at a complete component is, at almost every center `p`, the projection onto the
paper's frame `WposF η s ℓ p` (as the canonical projections are, `onComp` of `cnProj`), the
canonical planes `secPlane (s+ℓ+1) Pst η` agree with `gWpos ℓ η` at the component of almost every
center.  Hypotheses: `I7`, `hR` (G); `hgap`; `hRd`, `hc` (as in `posData_exists`); `hs`, `hℓ` (D);
`hP` (the reading of the canonical projections). -/
theorem ae_secPlane_eq_gWpos (I7 : Sec7Inputs I.G)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {s ℓ : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) (hℓ : ℓ ≤ (I.G.V.N - 2) / 2)
    {Pst : Measure (unitAreaLocus A) × I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hP : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      Pst (η, I.G.comp p) = projOf (I.WposF FI Fl η s ℓ p)) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      secPlane (s + ℓ + 1) Pst η (I.G.comp p) =
        I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ η (I.G.comp p) := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hgood : ∀ᵐ p ∂(I.G.lift η), I.Good57 FI Fl Kc Γm Γp p :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hx.2 p hp)
  filter_upwards [ae_gWpos_eq_comap FI Fl Kc Γm Γp I7 hR hgap η hRd hℓ, hP, hgood]
    with p h1 h2 hg hc
  have hpos := I.gramDet_WposF_pos FI Fl hs (ℓ := ℓ) (by omega) hg.1.1
  have hmem := projOf_mem hpos
  have hy : ∀ v ∈ LinearMap.range (projOf (I.WposF FI Fl η s ℓ p)).mulVecLin,
      I.G.V.Ωf v (I.G.secY (I.G.comp p)) = 0 := by
    intro v hv
    rw [range_projOf hpos, I.range_WposF FI Fl hs] at hv
    rw [secY_comp hc]
    exact omega_y_of_mem FI Fl hg.1.1 ℓ (sup_le_sup_right (I.relStab_le_K η) _ hv)
  rw [h1 hc, secPlane, h2 hc, span_secFr hc hmem.1 hmem.2 hy, range_projOf hpos,
    I.range_WposF FI Fl hs]

/-- **a.e. equality of the canonical section-coordinate planes with `gWneg`** (as
`ae_secPlane_eq_gWpos`; the frame is `WnegF (dwn k + 1) k`, `k ≤ n`). -/
theorem ae_secPlane_eq_gWneg (I7 : Sec7Inputs I.G)
    (hR : ∀ p p' : I.G.Mt, I.Good57 FI Fl Kc Γm Γp p → I.Good57 FI Fl Kc Γm Γp p' →
      I.G.comp p = I.G.comp p' → ∃ R : I.G.RelSecondRowCharts p p', ∃ n,
        ∀ j, R.l j ∈ I.retK Kc n p ∧ R.l j ∈ I.retK Kc n p')
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (hRd : ∀ᵐ x ∂η, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x) {k : ℕ}
    (hkn : k ≤ (I.G.V.N - 2) / 2)
    {Pst : Measure (unitAreaLocus A) × I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ}
    (hP : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      Pst (η, I.G.comp p) = projOf (I.WnegF FI Fl (I.dwn k + 1) k p)) :
    ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC →
      secPlane (I.dwn k + 1) Pst η (I.G.comp p) =
        I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k η (I.G.comp p) := by
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hdV := I.dV_eq
  have h2N : ∀ p : I.G.Mt, 2 ≤ I.G.V.N := fun p => I.two_le_N p
  have hgood : ∀ᵐ p ∂(I.G.lift η), I.Good57 FI Fl Kc Γm Γp p :=
    I.ae_lift_of_ae η (hRd.mono fun x hx p hp => hx.2 p hp)
  filter_upwards [ae_gWneg_eq_comap FI Fl Kc Γm Γp I7 hR hgap η hRd hkn, hP, hgood]
    with p h1 h2 hg hc
  have hm : I.dwn k + 1 + (k + 1) = I.G.V.dV := by have := h2N p; unfold dwn; omega
  obtain ⟨hr, hpos⟩ := I.WnegF_spec FI Fl (by omega) hm hg.1.1
  have hmem := projOf_mem hpos
  have hy : ∀ v ∈ LinearMap.range (projOf (I.WnegF FI Fl (I.dwn k + 1) k p)).mulVecLin,
      I.G.V.Ωf v (I.G.secY (I.G.comp p)) = 0 := by
    intro v hv
    rw [range_projOf hpos, hr] at hv
    have hy : (I.G.dev p).2 ∈ LinearMap.range (I.relPl FI Fl k p).mulVecLin := by
      rw [relPl, range_snocCol]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    rw [secY_comp hc]
    exact hv _ hy
  rw [h1 hc, secPlane, h2 hc, span_secFr hc hmem.1 hmem.2 hy, range_projOf hpos, hr]

end SecPlanes

section CanonSec

variable [PolishSpace (unitAreaLocus A)] (I7 : Sec7Inputs I.G) (ρ : Measure ℝ) [IsFiniteMeasure ρ]
  (GD : GeomData I) (FI : FlatInputs I.G)
  (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
  (hFl : ∀ k hk, Measurable (Fl k hk)) (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)

/-- **the canonical projection field of the positive stage `ℓ` in the labels** (Giry-indexed,
jointly Borel in `(η, b)`): the component projection `cnProj` of the projections onto
`[S(η) | Ê_ℓ | y]` (Borel frame `SfrC`), read at the normalized component of `b` -/
noncomputable def PposSec (s ℓ : ℕ) :
    Measure (unitAreaLocus A) × I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  onComp (cnProj I I7 GD measurable_id (fun η p => projOf (WposFC I7 ρ FI Fl s ℓ (η, p))))

include hFl in
lemma measurable_PposSec (s ℓ : ℕ) : Measurable (PposSec I7 ρ GD FI Fl s ℓ) :=
  measurable_onComp GD (measurable_cnProj I7 GD measurable_id
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s ℓ)))

include hFl in
/-- **The canonical positive planes are `gWpos` at almost every center of almost every label**
(the transfer of facts between `gWpos` and the canonical planes). Hypotheses: `hRd` (G); `hgap`;
`hlab`, `hP`, `hρ` (D: labels); `hRν`, `hcν`; `hℓ` (D). -/
theorem ae_secPlane_PposSec (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
    (hlab : Measurable lab) (hρ : ρ = ν.map (fun z => codeL I (lab z)))
    (hP : ∀ᵐ z ∂ν, IsProbabilityMeasure (lab z))
    (hRν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcν : ∀ᵐ z ∂ν, ∀ᵐ x ∂(lab z), ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {s ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, Module.finrank ℝ (I.relStab (lab z)) = s → ∀ᵐ p ∂(I.G.lift (lab z)),
      I.G.comp p ∈ I.G.completeC →
        secPlane (s + ℓ + 1) (PposSec I7 ρ GD FI Fl s ℓ) (lab z) (I.G.comp p) =
          I.gWpos FI Fl (I.Gd57 FI Kc Γm Γp Fl) ℓ (lab z) (I.G.comp p) := by
  have hR := FlagFlow.hR_of_hRd I hRd
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  filter_upwards [ae_SfrC I7 ρ hlab hρ hP, hP, hRν, hcν] with z hz hPz hRz hcz hs
  obtain ⟨⟨hSr, hSi⟩, -⟩ := hz s hs
  have : IsFiniteMeasure (id (lab z)) := by change IsFiniteMeasure (lab z); infer_instance
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp (lab z) hRz hcz
  have hGae : ∀ᵐ q ∂(I.G.lift (lab z)), q ∈ G := ae_iff.2 hG0
  have hr : ∀ p, LinearMap.range (WposFC I7 ρ FI Fl s ℓ (lab z, p)).mulVecLin =
      LinearMap.range (I.WposF FI Fl (lab z) s ℓ p).mulVecLin := fun p => by
    rw [WposFC, range_WposG, hSr, I.range_WposF FI Fl hs]
  have hfC : ∀ q ∈ G, 0 < gramDet (WposFC I7 ρ FI Fl s ℓ (lab z, q)) := fun q hq =>
    I.gramDet_WposG_pos FI Fl hSr hSi (by omega) (hG q hq).1.1.1
  have hfP : ∀ q ∈ G, 0 < gramDet (I.WposF FI Fl (lab z) s ℓ q) := fun q hq =>
    gramDet_pos_of_range_eq (hfC q hq) (hr q)
  have he : ∀ q ∈ G, projOf (WposFC I7 ρ FI Fl s ℓ (lab z, q)) =
      projOf (I.WposF FI Fl (lab z) s ℓ q) := fun q hq =>
    projI_eq_of_range_eq (hfC q hq).ne' (hfP q hq).ne' (hr q)
  have hread := ae_cnProj_eq (L := id) I7 GD measurable_id
    (Pt := fun η p => projOf (WposFC I7 ρ FI Fl s ℓ (η, p)))
    (measurable_projOf (measurable_WposFC I7 ρ FI Fl hFl s ℓ)) (lab z) hGm hG0
    (fun q hq q' hq' hcn => by
      rw [he q hq, he q' hq']
      refine projI_eq_of_range_eq (hfP q hq).ne' (hfP q' hq').ne' ?_
      rw [I.range_WposF FI Fl hs ℓ q, I.range_WposF FI Fl hs ℓ q',
        range_relPl_eq_of_cn hRd hgap (i := ℓ) hℓ (hG q hq).1 (hG q' hq').1 hcn])
    (fun q hq => isOrthProj_projI (hfC q hq).ne')
  refine ae_secPlane_eq_gWpos FI Fl Kc Γm Γp I7 hR hgap (lab z) hRz hs hℓ ?_
  filter_upwards [hread, hGae] with p hp hpG hc
  rw [PposSec, onComp_comp _ _ hc, hp, he p hpG]

variable (ν : Measure (unitAreaLocus A)) in
/-- **the canonical projection field of the negative stage `k`** (label-free): the component
projection `cnProjν` of the projections onto `(ℝy + Ê_k)^{⊥_Ω}`, read at the normalized
component -/
noncomputable def PnegSec (k : ℕ) :
    Measure (unitAreaLocus A) × I.G.Cmp → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ :=
  onComp (fun x : Measure (unitAreaLocus A) × I.G.Cmp =>
    cnProjν I I7 GD ν (ptWneg FI Fl (I.dwn k + 1) k) x.2)

include hFl in
lemma measurable_PnegSec (ν : Measure (unitAreaLocus A)) (k : ℕ) :
    Measurable (PnegSec I7 GD FI Fl ν k) :=
  measurable_onComp GD ((measurable_cnProjν I7 GD ν
    (measurable_ptWneg FI Fl hFl _ _)).comp measurable_snd)

include hFl in
/-- **The canonical negative planes are `gWneg` at almost every center of almost every label**.
Hypotheses: `hRd` (G); `hgap`; `hlab`, `hbind`, `hlab1` (D: labels); `hRν`, `hcomplν`; `k ≤ n` (D).
-/
theorem ae_secPlane_PnegSec (hRd : FlagFlow.DiagCharts I FI Fl Kc Γm Γp)
    (hgap : ∀ i ≤ (I.G.V.N - 2) / 2, Γm i + Γp i < 2 * (I.Λ i + 1))
    {ν : Measure (unitAreaLocus A)} [IsFiniteMeasure ν]
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} (hlab : Measurable lab)
    (hbind : ν = ν.bind lab) (hlab1 : ∀ᵐ z ∂ν, lab z univ ≤ 1)
    (hRν : ∀ᵐ x ∂ν, I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x)
    (hcomplν : ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → I.G.comp p ∈ I.G.completeC)
    {k : ℕ} (hkn : k ≤ (I.G.V.N - 2) / 2) :
    ∀ᵐ z ∂ν, ∀ᵐ p ∂(I.G.lift (lab z)), I.G.comp p ∈ I.G.completeC →
      secPlane (I.dwn k + 1) (PnegSec I7 GD FI Fl ν k) (lab z) (I.G.comp p) =
        I.gWneg FI Fl (I.Gd57 FI Kc Γm Γp Fl) k (lab z) (I.G.comp p) := by
  have hR := FlagFlow.hR_of_hRd I hRd
  have hNB : (I.G.V.N - 2) / 2 ≤ I.G.V.N - 2 := Nat.div_le_self _ _
  have hdV := I.dV_eq
  have hprob : ∀ᵐ z ∂ν, IsFiniteMeasure (lab z) :=
    hlab1.mono fun _ hz => ⟨hz.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨Gd, -, hGd0, hGdη⟩ := CaseMeas.exists_goodLabels hlab hbind hprob (hRν.and hcomplν)
  obtain ⟨G, hGm, hG0, hG⟩ := exists_goodSet FI Fl Kc Γm Γp ν hRν hcomplν
  have hWs : ∀ q ∈ G,
      LinearMap.range (I.WnegF FI Fl (I.dwn k + 1) k q).mulVecLin =
        I.omegaPerp (LinearMap.range (I.relPl FI Fl k q).mulVecLin) ∧
        0 < gramDet (I.WnegF FI Fl (I.dwn k + 1) k q) := fun q hq => by
    have := I.two_le_N q
    exact I.WnegF_spec FI Fl (by omega) (by unfold dwn; omega) (hG q hq).1.1.1
  have hmix : ∀ E, MeasurableSet E → ν E = ∫⁻ z, lab z E ∂ν := fun E hE => by
    conv_lhs => rw [hbind]
    exact Measure.bind_apply hE hlab.aemeasurable
  have hread := ae_cnProjν_eq I7 GD hlab hmix (measurable_ptWneg FI Fl hFl (I.dwn k + 1) k)
    hGm hG0 (fun q hq q' hq' hcn => by
      refine projI_eq_of_range_eq (hWs q hq).2.ne' (hWs q' hq').2.ne' ?_
      rw [(hWs q hq).1, (hWs q' hq').1,
        range_relPl_eq_of_cn hRd hgap (i := k) hkn (hG q hq).1 (hG q' hq').1 hcn])
    (fun q hq => isOrthProj_projI (hWs q hq).2.ne')
  filter_upwards [hGd0, hread] with z hz hrz
  obtain ⟨hfin, hRc⟩ := hGdη _ hz
  refine ae_secPlane_eq_gWneg FI Fl Kc Γm Γp I7 hR hgap (lab z) (hRc.mono fun _ h => h.1) hkn ?_
  filter_upwards [hrz] with p hp hc
  rw [PnegSec, onComp_comp _ _ hc]
  exact hp

end CanonSec

end CanonPlanes
end Thm18
end RationalBilliards
