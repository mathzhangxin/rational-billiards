/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.EnlargedCoordinates
import RationalBilliards.Sec07_Leaves.F77_FromSectionVolume
import RationalBilliards.Sec07_Leaves.MultiplierUnderDeck

/-!
# Sections enlarged by a line that depends on the larger coset: (7.7) and Lemma 7.14

The mixed line depends on the larger coset ("This line depends only on `b`", tex 2593–2596). For
the sections enlarged by it this file has the section hypothesis (`SecAtQ`), the disintegration
(7.7), Lemma 7.16, second half (`CosetSec.Lemma716Q`, tex 2634–2657), and the data of Lemma 7.14
that follow (`CosetSec.cosetDataQ_of_716`).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace CosetSec

/-! ## 0. Abstract lemmas -/

section Points

variable {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B]

/-- **From almost every point to almost every nonzero leaf**: for a fiber disintegration of `m`
over `π` (any base measure), a property of the leaf index holding at the index of almost every
point holds at almost every index whose leaf is nonzero.  No measurability of the property is
needed (a nonzero leaf is carried by its fiber). -/
theorem ae_base_of_ae_pts [MeasurableSingletonClass B] {m : Measure Y} {π : Y → B}
    {β : Measure B} {κ : B → Measure Y} (h : IsFiberDisintegration m π β κ) {P : B → Prop}
    (hP : ∀ᵐ x ∂m, P (π x)) : ∀ᵐ b ∂β, κ b ≠ 0 → P b := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hb : ∀ᵐ b ∂β, κ b N = 0 := by
    rw [h.measure_eq N hNm] at hN0
    exact (lintegral_eq_zero_iff (h.measurable_leaf N hNm)).1 hN0
  filter_upwards [hb] with b hbN hne
  by_contra hPb
  apply hne
  have hfib := h.fiber b {b}ᶜ (measurableSet_singleton b).compl (by simp)
  have hsub : univ ⊆ N ∪ π ⁻¹' ({b}ᶜ : Set B) := fun x _ => by
    by_cases hx : π x = b
    · refine Or.inl (hNsub ?_)
      show ¬ P (π x)
      rw [hx]; exact hPb
    · exact Or.inr (by simpa using hx)
  exact Measure.measure_univ_eq_zero.1 (measure_mono_null hsub (measure_union_null hbN hfib))

end Points

/-! ## 1. The section hypothesis along coset-dependent subspaces, and formula (7.7) -/

section Stratum

open Thm18 Thm18.StratumInputs Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

/-- **The larger-coset index read in the section coordinates** of the component `b`: the second
coordinate of `Dl.qc (Φ_b s)` (first row modulo `W⁺`; tex 2470, 2407–2409). -/
noncomputable def qpS {dw dq : ℕ} (Dl : I.CoordData dw dq) (b : I.G.Cmp)
    (s : Fin (I.G.V.dV - 1) → ℝ) : Fin I.G.V.dV → ℝ :=
  (Dl.qc (I.G.Φ b s)).2

lemma measurable_qpS {dw dq : ℕ} (Dl : I.CoordData dw dq) (b : I.G.Cmp) :
    Measurable (qpS Dl b) :=
  measurable_snd.comp (Dl.measurable_qc.comp (I.G.measurable_Φ b))

lemma qc_Φ {dw dq : ℕ} (Dl : I.CoordData dw dq) {b : I.G.Cmp} (hbc : b ∈ I.G.completeC)
    (s : Fin (I.G.V.dV - 1) → ℝ) : Dl.qc (I.G.Φ b s) = (b, qpS Dl b s) :=
  Prod.ext (I.G.comp_Φ b hbc s) rfl

/-- **Translations by vectors of `W⁺` keep the larger coset** (in section coordinates): if
`ι_b v` is killed by the projection `Mm` (fixed on the component), the larger-coset index of
`s + v` is that of `s`. -/
lemma qpS_add {dw dq : ℕ} (Dl : I.CoordData dw dq) {b : I.G.Cmp} (hbc : b ∈ I.G.completeC)
    {v : Fin (I.G.V.dV - 1) → ℝ} (hv : Dl.Mm (I.G.Φ b 0) *ᵥ I.G.secι b v = 0)
    (s : Fin (I.G.V.dV - 1) → ℝ) : qpS Dl b (s + v) = qpS Dl b s := by
  obtain ⟨-, -, -, hdevΦ⟩ := I.G.sec_spec hbc
  have hcompΦ := I.G.comp_Φ b hbc
  show Dl.Mm (I.G.Φ b (s + v)) *ᵥ (I.G.dev (I.G.Φ b (s + v))).1 =
    Dl.Mm (I.G.Φ b s) *ᵥ (I.G.dev (I.G.Φ b s)).1
  have hM1 : Dl.Mm (I.G.Φ b (s + v)) = Dl.Mm (I.G.Φ b 0) :=
    Dl.Mm_eq_of_comp ((hcompΦ _).trans (hcompΦ 0).symm)
  have hM2 : Dl.Mm (I.G.Φ b s) = Dl.Mm (I.G.Φ b 0) :=
    Dl.Mm_eq_of_comp ((hcompΦ _).trans (hcompΦ 0).symm)
  rw [hM1, hM2, hdevΦ, hdevΦ, map_add, ← add_assoc, Matrix.mulVec_add, hv, add_zero]

/-- **The section hypothesis along subspaces depending on the larger coset** (Lemma 7.14 for a
line that "can vary with `b`", tex 2585–2613; §10.1, tex 4122–4124: "By Lemma 7.14 there is
section volume in `D̃` at fixed `y` and fixed enlarged coset").  For every disintegration (7.1)
of the counting lift of `η` over the components and almost every complete component `b`, the
section leaf has a disintegration over the larger cosets (D: tex 2470, nested partitions tex
2407–2413) whose leaves have flat volume along `Wq (b, a)`, `a` the larger coset.  Derived for
`Wq = W + ℝ e_a` by `secAtQ_of_step`. -/
def SecAtQ {dw dq : ℕ} (Dl : I.CoordData dw dq)
    (Wq : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (η : Measure (unitAreaLocus A)) : Prop :=
  ∀ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), SigmaFinite β →
    IsFiberDisintegration (I.G.lift η) I.G.comp β κ' →
    ∀ᵐ b ∂β, b ∈ I.G.completeC → ∃ (ν : Measure (Fin I.G.V.dV → ℝ))
      (θa : (Fin I.G.V.dV → ℝ) → Measure (Fin (I.G.V.dV - 1) → ℝ)),
      IsFiberDisintegration (I.G.secLeaf κ' b) (qpS Dl b) ν θa ∧
        ∀ᵐ a ∂ν, FlatAlong (Wq (b, a)) (θa a)

/-- **`W̃ ⊂ W⁺` at a center** (D: "`W⁺ = W ⊕ ℝ e ⊕ Q`", (7.3), tex 2470–2476; the enlarged
`W̃ = W + ℝ(v̂ + z₀) ⊂ W⁺`, tex 4113–4115): the projection `Mm` killing `W⁺` (fixed on the
component) kills the section vectors of the subspace `Wq` of the larger coset of `p`. -/
def InWp {dw dq : ℕ} (Dl : I.CoordData dw dq)
    (Wq : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (p : I.G.Mt) : Prop :=
  ∀ v ∈ Wq (Dl.qc p), Dl.Mm p *ᵥ I.G.secι (I.G.comp p) v = 0

/-- **`W̃ ⊂ W⁺` read in section coordinates**: if `InWp` holds at almost every complete center,
then for every disintegration (7.1) and almost every complete component, at almost every point
`s` of the section leaf the translations of the subspace of the larger coset of `s` keep every
larger coset (`qpS_add`). -/
theorem ae_pts_inWp (I7 : Sec7Inputs I.G) {η : Measure (unitAreaLocus A)} {dw dq : ℕ}
    (Dl : I.CoordData dw dq)
    (Wq : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hW : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → InWp Dl Wq p)
    {β : Measure I.G.Cmp} {κ' : I.G.Cmp → Measure I.G.Mt}
    (hdis : IsFiberDisintegration (I.G.lift η) I.G.comp β κ') :
    ∀ᵐ b ∂β, b ∈ I.G.completeC → ∀ᵐ s ∂(I.G.secLeaf κ' b),
      ∀ v ∈ Wq (b, qpS Dl b s), ∀ s', qpS Dl b (s' + v) = qpS Dl b s' := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hW)
  have hNb : ∀ᵐ b ∂β, κ' b N = 0 := by
    have h := hdis.measure_eq _ hNm
    rw [hN0] at h
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf _ hNm)).1 h.symm
  filter_upwards [hNb] with b hbN hbc
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  have hθN : I.G.secLeaf κ' b (I.G.Φ b ⁻¹' N) = 0 := by
    rw [Cover.secLeaf, hΦ.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hbN
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hθN] with s hs v hv s'
  have hpc : I.G.comp (I.G.Φ b s) = b := I.G.comp_Φ b hbc s
  have hin : InWp Dl Wq (I.G.Φ b s) := by
    by_contra h
    exact hs (hNsub fun h' => h (h' (by rw [hpc]; exact hbc)))
  have h1 := hin v (by rw [qc_Φ Dl hbc s]; exact hv)
  rw [hpc, Dl.Mm_eq_of_comp (hpc.trans (I.G.comp_Φ b hbc 0).symm)] at h1
  exact qpS_add Dl hbc h1 s'

end Stratum

/-! ## 2. Lemma 7.14 for a line depending on the larger coset -/

section Step

open Thm18 Thm18.StratumInputs Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

/-- **The larger-coset data of a line depending on the larger coset** (hypothesis `hcoset` of
`secAtQ_of_step`).  `e (b, a)` is the section representative of the direction of the line of the
larger coset `a` of the component `b` (in the mixed case of §10.1 the new direction `v̂ + z₀`, tex
4113–4115; "The line can vary with `b`", tex 2610–2611).  For every disintegration (7.1) of the
counting lift of `η` and almost every complete component `b`, a disintegration of the section leaf
over the larger-coset index `qpS Dl b` (D: tex 2470, nested partitions tex 2407–2413) such that
* (D) on a larger coset almost all of whose centers lie in `ScalSet` (the centers at which the
  identity component of `J_x` is the line of their larger coset), the leaf is moved by the
  translation along `e (b, a)` to a positive multiple of itself (the coordinates (7.3): the line
  of `W⁺/W` is translation along `e (b, a)` on the larger coset, and `J_x` is the group of
  translations preserving the centered measure up to a positive scalar, Definition 7.12);
* **Lemma 7.16, second half, for the line of the larger coset** (tex 2634–2657, "We show that it is
  trivial"; "The proof applies to a mixed line as well", tex 2609; "whether or not the line has a
  relative component", tex 2629–2630): the exponential multiplier along `e (b, a)` is trivial on
  almost every nonzero larger-coset leaf. -/
def CosetDataQ {dw dq : ℕ} (Dl : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) (ScalSet : Set I.G.Mt) : Prop :=
  ∀ (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt), SigmaFinite β →
    IsFiberDisintegration (I.G.lift η) I.G.comp β κ' →
    ∀ᵐ b ∂β, b ∈ I.G.completeC → ∃ (ν : Measure (Fin I.G.V.dV → ℝ))
      (θa : (Fin I.G.V.dV → ℝ) → Measure (Fin (I.G.V.dV - 1) → ℝ)),
      IsFiberDisintegration (I.G.secLeaf κ' b) (qpS Dl b) ν θa ∧
      (∀ a, θa a ≠ 0 → (∀ᵐ w ∂(θa a), I.G.Φ b w ∈ ScalSet) → ∀ t : ℝ, ∃ c : ℝ, 0 < c ∧
        (θa a).map (· + t • e (b, a)) = ENNReal.ofReal c • θa a) ∧
      (∀ᵐ a ∂ν, θa a ≠ 0 → ∀ lam : ℝ, (∀ t : ℝ, (θa a).map (· + t • e (b, a)) =
        ENNReal.ofReal (Real.exp (lam * t)) • θa a) → lam = 0)

/-- the subspaces `W_b + ℝ e (b, a)` of the next stage, per larger coset -/
def Wsup (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) :
    I.G.Cmp × (Fin I.G.V.dV → ℝ) → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ) :=
  fun c => Wf c.1 ⊔ Submodule.span ℝ {e c}

/-- **A line depending on the larger coset advances the stage** (Lemma 7.14 with Lemma 7.16,
tex 2585–2613: "the leaf measures have flat volume along the sections enlarged by that line …
The line can vary with `b`"; §10.1, tex 4117–4124).  From the section hypothesis of the stage
along `W = Wf` (`SecAt`, per component), the case `ScalSet` at almost every complete center and
the larger-coset data `CosetDataQ` of the line, the section leaves have flat volume along
`W + ℝ e (b, a)` on almost every larger coset (`SecAtQ`).

Proof (the paper's, per larger coset): flatness of the component leaf along `W` gives, through
the uniqueness of disintegrations (`F77.ae_leaf_map_eq_of_disint`, any base measure), invariance
of the larger-coset leaf through almost every point under a dense set of translations of `W`,
hence (Radon leaves, closedness) under all of `W`, hence flat volume along `W`
(`flatAlong_of_map_add_eq`); on almost every nonzero leaf the multiplier along `e (b, a)` is
exponential (`exists_exp_multiplier`) and trivial (Lemma 7.16), so the leaf is genuinely
invariant along `e (b, a)` and has flat volume along `W + ℝ e (b, a)`
(`IsFlatAlong.flatAlong_sup_span_of_map_add`).

Hypotheses: `I7` (G); `η` finite (D: a label); `hcoset` (D + E: `CosetDataQ`, classification
there); `hsec` (the section hypothesis of the stage, tex 2463); `hscal` (the case at almost every
complete center; in §10.1 Corollary 7.15 with the line selection); `hWf` (D: `W ⊂ W⁺` at almost
every complete center, "`W⁺ = W ⊕ ℝ e ⊕ Q`", (7.3), tex 2470–2476, so the translations of `W` keep
the larger cosets). -/
theorem secAtQ_of_step (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    {dw dq : ℕ} (Dl : I.CoordData dw dq) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) (ScalSet : Set I.G.Mt)
    (hcoset : CosetDataQ Dl η e ScalSet) (hsec : I.SecAt Wf η)
    (hscal : I.CaseAt (· ∈ ScalSet) η)
    (hWf : ∀ᵐ p ∂(I.G.lift η), I.G.comp p ∈ I.G.completeC → InWp Dl (fun c => Wf c.1) p) :
    SecAtQ Dl (Wsup Wf e) η := by
  intro β κ' hβ hdis
  obtain ⟨Nn, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hscal)
  have hNb : ∀ᵐ b ∂β, κ' b Nn = 0 := by
    have h := hdis.measure_eq _ hNm
    rw [hN0] at h
    exact (lintegral_eq_zero_iff (hdis.measurable_leaf _ hNm)).1 h.symm
  filter_upwards [hsec β κ' hβ hdis, hcoset β κ' hβ hdis,
    Cover.ae_isLocallyFiniteMeasure_leaf I7 η hdis, hNb, ae_pts_inWp I7 Dl _ hWf hdis] with
    b hb1 hb2 hbloc hbN hbW hbc
  obtain ⟨ν, θa, hd, hq, hl⟩ := hb2 hbc
  refine ⟨ν, θa, hd, ?_⟩
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  have hθloc : IsLocallyFiniteMeasure (I.G.secLeaf κ' b) := by
    have := hbloc
    exact Cover.secLeaf_isLocallyFiniteMeasure I7 hbc
  have hflatb := hb1 hbc
  -- a countable dense set of translations of `W_b`
  obtain ⟨Dd, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Wf b)
  have : Countable Dd := hDc.to_subtype
  have hinv := F77.ae_leaf_map_eq_of_disint hd (ι := Dd)
    (fun v x => x + ((v : Wf b) : Fin (I.G.V.dV - 1) → ℝ)) (fun v => measurable_add_const _)
    (fun v => (hbW hbc).mono fun x hx => hx _ (v : Wf b).2 x)
    (fun v => hflatb.map_add_eq (v : Wf b).2)
  have hloc := F77.ae_comp_of_ae_base hd (F77.ae_isLocallyFiniteMeasure_leaf' hd)
  have hpts : ∀ᵐ x ∂(I.G.secLeaf κ' b), IsLocallyFiniteMeasure (θa (qpS Dl b x)) ∧
      ∀ v ∈ Wf b, (θa (qpS Dl b x)).map (· + v) = θa (qpS Dl b x) := by
    filter_upwards [hinv, hloc] with x hx hxl
    refine ⟨hxl, fun v hv => ?_⟩
    have hcl := isClosed_setOf_map_add_right_eq (θa (qpS Dl b x))
    have hsub : Subtype.val '' (Dd : Set (Wf b)) ⊆
        {a | (θa (qpS Dl b x)).map (fun y => y + a) = θa (qpS Dl b x)} := by
      rintro _ ⟨u, hu, rfl⟩
      exact hx ⟨u, hu⟩
    have hvc : v ∈ closure (Subtype.val '' (Dd : Set (Wf b))) := by
      have h1 : (⟨v, hv⟩ : Wf b) ∈ closure (Dd : Set (Wf b)) := by
        rw [hDd.closure_eq]; exact mem_univ _
      exact image_closure_subset_closure_image continuous_subtypeVal ⟨_, h1, rfl⟩
    exact hcl.closure_subset_iff.2 hsub hvc
  have hbase := ae_base_of_ae_pts hd (P := fun a => IsLocallyFiniteMeasure (θa a) ∧
    ∀ v ∈ Wf b, (θa a).map (· + v) = θa a) hpts
  -- the case `ScalSet` on almost every leaf
  have hpre : MeasurableSet (I.G.Φ b ⁻¹' Nn) := (I.G.measurable_Φ b) hNm
  have hθN : I.G.secLeaf κ' b (I.G.Φ b ⁻¹' Nn) = 0 := by
    rw [Cover.secLeaf, hΦ.comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hbN
  have hνN : ∀ᵐ a ∂ν, θa a (I.G.Φ b ⁻¹' Nn) = 0 := by
    rw [hd.measure_eq _ hpre] at hθN
    exact (lintegral_eq_zero_iff (hd.measurable_leaf _ hpre)).1 hθN
  filter_upwards [hbase, hνN, hl] with a hP haN hla
  by_cases h0 : θa a = 0
  · rw [h0]; exact flatAlong_zero _
  obtain ⟨hlocA, hinvA⟩ := hP h0
  obtain ⟨q, β', κ'', c', hW⟩ := flatAlong_of_map_add_eq (Wf b) (θa a) hinvA
  have hsc : ∀ᵐ w ∂(θa a), I.G.Φ b w ∈ ScalSet := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 haN] with w hw
    by_contra hcon
    refine hw (hNsub ?_)
    intro h
    exact hcon (h (by rw [I.G.comp_Φ b hbc]; exact hbc))
  choose cq hcq hcθ using hq a h0 hsc
  obtain ⟨lam, hlam⟩ := exists_exp_multiplier (θa a) h0 (e (b, a)) cq hcq hcθ
  have hl0 : lam = 0 := hla h0 lam fun s => by rw [hcθ s, hlam s]
  exact hW.flatAlong_sup_span_of_map_add (e (b, a)) fun t => by
    rw [hcθ t, hlam t, hl0, zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_smul]

end Step

/-! ## 4. The frame and `W̃ ⊂ W⁺` for the mixed line of the larger coset -/

section Link

open Thm18 Thm18.StratumInputs Dynamics Moduli Centered LabelMeas Units2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

variable {dw dq dq' : ℕ} {Dl : I.CoordData dw dq} (D : CDQ.CoordDataQ Dl dq')

/-- **The link of the section representative of the coset direction** (D: "Denote by `v̂` the
vector in the last quotient which together with `z_0` belongs to this line. Thus the new direction
is `v̂ + z_0`, independent modulo `D` of the choice of representative", tex 4113–4115): at the
center `p`, `ι_b e (qc p) = w₀ + t (e + ι_Q lq (qc p))` with `w₀ ∈ W` (in the frame of `Dl`) and
`t ≠ 0`. -/
def LinkQ (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) (p : I.G.Mt) : Prop :=
  ∃ (w₀ : Ew dw) (t : ℝ), t ≠ 0 ∧ I.G.secι (I.G.comp p) (e (Dl.qc p)) =
    Dl.Z p *ᵥ CoordData.cW (dq := dq) w₀ + t • (Dl.e p + Dl.ιQ *ᵥ D.lq (Dl.qc p))

/-- the mixed vector of the larger coset of `p` lies in `W⁺` (the frame of `Dl`) -/
lemma mixVec_eq_Z (p : I.G.Mt) :
    Dl.e p + Dl.ιQ *ᵥ D.lq (Dl.qc p) = Dl.Z p *ᵥ
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (D.lq (Dl.qc p))) : IZ dw dq → ℝ) := by
  rw [CoordData.Z_mulVec]
  simp only [Sum.elim_inl, Sum.elim_inr, zero_smul, one_smul, zero_add]
  have hz : (fun _ : Fin dw => (0 : ℝ)) = 0 := rfl
  rw [hz, Matrix.mulVec_zero, zero_add]

end Link

/-! ## 5. The larger-coset data of the coset line: field 1 proved, Lemma 7.16 as input -/

section Field1

open Thm18 Thm18.StratumInputs Dynamics Moduli Centered LabelMeas Units2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

variable {dw dq dq' : ℕ} {Dl : I.CoordData dw dq} (D : CDQ.CoordDataQ Dl dq')

/-- a fiber disintegration of `r • m` by the leaves `r • κ` -/
lemma disint_smul {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B] {m : Measure Y}
    {π : Y → B} {β : Measure B} {κ : B → Measure Y} (h : IsFiberDisintegration m π β κ)
    (r : ℝ≥0∞) : IsFiberDisintegration (r • m) π β (fun b => r • κ b) := by
  refine ⟨h.measurable_proj, fun E hE => (h.measurable_leaf E hE).const_mul r, fun E hE => ?_,
    fun b A hA hb => ?_⟩
  · rw [smul_apply, h.measure_eq E hE, smul_eq_mul,
      ← lintegral_const_mul r (h.measurable_leaf E hE)]
    rfl
  · change r * κ b (π ⁻¹' A) = 0
    rw [h.fiber b A hA hb, mul_zero]

/-- **The case of the larger-coset data of the coset line** (§10.1): the identity component of
`J_x` (data `Dl`) is the line `ℝ(1, lq (qc p))` of the larger coset of `p` (Corollary 7.15 with
the line selection), and, if the component of `p` is complete, the section representative
`e (qc p)` of the coset direction is linked to it (`LinkQ`, D). -/
def ScalSetQ (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (η : Measure (unitAreaLocus A)) : Set I.G.Mt :=
  {p | lineal (rayStab (Tq dq) (Dl.zetaU η p)) =
      Submodule.span ℝ {((1 : ℝ), D.lq (Dl.qc p))} ∧
    (I.G.comp p ∈ I.G.completeC → LinkQ D e p)}

/-- **The line of the larger coset moves its leaf to a positive multiple of itself** (field 1 of
`CosetDataQ` for the chosen larger-coset leaves; tex 2470, (7.3), Definition 7.12; the coset line
"depends only on `b`", tex 2593–2596).  Let `L` be the chosen leaf of the larger coset `(b, a)`
read in section coordinates, nonzero, with almost all of its points in `ScalSetQ`.  Pick such a
point `p`: it is retained (its `J_x` contains a nonzero line), hence good; its centered measure is
ray-invariant under `(s, s lq)`, so its leaf in the coordinates (7.3) is moved by that
translation to a positive multiple of itself (`CDQ.exists_map_snd_of_good`), and by translations
of `W` to itself (`flat_all`); the coset direction `e (b, a) = w₁ + t' (e + ι_Q lq)` (`LinkQ`) is
a combination of these, and (7.3) is injective on the larger coset (`map_eq_smul_of_coords`).
As field 2 of `StratumInputs.CoordData.cosetLeavesU`, with the mixed line of the larger coset in
place of the scalar line of the component. -/
theorem leafQuasiQ (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) {b : I.G.Cmp}
    (hbc : b ∈ I.G.completeC) (a : Fin I.G.V.dV → ℝ)
    (h0 : ((Dl.dis η).2 (b, a)).comap (I.G.Φ b) ≠ 0)
    (hS : ∀ᵐ w ∂(((Dl.dis η).2 (b, a)).comap (I.G.Φ b)), I.G.Φ b w ∈ ScalSetQ D e η) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ (((Dl.dis η).2 (b, a)).comap (I.G.Φ b)).map (· + t • e (b, a)) =
      ENNReal.ofReal c • ((Dl.dis η).2 (b, a)).comap (I.G.Φ b) := by
  classical
  have := I7.standardBorel
  have := CoordData.measurableEq_index I7
  set L := ((Dl.dis η).2 (b, a)).comap (I.G.Φ b) with hL
  have hdis := Dl.dis_spec η I7
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  obtain ⟨hιinj, -, -, hdevΦ⟩ := I.G.sec_spec hbc
  have hcompΦ : ∀ w, I.G.comp (I.G.Φ b w) = b := I.G.comp_Φ b hbc
  set S : Set (Fin (I.G.V.dV - 1) → ℝ) := {w' | qpS Dl b w' = a} with hSdef
  have hSm : MeasurableSet S := (measurable_qpS Dl b) (measurableSet_singleton a)
  have hθS : L Sᶜ = 0 := Dl.secLeafC_compl_null η I7 hbc a
  have hcar : ∀ᵐ w ∂L, w ∈ S := (measure_eq_zero_iff_ae_notMem.1 hθS).mono fun w hw => by
    simpa using hw
  have : (ae L).NeBot := ae_neBot.2 h0
  obtain ⟨w₀, ⟨hmixQ, hlk⟩, hw₀a⟩ := (hS.and hcar).exists
  set p := I.G.Φ b w₀ with hp
  have hpc : I.G.comp p = b := hcompΦ w₀
  have hqcp : Dl.qc p = (b, a) := by rw [hp, qc_Φ Dl hbc w₀]; exact congrArg _ hw₀a
  -- the center is retained, hence good
  have hlin : ((1 : ℝ), D.lq (Dl.qc p)) ∈ lineal (rayStab (Tq dq) (Dl.zetaU η p)) := by
    rw [hmixQ]; exact Submodule.mem_span_singleton_self _
  have hpG : p ∈ Dl.GsetU η := by
    by_contra hpn
    have h2 := lineal_le _ hlin
    rw [CoordData.zetaU, Set.piecewise_eq_of_notMem _ _ _ hpn, SetLike.mem_coe, mem_rayStab] at h2
    have h3 := eq_zero_of_preservesRay_dirac (by simpa only [vadd_eq_add] using h2)
    have h4 := congrArg Prod.fst h3
    simp at h4
  have hG := Dl.GoodU_one η hpG
  -- the coset direction in the coordinates (7.3) at `p`
  obtain ⟨w₁, t', ht', hlk'⟩ := hlk (by rw [hpc]; exact hbc)
  have he : e (Dl.qc p) = e (b, a) := by rw [hqcp]
  rw [he, hpc] at hlk'
  set cmv : IZ dw dq → ℝ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (D.lq (Dl.qc p)))
    with hcmv
  set ce : IZ dw dq → ℝ := CoordData.cW (dq := dq) w₁ + t' • cmv with hce
  have hceZ : I.G.secι b (e (b, a)) = Dl.Z p *ᵥ ce := by
    rw [hlk', mixVec_eq_Z D p, hce, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hLe : Dl.Lm p *ᵥ I.G.secι b (e (b, a)) = ce := by rw [hceZ, Dl.Lm_Z_mulVec hG.1]
  have hMp : Dl.Mm (I.G.Φ b 0) = Dl.Mm p := Dl.Mm_eq_of_comp ((hcompΦ 0).trans hpc.symm)
  have hMe : Dl.Mm (I.G.Φ b 0) *ᵥ I.G.secι b (t • e (b, a)) = 0 := by
    rw [map_smul, Matrix.mulVec_smul, hceZ, hMp, Dl.Mm_Z_mulVec hG.1, smul_zero]
  -- the leaf at `p` is moved along `t • convL ce` to a multiple of itself
  have hu : ((t * t' : ℝ), (t * t') • D.lq (Dl.qc p)) ∈ rayStab (Tq dq) (Dl.ζ₀ η p) := by
    have h1 := (mem_lineal.1 hlin) (t * t')
    rw [Dl.zetaU_of_mem η hpG] at h1
    simpa using h1
  obtain ⟨c, hc0, hctop, hcmap⟩ := CDQ.exists_map_snd_of_good Dl η hG hu
  set v : Ew dw × Tq dq := t • convL dw dq ce with hv
  have hθv : (Dl.θc η p).map (· + v) = c • Dl.θc η p := by
    have e1 : (· + v) = (fun z : Ew dw × Tq dq =>
        (z.1, z.2 + ((t * t' : ℝ), (t * t') • D.lq (Dl.qc p)))) ∘
          (· + (t • w₁, (0 : Tq dq))) := by
      funext z
      obtain ⟨z1, z2, z3⟩ := z
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · funext i
        simp [hv, hce, hcmv, convL_apply, CoordData.cW]
      · simp [hv, hce, hcmv, convL_apply, CoordData.cW]
      · funext k
        simp [hv, hce, hcmv, convL_apply, CoordData.cW, mul_assoc]
    rw [e1, ← Measure.map_map (by fun_prop) (measurable_add_const _), Dl.flat_all η hG, hcmap]
  -- transfer to section coordinates
  set F' : (Fin (I.G.V.dV - 1) → ℝ) → Ew dw × Tq dq := fun w' => Dl.F (p, I.G.Φ b w') with hF'
  have hF'm : Measurable F' :=
    Dl.measurable_F.comp (measurable_const.prodMk (I.G.measurable_Φ b))
  have hF'eq : ∀ w', F' w' = convL dw dq (Dl.Lm p *ᵥ I.G.secι b (w' - w₀)) := fun w' => by
    have h1 : (I.G.dev (I.G.Φ b w')).1 - (I.G.dev p).1 = I.G.secι b (w' - w₀) := by
      rw [hp, hdevΦ w', hdevΦ w₀, map_sub, add_sub_add_left_eq_sub]
    show convL dw dq (Dl.Lm p *ᵥ ((I.G.dev (I.G.Φ b w')).1 - (I.G.dev p).1)) = _
    rw [h1]
  have hkS : ∀ w' ∈ S, Dl.Mm p *ᵥ I.G.secι b (w' - w₀) = 0 := fun w' hw' => by
    have h1 : qpS Dl b w' = qpS Dl b w₀ := by rw [show qpS Dl b w' = a from hw', hw₀a]
    have hM' : Dl.Mm (I.G.Φ b w') = Dl.Mm p := Dl.Mm_eq_of_comp ((hcompΦ w').trans hpc.symm)
    change Dl.Mm (I.G.Φ b w') *ᵥ (I.G.dev (I.G.Φ b w')).1 =
      Dl.Mm (I.G.Φ b w₀) *ᵥ (I.G.dev (I.G.Φ b w₀)).1 at h1
    rw [hM', ← hp, hdevΦ w', hdevΦ w₀] at h1
    rw [map_sub, Matrix.mulVec_sub, sub_eq_zero]
    simpa [Matrix.mulVec_add] using h1
  have hinj : InjOn F' S := by
    intro w₁' h₁ w₂' h₂ h12
    have e1 := Dl.eq_Z_of_Mm (hkS w₁' h₁)
    have e2 := Dl.eq_Z_of_Mm (hkS w₂' h₂)
    rw [hF'eq, hF'eq] at h12
    have hL12 := convL_injective dw dq h12
    rw [hL12, ← e2] at e1
    have := hιinj e1
    exact sub_left_inj.1 this
  have : Nonempty (Fin (I.G.V.dV - 1) → ℝ) := ⟨0⟩
  obtain ⟨gi, hgi, hgiF⟩ := exists_leftInverse_on hSm hF'm hinj
  have hRS : ∀ w' ∈ S, w' + t • e (b, a) ∈ S := fun w' hw' => by
    show qpS Dl b (w' + t • e (b, a)) = a
    rw [qpS_add Dl hbc hMe]
    exact hw'
  have hRF : ∀ w' ∈ S, F' (w' + t • e (b, a)) = F' w' + v := fun w' _ => by
    rw [hF'eq, hF'eq, show w' + t • e (b, a) - w₀ = (w' - w₀) + t • e (b, a) by abel, map_add,
      map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, hLe, map_add, map_smul]
  have hθF : L.map F' = Dl.θc η p := by
    have hcarL : ∀ᵐ x ∂((Dl.dis η).2 (b, a)), x ∈ range (I.G.Φ b) := by
      rw [I.G.range_Φ hbc, ae_iff]
      refine measure_mono_null ?_ (hdis.fiber (b, a) ({(b, a)}ᶜ)
        (measurableSet_singleton _).compl (by simp))
      intro x hx hq
      apply hx
      have hq2 : Dl.qc x = (b, a) := by simpa using hq
      exact congrArg Prod.fst hq2
    have e2 : F' = (fun x => Dl.F (p, x)) ∘ I.G.Φ b := rfl
    rw [e2, ← Measure.map_map (show Measurable fun x => Dl.F (p, x) from
        Dl.measurable_F.comp measurable_prodMk_left) hΦ.measurable,
      hL, hΦ.map_comap, Measure.restrict_eq_self_of_ae_mem hcarL]
    unfold CoordData.θc
    rw [hqcp]
  have key := map_eq_smul_of_coords hθS hF'm hgi hgiF hRS hRF (by rw [hθF]; exact hθv)
  refine ⟨c.toReal, ENNReal.toReal_pos hc0 hctop, ?_⟩
  rw [key, ENNReal.ofReal_toReal hctop]

/-- **Lemma 7.16, second half, for the line of the larger coset** (tex 2634–2657: "We show that it
is trivial"; "The proof applies to a mixed line as well", tex 2609; "whether or not the line has a
relative component", tex 2629–2630; §10.1, tex 4117–4119: "By Lemma 7.16 there is genuine volume
along the mixed line"): for almost every complete component `b` and almost every larger coset `a`
of it, the chosen larger-coset leaf ("Choose one Borel version at each conditioning value", tex
2415; `CoordData.dis`, nested partitions `secLeaf_nested`), read in section coordinates, if
nonzero, has trivial exponential multiplier along the coset direction `e (b, a)`. -/
def Lemma716Q (Dl : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ) : Prop :=
  ∀ᵐ b ∂(Dl.dis η).1.fst, b ∈ I.G.completeC → ∀ᵐ a ∂((Dl.dis η).1.condKernel b),
    ((Dl.dis η).2 (b, a)).comap (I.G.Φ b) ≠ 0 → ∀ lam : ℝ,
      (∀ t : ℝ, (((Dl.dis η).2 (b, a)).comap (I.G.Φ b)).map (· + t • e (b, a)) =
        ENNReal.ofReal (Real.exp (lam * t)) • ((Dl.dis η).2 (b, a)).comap (I.G.Φ b)) → lam = 0

/-- the leaves of a disintegration of the zero measure vanish almost everywhere -/
lemma ae_leaf_eq_zero {Y B : Type*} [MeasurableSpace Y] [MeasurableSpace B] {m : Measure Y}
    {π : Y → B} {ν : Measure B} {θa : B → Measure Y} (hd : IsFiberDisintegration m π ν θa)
    (hm : m = 0) : ∀ᵐ a ∂ν, θa a = 0 := by
  have h := hd.measure_eq univ MeasurableSet.univ
  rw [hm] at h
  filter_upwards [(lintegral_eq_zero_iff (hd.measurable_leaf _ MeasurableSet.univ)).1 h.symm]
    with a ha
  exact Measure.measure_univ_eq_zero.1 ha

/-- **The larger-coset data of the coset line** (`CosetDataQ` with the case `ScalSetQ`): the
disintegration of each section leaf over the larger cosets is the chosen one (`secLeaf_nested`,
up to the constant factor of the given disintegration (7.1), `ae_eq_smul_of_disint`); field 1 is
proved (`leafQuasiQ`); field 2 is Lemma 7.16 for the coset line (`hL`, E), transported from the
chosen component disintegration to the given one through the points of the counting lift
(`F77.ae_comp_of_ae_base`, `ae_base_of_ae_pts`), the constant factor being finite on the
locally finite leaves (`exists_ball_pos_fin`).  Hypotheses: `I7` (G); `η` finite (D); `hL`
(E: `Lemma716Q`). -/
theorem cosetDataQ_of_716 (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (e : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin (I.G.V.dV - 1) → ℝ)
    (hL : Lemma716Q Dl η e) : CosetDataQ Dl η e (ScalSetQ D e η) := by
  intro β κ' hβ hκ'
  have := I7.standardBorel
  have := I7.measurableEq
  have := CoordData.measurableEq_index I7
  have hdis := Dl.dis_spec η I7
  have h0 : IsFiberDisintegration (I.G.lift η) I.G.comp (Dl.dis η).1.fst
      (fun b => ((Dl.dis η).1.condKernel b).bind fun a => (Dl.dis η).2 (b, a)) :=
    hdis.fst_condKernel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨gw, hgw0, hgwm, hgwlt⟩ := exists_pos_lintegral_lt_of_sigmaFinite (I.G.lift η)
    (one_ne_zero (α := ℝ≥0∞))
  have hprop := ae_eq_smul_of_disint hκ' h0 (w := fun x => (gw x : ℝ≥0∞))
    hgwm.coe_nnreal_ennreal (fun x => by simpa using (hgw0 x).ne') (fun _ => ENNReal.coe_ne_top)
    (hgwlt.trans ENNReal.one_lt_top).ne
  have hLβ := ae_base_of_ae_pts hκ' (F77.ae_comp_of_ae_base h0 hL)
  filter_upwards [hprop, hLβ, Cover.ae_isLocallyFiniteMeasure_leaf I7 η hκ'] with b ⟨r, hr⟩ hLb
    hbloc hbc
  have hΦ := Cover.measurableEmbedding_Φ I7 hbc
  have hd : IsFiberDisintegration (I.G.secLeaf κ' b) (qpS Dl b) ((Dl.dis η).1.condKernel b)
      (fun a => r • ((Dl.dis η).2 (b, a)).comap (I.G.Φ b)) := by
    have hsl : I.G.secLeaf κ' b =
        r • (((Dl.dis η).1.condKernel b).bind fun a => (Dl.dis η).2 (b, a)).comap (I.G.Φ b) := by
      ext E hE
      rw [Cover.secLeaf, hr, hΦ.comap_apply, smul_apply, smul_apply, hΦ.comap_apply]
    rw [hsl]
    exact disint_smul (Dl.secLeaf_nested η I7 hbc) r
  refine ⟨(Dl.dis η).1.condKernel b, _, hd, fun a ha0 hsc t => ?_, ?_⟩
  · have hr0 : r ≠ 0 := by
      rintro rfl
      exact ha0 (zero_smul _ _)
    have hL0 : ((Dl.dis η).2 (b, a)).comap (I.G.Φ b) ≠ 0 := by
      intro h
      exact ha0 (by rw [h, smul_zero])
    have hsc' : ∀ᵐ w ∂(((Dl.dis η).2 (b, a)).comap (I.G.Φ b)), I.G.Φ b w ∈ ScalSetQ D e η := by
      rwa [Measure.ae_ennreal_smul_measure_iff hr0] at hsc
    obtain ⟨c, hc, hcL⟩ := leafQuasiQ D I7 η e hbc a hL0 hsc' t
    refine ⟨c, hc, ?_⟩
    rw [Measure.map_smul _ (measurable_add_const _).aemeasurable, hcL, smul_comm]
  · by_cases hκ0 : κ' b = 0
    · have hz : I.G.secLeaf κ' b = 0 := by rw [Cover.secLeaf, hκ0, Measure.comap_zero]
      filter_upwards [ae_leaf_eq_zero hd hz] with a ha h0
      exact absurd ha h0
    have hsl : IsLocallyFiniteMeasure (I.G.secLeaf κ' b) := by
      have := hbloc
      exact Cover.secLeaf_isLocallyFiniteMeasure I7 hbc
    filter_upwards [hLb hκ0 hbc, ae_isLocallyFiniteMeasure_of_disint hd] with a ha hla h0 lam hlam
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact h0 (zero_smul _ _)
    have hrt : r ≠ ∞ := by
      rintro rfl
      obtain ⟨n, hn0, hnt⟩ := CoordData.exists_ball_pos_fin h0
      rw [smul_apply, smul_eq_mul] at hn0 hnt
      exact hnt (ENNReal.top_mul (fun h => hn0 (by rw [h, mul_zero])))
    have hL0 : ((Dl.dis η).2 (b, a)).comap (I.G.Φ b) ≠ 0 := by
      intro h
      exact h0 (by rw [h, smul_zero])
    refine ha hL0 lam fun t => ?_
    have h := hlam t
    rw [Measure.map_smul _ (measurable_add_const _).aemeasurable, smul_comm] at h
    have h2 := congrArg (fun ρ : Measure (Fin (I.G.V.dV - 1) → ℝ) => r⁻¹ • ρ) h
    simp only [smul_smul, ENNReal.inv_mul_cancel hr0 hrt, one_smul] at h2
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hr0 hrt, one_mul] at h2

end Field1

end CosetSec
end RationalBilliards
