/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.Assembly
import RationalBilliards.Sec07_Leaves.L717_FromDiscreteness

/-!
# Formula (7.7) from the section volume of a stage

Formula (7.7) (tex 2685–2690), "Use the same weighted disintegration as above, removing the weight
before making any local cuts", derived for almost every centre from the flat volume along `W` (tex
2462–2466): translations along `W` inside the larger cosets preserve the leaves of almost every
component (`StratumInputs.h77_of_secAt`), read in the coordinates of a stage (`F77.Coord77`).
-/

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

namespace F77

section Coset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A map that translates every coset of `W` inside itself, by a vector depending only on the
coset, preserves a measure with flat volume along `W`. -/
theorem FlatAlong.map_eq_of_cosetShift {W : Submodule ℝ E} {θ : Measure E} (hθ : FlatAlong W θ)
    (a : E → E) (ha : Measurable a) (haW : ∀ s, a s ∈ W) (hac : ∀ s, ∀ w ∈ W, a (s + w) = a s) :
    θ.map (fun s => s + a s) = θ := by
  obtain ⟨q, β, κ, c, h⟩ := hθ
  have hT : Measurable fun s => s + a s := measurable_id.add ha
  have hcv : ∀ x, (cosetVol W x).map (fun s => s + a s) = cosetVol W x := by
    intro x
    rw [cosetVol, Measure.map_map hT (by fun_prop)]
    have e : ((fun s => s + a s) ∘ fun w : W => x + (w : E)) =
        fun w : W => (x + a x) + (w : E) := by
      funext w
      simp only [Function.comp_apply]
      rw [hac x w w.2]
      abel
    rw [e]
    exact cosetVol_add_of_mem W x (haW x)
  ext S hS
  rw [Measure.map_apply hT hS, h.measure_eq_withDensity hS, h.measure_eq_withDensity (hT hS)]
  refine lintegral_congr fun x => ?_
  rw [← Measure.map_apply hT hS, hcv]

end Coset

section Leaves

variable {X B : Type*} [MeasurableSpace X] [MeasurableSpace B]

/-- If almost every leaf of a disintegration of `m` is invariant under a measurable map, so is
`m`. -/
theorem map_eq_of_ae_leaf {m : Measure X} {π : X → B} {β : Measure B} {κ : B → Measure X}
    (h : IsFiberDisintegration m π β κ) {τ : X → X} (hτ : Measurable τ)
    (hl : ∀ᵐ b ∂β, (κ b).map τ = κ b) : m.map τ = m := by
  ext E hE
  rw [Measure.map_apply hτ hE, h.measure_eq _ (hτ hE), h.measure_eq _ hE]
  refine lintegral_congr_ae (hl.mono fun b hb => ?_)
  change κ b (τ ⁻¹' E) = κ b E
  rw [← Measure.map_apply hτ hE, hb]

/-- A property of almost every base point holds at the base point of almost every point. -/
theorem ae_comp_of_ae_base {m : Measure X} {π : X → B} {β : Measure B} {κ : B → Measure X}
    (h : IsFiberDisintegration m π β κ) {P : B → Prop} (hP : ∀ᵐ b ∂β, P b) :
    ∀ᵐ x ∂m, P (π x) := by
  obtain ⟨N, hNsub, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have h0 : m (π ⁻¹' N) = 0 := by
    rw [h.measure_eq _ (h.measurable_proj hNm)]
    refine (lintegral_congr fun b => h.leaf_preimage hNm b).trans ?_
    rw [lintegral_indicator hNm]
    exact setLIntegral_measure_zero _ _ hN0
  refine measure_mono_null (fun x hx => ?_) h0
  exact hNsub hx

/-- **(A), almost everywhere version**: a measure-preserving map that preserves the labels
almost everywhere preserves almost every leaf, tested on a countable family of sets. -/
theorem ae_leaf_map_apply_eq' {β : Measure B} [SigmaFinite β] {m : Measure X} {π : X → B}
    {κ : B → Measure X}
    (h : IsFiberDisintegration m π β κ)
    (τ : X → X) (hτ : Measurable τ) (hπτ : ∀ᵐ x ∂m, π (τ x) = π x) (hmτ : m.map τ = m)
    (𝓔 : Set (Set X)) (h𝓔c : 𝓔.Countable) (h𝓔m : ∀ E ∈ 𝓔, MeasurableSet E) :
    ∀ᵐ b ∂β, ∀ E ∈ 𝓔, κ b (τ ⁻¹' E) = κ b E := by
  rw [ae_ball_iff h𝓔c]
  intro E hE
  have hEm := h𝓔m E hE
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (h.measurable_leaf _ (hτ hEm))
    (h.measurable_leaf _ hEm) fun A hA _ => ?_
  rw [h.setLIntegral_leaf (hτ hEm) hA, h.setLIntegral_leaf hEm hA]
  have h1 : τ ⁻¹' E ∩ π ⁻¹' A =ᵐ[m] τ ⁻¹' (E ∩ π ⁻¹' A) := by
    filter_upwards [hπτ] with x hx
    simp only [mem_inter_iff, mem_preimage, hx]
  rw [measure_congr h1, ← Measure.map_apply hτ (hEm.inter (h.measurable_proj hA)), hmτ]

variable [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X]

open Centered in
/-- **(A'), almost everywhere version** of `ae_leaf_map_eq`. -/
theorem ae_leaf_map_eq' {β : Measure B} [SigmaFinite β] {m : Measure X} {π : X → B}
    {κ : B → Measure X}
    (h : IsFiberDisintegration m π β κ)
    (hκ : ∀ᵐ b ∂β, IsLocallyFiniteMeasure (κ b))
    {ι : Type*} [Countable ι] (τ : ι → X → X) (hτ : ∀ i, Measurable (τ i))
    (hπτ : ∀ i, ∀ᵐ x ∂m, π (τ i x) = π x) (hmτ : ∀ i, m.map (τ i) = m) :
    ∀ᵐ b ∂β, ∀ i, (κ b).map (τ i) = κ b := by
  have h𝒞c : (countableBasis X).Countable := countable_countableBasis X
  have hopen : ∀ E ∈ finInter (countableBasis X), IsOpen E := by
    rintro _ ⟨s, rfl⟩
    exact isOpen_biInter_finset fun i _ => isOpen_of_mem_countableBasis i.2
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom (finInter (countableBasis X)) := by
    apply le_antisymm
    · rw [BorelSpace.measurable_eq (α := X), (isBasis_countableBasis X).borel_eq_generateFrom]
      exact MeasurableSpace.generateFrom_mono (subset_finInter _)
    · exact MeasurableSpace.generateFrom_le fun E hE => (hopen E hE).measurableSet
  have key : ∀ i, ∀ᵐ b ∂β, ∀ E ∈ finInter (countableBasis X), κ b (τ i ⁻¹' E) = κ b E :=
    fun i => ae_leaf_map_apply_eq' h (τ i) (hτ i) (hπτ i) (hmτ i) _ (countable_finInter h𝒞c)
      fun E hE => (hopen E hE).measurableSet
  filter_upwards [hκ, ae_all_iff.2 key] with b hb hkey i
  symm
  refine Measure.ext_of_generateFrom_of_cover_subset
    (T := {E ∈ finInter (countableBasis X) | κ b E ≠ ∞}) hgen (isPiSystem_finInter _)
    (sep_subset _ _) ((countable_finInter h𝒞c).mono (sep_subset _ _)) ?_ (fun s hs => hs.2)
    fun E hE => ?_
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨U, hU, hUfin⟩ := (κ b).finiteAt_nhds x
    obtain ⟨V, hV, hxV, hVU⟩ := (isBasis_countableBasis X).mem_nhds_iff.1 hU
    exact mem_sUnion.2
      ⟨V, ⟨subset_finInter _ hV, ((measure_mono hVU).trans_lt hUfin).ne⟩, hxV⟩
  · rw [Measure.map_apply (hτ i) (hopen E hE).measurableSet, hkey i E hE]

/-- The leaves of any disintegration of a locally finite measure on a second countable space are
locally finite almost everywhere. -/
theorem ae_isLocallyFiniteMeasure_leaf' {m : Measure X} [IsLocallyFiniteMeasure m] {π : X → B}
    {β : Measure B} {κ : B → Measure X} (h : IsFiberDisintegration m π β κ) :
    ∀ᵐ b ∂β, IsLocallyFiniteMeasure (κ b) := by
  have hex : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ m U < ∞ := fun x => by
    obtain ⟨U, hU, hUf⟩ := m.finiteAt_nhds x
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hVo, hxV, (measure_mono hVU).trans_lt hUf⟩
  choose U hUo hxU hUf using hex
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have hfin : ∀ x, ∀ᵐ b ∂β, κ b (U x) < ∞ := by
    intro x
    refine ae_lt_top (h.measurable_leaf _ (hUo x).measurableSet) ?_
    rw [← h.measure_eq _ (hUo x).measurableSet]
    exact (hUf x).ne
  have : Countable T := hTc.to_subtype
  have hall : ∀ᵐ b ∂β, ∀ x : T, κ b (U x) < ∞ := ae_all_iff.2 fun x => hfin x
  filter_upwards [hall] with b hb
  refine ⟨fun q => ?_⟩
  have hq : q ∈ ⋃ x ∈ T, U x := by rw [hTU]; exact mem_iUnion.2 ⟨q, hxU q⟩
  obtain ⟨x, hxT, hqx⟩ := mem_iUnion₂.1 hq
  exact ⟨U x, (hUo x).mem_nhds hqx, hb ⟨x, hxT⟩⟩

/-- **Uniqueness of the leaves transfers the invariance to any disintegration.**  On a
standard Borel space, let `m` be locally finite and `(β, κ)` *any* fiber disintegration of `m`
over `π` (the base measure need not be σ-finite).  If countably many measurable maps preserve `m`
and preserve the labels `m`-almost everywhere, then at almost every point `x` the leaf through
`x` is invariant under all of them.  (A σ-finite disintegration exists,
`Centered.exists_kernel_disintegration`; its leaves are invariant, `ae_leaf_map_eq'`; the leaves
of `κ` are proportional to its leaves, `Centered.ae_eq_smul_of_disint`.) -/
theorem ae_leaf_map_eq_of_disint [StandardBorelSpace X] [MeasurableEq B] {m : Measure X}
    [IsLocallyFiniteMeasure m] {π : X → B} {β : Measure B} {κ : B → Measure X}
    (h : IsFiberDisintegration m π β κ) {ι : Type*} [Countable ι] (τ : ι → X → X)
    (hτ : ∀ i, Measurable (τ i)) (hπτ : ∀ i, ∀ᵐ x ∂m, π (τ i x) = π x)
    (hmτ : ∀ i, m.map (τ i) = m) :
    ∀ᵐ x ∂m, ∀ i, (κ (π x)).map (τ i) = κ (π x) := by
  obtain ⟨β₀, κ₀, hβ₀, -, h₀⟩ := Centered.exists_kernel_disintegration m h.measurable_proj
  have hl₀ := ae_isLocallyFiniteMeasure_leaf' h₀
  have hinv₀ := ae_leaf_map_eq' h₀ hl₀ τ hτ hπτ hmτ
  have hc₀ := ae_comp_of_ae_base h₀ hinv₀
  obtain ⟨gw, hgw0, hgwm, hgwlt⟩ := exists_pos_lintegral_lt_of_sigmaFinite m
    (one_ne_zero (α := ℝ≥0∞))
  have hprop := Centered.ae_eq_smul_of_disint h h₀ (w := fun x => (gw x : ℝ≥0∞))
    hgwm.coe_nnreal_ennreal (fun x => by simpa using (hgw0 x).ne') (fun _ => ENNReal.coe_ne_top)
    (hgwlt.trans ENNReal.one_lt_top).ne
  have hc := ae_comp_of_ae_base h hprop
  filter_upwards [hc₀, hc] with x h1 h2 i
  obtain ⟨r, hr⟩ := h2
  rw [hr, Measure.map_smul _ (hτ i).aemeasurable, h1 i]

end Leaves

section Coordinates

variable {M E : Type*} [MeasurableSpace M] [MeasurableSpace E] {w : ℕ}

/-- **Translations read in the coordinates.**  If a measurable map `τ` preserves a measure `l`
carried by the image of a measurable embedding `Ψ` of `E × ℝ^w`, and `τ` acts in the coordinates
as the translation by `v` of the free coordinate, then the measure read in the coordinates is
invariant under that translation. -/
theorem comap_map_shift_eq {Ψ : E × (Fin w → ℝ) → M} (hΨ : MeasurableEmbedding Ψ)
    {l : Measure M} (hrange : l (range Ψ)ᶜ = 0) {τ : M → M} (hτ : Measurable τ)
    (hlτ : l.map τ = l) {v : Fin w → ℝ} (hτΨ : ∀ e u, τ (Ψ (e, u)) = Ψ (e, u + v)) :
    (l.comap Ψ).map (fun z => (z.1, z.2 + v)) = l.comap Ψ := by
  have hσ : Measurable fun z : E × (Fin w → ℝ) => (z.1, z.2 + v) := by fun_prop
  ext S hS
  rw [Measure.map_apply hσ hS, hΨ.comap_apply, hΨ.comap_apply]
  have hset : Ψ '' ((fun z : E × (Fin w → ℝ) => (z.1, z.2 + v)) ⁻¹' S) =
      range Ψ ∩ τ ⁻¹' (Ψ '' S) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨mem_range_self y, ⟨(y.1, y.2 + v), hy, ?_⟩⟩
      exact (hτΨ y.1 y.2).symm
    · rintro ⟨⟨y, rfl⟩, ⟨s, hs, hsy⟩⟩
      refine ⟨y, ?_, rfl⟩
      have h1 : Ψ (y.1, y.2 + v) = Ψ s := by rw [← hτΨ y.1 y.2]; exact hsy.symm
      have h2 := hΨ.injective h1
      rw [mem_preimage, h2]
      exact hs
  rw [hset, inter_comm, measure_inter_conull hrange,
    ← Measure.map_apply hτ (hΨ.measurableSet_image' hS), hlτ]

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [TopologicalSpace M]

/-- Invariance of a measure on `E × ℝ^w` that is finite on compact sets under the translations of
the free coordinate by a dense set of vectors gives invariance under all of them. -/
theorem shift_invariant_of_dense (lam : Measure (E × (Fin w → ℝ)))
    [IsFiniteMeasureOnCompacts lam] {v : ℕ → Fin w → ℝ} (hv : DenseRange v)
    (hinv : ∀ i, lam.map (fun z => (z.1, z.2 + v i)) = lam) (u : Fin w → ℝ) :
    lam.map (fun z => (z.1, z.2 + u)) = lam := by
  have hcl := isClosed_setOf_map_add_right_eq lam
  have hf : Continuous fun u : Fin w → ℝ => ((0 : E), u) := by fun_prop
  have hpre : IsClosed ((fun u : Fin w → ℝ => ((0 : E), u)) ⁻¹'
      {a : E × (Fin w → ℝ) | lam.map (fun x => x + a) = lam}) := hcl.preimage hf
  have hsub : range v ⊆ (fun u : Fin w → ℝ => ((0 : E), u)) ⁻¹'
      {a : E × (Fin w → ℝ) | lam.map (fun x => x + a) = lam} := by
    rintro _ ⟨i, rfl⟩
    have e : (fun x : E × (Fin w → ℝ) => x + ((0 : E), v i)) = fun z => (z.1, z.2 + v i) := by
      funext z
      ext <;> simp
    simp only [mem_preimage, mem_ofPred_eq, e]
    exact hinv i
  have hu : u ∈ (fun u : Fin w → ℝ => ((0 : E), u)) ⁻¹'
      {a : E × (Fin w → ℝ) | lam.map (fun x => x + a) = lam} :=
    hpre.closure_subset_iff.2 hsub (hv.closure_range ▸ mem_univ u)
  have e : (fun x : E × (Fin w → ℝ) => x + ((0 : E), u)) = fun z => (z.1, z.2 + u) := by
    funext z
    ext <;> simp
  simpa only [mem_preimage, mem_ofPred_eq, e] using hu

variable [SecondCountableTopology M] [BorelSpace M] [StandardBorelSpace M]

/-- **Formula (7.7) at almost every center, from translations of the leaves** (abstract form of
tex 2685–2690).  Let `(β, lc)` be a disintegration of the locally finite measure `m` over the
enlarged coset index `qc`.  Let `τ i` be countably many measurable maps preserving `m` and the
index (almost everywhere), which at almost every center `p` act in the coordinates `Ψ p` as the
translations of the free coordinate `u` by a dense set of vectors.  If at almost every center
the coordinates are a continuous measurable embedding whose image carries the leaf, then the leaf
is `(Θ ⊗ du)` pushed by `Ψ p`, with `Θ` the bump extraction. -/
theorem formula77_of_translations {B : Type*} [MeasurableSpace B] [MeasurableEq B]
    {m : Measure M} [IsLocallyFiniteMeasure m] {qc : M → B} {β : Measure B}
    {lc : B → Measure M} (hdis : IsFiberDisintegration m qc β lc)
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (Ψ : M → E × (Fin w → ℝ) → M) (τ : ℕ → M → M) (hτ : ∀ i, Measurable (τ i))
    (hqcτ : ∀ i, ∀ᵐ x ∂m, qc (τ i x) = qc x) (hmτ : ∀ i, m.map (τ i) = m)
    (hΨe : ∀ᵐ p ∂m, MeasurableEmbedding (Ψ p)) (hΨc : ∀ᵐ p ∂m, Continuous (Ψ p))
    (hrange : ∀ᵐ p ∂m, lc (qc p) (range (Ψ p))ᶜ = 0)
    (hτΨ : ∀ᵐ p ∂m, ∃ v : ℕ → Fin w → ℝ, DenseRange v ∧
      ∀ i e u, τ i (Ψ p (e, u)) = Ψ p (e, u + v i)) :
    ∀ᵐ p ∂m, lc (qc p) =
      ((Meas77.theta77 φ (Ψ p) (lc (qc p))).prod (volume : Measure (Fin w → ℝ))).map (Ψ p) := by
  have hloc := ae_comp_of_ae_base hdis (ae_isLocallyFiniteMeasure_leaf' hdis)
  have hinv := ae_leaf_map_eq_of_disint hdis τ hτ hqcτ hmτ
  filter_upwards [hloc, hinv, hΨe, hΨc, hrange, hτΨ] with p hl hi he hc hr hv
  obtain ⟨v, hvd, hvΨ⟩ := hv
  have hrad : ∀ K, IsCompact K → lc (qc p) K ≠ ∞ := fun K hK => hK.measure_lt_top.ne
  have hfoc : IsFiniteMeasureOnCompacts ((lc (qc p)).comap (Ψ p)) := by
    refine ⟨fun K hK => ?_⟩
    rw [he.comap_apply]
    exact (hK.image hc).measure_lt_top
  have hinv' : ∀ i, ((lc (qc p)).comap (Ψ p)).map (fun z => (z.1, z.2 + v i)) =
      (lc (qc p)).comap (Ψ p) := fun i =>
    comap_map_shift_eq he hr (hτ i) (hi i) (hvΨ i)
  exact (Meas77.formula77 φ hφ hφ1 he hc hr hrad
    (shift_invariant_of_dense _ hvd hinv')).2

end Coordinates

end F77

namespace Thm18

open Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

namespace StratumInputs

variable [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ)

/-- **Translations along `W` preserve the counting lift** (the section hypothesis of the stage,
read through one disintegration (7.1)).  Let `τ` be a measurable map of the cover which, on every
complete component `b`, acts in the section coordinates of Lemma 7.2 by a translation by a
vector of `Wst b` that is constant on the cosets of `Wst b`.  If `η` has flat volume along `Wst`
(`SecAt`) and almost every lifted point lies on a complete component, then `τ` preserves the
counting lift of `η`: almost every complete leaf has flat volume along `Wst b`, hence is
preserved (`FlatAlong.map_eq_of_cosetShift`, `map_secLeaf`), and the other leaves vanish. -/
theorem lift_map_eq_of_secAt (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A))
    [IsFiniteMeasure η] (Wst : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    (hsec : I.SecAt Wst η) (hcompl : ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC)
    (τ : I.G.Mt → I.G.Mt) (hτ : Measurable τ)
    (hτΦ : ∀ b ∈ I.G.completeC, ∃ a : (Fin (I.G.V.dV - 1) → ℝ) → (Fin (I.G.V.dV - 1) → ℝ),
      Measurable a ∧ (∀ s, a s ∈ Wst b) ∧ (∀ s, ∀ v ∈ Wst b, a (s + v) = a s) ∧
      ∀ s, τ (I.G.Φ b s) = I.G.Φ b (s + a s)) :
    (I.G.lift η).map τ = I.G.lift η := by
  have := I7.standardBorel
  have := I7.measurableEq
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β₀, κ₀, hβ₀, -, h₀⟩ :=
    Centered.exists_kernel_disintegration (I.G.lift η) I.G.measurable_comp
  have hflat := hsec β₀ κ₀ inferInstance h₀
  have hm := I.G.measurableSet_completeC
  have hnc : ∀ᵐ b ∂β₀, b ∉ I.G.completeC → κ₀ b = 0 := by
    have h0 : I.G.lift η (I.G.comp ⁻¹' I.G.completeCᶜ) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hcompl] with q hq h
      exact h hq
    rw [h₀.measure_eq _ (I.G.measurable_comp hm.compl)] at h0
    have h1 := (lintegral_eq_zero_iff (h₀.measurable_leaf _ (I.G.measurable_comp hm.compl))).1 h0
    filter_upwards [h1] with b hb hbc
    have h2 : κ₀ b (I.G.comp ⁻¹' I.G.completeCᶜ) = 0 := hb
    rw [h₀.leaf_preimage hm.compl b, indicator_of_mem hbc] at h2
    exact Measure.measure_univ_eq_zero.1 h2
  refine F77.map_eq_of_ae_leaf h₀ hτ ?_
  filter_upwards [hflat, hnc] with b hf hn
  by_cases hb : b ∈ I.G.completeC
  · obtain ⟨a, ham, haW, hac, hτa⟩ := hτΦ b hb
    have hΦm := I.G.measurable_Φ b
    rw [← I.G.map_secLeaf I7 h₀ hb, Measure.map_map hτ hΦm]
    have e : τ ∘ I.G.Φ b = I.G.Φ b ∘ fun s => s + a s := funext fun s => hτa s
    have hTm : Measurable fun s : Fin (I.G.V.dV - 1) → ℝ => s + a s := measurable_id.add ham
    rw [e, ← Measure.map_map hΦm hTm,
      F77.FlatAlong.map_eq_of_cosetShift (hf hb) a ham haW hac]
  · rw [hn hb, Measure.map_zero]

/-- **Formula (7.7) for one label, from the section hypothesis** (tex 2685–2690: "Use the same
weighted disintegration as above … Slicing first at `h` and then at `(t, z)` gives precisely the
previous cosets.  Hence the unweighted conditional measure is `du dΘ(h, t, z)`").  At almost
every center `p` of the counting lift of `η`, the leaf `lcOf I qc η (qc p)` of the enlarged
disintegration is `(Θ_p ⊗ du)` pushed by the coordinates `Ψ p`, with `Θ_p := theta77 φ (Ψ p) _`.
Hypotheses:
* `I7` (G/D, Section 7 inputs), `η` finite (D: labels are probability measures);
* `hsec` (E: **the section hypothesis of the stage**, flat volume along `W`, tex 2462–2466);
* `hcompl` (Lemma 7.2, almost sure half);
* `qc, hqc` (D: the enlarged coset index, measurable, values in a space with measurable
  diagonal);
* `φ, hφ, hφ1` (D: "a bump function of unit integral in `u`", tex 2690);
* `hΨe, hΨc, hrange` (G: the coordinates `a_h H_{tv+z+Mu} Z_0` are a continuous measurable
  embedding whose image carries the leaf: "Compact coordinate boxes have compact image, by the
  complete parametrization", tex 2691; "Slicing … gives precisely the previous cosets", 2686);
* `τ, hτ, hτqc, hτΦ, hτΨ` (G: **translations along `W` inside the enlarged cosets**: countably
  many measurable maps of the cover which keep the enlarged coset index (almost everywhere), act
  on each complete component, in the section coordinates of Lemma 7.2, by translations by vectors
  of `W` constant on the cosets of `W` (the `W`-cosets are the "previous cosets"), and act in the
  coordinates `Ψ p` of almost every center as the translations `u ↦ u + v_i` of the free
  coordinate, `(v_i)` dense: "`M ℝ^{dim W} = W`", tex 2683).
The proof is the paper's: the translations preserve every complete component leaf (flat volume),
hence the lift; by uniqueness of disintegrations they preserve almost every leaf of the enlarged
disintegration (`F77.ae_leaf_map_eq_of_disint`); in the coordinates this is invariance of the
leaf under a dense set of translations of `u`, hence under all (closedness, the leaves are Radon
by `F77.ae_isLocallyFiniteMeasure_leaf'`), and `Meas77.formula77` gives the product. -/
theorem h77_of_secAt (I7 : Sec7Inputs I.G) (η : Measure (unitAreaLocus A)) [IsFiniteMeasure η]
    (Wst : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) (hsec : I.SecAt Wst η)
    (hcompl : ∀ᵐ q ∂(I.G.lift η), I.G.comp q ∈ I.G.completeC)
    {B : Type*} [MeasurableSpace B] [MeasurableEq B] {qc : I.G.Mt → B} (hqc : Measurable qc)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (Ψ : I.G.Mt → E × (Fin w → ℝ) → I.G.Mt)
    (hΨe : ∀ᵐ p ∂(I.G.lift η), MeasurableEmbedding (Ψ p))
    (hΨc : ∀ᵐ p ∂(I.G.lift η), Continuous (Ψ p))
    (hrange : ∀ᵐ p ∂(I.G.lift η), lcOf I qc η (qc p) (range (Ψ p))ᶜ = 0)
    (τ : ℕ → I.G.Mt → I.G.Mt) (hτ : ∀ i, Measurable (τ i))
    (hτqc : ∀ i, ∀ᵐ x ∂(I.G.lift η), qc (τ i x) = qc x)
    (hτΦ : ∀ i, ∀ b ∈ I.G.completeC, ∃ a : (Fin (I.G.V.dV - 1) → ℝ) → (Fin (I.G.V.dV - 1) → ℝ),
      Measurable a ∧ (∀ s, a s ∈ Wst b) ∧ (∀ s, ∀ v ∈ Wst b, a (s + v) = a s) ∧
      ∀ s, τ i (I.G.Φ b s) = I.G.Φ b (s + a s))
    (hτΨ : ∀ᵐ p ∂(I.G.lift η), ∃ v : ℕ → Fin w → ℝ, DenseRange v ∧
      ∀ i e u, τ i (Ψ p (e, u)) = Ψ p (e, u + v i)) :
    ∀ᵐ p ∂(I.G.lift η), ∃ c : ℝ≥0∞,
      lcOf I qc η (qc p) = c • ((Meas77.theta77 φ (Ψ p) (lcOf I qc η (qc p))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ p) := by
  have := I7.standardBorel
  have := I.isLocallyFiniteMeasure_lift I7 η
  obtain ⟨β, hdis⟩ := I.lcOf_spec (I.exists_fiberDis I7 η hqc)
  have h := F77.formula77_of_translations hdis φ hφ hφ1 Ψ τ hτ hτqc
    (fun i => I.lift_map_eq_of_secAt I7 η Wst hsec hcompl (τ i) (hτ i) (hτΦ i)) hΨe hΨc hrange
    hτΨ
  filter_upwards [h] with p hp
  exact ⟨1, by rw [one_smul]; exact hp⟩

end StratumInputs

end Thm18

namespace F77

open Dynamics Moduli Thm18 Thm18.StratumInputs

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **The coordinate facts of (7.7) for a stage builder** (they replace the field `h77S`). For the
stage measure `ν`, the labelling `lab`, the stage set `S` and the stage subspaces `Wst η b` (in the
section coordinates of the complete component `b`), and the builder's enlarged coset index `qc`,
bump `φ` and coordinates `Ψ`:
* `hφ, hφ1` (D): "Extract `Θ` by a bump function of unit integral in `u`" (tex 2690);
* `hΨe, hΨc` (G): the coordinates `(h, t, z, u) ↦ a_h H_{tv+z+Mu} Z_0` (tex 2681–2683) of almost
  every center are a continuous measurable embedding ("Compact coordinate boxes have compact image,
  by the complete parametrization", tex 2691);
* `hrange` (G): the leaf of the enlarged disintegration is carried by the parametrized enlarged
  coset ("Slicing first at `h` and then at `(t, z)` gives precisely the previous cosets", tex
  2686);
* `τ, hτ, hτqc, hτΦ, hτΨ` (G): **the translations along `W` inside the enlarged cosets**, countably
  many for each label: measurable maps of the cover which keep the enlarged coset index (almost
  everywhere for the counting lift of the label), act on each complete component `b`, in the
  section coordinates `Φ_b` of Lemma 7.2, by a translation by a vector of `W = Wst η b` depending
  only on the coset of `W` (a `W⁺`-coset is a union of `W`-cosets, and its normalized height `h` is
  constant on a component), and act in the coordinates `Ψ p` of almost every center as the
  translations `u ↦ u + v_i` of the free coordinate, with `(v_i)` dense ("`M ℝ^{dim W} = W`", tex
  2683: `u ↦ Mu` parametrizes `W`). Degeneracy: with `τ = id` the last field forces
  `Ψ p (e, u + v_i) = Ψ p (e, u)` for a dense set of `v_i`, impossible for an embedding unless
  `w = 0`; `w ≥ 1` is forced (the image of `M` contains the second row). No field mentions the
  conclusion (7.7). -/
structure Coord77 (I : StratumInputs 𝔐 μ) (ν : Measure (unitAreaLocus A))
    (lab : unitAreaLocus A → Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A)))
    (Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {B : Type} [MeasurableSpace B] (qc : I.G.Mt → B)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : I.G.Mt → E × (Fin w → ℝ) → I.G.Mt) where
  hφ : Measurable φ
  hφ1 : ∫⁻ u, φ u = 1
  hΨe : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), MeasurableEmbedding (Ψ p)
  hΨc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), Continuous (Ψ p)
  hrange : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)),
    lcOf I qc (lab z) (qc p) (range (Ψ p))ᶜ = 0
  τ : Measure (unitAreaLocus A) → ℕ → I.G.Mt → I.G.Mt
  hτ : ∀ η i, Measurable (τ η i)
  hτqc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ i, ∀ᵐ x ∂(I.G.lift (lab z)), qc (τ (lab z) i x) = qc x
  hτΦ : ∀ᵐ z ∂ν, lab z ∈ S → ∀ i, ∀ b ∈ I.G.completeC,
    ∃ a : (Fin (I.G.V.dV - 1) → ℝ) → (Fin (I.G.V.dV - 1) → ℝ), Measurable a ∧
      (∀ s, a s ∈ Wst (lab z) b) ∧ (∀ s, ∀ v ∈ Wst (lab z) b, a (s + v) = a s) ∧
      ∀ s, τ (lab z) i (I.G.Φ b s) = I.G.Φ b (s + a s)
  hτΨ : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ p ∂(I.G.lift (lab z)), ∃ v : ℕ → Fin w → ℝ, DenseRange v ∧
    ∀ i e u, τ (lab z) i (Ψ p (e, u)) = Ψ p (e, u + v i)

/-- **The field `h77S` of the stage is derived** from the coordinate facts `Coord77`, the section
hypothesis of the stage for the labels of `S`, Lemma 7.2 almost surely, the stage fields `I7`,
`hqc`, `hfinS`. -/
theorem Coord77.h77S {I : StratumInputs 𝔐 μ} {ν : Measure (unitAreaLocus A)}
    {lab : unitAreaLocus A → Measure (unitAreaLocus A)} {S : Set (Measure (unitAreaLocus A))}
    {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
    {B : Type} [MeasurableSpace B] [MeasurableEq B] {qc : I.G.Mt → B}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {w : ℕ}
    {φ : (Fin w → ℝ) → ℝ≥0∞} {Ψ : I.G.Mt → E × (Fin w → ℝ) → I.G.Mt}
    (C : Coord77 I ν lab S Wst qc φ Ψ) (I7 : Sec7Inputs I.G) (hqc : Measurable qc)
    (hfinS : ∀ᵐ z ∂ν, lab z ∈ S → IsFiniteMeasure (lab z))
    (hsec : ∀ᵐ z ∂ν, lab z ∈ S → I.SecAt (Wst (lab z)) (lab z))
    (hc : ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), I.G.comp q ∈ I.G.completeC) :
    ∀ᵐ z ∂ν, lab z ∈ S → ∀ᵐ q ∂(I.G.lift (lab z)), ∃ c : ℝ≥0∞,
      lcOf I qc (lab z) (qc q) = c • ((Meas77.theta77 φ (Ψ q) (lcOf I qc (lab z) (qc q))).prod
        (volume : Measure (Fin w → ℝ))).map (Ψ q) := by
  filter_upwards [C.hΨe, C.hΨc, C.hrange, C.hτqc, C.hτΦ, C.hτΨ, hfinS, hsec, hc] with
    z h1 h2 h3 h4 h5 h6 h7 h8 h9 hz
  have := h7 hz
  exact I.h77_of_secAt I7 (lab z) (Wst (lab z)) (h8 hz) (h9 hz) hqc φ C.hφ C.hφ1 Ψ (h1 hz)
    (h2 hz) (h3 hz) (C.τ (lab z)) (C.hτ (lab z)) (h4 hz) (h5 hz) (h6 hz)

end F77

end RationalBilliards
