/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.GeometricData

/-!
# The boxes and marked lifts of the marked cover

The boxes of tex 2638–2657 and 2943–2955: an inner box is the image `pr '' W'` of a small open set
of the marked cover on which `pr` is injective, its outer box the image of a larger one, and the
marked lift is the inverse of `pr` there. The first-row margin is proved by continuation along
segments. This gives the structure `Thm18.GeomData` that the stages use.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat6

open Dynamics Moduli Thm18

section Patch

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- **A pair of nested patches with a first-row margin around every point of the marked cover**
("Use a small ball of inner centers … Use a still larger region for the outer sections", tex
2946–2952; "The entire closed cube has a fixed margin inside the chart", tex 2943–2944): open sets
`W' ⊆ W` with `closure W` compact, `pr` injective on `W`, and `δ > 0` such that a flat displacement
of developed size `≤ δ` from a point of `W'` ends in `W`. -/
theorem exists_patch (G : Cover (g := g) (κ := κ) μ) (I7 : Sec7Inputs G) (p : G.Mt) :
    ∃ (W' W : Set G.Mt) (δ : ℝ), IsOpen W' ∧ IsOpen W ∧ p ∈ W' ∧ W' ⊆ W ∧
      IsCompact (closure W) ∧ InjOn G.pr W ∧ 0 < δ ∧
      ∀ b ∈ G.completeC, ∀ w, G.Φ b w ∈ W' → ∀ v : Fin (G.V.dV - 1) → ℝ,
        ‖(G.dev (G.Φ b (w + v))).1 - (G.dev (G.Φ b w)).1‖ ≤ δ → G.Φ b (w + v) ∈ W := by
  set E := {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1} with hE
  set f : G.Mt → E := fun p => ⟨G.dev p, G.dev_area p⟩ with hf
  have hfc : Continuous f := G.dev_cont.subtype_mk _
  have hEc : IsClosed {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) | G.V.Ωf q.1 q.2 = 1} := by
    refine isClosed_eq ?_ continuous_const
    have h : Continuous fun q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) =>
        G.V.absP q.1 ⬝ᵥ (G.V.J.mulVec (G.V.absP q.2)) := by
      have h1 := (LinearMap.continuous_of_finiteDimensional G.V.absP)
      exact (h1.comp continuous_fst).dotProduct
        (continuous_const.matrix_mulVec (h1.comp continuous_snd))
    exact h
  have hEp : ProperSpace E := ProperSpace.of_isClosed hEc
  obtain ⟨e, hpe, hfe⟩ := G.dev_local p
  obtain ⟨P, hPo, hpP, hPinj⟩ := I7.pr_injPatch p
  set O := e.source ∩ P with hO
  have hOo : IsOpen O := e.open_source.inter hPo
  have heO : IsOpen (e '' O) := e.isOpen_image_of_subset_source hOo inter_subset_left
  have hfe' : ∀ q, f q = e q := fun q => congrFun hfe q
  have hmem : f p ∈ e '' O := ⟨p, ⟨hpe, hpP⟩, (hfe' p).symm⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (heO.mem_nhds hmem)
  -- the patches
  set W : Set G.Mt := O ∩ f ⁻¹' Metric.ball (f p) ρ with hW
  set W' : Set G.Mt := O ∩ f ⁻¹' Metric.ball (f p) (ρ / 2) with hW'
  have hbb : ∀ q, f q ∈ Metric.ball (f p) (ρ / 2) → f q ∈ Metric.ball (f p) ρ := fun q h =>
    Metric.mem_ball.2 ((Metric.mem_ball.1 h).trans (by linarith))
  have hWo : IsOpen W := hOo.inter (Metric.isOpen_ball.preimage hfc)
  have hW'o : IsOpen W' := hOo.inter (Metric.isOpen_ball.preimage hfc)
  -- the closure of `W` is a compact subset of `O`
  set Q : Set G.Mt := e.symm '' Metric.closedBall (f p) ρ with hQ
  have hballt : Metric.closedBall (f p) ρ ⊆ e.target := by
    refine hball.trans ?_
    rintro _ ⟨q, hq, rfl⟩
    exact e.map_source hq.1
  have hQc : IsCompact Q :=
    (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hballt)
  have hQO : Q ⊆ O := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, rfl⟩ := hball hz
    rw [e.left_inv hq.1]
    exact hq
  have hWQ : W ⊆ Q := by
    rintro q ⟨hqO, hqb⟩
    refine ⟨f q, Metric.ball_subset_closedBall hqb, ?_⟩
    rw [hfe', e.left_inv hqO.1]
  have hclQ : closure W ⊆ Q := closure_minimal hWQ hQc.isClosed
  refine ⟨W', W, ρ / 4, hW'o, hWo, ⟨⟨hpe, hpP⟩, ?_⟩, ?_,
    hQc.of_isClosed_subset isClosed_closure hclQ,
    hPinj.mono fun q hq => hq.1.2, by positivity, ?_⟩
  · exact Metric.mem_ball_self (x := f p) (half_pos hρ)
  · exact fun q hq => ⟨hq.1, hbb q hq.2⟩
  · -- continuation along the straight path
    intro b hb w hwW v hv
    obtain ⟨x, y, ι, hι, -, -, hdev⟩ := G.dev_Φ b hb
    set c : ℝ → G.Mt := fun t => G.Φ b (w + t • v) with hc
    have hcc : Continuous c := (I7.continuous_Φ b hb).comp
      (continuous_const.add (continuous_id.smul continuous_const))
    have hv' : ‖ι v‖ ≤ ρ / 4 := by
      have h1 : (G.dev (G.Φ b (w + v))).1 - (G.dev (G.Φ b w)).1 = ι v := by
        rw [hdev, hdev, map_add]; simp
      rwa [h1] at hv
    have hdist : ∀ t ∈ Icc (0 : ℝ) 1, f (c t) ∈ Metric.ball (f p) ρ := by
      intro t ht
      have h1 : dist (f (c t)) (f (G.Φ b w)) ≤ ρ / 4 := by
        rw [Subtype.dist_eq]
        change dist (G.dev (G.Φ b (w + t • v))) (G.dev (G.Φ b w)) ≤ ρ / 4
        rw [hdev, hdev, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, map_add,
          map_smul]
        have h2 : x + (ι w + t • ι v) - (x + ι w) = t • ι v := by abel
        rw [h2, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [norm_nonneg (ι v), ht.2]
      have h3 : dist (f (G.Φ b w)) (f p) < ρ / 2 := hwW.2
      rw [Metric.mem_ball]
      linarith [dist_triangle (f (c t)) (f (G.Φ b w)) (f p)]
    have hsub : Icc (0 : ℝ) 1 ⊆ c ⁻¹' W := by
      refine isPreconnected_Icc.subset_of_closure_inter_subset (hWo.preimage hcc)
        ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩ ?_
      · change G.Φ b (w + (0 : ℝ) • v) ∈ W
        rw [zero_smul, add_zero]
        exact ⟨hwW.1, hbb _ hwW.2⟩
      · rintro t ⟨htc, ht⟩
        have h1 : c t ∈ closure W := hcc.closure_preimage_subset W htc
        exact ⟨hQO (hclQ h1), hdist t ht⟩
    have h1 := hsub (right_mem_Icc.2 zero_le_one)
    change G.Φ b (w + (1 : ℝ) • v) ∈ W at h1
    rwa [one_smul] at h1

end Patch

section Geom

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}

/-- **`GeomData` exists** for the marked cover of any orbit closure (proper or not, with or without
multiple branches), from the inputs `Sec7Inputs`, `FlatInputs` of Theorem 1.10 and three properties
of the data chosen in `Cover`: `hjoint` (joint measurability of the flat charts, tex 2216,
2680–2683), `hstd` (the component index is standard Borel, tex 2361–2362), `hsec` (the Borel
section is bounded on compact sets, tex 2954–2955). -/
theorem geomStratum_of_cover (I : StratumInputs 𝔐 μ) (I7 : Sec7Inputs I.G) (FI : FlatInputs I.G)
    (hjoint : Measurable fun q : I.G.Cmp × (Fin (I.G.V.dV - 1) → ℝ) => I.G.Φ q.1 q.2)
    (hstd : StandardBorelSpace I.G.Cmp)
    (hsec : ∀ C : Set (unitAreaLocus A), IsCompact C → ∃ L : Set I.G.Mt, IsCompact L ∧
      ∀ x ∈ C, x ∈ μ.support → I.G.sec x ∈ L) : GeomStratum I := by
  classical
  have := I7.standardBorel
  have := hS.connected_unitArea
  obtain ⟨x₀⟩ : Nonempty (unitAreaLocus A) := inferInstance
  choose W' W δ hW'o hWo hpW' hW'W hWc hinj hδ hmar using exists_patch I.G I7
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds
    (fun p => (hW'o p).mem_nhds (hpW' p))
  have hTne : T.Nonempty := by
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ (I.G.sec x₀)))
    exact ⟨p, hp⟩
  obtain ⟨c, rfl⟩ := hTc.exists_eq_range hTne
  have hcov : ∀ p, ∃ i, p ∈ W' (c i) := fun p => by
    obtain ⟨q, ⟨i, rfl⟩, hq⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p))
    exact ⟨i, hq⟩
  have himg : ∀ i (E : Set I.G.Mt), MeasurableSet E → E ⊆ W (c i) →
      MeasurableSet (I.G.pr '' E) := fun i E hE hEW =>
    hE.image_of_measurable_injOn I.G.pr_cont.measurable ((hinj _).mono hEW)
  -- the marked lift of the outer box
  let s : ℕ → unitAreaLocus A → I.G.Mt := fun i x =>
    if h : ∃ q ∈ W (c i), I.G.pr q = x then h.choose else I.G.sec x
  have hs : ∀ i, ∀ q ∈ W (c i), s i (I.G.pr q) = q := fun i q hq => by
    have h : ∃ q' ∈ W (c i), I.G.pr q' = I.G.pr q := ⟨q, hq, rfl⟩
    simp only [s, h, ↓reduceDIte]
    exact hinj _ h.choose_spec.1 hq h.choose_spec.2
  refine ⟨{
    jointΦ := hjoint
    stdCmp := hstd
    sec_bdd := hsec
    inner := fun i => I.G.pr '' W' (c i)
    outer := fun i => I.G.pr '' W (c i)
    hinF := ⟨fun i => himg i _ (hW'o _).measurableSet (hW'W _), fun K hK => ?_⟩
    hinC := fun i => ?_
    hout := fun i => himg i _ (hWo _).measurableSet Subset.rfl
    hio := fun i => image_mono (hW'W _)
    hcov := fun x hx => ?_
    s := s
    hsm := fun i E hE => ?_
    hspr := ?_
    hsimg := fun i E hE hEO => ?_
    hsbd := fun i K _ => ⟨closure (W (c i)), hWc _, ?_⟩
    δ := fun i => δ (c i)
    hδ := fun i => hδ _
    hmargin := ?_ }⟩
  · -- finitely many inner boxes meet a compact set
    obtain ⟨L, hL, hLK⟩ := FI.proper K hK
    obtain ⟨t, ht⟩ := hL.elim_finite_subcover (fun i => W' (c i)) (fun i => hW'o _)
      (fun p _ => mem_iUnion.2 (hcov p))
    refine ⟨t, fun x hx => ?_⟩
    obtain ⟨p, rfl⟩ := I.G.pr_surj x hx.2
    obtain ⟨γ, hγ⟩ := hLK p hx.1
    obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (ht hγ)
    exact mem_iUnion₂.2 ⟨i, hi, _, hpi, I.G.pr_deck γ p⟩
  · refine ((hWc (c i)).image I.G.pr_cont).of_isClosed_subset isClosed_closure
      (closure_minimal (image_mono ((hW'W _).trans subset_closure))
        ((hWc (c i)).image I.G.pr_cont).isClosed)
  · obtain ⟨p, rfl⟩ := I.G.pr_surj x hx
    obtain ⟨i, hi⟩ := hcov p
    exact mem_iUnion.2 ⟨i, p, hi, rfl⟩
  · -- the marked lift is measurable
    have hpre : s i ⁻¹' E = I.G.pr '' (E ∩ W (c i)) ∪
        ((I.G.pr '' W (c i))ᶜ ∩ I.G.sec ⁻¹' E) := by
      ext x
      by_cases hx : ∃ q ∈ W (c i), I.G.pr q = x
      · obtain ⟨q, hq, rfl⟩ := hx
        rw [mem_preimage, hs i q hq]
        constructor
        · exact fun h => Or.inl ⟨q, ⟨h, hq⟩, rfl⟩
        · rintro (⟨q', ⟨hq'E, hq'⟩, h⟩ | ⟨h, -⟩)
          · exact hinj _ hq' hq h ▸ hq'E
          · exact absurd ⟨q, hq, rfl⟩ h
      · have h1 : s i x = I.G.sec x := by simp only [s, hx, ↓reduceDIte]
        rw [mem_preimage, h1]
        constructor
        · exact fun h => Or.inr ⟨hx, h⟩
        · rintro (⟨q', ⟨-, hq'⟩, h⟩ | ⟨-, h⟩)
          · exact absurd ⟨q', hq', h⟩ hx
          · exact h
    rw [hpre]
    exact (himg i _ (hE.inter (hWo _).measurableSet) inter_subset_right).union
      ((himg i _ (hWo _).measurableSet Subset.rfl).compl.inter (I.G.sec_meas hE))
  · rintro i _ ⟨q, hq, rfl⟩
    rw [hs i q hq]
  · have h1 : s i '' E = W (c i) ∩ I.G.pr ⁻¹' E := by
      ext q
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨q, hq, rfl⟩ := hEO hx
        rw [hs i q hq]
        exact ⟨hq, hx⟩
      · rintro ⟨hq, hqE⟩
        exact ⟨_, hqE, hs i q hq⟩
    rw [h1]
    exact (hWo _).measurableSet.inter (I.G.pr_cont.measurable hE)
  · rintro x ⟨-, q, hq, rfl⟩
    rw [hs i q hq]
    exact subset_closure hq
  · rintro i _ ⟨q, hq, rfl⟩ b hb w hw v hv
    have hq' := hs i q (hW'W _ hq)
    rw [hq'] at hw hv
    have h := hmar (c i) b hb w (hw ▸ hq) v (by rw [hw]; exact hv)
    exact ⟨_, ⟨_, h, rfl⟩, hs i _ h⟩

end Geom

end Sat6
end RationalBilliards
