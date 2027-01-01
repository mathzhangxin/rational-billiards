/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.AtlasOfStage
import RationalBilliards.Sec07_Leaves.NoAtoms

/-!
# The section laws of a plaque atlas have no atoms

Along a horocycle the plaque code takes countably many values and the reading takes each value at
most once (`subsingleton_rd_uSL`), so for a horocycle invariant measure the conditional laws of the
cube coordinate have no atoms (`hna_of_atlasData`). Paper: tex 2471–2472.
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat6Charts

open Dynamics Moduli Thm18 StratumCharts GeomAtlas PlaqueLabel StratumDisc StageChartsV2

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (D : AtlasData G lab Wst p)

/-- `ae_nullSingletonClass_condKernel` for a measure equal to the law of the reading -/
lemma ae_nullSingletonClass_of_eq {M 𝒜 Xs : Type*} [MeasurableSpace M] [MeasurableSpace 𝒜]
    [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs]
    (ρ : Measure M) [IsFiniteMeasure ρ] (u : ℝ → M → M)
    (hu : Measurable fun q : ℝ × M => u q.1 q.2) (hinv : ∀ s, ρ.map (u s) = ρ)
    {ι : M → 𝒜 × Xs} (hι : Measurable ι)
    (horb : ∀ᵐ y ∂ρ, ∃ C : Set 𝒜, C.Countable ∧ (∀ᵐ s : ℝ, (ι (u s y)).1 ∈ C) ∧
      ∀ z, volume {s : ℝ | ι (u s y) = z} = 0)
    (O : Measure (𝒜 × Xs)) [IsFiniteMeasure O] (hO : O = ρ.map ι) :
    ∀ᵐ a ∂O.fst, NullSingletonClass (O.condKernel a) := by
  subst hO
  exact ae_nullSingletonClass_condKernel ρ u hu hinv hι horb

/-- the section coordinate moves linearly along a horocycle -/
lemma wq_uSL {q : G.Mt} (hq : G.comp q ∈ G.completeC) (s : ℝ) :
    D.wq (SL2.uSL s • q) = D.wq q + s • G.vy (G.comp q) := by
  have hq' : G.comp (SL2.uSL s • q) ∈ G.completeC := by rw [G.comp_u]; exact hq
  have h1 := (winv_spec G D.b₀ hq).2
  have h2 := (winv_spec G D.b₀ hq').2
  rw [G.comp_u] at h2
  refine G.injective_Φ _ hq ?_
  show G.Φ (G.comp q) (winv G D.b₀ (SL2.uSL s • q)).2 = _
  rw [h2, ← G.uSL_Φ hq]
  show _ = SL2.uSL s • G.Φ (G.comp q) (winv G D.b₀ q).2
  rw [h1]

/-- the plaque codes of a horocycle through `q`, indexed by the cube indices -/
noncomputable def codeN (q : G.Mt) (n : Fin p → ℤ) : Code G :=
  (cmpCode G D.hstd (G.comp q),
    (D.wq q - ∑ k, (D.frq q k ⬝ᵥ D.wq q) • D.frq q k) + D.L • ∑ k, (n k : ℝ) • D.frq q k,
    D.LC.code (lab (G.pr q)), 0, 0)

/-- **the plaque code along a horocycle is one of the `codeN`**, at the times at which the label is
that of `q` -/
lemma codeOf_uSL {q : G.Mt} (hq : G.comp q ∈ G.completeC)
    (hprob : lab (G.pr q) univ = 1)
    (hdim : Module.finrank ℝ (Wst (lab (G.pr q)) (G.comp q)) = p)
    (hy : G.vy (G.comp q) ∈ Wst (lab (G.pr q)) (G.comp q)) {s : ℝ}
    (hl : lab (SL2.uSL s • G.pr q) = lab (G.pr q)) :
    ∃ n, D.codeOf (SL2.uSL s • q) = codeN D q n := by
  classical
  have hpr : lab (G.pr (SL2.uSL s • q)) = lab (G.pr q) := by rw [G.pr_smul, hl]
  have hf : D.frq (SL2.uSL s • q) = D.frq q := by
    unfold AtlasData.frq; rw [hpr, G.comp_u]
  set f := D.frq q with hfdef
  have horth : ∀ k l, f k ⬝ᵥ f l = if k = l then 1 else 0 := D.F.orth _ _
  set e := G.vy (G.comp q) with he
  have hL := D.hL.ne'
  have hexp : e = ∑ k, (f k ⬝ᵥ e) • f k := by
    have h1 : e ∈ Submodule.span ℝ (range f) := by
      rw [hfdef]; unfold AtlasData.frq; rw [D.F.span _ _ hdim]; exact hy
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
    rw [← hc]
    exact Finset.sum_congr rfl fun k _ => by rw [dot_lincomb f horth]
  refine ⟨fun k => ⌊(f k ⬝ᵥ (D.wq q + s • e)) / D.L⌋, ?_⟩
  have hw : D.w0q (SL2.uSL s • q) = (D.wq q - ∑ k, (f k ⬝ᵥ D.wq q) • f k) +
      D.L • ∑ k, ((⌊(f k ⬝ᵥ (D.wq q + s • e)) / D.L⌋ : ℤ) : ℝ) • f k := by
    have h1 : D.w0q (SL2.uSL s • q) = (D.wq q + s • e) -
        D.L • ∑ k, Int.fract ((f k ⬝ᵥ (D.wq q + s • e)) / D.L) • f k := by
      unfold AtlasData.w0q AtlasData.zq AtlasData.zfull
      rw [hf, wq_uSL D hq]
    have h2 : D.L • ∑ k, Int.fract ((f k ⬝ᵥ (D.wq q + s • e)) / D.L) • f k =
        ∑ k, (f k ⬝ᵥ D.wq q) • f k + s • ∑ k, (f k ⬝ᵥ e) • f k -
          D.L • ∑ k, ((⌊(f k ⬝ᵥ (D.wq q + s • e)) / D.L⌋ : ℤ) : ℝ) • f k := by
      rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, smul_smul, smul_smul, ← add_smul, ← sub_smul]
      congr 1
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ hL, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [h1, h2, ← hexp]
    abel
  unfold AtlasData.codeOf codeN
  rw [hpr, G.comp_u, hw]
  simp only [hprob, ↓reduceIte]
  rfl

/-- a point of the cover is met once along a horocycle -/
lemma uSL_smul_injective (q : G.Mt) : Function.Injective fun s : ℝ => SL2.uSL s • q := by
  intro s t h
  have h1 := congrArg (fun r => (G.dev r).1) h
  simp only [G.dev_uSL, add_right_inj] at h1
  by_contra hst
  have hy : (G.dev q).2 = 0 := by
    have h2 : (s - t) • (G.dev q).2 = 0 := by rw [sub_smul, h1, sub_self]
    exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hst)
  have h3 := G.dev_area q
  rw [hy, map_zero] at h3
  exact zero_ne_one h3

/-- **the reading of a lift takes each value at most once along its horocycle** -/
lemma subsingleton_rd_uSL {q : G.Mt} (hq : G.comp q ∈ G.completeC) (z : Code G × (Fin p → ℝ)) :
    {s : ℝ | D.rd (SL2.uSL s • q) = z}.Subsingleton := by
  intro s hs t ht
  have hc : ∀ r : ℝ, G.comp (SL2.uSL r • q) ∈ G.completeC := fun r => by rw [G.comp_u]; exact hq
  have key : ∀ r : ℝ, D.rd (SL2.uSL r • q) = z →
      SL2.uSL r • q = G.Φ (D.cmpOf z.1) (z.1.2.1 + D.Lsec z.1 z.2) := by
    intro r hr
    rw [D.rd_of_complete (hc r)] at hr
    rw [← hr]
    exact (D.ev_codeOf (hc r)).symm
  exact uSL_smul_injective q ((key s hs).trans (key t ht).symm)

/-- **The section laws of a plaque atlas have no atoms** (the hypothesis `hna` of `ChartRestZ`),
for every finite horocycle-invariant measure `ρ` carried by the good points: `hlabU` (Definition
2.4): at the earlier point the label is a probability measure and constant along the horocycle;
`hW` (D): at the earlier point the stage subspace of the label has dimension `p` and contains the
direction of the second row ("we include `y`", tex 2471–2472).  No condition on `μ.support`. -/
theorem hna_of_atlasData (Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ))
    (ρ : Measure (unitAreaLocus A)) [IsFiniteMeasure ρ]
    (hρU : ∀ s : ℝ, ρ.map (fun x => SL2.uSL s • x) = ρ) (hρg : ∀ᵐ x ∂ρ, x ∈ G.good)
    (hρC : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = x → G.comp q ∈ G.completeC) (j : ℕ)
    (hlabU : ∀ᵐ x ∂ρ, lab (SL2.aSL (-(j : ℝ)) • x) univ = 1 ∧
      ∀ᵐ s : ℝ, lab (SL2.uSL s • SL2.aSL (-(j : ℝ)) • x) = lab (SL2.aSL (-(j : ℝ)) • x))
    (hW : ∀ᵐ x ∂ρ, ∀ q : G.Mt, G.pr q = SL2.aSL (-(j : ℝ)) • x →
      Module.finrank ℝ (Wst (lab (G.pr q)) (G.comp q)) = p ∧
        G.vy (G.comp q) ∈ Wst (lab (G.pr q)) (G.comp q)) :
    ∀ᵐ a ∂(outerLaw ρ (PlaqueAtlasT.earlyPt (D.toLabelAtlasL.toPlaqueAtlas Wf) j) univ).fst,
      NullSingletonClass
        ((outerLaw ρ (PlaqueAtlasT.earlyPt (D.toLabelAtlasL.toPlaqueAtlas Wf) j) univ).condKernel
          a) := by
  classical
  set P := D.toLabelAtlasL.toPlaqueAtlas Wf with hP
  have hο : outerLaw ρ (PlaqueAtlasT.earlyPt P j) univ = ρ.map (PlaqueAtlasT.earlyPt P j) := by
    simp only [outerLaw, Measure.restrict_univ]
  have haa : ∀ x : unitAreaLocus A, SL2.aSL (-(j : ℝ)) • SL2.aSL (j : ℝ) • x = x := fun x => by
    rw [smul_smul, SL2.aSL_mul]; simp [SL2.aSL_zero]
  have haa' : ∀ x : unitAreaLocus A, SL2.aSL (j : ℝ) • SL2.aSL (-(j : ℝ)) • x = x := fun x => by
    rw [smul_smul, SL2.aSL_mul]; simp [SL2.aSL_zero]
  have hflow : ∀ (s : ℝ) (x : unitAreaLocus A),
      SL2.aSL (j : ℝ) • SL2.uSL s • SL2.aSL (-(j : ℝ)) • x =
        SL2.uSL (Real.exp (2 * (j : ℝ)) * s) • x := fun s x => by
    rw [smul_smul, SL2.aSL_mul_uSL_comm, mul_smul, haa']
  refine ae_nullSingletonClass_of_eq ρ
    (fun s x => SL2.aSL (j : ℝ) • SL2.uSL s • SL2.aSL (-(j : ℝ)) • x) ?_ (fun s => ?_)
    (PlaqueAtlasT.measurable_earlyPt P j) ?_ _ hο
  · have h0 : Continuous fun q : ℝ × unitAreaLocus A =>
        SL2.uSL q.1 • SL2.aSL (-(j : ℝ)) • q.2 :=
      (SL2.continuous_uSL.comp continuous_fst).smul
        ((continuous_const_smul (SL2.aSL (-(j : ℝ)))).comp continuous_snd)
    have h1 : Continuous fun q : ℝ × unitAreaLocus A =>
        SL2.aSL (j : ℝ) • SL2.uSL q.1 • SL2.aSL (-(j : ℝ)) • q.2 :=
      (continuous_const_smul (SL2.aSL (j : ℝ))).comp h0
    exact h1.measurable
  · have e : (fun x : unitAreaLocus A => SL2.aSL (j : ℝ) • SL2.uSL s • SL2.aSL (-(j : ℝ)) • x) =
        fun x => SL2.uSL (Real.exp (2 * (j : ℝ)) * s) • x := funext fun x => hflow s x
    rw [e, hρU]
  filter_upwards [hρg, hρC, hlabU, hW] with x hx hxC hxl hxW
  set y := SL2.aSL (-(j : ℝ)) • x with hy
  have hyg : y ∈ G.good := (G.smul_mem_good_iff _ _).2 hx
  -- all lifts of the earlier point are complete
  have hyC : ∀ q : G.Mt, G.pr q = y → G.comp q ∈ G.completeC := by
    intro q hq
    have h1 : G.comp (SL2.aSL (j : ℝ) • q) ∈ G.completeC :=
      hxC _ (by rw [G.pr_smul, hq, hy, haa'])
    have h2 := G.complete_τa (-(j : ℝ)) _ h1
    rw [← G.comp_a, smul_smul, SL2.aSL_mul] at h2
    simpa [SL2.aSL_zero] using h2
  -- the lifts of the earlier point
  set qγ : G.Γ → G.Mt := fun γ => γ⁻¹ • G.sec y with hqγ
  have hprγ : ∀ γ, G.pr (qγ γ) = y := fun γ => by
    rw [hqγ]; show G.pr (γ⁻¹ • G.sec y) = y; rw [G.pr_deck, G.pr_sec _ hyg.2]
  have hsec : ∀ s : ℝ, ∃ γ : G.Γ, G.sec (SL2.uSL s • y) = SL2.uSL s • qγ γ := fun s => by
    obtain ⟨γ, hγ⟩ := G.exists_deck (SL2.uSL s) hyg
    refine ⟨γ, ?_⟩
    rw [hqγ]
    show _ = SL2.uSL s • γ⁻¹ • G.sec y
    rw [← G.deck_comm, ← hγ, inv_smul_smul]
  have hread : ∀ s : ℝ, ∃ γ : G.Γ, PlaqueAtlasT.earlyPt P j
      (SL2.aSL (j : ℝ) • SL2.uSL s • y) =
        ((j, (D.rd (SL2.uSL s • qγ γ)).1), (D.rd (SL2.uSL s • qγ γ)).2) := fun s => by
    obtain ⟨γ, hγ⟩ := hsec s
    refine ⟨γ, ?_⟩
    have hback : SL2.aSL (-(j : ℝ)) • SL2.aSL (j : ℝ) • SL2.uSL s • y = SL2.uSL s • y := haa _
    have hg : SL2.aSL (j : ℝ) • SL2.uSL s • y ∈ goodAt G j := by
      refine ⟨(G.smul_mem_support_iff _ _).2 ((G.smul_mem_support_iff _ _).2 hyg.2), ?_⟩
      rw [hback, hγ, G.comp_u]
      exact hyC _ (hprγ γ)
    have he : D.toLabelAtlasL.earlyPt j (SL2.aSL (j : ℝ) • SL2.uSL s • y) =
        D.rd (SL2.uSL s • qγ γ) := by
      simp only [LabelAtlasL.earlyPt, hg, ↓reduceIte]
      rw [hback, hγ]
      rfl
    show ((j, (D.toLabelAtlasL.earlyPt j (SL2.aSL (j : ℝ) • SL2.uSL s • y)).1),
      (D.toLabelAtlasL.earlyPt j (SL2.aSL (j : ℝ) • SL2.uSL s • y)).2) = _
    rw [he]
    rfl
  refine ⟨⋃ γ : G.Γ, range fun n : Fin p → ℤ => (j, codeN D (qγ γ) n),
    countable_iUnion fun γ => countable_range _, ?_, fun z => ?_⟩
  · filter_upwards [hxl.2] with s hs
    obtain ⟨γ, hγ⟩ := hread s
    have hcq := hyC _ (hprγ γ)
    have hcq' : G.comp (SL2.uSL s • qγ γ) ∈ G.completeC := by rw [G.comp_u]; exact hcq
    obtain ⟨hd, hv⟩ := hxW _ (hprγ γ)
    obtain ⟨n, hn⟩ := codeOf_uSL D hcq (by rw [hprγ]; exact hxl.1) hd hv
      (s := s) (by rw [hprγ]; exact hs)
    refine mem_iUnion.2 ⟨γ, n, ?_⟩
    show _ = (PlaqueAtlasT.earlyPt P j (SL2.aSL (j : ℝ) • SL2.uSL s • y)).1
    rw [hγ, D.rd_of_complete hcq', hn]
    rfl
  · refine Set.Countable.measure_zero ?_ _
    refine (countable_iUnion fun γ : G.Γ =>
      (subsingleton_rd_uSL D (hyC _ (hprγ γ)) (z.1.2, z.2)).countable).mono fun s hs => ?_
    obtain ⟨γ, hγ⟩ := hread s
    refine mem_iUnion.2 ⟨γ, ?_⟩
    have h1 : PlaqueAtlasT.earlyPt P j (SL2.aSL (j : ℝ) • SL2.uSL s • y) = z := hs
    rw [hγ] at h1
    show D.rd (SL2.uSL s • qγ γ) = (z.1.2, z.2)
    rw [← h1]
    rfl

end Sat6Charts
end RationalBilliards
