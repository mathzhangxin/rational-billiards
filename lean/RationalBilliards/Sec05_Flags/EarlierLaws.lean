/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec05_Flags.FlagFlow
import RationalBilliards.Sec07_Leaves.StageDims

/-!
# The earlier laws: one canonical flag, the reading predicate, the dimension condition

The laws of the points `a_{-j} ω`: one canonical flag of Proposition 5.3 for `ν` and all earlier
laws ("The flags at negative times are the flat transports of these flags", tex 1730–1731;
`exists_flag_rdGood_earlier`), from the uniqueness of invariant sections (`ae_eq_acPart`), and the
dimensions of the stage planes on almost every complete component (`ae_finrank_gWpos`,
`ae_finrank_gWneg`).
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Thm18
namespace EarlierLaws

open Dynamics Moduli

section Overlap

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableEq β]

/-- **Two invariant sections agree on the absolutely continuous part** (the uniqueness step of
Proposition 5.3 (i) on overlaps, "Consequently any two lifts coupled over the same point agree
almost surely", tex 1727–1728).  Let `ρa`, `ρb` be `T`-invariant finite measures, `Fa` a section
whose graph measure is the unique `Tβ`-invariant lift of `ρa`, `Fb` a section that is almost
surely equivariant for `ρb`.  Then `Fa = Fb` almost everywhere for the absolutely continuous
part `ρb.withDensity (dρa/dρb)` of `ρa`.  Proof: the singular part `s` and the absolutely
continuous part `c` of `ρa` are `T`-invariant (`MeasurableEmbedding.singularPart_map`);
`Fb_* c + Fa_* s` is a `Tβ`-invariant probability lift of `ρa`; uniqueness and cancellation give
`Fb_* c = Fa_* c`; graphs of sections with equal image measures agree a.e. -/
theorem ae_eq_acPart (T : ℝ → α ≃ᵐ α) (Tβ : ℝ → β → β) (hTβ : ∀ t, Measurable (Tβ t))
    {r : β → α} (hr : Measurable r) (ρa ρb : Measure α) [IsProbabilityMeasure ρa]
    [IsFiniteMeasure ρb] (hρa : ∀ t, ρa.map (T t) = ρa) (hρb : ∀ t, ρb.map (T t) = ρb)
    {Fa Fb : α → β} (hFa : Measurable Fa) (hFb : Measurable Fb) (hra : ∀ x, r (Fa x) = x)
    (hrb : ∀ x, r (Fb x) = x) (heqa : ∀ t, ∀ᵐ x ∂ρa, Fa (T t x) = Tβ t (Fa x))
    (heqb : ∀ t, ∀ᵐ x ∂ρb, Fb (T t x) = Tβ t (Fb x))
    (huniq : ∀ lam : Measure β, IsProbabilityMeasure lam → (∀ t, lam.map (Tβ t) = lam) →
      lam.map r = ρa → lam = ρa.map Fa) :
    ∀ᵐ x ∂(ρb.withDensity (ρa.rnDeriv ρb)), Fa x = Fb x := by
  set s := ρa.singularPart ρb with hs
  set c := ρb.withDensity (ρa.rnDeriv ρb) with hc
  have hadd : ρa = s + c := Measure.haveLebesgueDecomposition_add ρa ρb
  have hsac : s ≪ ρa := Measure.absolutelyContinuous_of_le (Measure.singularPart_le ρa ρb)
  have hcac : c ≪ ρb := withDensity_absolutelyContinuous _ _
  have hsT : ∀ t, s.map (T t) = s := by
    intro t
    have h := (T t).measurableEmbedding.singularPart_map ρa ρb
    rw [hρa, hρb] at h
    exact h.symm
  have hcT : ∀ t, c.map (T t) = c := by
    intro t
    have h1 : s + c.map (T t) = s + c := by
      have h := hρa t
      rw [hadd, Measure.map_add _ _ (T t).measurable, hsT t] at h
      exact h
    ext E hE
    have h2 := congrArg (fun m : Measure α => m E) h1
    simp only [add_apply] at h2
    exact (ENNReal.add_right_inj (measure_ne_top s E)).1 h2
  -- the mixed lift
  set lam := c.map Fb + s.map Fa with hlam
  have hlamU : ∀ t, lam.map (Tβ t) = lam := by
    intro t
    rw [hlam, Measure.map_add _ _ (hTβ t), Measure.map_map (hTβ t) hFb,
      Measure.map_map (hTβ t) hFa]
    have e1 : c.map (Tβ t ∘ Fb) = c.map (Fb ∘ T t) :=
      Measure.map_congr (Filter.Eventually.mono (hcac.ae_le (heqb t)) fun x hx => hx.symm)
    have e2 : s.map (Tβ t ∘ Fa) = s.map (Fa ∘ T t) :=
      Measure.map_congr (Filter.Eventually.mono (hsac.ae_le (heqa t)) fun x hx => hx.symm)
    rw [e1, e2, ← Measure.map_map hFb (T t).measurable, ← Measure.map_map hFa (T t).measurable,
      hcT t, hsT t]
  have hlamπ : lam.map r = ρa := by
    rw [hlam, Measure.map_add _ _ hr, Measure.map_map hr hFb, Measure.map_map hr hFa]
    have e1 : r ∘ Fb = id := funext hrb
    have e2 : r ∘ Fa = id := funext hra
    rw [e1, e2, Measure.map_id, Measure.map_id, add_comm, ← hadd]
  have hlam1 : IsProbabilityMeasure lam := by
    refine ⟨?_⟩
    have h := congrArg (fun m : Measure α => m univ) hlamπ
    simp only [Measure.map_apply hr MeasurableSet.univ, preimage_univ] at h
    rw [h]; exact measure_univ
  have hu := huniq lam hlam1 hlamU hlamπ
  rw [hadd, Measure.map_add _ _ hFa, hlam, add_comm (s.map Fa)] at hu
  have hcm : c.map Fb = c.map Fa := by
    ext E hE
    have h2 := congrArg (fun m : Measure β => m E) hu
    simp only [add_apply] at h2
    exact (ENNReal.add_left_inj (measure_ne_top (s.map Fa) E)).1 h2
  exact (FlagFlow.ae_eq_of_map_eq_of_leftInv hFb hFa hr hrb hra hcm).mono fun x hx => hx.symm

/-- **A measurable selection of indices adapted to countably many finite measures**: a
measurable `N : α → ℕ` such that `{N = n}` is null for the singular part of every `ρ_j` with
respect to `ρ_n` (take `T_n = ⋂_j S_{jn}` with `S_{jn}` separating the singular part of `ρ_j`
from `ρ_n`, and `N x` the first `n` with `x ∈ T_n`). -/
theorem exists_select (ρs : ℕ → Measure α) [∀ j, IsFiniteMeasure (ρs j)] :
    ∃ N : α → ℕ, Measurable N ∧
      ∀ j n, (ρs j).singularPart (ρs n) {x | N x = n} = 0 := by
  classical
  have hS : ∀ j n, ∃ S, MeasurableSet S ∧ (ρs j).singularPart (ρs n) S = 0 ∧ ρs n Sᶜ = 0 :=
    fun j n => Measure.mutuallySingular_singularPart (ρs j) (ρs n)
  choose S hSm hS0 hS1 using hS
  set T : ℕ → Set α := fun n => ⋂ j, S j n with hT
  have hTm : ∀ n, MeasurableSet (T n) := fun n => MeasurableSet.iInter fun j => hSm j n
  have hTc : ∀ n, ρs n (T n)ᶜ = 0 := by
    intro n
    rw [hT]
    simp only [compl_iInter]
    exact measure_iUnion_null fun j => hS1 j n
  set p : α → ℕ → Prop := fun x n => x ∈ T n ∨ ∀ m, x ∉ T m with hp
  have hex : ∀ x, ∃ n, p x n := by
    intro x
    by_cases h : ∃ m, x ∈ T m
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, Or.inl hm⟩
    · exact ⟨0, Or.inr fun m hm => h ⟨m, hm⟩⟩
  have hpm : ∀ n, MeasurableSet {x | p x n} := fun n => by
    have e : {x | p x n} = T n ∪ ⋂ m, (T m)ᶜ := by
      ext x
      simp only [hp, mem_ofPred_eq, mem_union, mem_iInter, mem_compl_iff]
    rw [e]
    exact (hTm n).union (MeasurableSet.iInter fun m => (hTm m).compl)
  refine ⟨fun x => Nat.find (hex x), measurable_find hex hpm, fun j n => ?_⟩
  have hsub : {x | Nat.find (hex x) = n} ⊆ S j n ∪ (T j)ᶜ := by
    intro x hx
    have h := Nat.find_spec (hex x)
    simp only [mem_ofPred_eq] at hx
    rw [hx] at h
    rcases h with h | h
    · exact Or.inl (mem_iInter.1 h j)
    · exact Or.inr (h j)
  refine measure_mono_null hsub (measure_union_null (hS0 j n) ?_)
  exact Measure.absolutelyContinuous_of_le (Measure.singularPart_le _ _) (hTc j)

end Overlap

section Canon

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} (FI : FlatInputs I.G)

/-- `u_t` acting on the base of the flat bundle, as a measurable equivalence -/
noncomputable def uEquiv (t : ℝ) : Cover.FlatBundle FI 0 ≃ᵐ Cover.FlatBundle FI 0 where
  toFun ω := SL2.uSL t • ω
  invFun ω := SL2.uSL (-t) • ω
  left_inv ω := by
    simp only [← mul_smul, SL2.uSL_mul, neg_add_cancel, SL2.uSL_zero, one_smul]
  right_inv ω := by
    simp only [← mul_smul, SL2.uSL_mul, add_neg_cancel, SL2.uSL_zero, one_smul]
  measurable_toFun := (continuous_const_smul (SL2.uSL t)).measurable
  measurable_invFun := (continuous_const_smul (SL2.uSL (-t))).measurable

private lemma measurable_smul_bSub (k : ℕ) (h : SL(2, ℝ)) :
    Measurable fun z : Cover.FlatBundle.bSub FI k => h • z :=
  (((continuous_const_smul h).comp continuous_subtypeVal).subtype_mk _).measurable

private lemma measurable_prB (k : ℕ) :
    Measurable fun z : Cover.FlatBundle.bSub FI k => Cover.FlatBundle.piB FI k z.1 :=
  ((Cover.FlatBundle.continuous_piB FI k).comp continuous_subtypeVal).measurable

variable {FI}

/-- the base law of a measure with a canonical flag is `U`-invariant (project the invariant graph
measure of `F_0`) -/
theorem map_τB_uSL {ν : Measure (unitAreaLocus A)}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
    (hFl : I.IsCanonFlag FI ν Fl) (t : ℝ) :
    (ν.map (Cover.FlatBundle.τB FI)).map (uEquiv FI t) = ν.map (Cover.FlatBundle.τB FI) := by
  obtain ⟨hm, hπ, hFU, -⟩ := hFl
  have h0 : 0 ≤ I.G.V.N - 2 := Nat.zero_le _
  have h := congrArg (Measure.map fun z : Cover.FlatBundle.bSub FI 0 =>
    Cover.FlatBundle.piB FI 0 z.1) (hFU 0 h0 t)
  rw [Measure.map_map (measurable_prB FI 0) (measurable_smul_bSub FI 0 _),
    Measure.map_map ((measurable_prB FI 0).comp (measurable_smul_bSub FI 0 _)) (hm 0 h0),
    Measure.map_map (measurable_prB FI 0) (hm 0 h0)] at h
  have e1 : ((fun z : Cover.FlatBundle.bSub FI 0 => Cover.FlatBundle.piB FI 0 z.1) ∘ Fl 0 h0) =
      id := funext fun ω => hπ 0 h0 ω
  have e2 : (((fun z : Cover.FlatBundle.bSub FI 0 => Cover.FlatBundle.piB FI 0 z.1) ∘
      fun z => SL2.uSL t • z) ∘ Fl 0 h0) = uEquiv FI t := funext fun ω => by
    show Cover.FlatBundle.piB FI 0 (SL2.uSL t • (Fl 0 h0 ω).1) = SL2.uSL t • ω
    rw [Cover.FlatBundle.piB_smul, hπ 0 h0 ω]
  rw [e1, e2, Measure.map_id] at h
  exact h

/-- **A canonical flag may be changed on a null set of the base law** (all clauses of
`IsCanonFlag` except measurability and the section property only see `Fl` almost surely) -/
theorem isCanonFlag_congr {ν : Measure (unitAreaLocus A)}
    {Fl Fl' : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
    (hFl' : I.IsCanonFlag FI ν Fl') (hm : ∀ k hk, Measurable (Fl k hk))
    (hπ : ∀ k hk ω, Cover.FlatBundle.piB FI k (Fl k hk ω).1 = ω)
    (he : ∀ k hk, ∀ᵐ ω ∂(ν.map (Cover.FlatBundle.τB FI)), Fl k hk ω = Fl' k hk ω) :
    I.IsCanonFlag FI ν Fl := by
  have hU := map_τB_uSL hFl'
  obtain ⟨-, -, hFU', heq', hun', hae'⟩ := hFl'
  have hmap : ∀ k hk, (ν.map (Cover.FlatBundle.τB FI)).map (Fl k hk) =
      (ν.map (Cover.FlatBundle.τB FI)).map (Fl' k hk) := fun k hk => Measure.map_congr (he k hk)
  refine ⟨hm, hπ, fun k hk t => by rw [hmap]; exact hFU' k hk t, fun k hk t => ?_,
    fun k hk ν' h1 h2 h3 => by rw [hmap]; exact hun' k hk ν' h1 h2 h3, ?_⟩
  · have h1 : ∀ᵐ ω ∂(ν.map (Cover.FlatBundle.τB FI)),
        Fl k hk (uEquiv FI t ω) = Fl' k hk (uEquiv FI t ω) := by
      have h := he k hk
      rw [← hU t] at h
      exact (uEquiv FI t).measurableEmbedding.ae_map_iff.1 h
    filter_upwards [h1, he k hk, heq' k hk t] with ω a b c
    have a' : Fl k hk (SL2.uSL t • ω) = Fl' k hk (SL2.uSL t • ω) := a
    rw [a', c, b]
  · have hx : ∀ k, ∀ᵐ x ∂ν, ∀ hk : k ≤ I.G.V.N - 2,
        Fl k hk (Cover.FlatBundle.τB FI x) = Fl' k hk (Cover.FlatBundle.τB FI x) := by
      intro k
      by_cases hk : k ≤ I.G.V.N - 2
      · filter_upwards [ae_of_ae_map (Cover.FlatBundle.measurable_τB FI).aemeasurable (he k hk)]
          with x hx hk' using hx
      · exact ae_of_all _ fun x hk' => absurd hk' hk
    filter_upwards [hae', ae_all_iff.2 hx] with x h1 h2
    have hrf : ∀ k (hk : k ≤ I.G.V.N - 2), Cover.FlatBundle.relFrame FI k (Fl k hk) x =
        Cover.FlatBundle.relFrame FI k (Fl' k hk) x := fun k hk => by
      simp only [Cover.FlatBundle.relFrame, h2 k hk]
    simp only [hrf]
    exact h1

/-- **One measurable flag that is canonical for countably many laws at once**: if each `ν_j`
has a canonical flag `Fls j`, the flag `x ↦ Fls (N x) x` (`exists_select` applied to the base
laws) is canonical for every `ν_j` and agrees with `Fls j` almost surely for `ν_j`.  On
`{N = n}` the law of `ν_j` is carried by its part absolutely continuous to `ν_n`, where
`Fls j = Fls n` (`ae_eq_acPart`); then `isCanonFlag_congr`. -/
theorem exists_isCanonFlag_forall (νs : ℕ → Measure (unitAreaLocus A))
    [∀ j, IsProbabilityMeasure (νs j)]
    (Fls : ℕ → ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (hFls : ∀ j, I.IsCanonFlag FI (νs j) (Fls j)) :
    ∃ Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k,
      (∀ j, I.IsCanonFlag FI (νs j) Fl) ∧
      ∀ j k hk, ∀ᵐ ω ∂((νs j).map (Cover.FlatBundle.τB FI)), Fl k hk ω = Fls j k hk ω := by
  set ρs : ℕ → Measure (Cover.FlatBundle FI 0) := fun j => (νs j).map (Cover.FlatBundle.τB FI)
    with hρs
  obtain ⟨N, hN, hN0⟩ := exists_select ρs
  set Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k :=
    fun k hk ω => Fls (N ω) k hk ω with hFl
  have hm : ∀ k hk, Measurable (Fl k hk) := by
    intro k hk
    have h : Measurable fun q : Cover.FlatBundle FI 0 × ℕ => Fls q.2 k hk q.1 :=
      measurable_from_prod_countable_left fun n => (hFls n).1 k hk
    exact h.comp (measurable_id.prodMk hN)
  have hπ : ∀ k hk ω, Cover.FlatBundle.piB FI k (Fl k hk ω).1 = ω :=
    fun k hk ω => (hFls (N ω)).2.1 k hk ω
  have hae : ∀ j k hk, ∀ᵐ ω ∂ρs j, Fl k hk ω = Fls j k hk ω := by
    intro j k hk
    have hn : ∀ n, ∀ᵐ ω ∂ρs j, N ω = n → Fls n k hk ω = Fls j k hk ω := by
      intro n
      have hov := ae_eq_acPart (uEquiv FI) (fun t z => SL2.uSL t • z)
        (fun t => measurable_smul_bSub FI k _) (measurable_prB FI k) (ρs j) (ρs n)
        (map_τB_uSL (hFls j)) (map_τB_uSL (hFls n)) ((hFls j).1 k hk) ((hFls n).1 k hk)
        ((hFls j).2.1 k hk) ((hFls n).2.1 k hk) ((hFls j).2.2.2.1 k hk)
        ((hFls n).2.2.2.1 k hk) ((hFls j).2.2.2.2.1 k hk)
      rw [ae_iff] at hov ⊢
      have hsub : {ω | ¬(N ω = n → Fls n k hk ω = Fls j k hk ω)} ⊆
          {ω | N ω = n} ∩ {ω | ¬Fls j k hk ω = Fls n k hk ω} := by
        intro ω hω
        simp only [mem_ofPred_eq, Classical.not_imp] at hω
        exact ⟨hω.1, fun h => hω.2 h.symm⟩
      refine measure_mono_null hsub ?_
      rw [Measure.haveLebesgueDecomposition_add (ρs j) (ρs n), add_apply]
      refine add_eq_zero.2 ⟨measure_mono_null inter_subset_left (hN0 j n),
        measure_mono_null inter_subset_right hov⟩
    filter_upwards [ae_all_iff.2 hn] with ω h using h (N ω) rfl
  exact ⟨Fl, fun j => isCanonFlag_congr (hFls j) hm hπ (hae j), hae⟩

end Canon

section Earlier

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- `a_t` as a measurable equivalence -/
noncomputable def aEquiv {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z] (t : ℝ) : Z ≃ᵐ Z where
  toFun x := SL2.aSL t • x
  invFun x := SL2.aSL (-t) • x
  left_inv x := by
    simp only [← mul_smul, SL2.aSL_mul, neg_add_cancel, SL2.aSL_zero, one_smul]
  right_inv x := by
    simp only [← mul_smul, SL2.aSL_mul, add_neg_cancel, SL2.aSL_zero, one_smul]
  measurable_toFun := (continuous_const_smul (SL2.aSL t)).measurable
  measurable_invFun := (continuous_const_smul (SL2.aSL (-t))).measurable

section Gen

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [MulAction SL(2, ℝ) Z] [ContinuousSMul SL(2, ℝ) Z]

/-- almost sure statements under `(a_t)_* ν` (no measurability of the predicate needed) -/
theorem ae_map_aSL_iff (ν : Measure Z) (t : ℝ) {P : Z → Prop} :
    (∀ᵐ x ∂(ν.map fun y => SL2.aSL t • y), P x) ↔ ∀ᵐ x ∂ν, P (SL2.aSL t • x) :=
  (aEquiv (Z := Z) t).measurableEmbedding.ae_map_iff

/-- two backward moves compose -/
theorem map_aSL_neg_comp (ν : Measure Z) (s s' : ℝ) :
    (ν.map fun y => SL2.aSL (-s) • y).map (fun y => SL2.aSL (-s') • y) =
      ν.map fun y => SL2.aSL (-(s' + s)) • y := by
  rw [Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  congr 1
  funext y
  simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul, neg_add]

/-- two backward integer moves compose -/
theorem map_aSL_neg_comp_nat (ν : Measure Z) (j j' : ℕ) :
    (ν.map fun y => SL2.aSL (-(j : ℝ)) • y).map (fun y => SL2.aSL (-(j' : ℝ)) • y) =
      ν.map fun y => SL2.aSL (-((j' + j : ℕ) : ℝ)) • y := by
  rw [map_aSL_neg_comp, Nat.cast_add]

omit [TopologicalSpace Z] [BorelSpace Z] [ContinuousSMul SL(2, ℝ) Z] in
/-- the law at time `0` -/
theorem map_aSL_neg_zero (ν : Measure Z) :
    (ν.map fun y => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = ν := by
  have e : (fun y : Z => SL2.aSL (-((0 : ℕ) : ℝ)) • y) = id := funext fun y => by
    simp only [Nat.cast_zero, neg_zero, SL2.aSL_zero, one_smul, id]
  rw [e, Measure.map_id]

end Gen

/-- **The hypotheses of Theorem 1.10 pass to the earlier laws** `(a_{-j})_* ν`: support in the
orbit closure, `U`-invariance (`a_t` normalizes `U`), and the uniform systole and height moments
over all earlier times (the earlier times of `(a_{-j})_* ν` are earlier times of `ν`). -/
theorem thm18Hyps_earlier (I : StratumInputs 𝔐 μ) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    (x₀ : unitAreaLocus A)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (ν : Measure (unitAreaLocus A))
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) (j : ℕ) :
    (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0 ∧
    (∀ s : ℝ, (ν.map fun y => SL2.aSL (-(j : ℝ)) • y).map (fun y => SL2.uSL s • y) =
      ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ∧
    (∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j' : ℕ, ∫⁻ y, 𝔐.sysInv (3 / 2) y
      ∂((ν.map fun y => SL2.aSL (-(j : ℝ)) • y).map fun y => SL2.aSL (-(j' : ℝ)) • y) ≤ C) ∧
    (∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j' : ℕ, ∫⁻ y, 𝔐.height hg hκ N y
      ∂((ν.map fun y => SL2.aSL (-(j : ℝ)) • y).map fun y => SL2.aSL (-(j' : ℝ)) • y) ≤ C) := by
  refine ⟨?_, fun s => BackwardMoments.map_uSL_bwd ν hU j s, ?_, fun N hN => ?_⟩
  · rw [← hsupp]
    have hm : MeasurableSet (μ.support)ᶜ := Measure.isClosed_support.measurableSet.compl
    rw [Measure.map_apply (measurable_smul_unitArea _) hm, ← hνM, ← hsupp]
    congr 1
    ext x
    simp only [mem_preimage, mem_compl_iff, I.G.smul_mem_support_iff]
  · obtain ⟨C, hC, hCj⟩ := hsys
    exact ⟨C, hC, fun j' => by rw [map_aSL_neg_comp_nat]; exact hCj _⟩
  · obtain ⟨C, hC, hCj⟩ := hheight N hN
    exact ⟨C, hC, fun j' => by rw [map_aSL_neg_comp_nat]; exact hCj _⟩

end Earlier

section Reading

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **Proposition 5.3 (i) for one measure satisfying the hypotheses of Theorem 1.10**: a canonical
flag exists (`Cover.FlatBundle.ae_relFlag_stratum`). -/
theorem exists_canonFlag_of_thm18 [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ∃ Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k,
      I.IsCanonFlag FI ν Fl := by
  have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
  have hdec := ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := A) hg hκ 𝔐
  have hgoodν := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  have hmom := BackwardMoments.sysmoment hg hκ 𝔐 hlen ν hsys ν ENNReal.one_ne_top
    (by rw [one_smul])
  let F : 𝔐.excludedLoci x₀ → unitAreaLocus A → ℝ≥0∞ := fun a => 𝔐.height hg hκ a.1
  have hF : ∀ a : 𝔐.excludedLoci x₀, IsRegularHeight a.1 (F a) := fun a =>
    𝔐.isRegularHeight_height hg hκ (a.2.imp id And.left)
  choose Cb hCb hH using fun a : 𝔐.excludedLoci x₀ => hheight a.1 a.2
  obtain ⟨Fl, hFl⟩ := Cover.FlatBundle.ae_relFlag_stratum I FI hg hκ x₀ hμ herg hsupp hdec
    hdich huniq F hF ⟨∅, Or.inl rfl⟩ O I.Λ_gap ν hU hgoodν Cb hCb (fun j a => hH a j) hmom
  exact ⟨Fl, hFl⟩

/-- **One canonical flag for `ν` and all its earlier laws** (Proposition 5.3 (i), "The flags at
negative times are the flat transports of these flags", tex 1730–1731, with the paper's `F_i` one
pointwise object): under the hypotheses of Theorem 1.10 there is a single measurable flag `Fl` that
is a canonical flag (`IsCanonFlag`) of every earlier law `(a_{-j})_* ν`, `j ∈ ℕ` (`j = 0` is `ν`).
Proof: Proposition 5.3 for each earlier law (`exists_canonFlag_of_thm18`, whose hypotheses pass to
the earlier laws, `thm18Hyps_earlier`), glued by `exists_isCanonFlag_forall` (uniqueness of
`U`-invariant lifts on the mutually absolutely continuous parts, `ae_eq_acPart`).  By
`FlagFlow.canonFlag_map_aSL` this `Fl` satisfies `Fl(a_{-j} ω) = a_{-j} Fl(ω)` almost surely. -/
theorem exists_canonFlag_earlier [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) :
    ∃ Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k,
      ∀ j : ℕ, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl := by
  have h : ∀ j : ℕ, ∃ Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 →
      Cover.FlatBundle.bSub FI k,
      I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl := by
    intro j
    obtain ⟨h1, h2, h3, h4⟩ := thm18Hyps_earlier I hg hκ x₀ hsupp ν hνM hU hsys hheight j
    exact exists_canonFlag_of_thm18 I FI hg hκ x₀ hμ herg hsupp hdich huniq hlen hmb O _ h1 h2
      h3 h4
  choose Fls hFls using h
  obtain ⟨Fl, hFl, -⟩ := exists_isCanonFlag_forall (fun j : ℕ =>
    ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fls hFls
  exact ⟨Fl, hFl⟩

/-- **(5.4) at every lift, almost surely for every earlier law** (Lemma 5.6, "Uniformly in `j`
… at `Z_j`", tex 1856–1865): `StratumInputs.ae_yperp_of_inputs` applied to `(a_{-j})_* ν`, whose
hypotheses are those of Theorem 1.10 for `ν` (`thm18Hyps_earlier`). -/
theorem ae_yperp_earlier [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C) (j : ℕ) :
    ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.YperpEventually p := by
  obtain ⟨h1, h2, h3, h4⟩ := thm18Hyps_earlier I hg hκ x₀ hsupp ν hνM hU hsys hheight j
  exact I.ae_yperp_of_inputs hg hκ x₀ hμ herg hsupp hdich huniq hlen hmb FI O hrow _ h1 h2 h3 h4

/-- the good locus at the earlier laws -/
theorem ae_good_earlier (I : StratumInputs 𝔐 μ) (ν : Measure (unitAreaLocus A))
    (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good) (t : ℝ) :
    ∀ᵐ x ∂(ν.map fun y => SL2.aSL t • y), x ∈ I.G.good := by
  rw [ae_map_aSL_iff]
  filter_upwards [hgood] with x hx using (I.G.smul_mem_good_iff _ x).2 hx

/-- **The estimates of the inputs of Lemma 5.7 at one law** `ν'`: the fields `ext`, `vol`, `tail`
of `StratumInputs.L57Inputs`.  At the earlier laws `ν' = (a_{-j})_* ν` these are the paper's
statements "uniformly over the earlier measures": `ext` (Lemma 5.5, "This holds in either direction
for the segment from `Z_{p+j}` to `Z_p`, uniformly in `p ≥ 0`", tex 1806–1807, and consequence (3),
tex 1849–1852); `vol` (Proposition 5.3 (ii), "The corresponding estimates with any fixed positive
slack have exponentially small exceptional probabilities, uniformly over the earlier measures
`ρ_s`", tex 1708–1710); `tail` (proof of Proposition 5.3 (iii), "under each earlier measure the
shear and absolute flag estimates give … uniformly in `j` … The entire lift has norm at most
`C_ξ e^{ξL}` outside mass `O_ξ(e^{−c_ξ L})`", tex 1742–1751). -/
structure L57Est (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ) (ν : Measure (unitAreaLocus A)) : Prop where
  ext : ∀ i ≤ (I.G.V.N - 2) / 2, ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → ∀ n, ∀ ε > 0,
    ∀ᶠ L : ℕ in atTop, L ∈ I.retK Kc n p →
      extNormSq (I.G.V.N + I.G.V.r - i) (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
          Real.exp (2 * (Γm i + ε) * L) ∧
        extNormSq (I.G.V.N + I.G.V.r - (i + 2)) (I.G.trR (SL2.aSL (-(L : ℝ))) p) ≤
          Real.exp (2 * (Γp i + ε) * L)
  vol : ∀ i ≤ (I.G.V.N - 2) / 2, ∀ᵐ x ∂ν, ∀ p : I.G.Mt, I.G.pr p = x → ∀ n, ∀ ε > 0,
    ∀ᶠ L : ℕ in atTop, L ∈ I.retK Kc n p →
      gramDet (I.G.hL (SL2.aSL (-(L : ℝ)) • p) * I.G.absPart (I.EA FI Fl i p)) ≤
        Real.exp (2 * (-I.Λ i + ε) * L) * gramDet (I.G.hL p * I.G.absPart (I.EA FI Fl i p))
  tail : ∀ i ≤ (I.G.V.N - 2) / 2, ∀ ξ : ℝ, 0 < ξ → ∃ C C' c : ℝ, 0 ≤ C' ∧ 0 < c ∧
    ∀ L : ℕ, ν {x | ∃ p : I.G.Mt, I.G.pr p = x ∧ C * Real.exp (ξ * L) <
      CD2.frob (I.G.slopeM (I.EA FI Fl i p) (SL2.aSL (-(L : ℝ)) • p))} ≤
        ENNReal.ofReal (C' * Real.exp (-(c * L)))

/-- **The late compact returns pass to the earlier laws** (Corollary 4.5 is about the backward
orbit, and the backward orbit of `a_{-j} x` is a tail of that of `x`) -/
theorem ret_earlier (ν : Measure (unitAreaLocus A)) (Kc : ℕ → Set (unitAreaLocus A))
    (hret : ∀ᵐ x ∂ν, ∃ n, ∃ᶠ L : ℕ in atTop, SL2.aSL (-(L : ℝ)) • x ∈ Kc n) (j : ℕ) :
    ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), ∃ n, ∃ᶠ L : ℕ in atTop,
      SL2.aSL (-(L : ℝ)) • x ∈ Kc n := by
  rw [ae_map_aSL_iff]
  filter_upwards [hret] with x ⟨n, hn⟩
  refine ⟨n, frequently_atTop.2 fun a => ?_⟩
  obtain ⟨b, hb, hbK⟩ := frequently_atTop.1 hn (a + j)
  refine ⟨b - j, by omega, ?_⟩
  have e : SL2.aSL (-((b - j : ℕ) : ℝ)) • SL2.aSL (-(j : ℝ)) • x = SL2.aSL (-(b : ℝ)) • x := by
    rw [← mul_smul, SL2.aSL_mul, Nat.cast_sub (by omega)]
    congr 2
    ring
  rw [e]
  exact hbK

/-- **The inputs of Lemma 5.7 at an earlier law**: the fields not involving the law come from
`ν`, the returns are transported (`ret_earlier`), the estimates are `L57Est` at the earlier
law. -/
theorem l57Inputs_earlier {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl Fl₀ : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
    {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ} {ν : Measure (unitAreaLocus A)}
    (H : I.L57Inputs FI Fl₀ Kc Γm Γp ν) (j : ℕ)
    (E : L57Est I FI Fl Kc Γm Γp (ν.map fun y => SL2.aSL (-(j : ℝ)) • y)) :
    I.L57Inputs FI Fl Kc Γm Γp (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) :=
  ⟨H.compact, H.exhaust, H.gap, ret_earlier ν Kc H.ret j, E.ext, E.vol, E.tail⟩

/-- **The reading predicate of Lemma 5.7 holds almost surely under every earlier law**, for one
flag that is canonical for all of them (Proposition 5.3 (ii) "uniformly over the earlier measures
`ρ_s`", Lemma 5.6 "Uniformly in `j`", the conull set of Lemma 5.7, tex 1893–1898):
`FlagFlow.ae_rdGood_of_inputs` at `(a_{-j})_* ν`.  Hypotheses: `hgood` (the good locus is
`ν`-conull, `ae_good_of_heights`); `hFl` (Proposition 5.3 (i) at the earlier laws, constructed by
`exists_canonFlag_earlier`); `hy` (Lemma 5.6 at the earlier laws, `ae_yperp_earlier`); `H` (the
inputs of Lemma 5.7 at `ν`, for the flag `Fl`); `hE` (their estimates at the earlier laws,
`L57Est`); `hrow` (G). -/
theorem ae_rdGood_earlier [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν] (hgood : ∀ᵐ x ∂ν, x ∈ I.G.good)
    (hFl : ∀ j : ℕ, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl)
    (hy : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), ∀ p : I.G.Mt, I.G.pr p = x →
      I.G.YperpEventually p)
    (H : I.L57Inputs FI Fl Kc Γm Γp ν)
    (hE : ∀ j : ℕ, L57Est I FI Fl Kc Γm Γp (ν.map fun y => SL2.aSL (-(j : ℝ)) • y)) (j : ℕ) :
    ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x :=
  FlagFlow.ae_rdGood_of_inputs I hg hκ x₀ FI Fl Kc Γm Γp hrow _
    (ae_good_earlier I ν hgood _) (hFl j) (hy j) (l57Inputs_earlier H j (hE j))

end Reading

section Dims

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}

/-- **The dimension of the positive stage plane on almost every complete component with nonzero
leaf** (`StratumInputs.ae_gStages_good` and `finrank_gWpos`), given the reading predicate almost
surely. -/
theorem ae_finrank_gWpos (I7 : Sec7Inputs I.G) (Gd : unitAreaLocus A → Prop)
    (η : Measure (unitAreaLocus A)) (hR : ∀ᵐ x ∂η, I.RdGood FI Fl Gd x) {s : ℕ}
    (hs : Module.finrank ℝ (I.relStab η) = s) {ℓ : ℕ} (hℓ : ℓ ≤ (I.G.V.N - 2) / 2)
    (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt)
    (hdis : IsFiberDisintegration (I.G.lift η) I.G.comp β κ') :
    ∀ᵐ b ∂β, b ∈ I.G.completeC → κ' b ≠ 0 →
      Module.finrank ℝ (I.gWpos FI Fl Gd ℓ η b) = 1 + s + ℓ := by
  filter_upwards [I.ae_gStages_good I7 FI Fl Gd η hR hdis] with b hb hbc hκ
  exact I.finrank_gWpos FI Fl Gd hbc (hb hbc hκ).1 η hs hℓ

/-- **The dimension of the negative stage plane on almost every complete component with nonzero
leaf** (`StratumInputs.ae_gStages_good` and `finrank_gWneg`: `dim V − (k + 1)`). -/
theorem ae_finrank_gWneg (I7 : Sec7Inputs I.G) (Gd : unitAreaLocus A → Prop)
    (η : Measure (unitAreaLocus A)) (hR : ∀ᵐ x ∂η, I.RdGood FI Fl Gd x) {k : ℕ}
    (hk : k ≤ (I.G.V.N - 2) / 2) (β : Measure I.G.Cmp) (κ' : I.G.Cmp → Measure I.G.Mt)
    (hdis : IsFiberDisintegration (I.G.lift η) I.G.comp β κ') :
    ∀ᵐ b ∂β, b ∈ I.G.completeC → κ' b ≠ 0 →
      Module.finrank ℝ (I.gWneg FI Fl Gd k η b) = I.G.V.dV - (k + 1) := by
  filter_upwards [I.ae_gStages_good I7 FI Fl Gd η hR hdis] with b hb hbc hκ
  exact I.finrank_gWneg FI Fl Gd hbc (hb hbc hκ).1 η hk

end Dims

section Top

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

/-- **From the hypotheses of Theorem 1.10: one canonical flag for `ν` and all earlier laws, with
the reading predicate of Lemma 5.7 almost surely under each of them.** The flag is
`exists_canonFlag_earlier`; (5.4) at the earlier laws is `ae_yperp_earlier`; the good locus is
`ae_good_of_heights`. Hypotheses: those of Theorem 1.10 and the data used by Proposition 5.3 and
Lemma 5.6; `hL57` (the inputs of Lemma 5.7 at `ν`); `hL57e` (their estimates at the earlier laws,
`L57Est`: Lemma 5.5 "uniformly in `p ≥ 0`", Proposition 5.3 (ii) "uniformly over the earlier
measures `ρ_s`", proof of Proposition 5.3 (iii) "under each earlier measure … uniformly in `j`").
-/
theorem exists_flag_rdGood_earlier [𝔐.CoverFacts] (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G)
    (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i) (x₀ : unitAreaLocus A)
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (hsupp : μ.support = closure (MulAction.orbit SL(2, ℝ) x₀))
    (hdich : BackwardMoments.SupportDichotomy g κ A 𝔐 x₀)
    (huniq : BackwardMoments.AffineUnique g κ A x₀ μ)
    (hlen : ∀ x : unitAreaLocus A, ∀ r ∈ Icc (0 : ℝ) 1,
      Real.exp (-1) * 𝔐.sys (x : X) ≤ 𝔐.sys ((SL2.aSL (-r) • x : unitAreaLocus A) : X))
    (hmb : MultBranchInLoci 𝔐 x₀ I.G) (O : ∀ b, 2 * b ≤ I.G.V.N - 2 → OseledetsInput I b)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1)
    (ν : Measure (unitAreaLocus A)) [IsProbabilityMeasure ν]
    (hνM : ν (closure (MulAction.orbit SL(2, ℝ) x₀))ᶜ = 0)
    (hU : ∀ s : ℝ, ν.map (fun y => SL2.uSL s • y) = ν)
    (hsys : ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.sysInv (3 / 2) y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (hheight : ∀ N ∈ 𝔐.excludedLoci x₀, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ j : ℕ,
      ∫⁻ y, 𝔐.height hg hκ N y ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y) ≤ C)
    (Kc : ℕ → Set (unitAreaLocus A)) (Γm Γp : ℕ → ℝ)
    (hL57 : ∀ Fl, I.IsCanonFlag FI ν Fl → I.L57Inputs FI Fl Kc Γm Γp ν)
    (hL57e : ∀ j : ℕ, ∀ Fl,
      I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl →
        L57Est I FI Fl Kc Γm Γp (ν.map fun y => SL2.aSL (-(j : ℝ)) • y)) :
    ∃ Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k,
      I.IsCanonFlag FI ν Fl ∧
      (∀ j : ℕ, I.IsCanonFlag FI (ν.map fun y => SL2.aSL (-(j : ℝ)) • y) Fl) ∧
      ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y),
        I.RdGood FI Fl (I.Gd57 FI Kc Γm Γp Fl) x := by
  obtain ⟨Fl, hFl⟩ := exists_canonFlag_earlier I FI hg hκ x₀ hμ herg hsupp hdich huniq hlen hmb
    O ν hνM hU hsys hheight
  have hFl0 : I.IsCanonFlag FI ν Fl := by
    have h := hFl 0
    rwa [map_aSL_neg_zero] at h
  have hgood := ae_good_of_heights hg hκ 𝔐 x₀ hsupp I.G hmb
    (BackwardMoments.lociCountable hg hκ 𝔐) ν hνM hheight
  exact ⟨Fl, hFl0, hFl, ae_rdGood_earlier I FI hg hκ x₀ Fl Kc Γm Γp hrow ν hgood hFl
    (ae_yperp_earlier I FI hg hκ x₀ hμ herg hsupp hdich huniq hlen hmb O hrow ν hνM hU hsys
      hheight) (hL57 Fl hFl0) (fun j => hL57e j Fl (hFl j))⟩

/-- the reading predicate at `ν` itself from the version at the earlier laws (`j = 0`) -/
theorem ae_rdGood_zero {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
    {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
    {Gd : unitAreaLocus A → Prop} {ν : Measure (unitAreaLocus A)}
    (h : ∀ j : ℕ, ∀ᵐ x ∂(ν.map fun y => SL2.aSL (-(j : ℝ)) • y), I.RdGood FI Fl Gd x) :
    ∀ᵐ x ∂ν, I.RdGood FI Fl Gd x := by
  have h0 := h 0
  rwa [map_aSL_neg_zero] at h0

end Top

end EarlierLaws
end Thm18
end RationalBilliards
