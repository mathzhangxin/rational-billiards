/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Measurable frames of a Borel field of subspaces

`exists_measurable_frame`: let `F x` be subspaces of `ℝ^d` indexed by a standard Borel space whose
graph `{(x, v) | v ∈ F x}` is measurable.  Then for every `n` there is a measurable `N` such that
`N x` spans `F x` whenever `dim (F x) = n`, and `N x = 0` otherwise.

Proof: a subspace of dimension `n` has, for some choice `σ` of `n` coordinates, a unique basis
whose `σ`-coordinates are the unit vectors (`exists_normal_frame`, `normal_frame_unique`), so the
graph of the normalized basis projects injectively and the Lusin–Souslin theorem applies.  The
sets `{dim F = n}` are measurable by descending induction on `n`.
-/

open MeasureTheory Set Module

namespace RationalBilliards
namespace Sat6

variable {d n : ℕ}

/-- the vectors `v` lie in `F` and their `σ`-coordinates are the unit vectors -/
def IsNormalFrame (F : Submodule ℝ (Fin d → ℝ)) (σ : Fin n → Fin d) (v : Fin n → Fin d → ℝ) :
    Prop := (∀ j, v j ∈ F) ∧ ∀ i j, v j (σ i) = if i = j then 1 else 0

lemma IsNormalFrame.sum_apply {F : Submodule ℝ (Fin d → ℝ)} {σ : Fin n → Fin d}
    {v : Fin n → Fin d → ℝ} (h : IsNormalFrame F σ v) (c : Fin n → ℝ) (i : Fin n) :
    (∑ j, c j • v j) (σ i) = c i := by
  simp [Finset.sum_apply, h.2]

lemma IsNormalFrame.linearIndependent {F : Submodule ℝ (Fin d → ℝ)} {σ : Fin n → Fin d}
    {v : Fin n → Fin d → ℝ} (h : IsNormalFrame F σ v) : LinearIndependent ℝ v := by
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  rw [← h.sum_apply c i, hc]
  rfl

lemma IsNormalFrame.finrank_span {F : Submodule ℝ (Fin d → ℝ)} {σ : Fin n → Fin d}
    {v : Fin n → Fin d → ℝ} (h : IsNormalFrame F σ v) :
    finrank ℝ (Submodule.span ℝ (range v)) = n := by
  rw [finrank_span_eq_card h.linearIndependent, Fintype.card_fin]

lemma IsNormalFrame.span_le {F : Submodule ℝ (Fin d → ℝ)} {σ : Fin n → Fin d}
    {v : Fin n → Fin d → ℝ} (h : IsNormalFrame F σ v) : Submodule.span ℝ (range v) ≤ F :=
  Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact h.1 j)

lemma IsNormalFrame.le_finrank {F : Submodule ℝ (Fin d → ℝ)} {σ : Fin n → Fin d}
    {v : Fin n → Fin d → ℝ} (h : IsNormalFrame F σ v) : n ≤ finrank ℝ F := by
  rw [← h.finrank_span]
  exact Submodule.finrank_mono h.span_le

lemma IsNormalFrame.span_eq {F : Submodule ℝ (Fin d → ℝ)} {σ : Fin n → Fin d}
    {v : Fin n → Fin d → ℝ} (h : IsNormalFrame F σ v) (hF : finrank ℝ F ≤ n) :
    Submodule.span ℝ (range v) = F :=
  Submodule.eq_of_le_of_finrank_le h.span_le (by rwa [h.finrank_span])

/-- the normalized basis is unique -/
lemma normal_frame_unique {F : Submodule ℝ (Fin d → ℝ)} {σ : Fin n → Fin d}
    {v v' : Fin n → Fin d → ℝ} (h : IsNormalFrame F σ v) (h' : IsNormalFrame F σ v')
    (hF : finrank ℝ F ≤ n) : v = v' := by
  funext j
  have h1 : v' j ∈ Submodule.span ℝ (range v) := by rw [h.span_eq hF]; exact h'.1 j
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 h1
  have h2 : c = Pi.single j 1 := by
    funext i
    rw [← h.sum_apply c i, hc, h'.2, Pi.single_apply]
  rw [← hc, h2]
  simp [Pi.single_apply]

/-- a subspace of dimension `n` has a normalized basis for some choice of coordinates -/
theorem exists_normal_frame (F : Submodule ℝ (Fin d → ℝ)) (hF : finrank ℝ F = n) :
    ∃ (σ : Fin n → Fin d) (v : Fin n → Fin d → ℝ), IsNormalFrame F σ v := by
  let f : Fin d → Module.Dual ℝ F := fun i => (LinearMap.proj i).comp F.subtype
  obtain ⟨r, φ, hφ, hspan, hli⟩ : ∃ (r : ℕ) (φ : Fin r → Module.Dual ℝ F),
      (∀ i, φ i ∈ range f) ∧ Submodule.span ℝ (range φ) = Submodule.span ℝ (range f) ∧
        LinearIndependent ℝ φ := ⟨_, Submodule.exists_fun_fin_finrank_span_eq ℝ (range f)⟩
  choose τ hτ using hφ
  let L : F →ₗ[ℝ] (Fin r → ℝ) := LinearMap.pi φ
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have h1 : ∀ ψ ∈ Submodule.span ℝ (range φ), ψ w = 0 := by
      intro ψ hψ
      induction hψ using Submodule.span_induction with
      | mem ψ h => obtain ⟨i, rfl⟩ := h; exact congrFun hw i
      | zero => rfl
      | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
      | smul c a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]
    ext i
    exact h1 (f i) (by rw [hspan]; exact Submodule.subset_span ⟨i, rfl⟩)
  have h1 : n ≤ r := by
    have := LinearMap.finrank_le_finrank_of_injective hL
    rwa [hF, finrank_fin_fun] at this
  have h2 : r ≤ n := by
    have := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, Subspace.dual_finrank_eq, hF] at this
  have h3 : r = n := le_antisymm h2 h1
  have hLs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hF, finrank_fin_fun, h3])).1 hL
  subst h3
  choose w hw using fun j : Fin r => hLs (Pi.single j 1)
  refine ⟨τ, fun j => (w j : Fin d → ℝ), fun j => (w j).2, fun i j => ?_⟩
  have h4 := congrFun (hw j) i
  have h5 : L (w j) i = f (τ i) (w j) := by rw [hτ]; rfl
  rw [h5, Pi.single_apply] at h4
  exact h4

variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {F : Ω → Submodule ℝ (Fin d → ℝ)}

/-- the graph of the normalized frames over the points where `dim F ≤ n` -/
private def frameGraph (F : Ω → Submodule ℝ (Fin d → ℝ)) (n : ℕ) (σ : Fin n → Fin d) :
    Set (Ω × (Fin n → Fin d → ℝ)) :=
  {p | IsNormalFrame (F p.1) σ p.2 ∧ ¬ n < finrank ℝ (F p.1)}

omit [StandardBorelSpace Ω] in
private lemma measurableSet_frameGraph
    (hF : MeasurableSet {p : Ω × (Fin d → ℝ) | p.2 ∈ F p.1}) (n : ℕ)
    (hn : MeasurableSet {x | n < finrank ℝ (F x)}) (σ : Fin n → Fin d) :
    MeasurableSet (frameGraph F n σ) := by
  have h1 : ∀ j : Fin n, MeasurableSet
      {p : Ω × (Fin n → Fin d → ℝ) | p.2 j ∈ F p.1} := fun j =>
    (show Measurable fun p : Ω × (Fin n → Fin d → ℝ) => (p.1, p.2 j) from
      measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)) hF
  have h2 : ∀ i j : Fin n, MeasurableSet
      {p : Ω × (Fin n → Fin d → ℝ) | p.2 j (σ i) = if i = j then 1 else 0} := fun i j =>
    ((measurable_pi_apply (σ i)).comp ((measurable_pi_apply j).comp measurable_snd))
      (measurableSet_singleton _)
  have h3 : frameGraph F n σ =
      ((⋂ j, {p : Ω × (Fin n → Fin d → ℝ) | p.2 j ∈ F p.1}) ∩
      ⋂ i, ⋂ j, {p : Ω × (Fin n → Fin d → ℝ) | p.2 j (σ i) = if i = j then 1 else 0}) ∩
      Prod.fst ⁻¹' {x | n < finrank ℝ (F x)}ᶜ := by
    ext p
    simp [frameGraph, IsNormalFrame]
  rw [h3]
  exact ((MeasurableSet.iInter h1).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun j => h2 i j)).inter (measurable_fst hn.compl)

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] in
private lemma injOn_frameGraph (n : ℕ) (σ : Fin n → Fin d) :
    InjOn Prod.fst (frameGraph F n σ) := by
  rintro ⟨x, v⟩ ⟨h, hle⟩ ⟨x', v'⟩ ⟨h', -⟩ hxx
  obtain rfl : x = x' := hxx
  exact congrArg (Prod.mk x) (normal_frame_unique h h' (not_lt.1 hle))

omit [MeasurableSpace Ω] [StandardBorelSpace Ω] in
private lemma eq_iUnion_image (n : ℕ) :
    {x | finrank ℝ (F x) = n} = ⋃ σ : Fin n → Fin d, Prod.fst '' frameGraph F n σ := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · intro h
    obtain ⟨σ, v, hv⟩ := exists_normal_frame (F x) h
    exact ⟨σ, (x, v), ⟨hv, by simp only [h, lt_irrefl, not_false_eq_true]⟩, rfl⟩
  · rintro ⟨σ, ⟨x', v⟩, ⟨hv, hle⟩, rfl⟩
    exact le_antisymm (not_lt.1 hle) hv.le_finrank

/-- the dimension of a Borel field of subspaces is measurable -/
theorem measurableSet_lt_finrank
    (hF : MeasurableSet {p : Ω × (Fin d → ℝ) | p.2 ∈ F p.1}) (n : ℕ) :
    MeasurableSet {x | n < finrank ℝ (F x)} := by
  have hbig : ∀ n, d ≤ n → {x | n < finrank ℝ (F x)} = ∅ := by
    intro n hn
    ext x
    have := Submodule.finrank_le (F x)
    rw [finrank_fin_fun] at this
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    omega
  have key : ∀ j n, d ≤ n + j → MeasurableSet {x | n < finrank ℝ (F x)} := by
    intro j
    induction j with
    | zero => intro n hn; rw [hbig n (by omega)]; exact MeasurableSet.empty
    | succ j ih =>
      intro n hn
      have h1 := ih (n + 1) (by omega)
      have h2 : {x | n < finrank ℝ (F x)} =
          {x | n + 1 < finrank ℝ (F x)} ∪ {x | finrank ℝ (F x) = n + 1} := by
        ext x
        simp only [mem_ofPred_eq, mem_union]
        omega
      rw [h2, eq_iUnion_image]
      exact h1.union (MeasurableSet.iUnion fun σ =>
        (measurableSet_frameGraph hF _ h1 σ).image_of_measurable_injOn measurable_fst
          (injOn_frameGraph _ σ))
  exact key d n (by omega)

/-- **A Borel field of subspaces has a measurable frame** on the set where its dimension is `n`. -/
theorem exists_measurable_frame
    (hF : MeasurableSet {p : Ω × (Fin d → ℝ) | p.2 ∈ F p.1}) (n : ℕ) :
    ∃ N : Ω → Fin n → Fin d → ℝ, Measurable N ∧
      (∀ x, finrank ℝ (F x) = n → Submodule.span ℝ (range (N x)) = F x) ∧
      ∀ x, finrank ℝ (F x) ≠ n → N x = 0 := by
  classical
  have hn := measurableSet_lt_finrank hF n
  have hG := measurableSet_frameGraph hF n hn
  have hGi : ∀ σ, MeasurableSet (Prod.fst '' frameGraph F n σ) := fun σ =>
    (hG σ).image_of_measurable_injOn measurable_fst (injOn_frameGraph _ σ)
  -- one frame for each point: the first admissible choice of coordinates
  let e : (Fin n → Fin d) ≃ Fin (Fintype.card (Fin n → Fin d)) := Fintype.equivFin _
  let S : Set (Ω × (Fin n → Fin d → ℝ)) := ⋃ σ : Fin n → Fin d, frameGraph F n σ ∩
    Prod.fst ⁻¹' (⋂ σ' : Fin n → Fin d, if e σ' < e σ then (Prod.fst '' frameGraph F n σ')ᶜ
      else univ)
  have hS : MeasurableSet S := by
    refine MeasurableSet.iUnion fun σ => (hG σ).inter (measurable_fst
      (MeasurableSet.iInter fun σ' => ?_))
    split_ifs
    · exact (hGi σ').compl
    · exact MeasurableSet.univ
  have hSi : InjOn Prod.fst S := by
    rintro p hp p' hp' hpp
    obtain ⟨σ, hσ, h1⟩ := mem_iUnion.1 hp
    obtain ⟨σ', hσ', h1'⟩ := mem_iUnion.1 hp'
    have h2 := mem_iInter.1 h1 σ'
    have h2' := mem_iInter.1 h1' σ
    rcases lt_trichotomy (e σ) (e σ') with h | h | h
    · rw [ite_eq_left h] at h2'
      exact absurd ⟨p, hσ, hpp⟩ h2'
    · obtain rfl := e.injective h
      exact injOn_frameGraph n σ hσ hσ' hpp
    · rw [ite_eq_left h] at h2
      exact absurd ⟨p', hσ', hpp.symm⟩ h2
  have hSx : ∀ x, finrank ℝ (F x) = n → ∃ v, (x, v) ∈ S := by
    intro x hx
    have h1 : x ∈ ⋃ σ : Fin n → Fin d, Prod.fst '' frameGraph F n σ := by
      rw [← eq_iUnion_image]; exact hx
    obtain ⟨σ₀, hσ₀⟩ := mem_iUnion.1 h1
    obtain ⟨σ, hσ, hmin⟩ := Finset.exists_min_image
      (Finset.univ.filter fun σ => x ∈ Prod.fst '' frameGraph F n σ) e ⟨σ₀, by simpa using hσ₀⟩
    obtain ⟨⟨x', v⟩, hv, rfl⟩ := (Finset.mem_filter.1 hσ).2
    refine ⟨v, mem_iUnion.2 ⟨σ, hv, mem_iInter.2 fun σ' => ?_⟩⟩
    split_ifs with h
    · exact fun h' => absurd (hmin σ' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩)) (not_le.2 h)
    · trivial
  have hSf : ∀ x v, (x, v) ∈ S → ∃ σ, IsNormalFrame (F x) σ v ∧ finrank ℝ (F x) = n := by
    intro x v h
    obtain ⟨σ, hσ, -⟩ := mem_iUnion.1 h
    exact ⟨σ, hσ.1, le_antisymm (not_lt.1 hσ.2) hσ.1.le_finrank⟩
  let N : Ω → Fin n → Fin d → ℝ := fun x => if h : ∃ v, (x, v) ∈ S then h.choose else 0
  have hN : ∀ x v, (x, v) ∈ S → N x = v := by
    intro x v h
    have h' : ∃ v, (x, v) ∈ S := ⟨v, h⟩
    have h1 : N x = h'.choose := dite_eq_left h'
    rw [h1]
    exact congrArg Prod.snd (hSi h'.choose_spec h rfl)
  have hN0 : ∀ x, (¬ ∃ v, (x, v) ∈ S) → N x = 0 := fun x h => dite_eq_right h
  refine ⟨N, fun U hU => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have h1 : N ⁻¹' U = Prod.fst '' (S ∩ Prod.snd ⁻¹' U) ∪
        ((Prod.fst '' S)ᶜ ∩ (fun _ => (0 : Fin n → Fin d → ℝ)) ⁻¹' U) := by
      ext x
      by_cases hx : ∃ v, (x, v) ∈ S
      · obtain ⟨v, hv⟩ := hx
        rw [mem_preimage, hN x v hv]
        constructor
        · exact fun h => Or.inl ⟨(x, v), ⟨hv, h⟩, rfl⟩
        · rintro (⟨⟨x', v'⟩, ⟨h1, h2⟩, rfl⟩ | ⟨h, -⟩)
          · rw [← hN x' v hv, hN x' v' h1]; exact h2
          · exact absurd ⟨(x, v), hv, rfl⟩ h
      · rw [mem_preimage, hN0 x hx]
        constructor
        · refine fun h => Or.inr ⟨?_, h⟩
          rintro ⟨⟨x', v'⟩, h1, rfl⟩
          exact hx ⟨v', h1⟩
        · rintro (⟨⟨x', v'⟩, ⟨h1, -⟩, rfl⟩ | ⟨-, h⟩)
          · exact absurd ⟨v', h1⟩ hx
          · exact h
    rw [h1]
    exact ((hS.inter (measurable_snd hU)).image_of_measurable_injOn measurable_fst
      (hSi.mono inter_subset_left)).union
      ((hS.image_of_measurable_injOn measurable_fst hSi).compl.inter (measurable_const hU))
  · obtain ⟨v, hv⟩ := hSx x hx
    obtain ⟨σ, hσ, -⟩ := hSf x v hv
    rw [hN x v hv, hσ.span_eq hx.le]
  · refine hN0 x ?_
    rintro ⟨v, hv⟩
    exact hx (hSf x v hv).choose_spec.2

end Sat6
end RationalBilliards
