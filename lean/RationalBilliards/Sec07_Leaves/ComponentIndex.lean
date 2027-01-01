/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.EskinMirzakhaniMohammadi

/-!
# A Borel index for the components of the fibres of a map

"At a fixed second row, label a component by the first chart meeting it. … Thus the component index
is Borel, by countable unions over chains" (tex 2355–2362).  Here this is proved for a continuous
map `π : M → Y` (the second row) such that every point has arbitrarily small open neighbourhoods
`U` with connected slices `U ∩ π⁻¹{y}`, open image and a continuous section (`Slices`):

* `isOpen_meets`: the union of the components that meet an open set is open;
* `exists_index`: there are a Borel map `c : M → Y × ℕ`, constant exactly on the components, and a
  Borel map `s : Y × ℕ → M` that picks a point of every component; so the range of `c` is Borel
  (`{z | c (s z) = z}`).  No index of the form `(y, 0)` is used.

The chains of slices of the paper are replaced by the statement that a component is connected.
-/

open Set Filter Topology MeasureTheory

namespace RationalBilliards
namespace Sat9Top

variable {M Y : Type*} [TopologicalSpace M]

/-- Every point has arbitrarily small open neighbourhoods with connected slices, open image and a
continuous section ("a countable atlas upstairs with convex horizontal slices … by the submersion
in period coordinates", tex 2355–2361). -/
def Slices [TopologicalSpace Y] (π : M → Y) : Prop :=
  ∀ p, ∀ W ∈ 𝓝 p, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ IsOpen (π '' U) ∧
    (∀ y, IsPreconnected (U ∩ π ⁻¹' {y})) ∧
    ∃ σ : Y → M, ContinuousOn σ (π '' U) ∧ ∀ y ∈ π '' U, σ y ∈ U ∧ π (σ y) = y

variable {π : M → Y}

/-- the component of `p` in its fibre -/
noncomputable def fibComp (π : M → Y) (p : M) : Set M := connectedComponentIn {r | π r = π p} p

lemma mem_fibComp_self (p : M) : p ∈ fibComp π p := mem_connectedComponentIn rfl

lemma fibComp_fiber {p q : M} (h : q ∈ fibComp π p) : π q = π p :=
  connectedComponentIn_subset _ _ h

lemma fibComp_eq {p q : M} (h : q ∈ fibComp π p) : fibComp π q = fibComp π p := by
  have h1 := connectedComponentIn_eq h
  unfold fibComp
  rw [fibComp_fiber h, h1]

lemma mem_fibComp_symm {p q : M} (h : q ∈ fibComp π p) : p ∈ fibComp π q := by
  rw [fibComp_eq h]; exact mem_fibComp_self p

lemma mem_fibComp_of_preconn {S : Set M} (hS : IsPreconnected S) {p q : M} (hp : p ∈ S)
    (hq : q ∈ S) (h : ∀ r ∈ S, π r = π p) : q ∈ fibComp π p :=
  hS.subset_connectedComponentIn hp (fun r hr => h r hr) hq

variable [TopologicalSpace Y]

lemma Slices.isOpenMap (hS : Slices π) : IsOpenMap π := by
  intro O hO
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨U, -, hpU, hUO, hoU, -⟩ := hS p O (hO.mem_nhds hp)
  exact Filter.mem_of_superset (hoU.mem_nhds ⟨p, hpU, rfl⟩) (image_mono hUO)

/-- **The union of the components that meet an open set is open.** -/
theorem isOpen_meets (hπ : Continuous π) (hS : Slices π) {O : Set M} (hO : IsOpen O) :
    IsOpen {p | (fibComp π p ∩ O).Nonempty} := by
  set E := {p | (fibComp π p ∩ O).Nonempty} with hE
  rw [← subset_interior_iff_isOpen]
  rintro p ⟨q, hq, hqO⟩
  have hOE : O ⊆ interior E := interior_maximal (fun r hr => ⟨r, mem_fibComp_self r, hr⟩) hO
  -- a point whose patch meets the interior in the same component is in the interior
  have key : ∀ r ∈ fibComp π p, ∃ U, IsOpen U ∧ r ∈ U ∧
      ((fibComp π p ∩ (U ∩ interior E)).Nonempty → r ∈ interior E) := by
    intro r hr
    obtain ⟨U, hU, hrU, -, -, hsl, -⟩ := hS r univ univ_mem
    refine ⟨U, hU, hrU, ?_⟩
    rintro ⟨v, hv, hvU, hvE⟩
    have hV : IsOpen (π '' (U ∩ interior E)) := hS.isOpenMap _ (hU.inter isOpen_interior)
    refine interior_maximal ?_ (hU.inter (hV.preimage hπ))
      ⟨hrU, v, ⟨hvU, hvE⟩, (fibComp_fiber hv).trans (fibComp_fiber hr).symm⟩
    rintro z ⟨hzU, z', ⟨hz'U, hz'E⟩, hz'⟩
    obtain ⟨u, hu, huO⟩ := interior_subset hz'E
    have h1 : z' ∈ fibComp π z := mem_fibComp_of_preconn (hsl (π z)) ⟨hzU, rfl⟩ ⟨hz'U, hz'⟩
      fun r hr => hr.2
    exact ⟨u, by rwa [← fibComp_eq h1], huO⟩
  by_contra hp
  -- the points of the component outside the interior
  let A : Set M := ⋃ r : {r // r ∈ fibComp π p ∧ r ∉ interior E}, (key r.1 r.2.1).choose
  have hA : IsOpen A := isOpen_iUnion fun r => (key r.1 r.2.1).choose_spec.1
  have hcov : fibComp π p ⊆ interior E ∪ A := fun r hr => by
    by_cases h : r ∈ interior E
    · exact Or.inl h
    · exact Or.inr (mem_iUnion.2 ⟨⟨r, hr, h⟩, (key r hr).choose_spec.2.1⟩)
  obtain ⟨v, hv, hvE, hvA⟩ := isPreconnected_connectedComponentIn (interior E) A isOpen_interior hA
    hcov ⟨q, hq, hOE hqO⟩ ⟨p, mem_fibComp_self p, (hcov (mem_fibComp_self p)).resolve_left hp⟩
  obtain ⟨⟨r, hr, hrE⟩, hvr⟩ := mem_iUnion.1 hvA
  exact hrE ((key r hr).choose_spec.2.2 ⟨v, hv, hvr, hvE⟩)

/-- **The Borel component index, with a Borel choice of a point in every component** (tex
2355–2362). -/
theorem exists_index [Nonempty M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (hπ : Continuous π) (hS : Slices π) :
    ∃ (c : M → Y × ℕ) (s : Y × ℕ → M), Measurable c ∧ Measurable s ∧
      (∀ p, (c p).1 = π p) ∧ (∀ p, (c p).2 ≠ 0) ∧
      (∀ p q, c q = c p ↔ q ∈ fibComp π p) ∧ ∀ p, c (s (c p)) = c p := by
  classical
  choose U hUo hpU _ hUi hUs σ hσc hσ using fun p => hS p univ univ_mem
  obtain ⟨T, hTc, hT⟩ := TopologicalSpace.countable_cover_nhds
    (fun p => (hUo p).mem_nhds (hpU p))
  obtain ⟨p₀⟩ := ‹Nonempty M›
  have hTne : T.Nonempty := by
    obtain ⟨p, hp, -⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p₀))
    exact ⟨p, hp⟩
  obtain ⟨u, rfl⟩ := hTc.exists_eq_range hTne
  have hcov : ∀ p, ∃ i, p ∈ U (u i) := fun p => by
    obtain ⟨q, ⟨i, rfl⟩, hq⟩ := mem_iUnion₂.1 (hT.symm.subset (mem_univ p))
    exact ⟨i, hq⟩
  let E : ℕ → Set M := fun i => {p | (fibComp π p ∩ U (u i)).Nonempty}
  have hEo : ∀ i, IsOpen (E i) := fun i => isOpen_meets hπ hS (hUo _)
  have hE : ∀ p, ∃ i, p ∈ E i := fun p => (hcov p).imp fun i hi => ⟨p, mem_fibComp_self p, hi⟩
  let n : M → ℕ := fun p => Nat.find (hE p)
  have hnE : ∀ p, p ∈ E (n p) := fun p => Nat.find_spec (hE p)
  have hn : Measurable n := measurable_find hE fun i => (hEo i).measurableSet
  have hnc : ∀ p q, q ∈ fibComp π p → n q = n p := fun p q h => by
    have h1 : ∀ i, q ∈ E i ↔ p ∈ E i := fun i => by
      show (fibComp π q ∩ _).Nonempty ↔ (fibComp π p ∩ _).Nonempty
      rw [fibComp_eq h]
    exact Nat.find_congr' (h1 _)
  let c : M → Y × ℕ := fun p => (π p, n p + 1)
  have hc : Measurable c := hπ.measurable.prodMk (hn.add_const 1)
  have hiff : ∀ p q, c q = c p ↔ q ∈ fibComp π p := by
    intro p q
    constructor
    · intro h
      have h1 : π q = π p := congrArg Prod.fst h
      have h2 : n q = n p := Nat.succ_injective (congrArg Prod.snd h)
      obtain ⟨a, ha, haU⟩ := hnE p
      obtain ⟨b, hb, hbU⟩ := hnE q
      rw [h2] at hbU
      have h3 : b ∈ fibComp π a := mem_fibComp_of_preconn (hUs _ (π a)) ⟨haU, rfl⟩
        ⟨hbU, by rw [mem_preimage, mem_singleton_iff, fibComp_fiber hb, fibComp_fiber ha, h1]⟩
        fun r hr => hr.2
      have h4 := mem_fibComp_symm hb
      rw [fibComp_eq h3, fibComp_eq ha] at h4
      exact h4
    · intro h
      exact Prod.ext (fibComp_fiber (π := π) h) (congrArg (· + 1) (hnc p q h))
  let s : Y × ℕ → M := fun z =>
    if z.1 ∈ π '' U (u (z.2 - 1)) then σ (u (z.2 - 1)) z.1 else p₀
  have hs : Measurable s := by
    refine measurable_from_prod_countable_left fun k => ?_
    show Measurable fun y => if y ∈ π '' U (u (k - 1)) then σ (u (k - 1)) y else p₀
    refine Measurable.of_union_range_cover (MeasurableEmbedding.subtypeVal
      (hUi (u (k - 1))).measurableSet) (MeasurableEmbedding.subtypeVal
      (hUi (u (k - 1))).measurableSet.compl)
      (by rw [Subtype.range_val, Subtype.range_val]; exact (union_compl_self _).ge) ?_ ?_
    · have h1 := (continuousOn_iff_continuous_domRestrict.1 (hσc (u (k - 1)))).measurable
      convert h1 using 1
      ext ⟨y, hy⟩
      exact ite_eq_left hy
    · convert (measurable_const : Measurable fun _ => p₀) using 1
      ext ⟨y, hy⟩
      exact ite_eq_right hy
  refine ⟨c, s, hc, hs, fun _ => rfl, fun p => Nat.succ_ne_zero _, hiff, fun p => ?_⟩
  obtain ⟨a, ha, haU⟩ := hnE p
  have hy : π p ∈ π '' U (u (n p)) := ⟨a, haU, fibComp_fiber ha⟩
  have h1 : s (c p) = σ (u (n p)) (π p) := by
    show (if π p ∈ π '' U (u (n p)) then _ else _) = _
    rw [ite_eq_left hy]; rfl
  obtain ⟨h2, h3⟩ := hσ (u (n p)) (π p) hy
  rw [h1, hiff, ← fibComp_eq ha]
  exact mem_fibComp_of_preconn (hUs _ (π a)) ⟨haU, rfl⟩
    ⟨h2, by rw [mem_preimage, mem_singleton_iff, h3, fibComp_fiber ha]⟩ fun r hr => hr.2

end Sat9Top
end RationalBilliards
