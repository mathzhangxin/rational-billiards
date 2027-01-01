/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C05_NearStructures
import RationalBilliards.Strata.C06_SerreLemma

/-!
# Construction of a stratum, 7: the space, its period charts, and Hausdorff

The structures on one surface `S₀` with marked points `p₀` and orders `κ`, modulo isomorphisms that
fix the marked points and act trivially on `H₁(S₀, Σ; ℤ/3)`: a level cover of the stratum with
labelled zeros (tex 753–772, Section 1.7).

* `Lev`, `IsoL`, `Sp p₀ κ`: the level structure, the equivalence relation, the space; its topology
  is the finest one in which all continuous families of structures (parametrized by first countable
  spaces) are continuous, so path lifting for a continuous family on `S₀` holds by definition
  (`continuous_family`, `path_lifting`);
* `Coord`: the data for period coordinates: `d` generating relative paths and dual closed forms;
* `isOpen_lin`, `exists_injOn`: `v ↦ [ω_a + ∑ v_i θ_i]` is open, and injective near `0`;
* **`exists_chart`**: so the relative periods along the generators are a chart around every point;
* **`t2Space`**: the space is Hausdorff.

The data `Coord` is a hypothesis (homology of the surface); nothing here uses the class of strata.
No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat19

open Sec13 Sat12Com Sat13

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a b c : TranslationStructure S₀ p₀ κ}

/-! ## The level structure -/

/-- (D) the integral classes of `H¹(S₀, Σ)`: closed forms, zero near the marked points, with
integral relative periods -/
def Intg (p₀ : Fin m → S₀) (ξ : FF S₀) : Prop :=
  ξ ∈ VF p₀ ∧ ∀ δ, Adm p₀ δ → ∃ n : ℤ, fP ξ δ = n

/-- (D) `f` acts trivially on `H₁(S₀, Σ; ℤ/3)`: the integral of an integral class along a relative
path changes by a multiple of three -/
def Lev (p₀ : Fin m → S₀) (f : S₀ → S₀) : Prop :=
  ∀ ξ, Intg p₀ ξ → ∀ δ, Adm p₀ δ → ∃ n : ℤ, fP ξ (fun t => f (δ t)) = fP ξ δ + 3 * n

lemma Intg.pul {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo a b 1 f) {ξ : FF S₀} (hξ : Intg p₀ ξ) :
    Intg p₀ (pul f ξ) := ⟨pul_mem h hξ.1, fun δ hδ => by
  rw [fP_pul (aff_c1 h).1 hδ.1]; exact hξ.2 _ (hδ.comp h)⟩

lemma Lev.id : Lev p₀ fun x => x := fun _ _ _ _ => ⟨0, by simp⟩

lemma Lev.comp {f g : S₀ ≃ₜ S₀} (hf : IsAffineHomeo a b 1 f) (hg : IsAffineHomeo b c 1 g)
    (h : Lev p₀ f) (h' : Lev p₀ g) : Lev p₀ fun x => g (f x) := fun ξ hξ δ hδ => by
  obtain ⟨n, hn⟩ := h _ (hξ.pul hg) δ hδ
  obtain ⟨n', hn'⟩ := h' ξ hξ δ hδ
  rw [fP_pul (aff_c1 hg).1 (hδ.comp hf).1, fP_pul (aff_c1 hg).1 hδ.1, hn'] at hn
  exact ⟨n' + n, by rw [hn]; push_cast; ring⟩

lemma Lev.symm {g : S₀ ≃ₜ S₀} (hg : IsAffineHomeo a b 1 g) (h : Lev p₀ g) : Lev p₀ g.symm :=
  fun ξ hξ δ hδ => by
  have hs := aff_symm hg
  obtain ⟨n, hn⟩ := h _ (hξ.pul hs) δ hδ
  rw [fP_pul (aff_c1 hs).1 (hδ.comp hg).1, fP_pul (aff_c1 hs).1 hδ.1] at hn
  simp only [Homeomorph.symm_apply_apply] at hn
  exact ⟨-n, by rw [hn]; push_cast; ring⟩

lemma Tor.lev (hinj : Function.Injective p₀) (a : TranslationStructure S₀ p₀ κ) {f : S₀ ≃ₜ S₀}
    (hf : IsAffineHomeo b c 1 f) (h : Tor p₀ κ f) : Lev p₀ f := fun ξ hξ δ hδ =>
  ⟨0, by rw [(h δ hδ).fP hinj a (hδ.comp hf).1 hδ.1 hξ.1]; simp⟩

/-- (D) isomorphic by a homeomorphism that respects the level structure -/
def IsoL (a b : TranslationStructure S₀ p₀ κ) : Prop :=
  ∃ g : S₀ ≃ₜ S₀, IsAffineHomeo a b 1 g ∧ Lev p₀ g

lemma IsoL.refl (a : TranslationStructure S₀ p₀ κ) : IsoL a a :=
  ⟨Homeomorph.refl S₀, IsAffineHomeo.refl a, Lev.id⟩

lemma IsoL.symm (h : IsoL a b) : IsoL b a := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g.symm, aff_symm hg, h.symm hg⟩

lemma IsoL.trans (h : IsoL a b) (h' : IsoL b c) : IsoL a c := by
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨g, hg, h'⟩ := h'
  exact ⟨f.trans g, aff_trans hf hg, h.comp hf hg h'⟩

lemma Iso₀.isoL (hinj : Function.Injective p₀) (h : Iso₀ a b) : IsoL a b := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨g, hg, h.lev hinj a hg⟩

/-! ## The space -/

/-- the equivalence relation -/
def stg (p₀ : Fin m → S₀) (κ : Fin m → ℕ) : Setoid (TranslationStructure S₀ p₀ κ) :=
  ⟨IsoL, IsoL.refl, IsoL.symm, IsoL.trans⟩

/-- (D) **the space of translation structures** on `S₀` with marked points `p₀` of orders `κ`,
modulo isomorphisms that respect the level structure -/
def Sp (p₀ : Fin m → S₀) (κ : Fin m → ℕ) : Type := Quotient (stg p₀ κ)

/-- the class of a structure -/
def mkS (a : TranslationStructure S₀ p₀ κ) : Sp p₀ κ := Quotient.mk (stg p₀ κ) a

lemma mkS_surj (x : Sp p₀ κ) : ∃ a, mkS a = x := Quotient.exists_rep x

lemma mkS_eq : mkS a = mkS b ↔ IsoL a b := Quotient.eq (r := stg p₀ κ)

/-- (D) the topology: a set is open if its preimage under every continuous family is open -/
instance : TopologicalSpace (Sp p₀ κ) where
  IsOpen U := ∀ (T : Type) [TopologicalSpace T] [FirstCountableTopology T]
    (β : T → TranslationStructure S₀ p₀ κ), TranslationStructure.IsContinuousFamily β →
      IsOpen {t | mkS (β t) ∈ U}
  isOpen_univ _ _ _ _ _ := isOpen_univ
  isOpen_inter U V hU hV T _ _ β hβ := (hU T β hβ).inter (hV T β hβ)
  isOpen_sUnion 𝒰 h T _ _ β hβ := by
    have : {t | mkS (β t) ∈ ⋃₀ 𝒰} = ⋃ U ∈ 𝒰, {t | mkS (β t) ∈ U} := by
      ext t; simp
    rw [this]
    exact isOpen_biUnion fun U hU => h U hU T β hβ

/-- **continuous families of structures are continuous maps to the space** -/
theorem continuous_family {T : Type} [TopologicalSpace T] [FirstCountableTopology T]
    {β : T → TranslationStructure S₀ p₀ κ} (hβ : TranslationStructure.IsContinuousFamily β) :
    Continuous fun t => mkS (β t) :=
  continuous_def.2 fun _ hU => hU T β hβ

/-- **path lifting**, in the form of the class of strata: a continuous path of structures that
starts at a representative of `x₀`, by an isomorphism `f` that need not respect the level
structure, is carried by `f` to a path of the space that starts at `x₀` -/
theorem path_lifting_level {β : unitInterval → TranslationStructure S₀ p₀ κ}
    (hβ : TranslationStructure.IsContinuousFamily β) {x₀ : Sp p₀ κ} (h : mkS (β 0) = x₀) :
    ∃ c : unitInterval → Sp p₀ κ, Continuous c ∧ c 0 = x₀ ∧ ∀ t, c t = mkS (β t) :=
  ⟨_, continuous_family hβ, h, fun _ => rfl⟩

/-- a set is open if it contains the near structures, along sequences -/
lemma isOpen_of_seq {U : Set (Sp p₀ κ)} (h : ∀ a, mkS a ∈ U →
    ∀ b : ℕ → TranslationStructure S₀ p₀ κ, Conv b a → ∀ᶠ n in atTop, mkS (b n) ∈ U) :
    IsOpen U := by
  intro T _ _ β hβ
  refine isOpen_iff_mem_nhds.2 fun t ht => ?_
  by_contra hcon
  obtain ⟨s, hs, hsn⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨n, hn⟩ := (h _ ht _ (Conv.of_family hβ hs)).exists
  exact hsn n hn

/-! ## Period coordinates -/

variable {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}

/-- (D) the data for period coordinates on `S₀`: generators of the relative homology and closed
forms dual to them -/
structure Coord (p₀ : Fin m → S₀) (γ : Fin d → ℝ → S₀) (θ : Fin d → FF S₀) : Prop where
  hm : 0 < m
  inj : Function.Injective p₀
  gens : Gens p₀ γ
  dual : Dual p₀ γ θ

/-- the integrals of a closed form along a relative path in terms of the dual forms -/
lemma Coord.expand (C : Coord p₀ γ θ) {δ : ℝ → S₀} (hδ : Adm p₀ δ) :
    (∀ i, ∃ n : ℤ, fP (θ i) δ = n) ∧
      ∀ ξ : FF S₀, IsCl ξ → fP ξ δ = ∑ i, fP (θ i) δ * fP ξ (γ i) := by
  obtain ⟨n, hn⟩ := C.gens.gen δ hδ
  have h1 : ∀ i, fP (θ i) δ = n i := fun i => by
    rw [hn _ (C.dual.1 i).1]
    simp [C.dual.2]
  exact ⟨fun i => ⟨n i, h1 i⟩, fun ξ hξ => by simp only [h1]; exact hn ξ hξ⟩

lemma Coord.intg (C : Coord p₀ γ θ) (i : Fin d) : Intg p₀ (θ i) :=
  ⟨C.dual.1 i, fun _ hδ => (C.expand hδ).1 i⟩

/-- the data moved by an isomorphism -/
lemma Coord.map (C : Coord p₀ γ θ) {g : S₀ ≃ₜ S₀} (hg : IsAffineHomeo a b 1 g) :
    Coord p₀ (fun j t => g.symm (γ j t)) fun i => pul g (θ i) where
  hm := C.hm
  inj := C.inj
  gens := ⟨fun j => (C.gens.adm j).comp (aff_symm hg), fun δ hδ => by
    have hs := aff_symm hg
    obtain ⟨n, hn⟩ := C.gens.gen _ (hδ.comp hg)
    refine ⟨n, fun ξ hξ => ?_⟩
    have h1 := hn _ (hξ.pul (aff_c1 hs).1)
    rw [fP_pul (aff_c1 hs).1 (hδ.comp hg).1] at h1
    simp only [Homeomorph.symm_apply_apply] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun j _ => by rw [fP_pul (aff_c1 hs).1 (C.gens.adm j).1]⟩
  dual := ⟨fun i => pul_mem hg (C.dual.1 i), fun i j => by
    rw [fP_pul (aff_c1 hg).1 ((C.gens.adm j).comp (aff_symm hg)).1]
    simp only [Homeomorph.apply_symm_apply]
    exact C.dual.2 i j⟩

lemma lin_add (θ : Fin d → FF S₀) (v w : Fin d → ℂ) : lin θ (v + w) = lin θ v + lin θ w := by
  funext x; ext u
  change _ = lin θ v x u + lin θ w x u
  rw [lin_apply, lin_apply, lin_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring

lemma pul_lin (f : S₀ → S₀) (θ : Fin d → FF S₀) (v : Fin d → ℂ) :
    pul f (lin θ v) = lin (fun i => pul f (θ i)) v := by
  funext x; ext u
  change lin θ v (f x) (dm f x u) = _
  rw [lin_apply, lin_apply]; rfl

variable {ε : ℝ} {B : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ}

/-- **the linear families are open** -/
theorem isOpen_lin (C : Coord p₀ γ θ) (hB : LinFam a θ ε B) {W : Set (Fin d → ℂ)} (hW : IsOpen W)
    (hWε : ∀ v ∈ W, ‖v‖ < ε) : IsOpen ((fun v => mkS (B v)) '' W) := by
  refine isOpen_of_seq fun c ⟨v₀, hv₀, hc⟩ b hb => ?_
  obtain ⟨g, hg, hgL⟩ := (mkS_eq.1 hc).symm
  have C' := C.map hg
  obtain ⟨ε', B', hB'⟩ := exists_linFam C.inj c C'.dual.1
  obtain ⟨h1, h2⟩ := near_lin C.hm C.inj C'.gens C'.dual hB' (v₀ := 0)
    (by rw [norm_zero]; exact hB'.pos) (hb.congr_right hB'.cv_zero.symm)
  have h3 := h1.const_add v₀
  rw [add_zero] at h3
  filter_upwards [h2, h1.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact hB'.pos)),
    h3.eventually (hW.mem_nhds hv₀)] with n k1 k2 k3
  refine ⟨_, k3, mkS_eq.2 (IsoL.trans ?_ (k1.isoL C.inj).symm)⟩
  refine IsoL.symm ⟨g, aff_of_pul (aff_c1 hg).1 (aff_c1 (aff_symm hg)).1 hg.map_marked ?_, hgL⟩
  rw [hB.cv_eq _ (hWε _ k3), hB'.cv_eq _ k2, ← (aff_c1 hg).2, hB.cv_eq _ (hWε _ hv₀), lin_add,
    pul_add, pul_add, pul_add, pul_lin, pul_lin, add_assoc]

/-! ## The matrix of an automorphism -/

/-- (D) the matrix of a map on the relative homology -/
noncomputable def Mt (γ : Fin d → ℝ → S₀) (θ : Fin d → FF S₀) (f : S₀ → S₀) :
    Matrix (Fin d) (Fin d) ℤ := fun i j => ⌊(fP (θ i) fun t => f (γ j t)).re⌋

lemma Coord.mt (C : Coord p₀ γ θ) {f : S₀ ≃ₜ S₀} (hf : IsAffineHomeo a b 1 f) (i j : Fin d) :
    fP (θ i) (fun t => f (γ j t)) = Mt γ θ f i j := by
  obtain ⟨n, hn⟩ := (C.expand ((C.gens.adm j).comp hf)).1 i
  rw [Mt, hn]; simp

lemma Coord.mt_id (C : Coord p₀ γ θ) : Mt γ θ (fun x => x) = 1 := by
  ext i j
  simp only [Mt, C.dual.2]
  by_cases h : i = j
  · subst h; simp [Matrix.one_apply]
  · simp [h, Matrix.one_apply]

lemma Coord.mt_comp (C : Coord p₀ γ θ) {f g : S₀ ≃ₜ S₀} (hf : IsAffineHomeo a b 1 f)
    (hg : IsAffineHomeo b c 1 g) : Mt γ θ (fun x => g (f x)) = Mt γ θ g * Mt γ θ f := by
  ext i j
  have h1 := C.mt (aff_trans hf hg) i j
  change fP (θ i) (fun t => g (f (γ j t))) = _ at h1
  have hfa := (C.gens.adm j).comp hf
  rw [← fP_pul (aff_c1 hg).1 hfa.1, (C.expand hfa).2 _ ((C.dual.1 i).1.pul (aff_c1 hg).1)] at h1
  have h2 : ∑ k, fP (θ k) (fun t => f (γ j t)) * fP (pul g (θ i)) (γ k) =
      ((Mt γ θ g * Mt γ θ f) i j : ℤ) := by
    rw [Matrix.mul_apply]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fP_pul (aff_c1 hg).1 (C.gens.adm k).1, C.mt hf, C.mt hg]; ring
  rw [h2] at h1
  exact_mod_cast h1.symm

/-- the matrices of the automorphisms are finitely many -/
lemma Coord.finite_mt (C : Coord p₀ γ θ) (a : TranslationStructure S₀ p₀ κ) :
    {M | ∃ h : S₀ ≃ₜ S₀, IsAffineHomeo a a 1 h ∧ M = Mt γ θ h}.Finite := by
  by_contra hinf
  let M := Set.Infinite.natEmbedding _ hinf
  choose h hh hM using fun n => (M n).2
  have hc : Conv (fun _ : ℕ => a) a := Conv.const a
  obtain ⟨h₀, hh₀, hcc⟩ := limit_aff hc hc hh (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)
  have h1 := Filter.eventually_all.2 fun j => same_of_limit hh hh₀ hcc (C.gens.adm j)
  have h2 : ∀ᶠ n in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ),
      ((M n : _) : Matrix (Fin d) (Fin d) ℤ) = Mt γ θ h₀ := by
    filter_upwards [h1] with n hn
    rw [hM n]
    ext i j
    simp only [Mt]
    rw [(hn j).fP C.inj a ((C.gens.adm j).comp (hh n)).1 ((C.gens.adm j).comp hh₀).1 (C.dual.1 i)]
  obtain ⟨n, hn⟩ := h2.exists
  have h3 : ∀ᶠ k in (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ), k = n := by
    filter_upwards [h2] with k hk
    exact M.injective (Subtype.ext (hk.trans hn.symm))
  obtain ⟨k, rfl, hk⟩ := (h3.and ((eventually_gt_atTop n).filter_mono
    (Ultrafilter.of_le atTop))).exists
  exact lt_irrefl _ hk

/-- **an automorphism that is trivial modulo three is trivial on the relative homology** -/
theorem Coord.mt_eq_one (C : Coord p₀ γ θ) {f : S₀ ≃ₜ S₀} (hf : IsAffineHomeo a a 1 f)
    (h : Dv 3 (Mt γ θ f - 1)) : Mt γ θ f = 1 := by
  set A := Mt γ θ f with hA
  have hpow : ∀ k : ℕ, ∃ h : S₀ ≃ₜ S₀, IsAffineHomeo a a 1 h ∧ A ^ k = Mt γ θ h := fun k => by
    induction k with
    | zero => exact ⟨Homeomorph.refl S₀, IsAffineHomeo.refl a, by rw [pow_zero]; exact C.mt_id.symm⟩
    | succ k ih =>
      obtain ⟨h, hh, e⟩ := ih
      exact ⟨f.trans h, aff_trans hf hh, by rw [pow_succ, e, hA]; exact (C.mt_comp hf hh).symm⟩
  have hunit : IsUnit A := by
    have h1 := C.mt_comp hf (aff_symm hf)
    have h2 := C.mt_comp (aff_symm hf) hf
    simp only [Homeomorph.symm_apply_apply, Homeomorph.apply_symm_apply, C.mt_id] at h1 h2
    exact ⟨⟨A, Mt γ θ f.symm, h2.symm, h1.symm⟩, rfl⟩
  obtain ⟨i, j, hij, e⟩ : ∃ i j : ℕ, i < j ∧ A ^ i = A ^ j := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective fun k : ℕ => A ^ k := fun i j e => by
      rcases lt_trichotomy i j with h | h | h
      · exact absurd e (hcon i j h)
      · exact h
      · exact absurd e.symm (hcon j i h)
    exact infinite_range_of_injective hinj ((C.finite_mt a).subset (by
      rintro _ ⟨k, rfl⟩; exact hpow k))
  refine eq_one_of_pow (k := j - i) (by omega) h ?_
  have h1 : A ^ i * A ^ (j - i) = A ^ i * 1 := by
    rw [← pow_add, Nat.add_sub_cancel' hij.le, mul_one, e]
  exact (hunit.pow i).mul_left_cancel h1

/-- isomorphisms that respect the level structure, between structures that converge to `a`, do not
change the periods -/
lemma Coord.period_limit (C : Coord p₀ γ θ) {b c : ℕ → TranslationStructure S₀ p₀ κ}
    (hb : Conv b a) (hc : Conv c a) (h : ∀ n, IsoL (b n) (c n)) :
    ∃ n, ∀ j, (b n).pathPeriod (γ j) = (c n).pathPeriod (γ j) := by
  choose f hf hfL using h
  obtain ⟨f₀, hf₀, hcc⟩ := limit_aff hb hc hf (Ultrafilter.of atTop) (Ultrafilter.of_le atTop)
  obtain ⟨n, hn⟩ := (Filter.eventually_all.2 fun j =>
    same_of_limit hf hf₀ hcc (C.gens.adm j)).exists
  refine ⟨n, fun j => ?_⟩
  have hS : ∀ i j, fP (θ i) (fun t => f n (γ j t)) = fP (θ i) (fun t => f₀ (γ j t)) := fun i j =>
    (hn j).fP C.inj a ((C.gens.adm j).comp (hf n)).1 ((C.gens.adm j).comp hf₀).1 (C.dual.1 i)
  have h1 : Mt γ θ f₀ = 1 := C.mt_eq_one hf₀ fun i j => by
    obtain ⟨k, hk⟩ := hfL n _ (C.intg i) _ (C.gens.adm j)
    rw [hS, C.mt hf₀, C.dual.2] at hk
    refine ⟨k, ?_⟩
    rw [Matrix.sub_apply, Matrix.one_apply]
    have h2 : ((Mt γ θ f₀ i j - (if i = j then 1 else 0) : ℤ) : ℂ) = ((3 * k : ℤ) : ℂ) := by
      push_cast; rw [hk]; ring
    exact_mod_cast h2
  have hA := (C.gens.adm j).comp hf₀
  rw [← period_aff (hf n) (C.gens.adm j).1, hn j (c n), ← fP_cv,
    (C.expand hA).2 _ (isCl_cv _)]
  have h2 : ∀ i, fP (θ i) (fun t => f₀ (γ j t)) = if i = j then 1 else 0 := fun i => by
    rw [C.mt hf₀, h1, Matrix.one_apply]; push_cast; rfl
  simp only [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, fP_cv]

/-- **the linear families are injective near the centre** -/
theorem exists_injOn (C : Coord p₀ γ θ) (hB : LinFam a θ ε B) :
    ∃ ρ > 0, ρ ≤ ε ∧ InjOn (fun v => mkS (B v)) (ball 0 ρ) := by
  by_contra hcon
  push Not at hcon
  have hε := hB.pos
  let ρ : ℕ → ℝ := fun n => ε / ((n : ℝ) + 1)
  have hρ : ∀ n, 0 < ρ n := fun n => by positivity
  have hρε : ∀ n, ρ n ≤ ε := fun n => div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hρ0 : Tendsto ρ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ε
    simpa [ρ, div_eq_mul_inv] using this
  have h1 : ∀ n, ∃ v w : Fin d → ℂ, ‖v‖ < ρ n ∧ ‖w‖ < ρ n ∧ IsoL (B v) (B w) ∧ v ≠ w := fun n => by
    have h2 := hcon (ρ n) (hρ n) (hρε n)
    simp only [InjOn, not_forall] at h2
    obtain ⟨v, hv, w, hw, h3, h4⟩ := h2
    exact ⟨v, w, mem_ball_zero_iff.1 hv, mem_ball_zero_iff.1 hw, mkS_eq.1 h3, h4⟩
  choose v w hv hw hvw hne using h1
  have hv0 : Tendsto v atTop (𝓝 0) := squeeze_zero_norm (fun n => (hv n).le) hρ0
  have hw0 : Tendsto w atTop (𝓝 0) := squeeze_zero_norm (fun n => (hw n).le) hρ0
  have hvε := fun n => (hv n).trans_le (hρε n)
  have hwε := fun n => (hw n).trans_le (hρε n)
  obtain ⟨n, hn⟩ := C.period_limit (hB.conv_zero hvε hv0) (hB.conv_zero hwε hw0) hvw
  refine hne n (funext fun j => ?_)
  have h3 := hn j
  rw [C.dual.period C.gens hB (hvε n), C.dual.period C.gens hB (hwε n)] at h3
  exact add_left_cancel h3

/-- **period charts**: around the class of every structure `a` the relative periods along the
generators are a chart of the space.  In the chart the space is the linear family
`ω_a + ∑ v_i θ_i`, `‖v‖ < ρ` -/
theorem exists_chart (C : Coord p₀ γ θ) (a : TranslationStructure S₀ p₀ κ) :
    ∃ (e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)) (ε ρ : ℝ)
      (B : (Fin d → ℂ) → TranslationStructure S₀ p₀ κ), LinFam a θ ε B ∧ 0 < ρ ∧ ρ ≤ ε ∧
        e.source = (fun v => mkS (B v)) '' ball 0 ρ ∧ mkS a ∈ e.source ∧
          ∀ v ∈ ball 0 ρ, e (mkS (B v)) = fun j => (B v).pathPeriod (γ j) := by
  obtain ⟨ε, B, hB⟩ := exists_linFam C.inj a C.dual.1
  obtain ⟨ρ, hρ, hρε, hi⟩ := exists_injOn C hB
  have hbε : ∀ v ∈ ball (0 : Fin d → ℂ) ρ, ‖v‖ < ε := fun v hv =>
    (mem_ball_zero_iff.1 hv).trans_le hρε
  let P : PartialEquiv (Fin d → ℂ) (Sp p₀ κ) := hi.toPartialEquiv
  have hcont : ContinuousOn P P.source := continuousOn_iff_continuous_restrict.2
    (continuous_family (T := ball (0 : Fin d → ℂ) ρ)
      (hB.family continuous_subtypeVal fun t => hbε _ t.2))
  have hopen : IsOpenMap (P.source.domRestrict P) := fun W hW => by
    obtain ⟨W', hW', rfl⟩ := isOpen_induced_iff.1 hW
    have h1 := isOpen_lin C hB (isOpen_ball.inter hW') fun v hv => hbε v hv.1
    convert h1 using 1
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v, ⟨v.2, hv⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hv'⟩, rfl⟩; exact ⟨⟨v, hv⟩, hv', rfl⟩
  let F := OpenPartialHomeomorph.ofContinuousOpenRestrict P hcont hopen isOpen_ball
  let T : (Fin d → ℂ) ≃ₜ (Fin d → ℂ) := Homeomorph.addLeft fun j => a.pathPeriod (γ j)
  have hF : ∀ v, F v = mkS (B v) := fun v => rfl
  have h0 : (0 : Fin d → ℂ) ∈ ball (0 : Fin d → ℂ) ρ := mem_ball_self hρ
  have hs : (F.symm.trans T.toOpenPartialHomeomorph).source = (fun v => mkS (B v)) '' ball 0 ρ := by
    rw [OpenPartialHomeomorph.trans_source]
    simp only [Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    rfl
  refine ⟨F.symm.trans T.toOpenPartialHomeomorph, ε, ρ, B, hB, hρ, hρε, hs, ?_, fun v hv => ?_⟩
  · rw [hs]
    exact ⟨0, h0, mkS_eq.2 ((Iso₀.of_cv hB.cv_zero).isoL C.inj)⟩
  · change T (F.symm (mkS (B v))) = _
    rw [← hF, F.left_inv hv]
    funext j
    rw [C.dual.period C.gens hB (hbε v hv)]; rfl

/-- **the space is Hausdorff** -/
theorem t2Space (C : Coord p₀ γ θ) : T2Space (Sp p₀ κ) := by
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy => ?_
  by_contra hcon
  obtain ⟨a, rfl⟩ := mkS_surj x
  obtain ⟨a', rfl⟩ := mkS_surj y
  have key : ∀ a : TranslationStructure S₀ p₀ κ, (𝓝 (mkS a)).IsCountablyGenerated ∧
      ∀ z : ℕ → Sp p₀ κ, Tendsto z atTop (𝓝 (mkS a)) →
        ∃ b : ℕ → TranslationStructure S₀ p₀ κ, Conv b a ∧ ∀ᶠ n in atTop, mkS (b n) = z n := by
    intro a
    obtain ⟨e, ε, ρ, B, hB, hρ, hρε, hs, ha, he⟩ := exists_chart C a
    refine ⟨?_, fun z hz => ?_⟩
    · rw [← e.symm_map_nhds_eq ha]; infer_instance
    · have h1 : ∀ᶠ n in atTop, z n ∈ e.source := hz.eventually (e.open_source.mem_nhds ha)
      have h2 : ∀ᶠ n in atTop, ∃ v ∈ ball (0 : Fin d → ℂ) ρ, mkS (B v) = z n := by
        rw [hs] at h1; exact h1
      classical
      let v : ℕ → Fin d → ℂ := fun n =>
        if h : ∃ v ∈ ball (0 : Fin d → ℂ) ρ, mkS (B v) = z n then h.choose else 0
      have hvb : ∀ n, v n ∈ ball (0 : Fin d → ℂ) ρ := fun n => by
        by_cases h : ∃ v ∈ ball (0 : Fin d → ℂ) ρ, mkS (B v) = z n
        · simp only [v, h, ↓reduceDIte]; exact h.choose_spec.1
        · simp only [v, h, ↓reduceDIte]; exact mem_ball_self hρ
      have hvz : ∀ᶠ n in atTop, mkS (B (v n)) = z n := h2.mono fun n h => by
        simp only [v, h, ↓reduceDIte]; exact h.choose_spec.2
      have hvε : ∀ n, ‖v n‖ < ε := fun n => (mem_ball_zero_iff.1 (hvb n)).trans_le hρε
      have hB0 : mkS (B 0) = mkS a := mkS_eq.2 ((Iso₀.of_cv hB.cv_zero).isoL C.inj)
      have hv0 : Tendsto v atTop (𝓝 0) := by
        have h3 := ((e.continuousAt ha).tendsto.comp hz).congr' (hvz.mono fun n hn => by
          rw [Function.comp_apply, ← hn, he _ (hvb n)])
        have h4 : e (mkS a) = fun j => a.pathPeriod (γ j) := by
          rw [← hB0, he 0 (mem_ball_self hρ)]
          funext j
          rw [C.dual.period C.gens hB (by rw [norm_zero]; exact hB.pos)]; simp
        rw [h4] at h3
        refine tendsto_pi_nhds.2 fun j => ?_
        have h5 := (tendsto_pi_nhds.1 h3 j).sub_const (a.pathPeriod (γ j))
        rw [sub_self] at h5
        refine h5.congr fun n => ?_
        rw [C.dual.period C.gens hB (hvε n), add_sub_cancel_left]
      exact ⟨fun n => B (v n), hB.conv_zero hvε hv0, hvz⟩
  have hc1 := (key a).1
  have hc2 := (key a').1
  have hne : (𝓝 (mkS a) ⊓ 𝓝 (mkS a')).NeBot := ⟨fun h => hcon (disjoint_iff.2 h)⟩
  obtain ⟨z, hz⟩ := exists_seq_tendsto (𝓝 (mkS a) ⊓ 𝓝 (mkS a'))
  obtain ⟨b, hb, hbz⟩ := (key a).2 z (hz.mono_right inf_le_left)
  obtain ⟨b', hb', hbz'⟩ := (key a').2 z (hz.mono_right inf_le_right)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hbz.and hbz')
  have hs := tendsto_add_atTop_nat N
  have h1 : ∀ n, IsoL (b (n + N)) (b' (n + N)) := fun n => by
    obtain ⟨h1, h2⟩ := hN (n + N) (Nat.le_add_left N n)
    exact mkS_eq.1 (h1.trans h2.symm)
  choose f hf hfL using h1
  obtain ⟨f₀, hf₀, hcc⟩ := limit_aff (hb.subseq hs) (hb'.subseq hs) hf (Ultrafilter.of atTop)
    (Ultrafilter.of_le atTop)
  refine hxy (mkS_eq.2 ⟨f₀, hf₀, fun ξ hξ δ hδ => ?_⟩)
  obtain ⟨n, hn⟩ := (same_of_limit hf hf₀ hcc hδ).exists
  obtain ⟨k, hk⟩ := hfL n ξ hξ δ hδ
  exact ⟨k, by rw [← hk, hn.fP C.inj a (hδ.comp (hf n)).1 (hδ.comp hf₀).1 hξ.1]⟩

end Sat19
end RationalBilliards
