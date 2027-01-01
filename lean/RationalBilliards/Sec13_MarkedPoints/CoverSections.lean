/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.QuotientMapCharts
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible

/-!
# Section 13: sections of a cyclic triple cover, and covers with the same finite data

"A marked surface has only finitely many such covers, since there are finitely many homomorphisms
from the fundamental group of the punctured surface to `ℤ/3`" (tex 5190–5192).  Here the monodromy
is recorded on a finite cover of the punctured surface instead of on its fundamental group.

* `IsTripleCover.isCoveringMapOn`: the projection is a covering map off the obstacles;
* `Par D`: `D` is parametrized by a convex open set of the plane; then the cover has a section over
  `D` (`Par.exists_section`);
* `GoodCov`: a finite cover of the punctured surface by connected open sets such that the union of
  two that meet is contained in such a `D`;
* **`GoodCov.equiv`**: two cyclic triple covers with the same transition numbers are isomorphic.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped ENNReal Manifold MatrixGroups

namespace RationalBilliards
namespace Sec13

open Sat11Top Sat12Com Cx Sat13

set_option linter.unusedSectionVars false

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {α' : TranslationStructure T₀ q₀ (upOrder κ)} {α : TranslationStructure S₀ p₀ κ}
  {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀}

namespace IsTripleCover

lemma notMem_up (h : IsTripleCover α' α π τ) {x : T₀} (hx : π x ∉ range p₀) : x ∉ range q₀ := by
  rintro ⟨i, rfl⟩; exact hx ⟨i, (h.map_marked i).symm⟩

/-- the projection is a local homeomorphism off the obstacles -/
lemma isLocalHomeomorphOn (h : IsTripleCover α' α π τ) :
    IsLocalHomeomorphOn π (π ⁻¹' (range p₀)ᶜ) := by
  refine IsLocalHomeomorphOn.mk _ _ fun x hx => ?_
  have hx : x ∉ range q₀ := h.notMem_up hx
  obtain ⟨f, hf, hfd⟩ := isCl_cv α (π x)
  obtain ⟨e, he, he0, hed, hec, -⟩ := exists_flat_chart hf hfd fun v hv => cv_inj α (h.notMem hx) hv
  have hπ : Tendsto π (𝓝 x) (𝓝 (π x)) := h.continuous.tendsto x
  have hd : ∀ᶠ y in 𝓝 x, HD (fun y => e (π y)) (pul π (cv α) y) y := by
    filter_upwards [hπ.eventually (e.open_source.mem_nhds he)] with y hy
    exact (hed _ hy).comp (HD.of_contMDiffAt (h.c1 y))
  obtain ⟨e', he', he0', hed', -, -⟩ := exists_flat_chart (x := x)
    (f := fun y => e (π y)) (ω := pul π (cv α)) (hec.comp x (h.c1 x)) hd fun v hv => by
      refine h.dm_inj hx (cv_inj α (h.notMem hx) hv)
  have h1 := const_of_hd (f := e') (g := fun y => e (π y)) (η := pul π (cv α)) (x := x)
    (by filter_upwards [e'.open_source.mem_nhds he'] with y hy using hed' y hy) hd
  have hevc : ∀ᶠ y in 𝓝 x, e' y = e (π y) ∧ π y ∈ e.source := by
    filter_upwards [h1, hπ.eventually (e.open_source.mem_nhds he)] with y hy hys
    rw [he0', he0, sub_self] at hy
    exact ⟨sub_eq_zero.1 hy, hys⟩
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hevc
  let φ := (e'.trans e.symm).restrOpen O hOo
  have hφs : φ.source = (e'.trans e.symm).source ∩ O := (e'.trans e.symm).restrOpen_source O hOo
  refine ⟨φ, ?_, fun y hy => ?_⟩
  · rw [hφs, OpenPartialHomeomorph.trans_source]
    refine ⟨⟨he', ?_⟩, hxO⟩
    change e' x ∈ e.target
    rw [(hO x hxO).1]; exact e.map_source he
  · rw [hφs] at hy
    change π y = e.symm (e' y)
    rw [(hO y hy.2).1, e.left_inv (hO y hy.2).2]

theorem isCoveringMapOn (h : IsTripleCover α' α π τ) : IsCoveringMapOn π (range p₀)ᶜ :=
  IsCoveringMapOn.of_isLocalHomeomorphOn h.continuous h.isLocalHomeomorphOn

/-- the iterates of the deck transformation -/
lemma iter_pi (h : IsTripleCover α' α π τ) (k : ℕ) (x : T₀) : π (τ^[k] x) = π x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', h.map_deck, ih]

lemma iter_cont (_h : IsTripleCover α' α π τ) (k : ℕ) : Continuous (τ^[k]) :=
  τ.continuous.iterate k

lemma iter_three (h : IsTripleCover α' α π τ) (x : T₀) : τ^[3] x = x := h.deck.cube x

lemma iter_mod (h : IsTripleCover α' α π τ) (k : ℕ) (x : T₀) : τ^[k] x = τ^[k % 3] x := by
  conv_lhs => rw [← Nat.mod_add_div k 3]
  rw [Function.iterate_add_apply, Function.iterate_mul]
  congr 1
  have : (τ^[3]) = id := funext h.iter_three
  rw [this, Function.iterate_id]; rfl

lemma exists_iter (h : IsTripleCover α' α π τ) {x y : T₀} (hxy : π x = π y) :
    ∃ k < 3, y = τ^[k] x := by
  rcases (h.fibre x y).1 hxy with e | e | e
  · exact ⟨0, by norm_num, e⟩
  · exact ⟨1, by norm_num, e⟩
  · exact ⟨2, by norm_num, e⟩

lemma iter_inj (h : IsTripleCover α' α π τ) {x : T₀} (hx : π x ∉ range p₀) {k l : ℕ}
    (e : τ^[k] x = τ^[l] x) : k % 3 = l % 3 := by
  have hx' := h.notMem_up hx
  have h1 : τ x ≠ x := h.free x hx'
  have h2 : τ (τ x) ≠ x := fun e2 => h1 (by
    have := h.deck.cube x
    rw [e2] at this; exact this)
  have h3 : τ (τ x) ≠ τ x := fun e2 => h1 (τ.injective e2)
  rw [h.iter_mod k, h.iter_mod l] at e
  have hk := Nat.mod_lt k (show 0 < 3 by norm_num)
  have hl := Nat.mod_lt l (show 0 < 3 by norm_num)
  interval_cases k % 3 <;> interval_cases l % 3 <;> simp only [Function.iterate_succ,
    Function.iterate_zero, Function.comp_apply, id_eq] at e ⊢ <;>
    first | rfl | exact absurd e h1 | exact absurd e h2 | exact absurd e h3 |
      exact absurd e.symm h1 | exact absurd e.symm h2 | exact absurd e.symm h3

/-- **sections that agree at one point of a connected set agree on it** -/
lemma section_unique (h : IsTripleCover α' α π τ) {W : Set S₀} (hW : IsPreconnected W)
    (hWp : W ⊆ (range p₀)ᶜ) {σ₁ σ₂ : S₀ → T₀} (h₁ : ContinuousOn σ₁ W) (h₂ : ContinuousOn σ₂ W)
    (e₁ : ∀ s ∈ W, π (σ₁ s) = s) (e₂ : ∀ s ∈ W, π (σ₂ s) = s) {x : S₀} (hx : x ∈ W)
    (hxe : σ₁ x = σ₂ x) : ∀ s ∈ W, σ₁ s = σ₂ s := by
  have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.1 hW
  have c₁ : Continuous fun s : W => σ₁ s := h₁.restrict
  have c₂ : Continuous fun s : W => σ₂ s := h₂.restrict
  let K : ℕ → Set W := fun k => {s | σ₁ s = τ^[k] (σ₂ s)}
  have hK : ∀ k, IsClosed (K k) := fun k => isClosed_eq c₁ ((h.iter_cont k).comp c₂)
  have hcomp : (K 0)ᶜ = K 1 ∪ K 2 := by
    ext s
    have hne : ∀ {k l : ℕ}, σ₁ s = τ^[k] (σ₂ s) → σ₁ s = τ^[l] (σ₂ s) → k % 3 = l % 3 :=
      fun a b => h.iter_inj (by rw [e₂ s s.2]; exact hWp s.2) (a.symm.trans b)
    constructor
    · intro hs
      obtain ⟨k, hk, e⟩ := h.exists_iter ((e₂ s s.2).trans (e₁ s s.2).symm)
      interval_cases k
      · exact absurd e hs
      · exact Or.inl e
      · exact Or.inr e
    · rintro (hs | hs) h0
      · exact absurd (hne h0 hs) (by norm_num)
      · exact absurd (hne h0 hs) (by norm_num)
  have hclop : IsClopen (K 0) := ⟨hK 0, isClosed_compl_iff.1 (hcomp ▸ (hK 1).union (hK 2))⟩
  have huniv := hclop.eq_univ ⟨⟨x, hx⟩, hxe⟩
  intro s hs
  have : (⟨s, hs⟩ : W) ∈ K 0 := huniv ▸ mem_univ _
  exact this

/-- **a homeomorphism over the identity is an isomorphism** -/
theorem over_aff {α₁ α₂ : TranslationStructure T₀ q₀ (upOrder κ)} {π₁ π₂ : T₀ → S₀}
    {τ₁ τ₂ : T₀ ≃ₜ T₀} (h₁ : IsTripleCover α₁ α π₁ τ₁) (h₂ : IsTripleCover α₂ α π₂ τ₂)
    {F : T₀ ≃ₜ T₀} (hF : ∀ t, π₂ (F t) = π₁ t) : IsAffineHomeo α₁ α₂ 1 F := by
  have hsm : ∀ {β₁ β₂ : TranslationStructure T₀ q₀ (upOrder κ)} {ϖ₁ ϖ₂ : T₀ → S₀}
      {υ₁ υ₂ : T₀ ≃ₜ T₀}, IsTripleCover β₁ α ϖ₁ υ₁ → IsTripleCover β₂ α ϖ₂ υ₂ → ∀ {G : T₀ ≃ₜ T₀},
      (∀ t, ϖ₂ (G t) = ϖ₁ t) → ∀ t, t ∉ range q₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 G t := by
    intro β₁ β₂ ϖ₁ ϖ₂ υ₁ υ₂ k₁ k₂ G hG t ht
    have hs := k₁.notMem ht
    have hGt : G t ∉ range q₀ := k₂.notMem_up (by rw [hG]; exact hs)
    obtain ⟨σ, hσ0, hσc, hσ⟩ := k₂.exists_section hGt
    obtain ⟨φ, hφ, hφe⟩ := k₂.isLocalHomeomorphOn (G t) (by
      change ϖ₂ (G t) ∉ _; rw [hG]; exact hs)
    have hσt : Tendsto σ (𝓝 (ϖ₂ (G t))) (𝓝 (G t)) := by
      have := hσc.continuousAt.tendsto; rwa [hσ0] at this
    have hϖ : Tendsto ϖ₁ (𝓝 t) (𝓝 (ϖ₂ (G t))) := by rw [hG]; exact k₁.continuous.tendsto t
    refine ContMDiffAt.congr_of_eventuallyEq (f := fun t => σ (ϖ₁ t)) ?_ ?_
    · rw [hG] at hσc
      exact ContMDiffAt.comp t hσc (k₁.c1 t)
    · filter_upwards [(G.continuous.tendsto t).eventually (φ.open_source.mem_nhds hφ),
        (hσt.comp hϖ).eventually (φ.open_source.mem_nhds hφ), hϖ.eventually hσ] with u a1 a2 a3
      refine φ.injOn a1 a2 ?_
      rw [← hφe]
      exact (hG u).trans a3.symm
  have hFs : ∀ t, π₁ (F.symm t) = π₂ t := fun t => by rw [← hF, F.apply_symm_apply]
  refine ⟨fun i => h₂.fibre_marked i ?_, fun t ht => (hsm h₁ h₂ hF t ht).contMDiffWithinAt,
    fun t ht => (hsm h₂ h₁ hFs t ht).contMDiffWithinAt, fun t ht v => ?_⟩
  · rw [hF, h₁.map_marked]
  · rw [Matrix.one_mulVec]
    have d1 := (HD.of_contMDiffAt (h₂.c1 (F t))).comp (HD.of_contMDiffAt (hsm h₁ h₂ hF t ht))
    have d2 := (d1.congr (Eventually.of_forall fun t => (hF t).symm)).dm_eq
    have e1 := h₂.cv_eq (F t) (dm F t v)
    have e2 := h₁.cv_eq t v
    have e3 : ∀ s, s = π₁ t → cv α s (dm π₂ (F t) (dm F t v)) = cv α (π₁ t) (dm π₁ t v) := by
      rintro s rfl
      rw [d2]; rfl
    rw [e3 _ (hF t), e2] at e1
    have e4 : α₂.complexCovector (F t) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F t v) = α₁.complexCovector t v :=
      (mul_left_cancel₀ sqrt3_ne e1).symm
    rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def, e4]

end IsTripleCover

/-! ## Sections -/

/-- (D) `D` is parametrized by a convex open set of the plane, off the marked points -/
def Par (p₀ : Fin m → S₀) (D : Set S₀) : Prop :=
  ∃ (Q : Set ℂ) (G : ℂ → S₀) (L : S₀ → ℂ), IsOpen Q ∧ Convex ℝ Q ∧ ContinuousOn G Q ∧
    (∀ z ∈ Q, G z ∉ range p₀) ∧ ContinuousOn L D ∧ MapsTo L D Q ∧ ∀ s ∈ D, G (L s) = s

/-- **a triple cover has a section over `D` through every point above `D`** -/
theorem Par.exists_section {D : Set S₀} (hD : Par p₀ D) (h : IsTripleCover α' α π τ) {t : T₀}
    (ht : π t ∈ D) : ∃ σ : S₀ → T₀, ContinuousOn σ D ∧ (∀ s ∈ D, π (σ s) = s) ∧ σ (π t) = t := by
  classical
  obtain ⟨Q, G, L, hQo, hQc, hG, hGp, hL, hLQ, hGL⟩ := hD
  have hne : Q.Nonempty := ⟨_, hLQ ht⟩
  have : ContractibleSpace Q := hQc.contractibleSpace hne
  have : LocallyPathConnectedSpace Q := hQo.locallyPathConnectedSpace
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := h.isCoveringMapOn.existsUnique_continuousMap_lifts
    (f := ⟨fun z : Q => G z, hG.restrict⟩) (a₀ := ⟨L (π t), hLQ ht⟩) (e₀ := t)
    (hGL _ ht).symm fun z => hGp z z.2
  refine ⟨fun s => if hs : L s ∈ Q then F ⟨L s, hs⟩ else t, ?_, fun s hs => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun s : D => F ⟨L s, hLQ s.2⟩ :=
      F.continuous.comp (hL.restrict.subtype_mk _)
    refine h1.congr fun s => ?_
    simp only [restrict_apply, hLQ s.2, ↓reduceDIte]
  · simp only [hLQ hs, ↓reduceDIte]
    exact (congrFun hF _).trans (hGL s hs)
  · simp only [hLQ ht, ↓reduceDIte]
    exact hF0

/-! ## Finite data -/

/-- (D) a finite cover of the punctured surface by connected open sets such that two that meet are
together in a parametrized set -/
structure GoodCov (p₀ : Fin m → S₀) (I : Type) where
  W : I → Set S₀
  x : I → S₀
  open_ : ∀ i, IsOpen (W i)
  conn : ∀ i, IsPreconnected (W i)
  mem : ∀ i, x i ∈ W i
  sub : ∀ i, W i ⊆ (range p₀)ᶜ
  cover : ∀ s, s ∉ range p₀ → ∃ i, s ∈ W i
  par : ∀ i j, (W i ∩ W j).Nonempty → ∃ D, Par p₀ D ∧ W i ⊆ D ∧ W j ⊆ D

/-- (D) sections over the sets of the cover and their transition numbers -/
structure CovData {I : Type} (𝒲 : GoodCov p₀ I) (π : T₀ → S₀) (τ : T₀ ≃ₜ T₀)
    (d : I → I → ZMod 3) : Prop where
  ex : ∃ σ : I → S₀ → T₀, (∀ i, ContinuousOn (σ i) (𝒲.W i)) ∧ (∀ i, ∀ s ∈ 𝒲.W i, π (σ i s) = s) ∧
    ∀ i j, ∀ s ∈ 𝒲.W i, s ∈ 𝒲.W j → σ i s = τ^[(d i j).val] (σ j s)

theorem GoodCov.exists_data {I : Type} (𝒲 : GoodCov p₀ I) (h : IsTripleCover α' α π τ) :
    ∃ d, CovData 𝒲 π τ d := by
  classical
  choose e he using fun i => h.surjective (𝒲.x i)
  choose D hD hDi hDj using 𝒲.par
  have hii : ∀ i, (𝒲.W i ∩ 𝒲.W i).Nonempty := fun i => ⟨_, 𝒲.mem i, 𝒲.mem i⟩
  choose σ hσc hσ hσe using fun i j hij => (hD i j hij).exists_section h
    (t := e i) (by rw [he]; exact hDi i j hij (𝒲.mem i))
  have hσx : ∀ i j hij, σ i j hij (𝒲.x i) = e i := fun i j hij => by
    have := hσe i j hij; rwa [he] at this
  have hk : ∀ i j (hij : (𝒲.W i ∩ 𝒲.W j).Nonempty), ∃ k < 3, σ i j hij (𝒲.x j) = τ^[k] (e j) :=
    fun i j hij => h.exists_iter (by rw [he, hσ i j hij _ (hDj i j hij (𝒲.mem j))])
  choose k hk3 hk using hk
  refine ⟨fun i j => if hij : (𝒲.W i ∩ 𝒲.W j).Nonempty then (k i j hij : ZMod 3) else 0,
    fun i => σ i i (hii i), fun i => (hσc i i _).mono (hDi i i _),
    fun i s hs => hσ i i _ s (hDi i i _ hs), fun i j s hi hj => ?_⟩
  have hij : (𝒲.W i ∩ 𝒲.W j).Nonempty := ⟨s, hi, hj⟩
  have hv : ((k i j hij : ZMod 3)).val = k i j hij := ZMod.val_cast_of_lt (hk3 i j hij)
  simp only [hij, ↓reduceDIte, hv]
  have h1 := h.section_unique (𝒲.conn i) (𝒲.sub i) ((hσc i i (hii i)).mono (hDi i i _))
    ((hσc i j hij).mono (hDi i j hij)) (fun s hs => hσ i i _ s (hDi i i _ hs))
    (fun s hs => hσ i j _ s (hDi i j _ hs)) (𝒲.mem i) ((hσx i i _).trans (hσx i j _).symm) s hi
  have h2 := h.section_unique (𝒲.conn j) (𝒲.sub j) ((hσc i j hij).mono (hDj i j hij))
    ((h.iter_cont (k i j hij)).comp_continuousOn ((hσc j j (hii j)).mono (hDi j j _)))
    (fun s hs => hσ i j _ s (hDj i j _ hs))
    (fun s hs => (h.iter_pi _ _).trans (hσ j j _ s (hDi j j _ hs))) (𝒲.mem j)
    ((hk i j hij).trans (by rw [Function.comp_apply, hσx])) s hj
  exact h1.trans h2

/-- **covers with the same transition numbers are isomorphic** -/
theorem GoodCov.equiv {I : Type} (𝒲 : GoodCov p₀ I)
    {α₁ α₂ : TranslationStructure T₀ q₀ (upOrder κ)} {π₁ π₂ : T₀ → S₀} {τ₁ τ₂ : T₀ ≃ₜ T₀}
    (h₁ : IsTripleCover α₁ α π₁ τ₁) (h₂ : IsTripleCover α₂ α π₂ τ₂) {d : I → I → ZMod 3}
    (D₁ : CovData 𝒲 π₁ τ₁ d) (D₂ : CovData 𝒲 π₂ τ₂ d) : α₁.IsMarkedDiffeoEquiv α₂ := by
  classical
  obtain ⟨σ₁, c₁, e₁, g₁⟩ := D₁
  obtain ⟨σ₂, c₂, e₂, g₂⟩ := D₂
  let R : T₀ → T₀ → Prop := fun t u => ∃ i k, π₁ t ∈ 𝒲.W i ∧ t = τ₁^[k] (σ₁ i (π₁ t)) ∧
    u = τ₂^[k] (σ₂ i (π₁ t))
  have hRex : ∀ t, π₁ t ∉ range p₀ → ∃ u, R t u := fun t ht => by
    obtain ⟨i, hi⟩ := 𝒲.cover _ ht
    obtain ⟨k, -, hk⟩ := h₁.exists_iter (e₁ i _ hi)
    exact ⟨_, i, k, hi, hk, rfl⟩
  have hRu : ∀ {t u v}, R t u → R t v → u = v := by
    rintro t u v ⟨i, k, hi, hk, rfl⟩ ⟨j, l, hj, hl, rfl⟩
    have h3 := g₁ i j _ hi hj
    rw [h3, ← Function.iterate_add_apply] at hk
    have h4 : (k + (d i j).val) % 3 = l % 3 := h₁.iter_inj (x := σ₁ j (π₁ t))
      (by rw [e₁ j _ hj]; exact 𝒲.sub j hj) (hk.symm.trans hl)
    rw [g₂ i j _ hi hj, ← Function.iterate_add_apply, h₂.iter_mod, h4, ← h₂.iter_mod]
  let F : T₀ → T₀ := fun t => if ht : ∃ u, R t u then ht.choose else t
  have hFR : ∀ {t}, π₁ t ∉ range p₀ → R t (F t) := fun {t} ht => by
    have h3 := hRex t ht
    have h4 : F t = h3.choose := dif_pos h3
    rw [h4]; exact h3.choose_spec
  have hFm : ∀ i, F (q₀ i) = q₀ i := fun i => dif_neg (by
    rintro ⟨u, j, k, hj, -⟩
    exact 𝒲.sub j hj ⟨i, (h₁.map_marked i).symm⟩)
  have hFeq : ∀ {t i k}, π₁ t ∈ 𝒲.W i → t = τ₁^[k] (σ₁ i (π₁ t)) → F t = τ₂^[k] (σ₂ i (π₁ t)) :=
    fun {t i k} hi hk => hRu (hFR (𝒲.sub i hi)) ⟨i, k, hi, hk, rfl⟩
  have hFπ : ∀ t, π₂ (F t) = π₁ t := fun t => by
    by_cases ht : π₁ t ∈ range p₀
    · obtain ⟨i, hi⟩ := ht
      have := h₁.fibre_marked i hi.symm
      rw [this, hFm, h₁.map_marked, h₂.map_marked]
    · obtain ⟨i, k, hi, hk, hu⟩ := hFR ht
      rw [hu, h₂.iter_pi, e₂ i _ hi]
  have hFc : Continuous F := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    by_cases ht : π₁ t ∈ range p₀
    · obtain ⟨i, hi⟩ := ht
      obtain rfl := h₁.fibre_marked i hi.symm
      rw [ContinuousAt, hFm, tendsto_iff_ultrafilter]
      intro u hu
      obtain ⟨w, -, hw⟩ := isCompact_univ.ultrafilter_le_nhds (u.map F) (by simp)
      have h3 : Tendsto (fun t => π₂ (F t)) u (𝓝 (π₂ w)) := (h₂.continuous.tendsto w).comp hw
      have h4 : Tendsto (fun t => π₂ (F t)) u (𝓝 (p₀ i)) := by
        simp only [hFπ]
        have := (h₁.continuous.tendsto (q₀ i)).mono_left hu
        rwa [h₁.map_marked] at this
      rw [h₂.fibre_marked i (tendsto_nhds_unique h3 h4)] at hw
      exact hw
    · obtain ⟨i, k, hi, hk, -⟩ := hFR ht
      -- the points with the same number as `t`
      let O : Set T₀ := π₁ ⁻¹' 𝒲.W i
      have hO : IsOpen O := (𝒲.open_ i).preimage h₁.continuous
      have hsc : ContinuousOn (fun t => σ₁ i (π₁ t)) O :=
        (c₁ i).comp h₁.continuous.continuousOn fun t ht => ht
      have hne : ∀ l, l % 3 ≠ k % 3 → ∀ᶠ t' in 𝓝 t, t' ≠ τ₁^[l] (σ₁ i (π₁ t')) := by
        intro l hl
        have h3 : ContinuousAt (fun t' => τ₁^[l] (σ₁ i (π₁ t'))) t :=
          (h₁.iter_cont l).continuousAt.comp (hsc.continuousAt (hO.mem_nhds hi))
        have h4 : t ≠ τ₁^[l] (σ₁ i (π₁ t)) := fun h4 => hl
          (h₁.iter_inj (by rw [e₁ i _ hi]; exact ht) (h4.symm.trans hk))
        exact (continuousAt_id.prodMk h3).eventually_mem
          (isClosed_diagonal.isOpen_compl.mem_nhds h4)
      have hev : ∀ᶠ t' in 𝓝 t, F t' = τ₂^[k] (σ₂ i (π₁ t')) := by
        have h3 : ∀ᶠ t' in 𝓝 t, ∀ l : Fin 3, l.val % 3 ≠ k % 3 → t' ≠ τ₁^[l] (σ₁ i (π₁ t')) :=
          Filter.eventually_all.2 fun l => by
            by_cases hl : l.val % 3 = k % 3
            · exact Eventually.of_forall fun _ h => absurd hl h
            · exact (hne l hl).mono fun _ h _ => h
        filter_upwards [h3, hO.mem_nhds hi] with t' h4 h5
        obtain ⟨l, hl3, hl⟩ := h₁.exists_iter (e₁ i _ h5)
        have h6 : l % 3 = k % 3 := by
          by_contra h7; exact h4 ⟨l, hl3⟩ h7 hl
        rw [hFeq h5 hl, h₂.iter_mod, h6, ← h₂.iter_mod]
      refine ContinuousAt.congr ?_ (hev.mono fun _ h => h.symm)
      have hsc2 : ContinuousOn (fun t => σ₂ i (π₁ t)) O :=
        (c₂ i).comp h₁.continuous.continuousOn fun t ht => ht
      exact (h₂.iter_cont k).continuousAt.comp (hsc2.continuousAt (hO.mem_nhds hi))
  have hinj : Function.Injective F := by
    intro t t' hh
    have hπ : π₁ t = π₁ t' := by rw [← hFπ, hh, hFπ]
    by_cases ht : π₁ t ∈ range p₀
    · obtain ⟨i, hi⟩ := ht
      rw [h₁.fibre_marked i hi.symm, h₁.fibre_marked i (hπ.symm.trans hi.symm)]
    · obtain ⟨i, hi⟩ := 𝒲.cover _ ht
      obtain ⟨k, -, hk⟩ := h₁.exists_iter (e₁ i _ hi)
      obtain ⟨l, -, hl⟩ := h₁.exists_iter ((e₁ i _ hi).trans hπ)
      have h3 := hFeq hi hk
      have h4 := hFeq (hπ ▸ hi) (hπ ▸ hl)
      rw [hh, h4, ← hπ] at h3
      have h5 := h₂.iter_inj (by rw [e₂ i _ hi]; exact ht) h3
      rw [hk, h₁.iter_mod, ← h5, ← h₁.iter_mod, ← hl]
  have hsur : Function.Surjective F := by
    intro w
    by_cases hw : π₂ w ∈ range p₀
    · obtain ⟨i, hi⟩ := hw
      exact ⟨q₀ i, by rw [hFm, h₂.fibre_marked i hi.symm]⟩
    · obtain ⟨i, hi⟩ := 𝒲.cover _ hw
      obtain ⟨k, -, hk⟩ := h₂.exists_iter (e₂ i _ hi)
      have h3 : π₁ (τ₁^[k] (σ₁ i (π₂ w))) = π₂ w := (h₁.iter_pi _ _).trans (e₁ i _ hi)
      exact ⟨τ₁^[k] (σ₁ i (π₂ w)), (hFeq (k := k) (by rw [h3]; exact hi) (by rw [h3])).trans
        (by rw [h3]; exact hk.symm)⟩
  let F' : T₀ ≃ₜ T₀ := hFc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨hinj, hsur⟩)
  exact (IsTripleCover.over_aff h₁ h₂ (F := F') hFπ).isMarkedDiffeoEquiv

end Sec13
end RationalBilliards
