/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddleConnections
import RationalBilliards.Sec14_Billiards.CylindersSaddles
import RationalBilliards.Sec14_Billiards.CylindersOfStructure

/-!
# Saddle connections and isomorphisms of marked surfaces

The number `N^sc_X(L)` of saddle connections of length at most `L` (`sadCount`) depends only on the
marked translation surface, and an affine map with linear part `g` in `SL(2, ℝ)` carries saddle
connections to saddle connections and their holonomies `± v` to `± g v`.

* `IsSaddleConnection.neg`: the reversed segment;
* `mkSaddle`: the saddle connection, without orientation, of a parametrized one;
* `SadEquiv α β f L`: (D) the homeomorphism `f` carries the parametrized saddle connections of `α`
  to those of `β`, with linear part `L`; `SadEquiv.exists_equiv`: the bijection of the unoriented
  saddle connections;
* `Saddle.exists_equiv`: affine homeomorphisms; `sadCount_congr`: isomorphic structures;
  `sadCount_of_scale`: a change of all lengths by one factor.

No `sorry`, no axiom.
-/

open Set Filter Topology Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Moduli Sat11Top Sat12Com Sat13

set_option linter.unusedSectionVars false

lemma Pos.eq_of_pm {u w : ℂ} (hu : Pos u) (hw : Pos w) (h : u = w ∨ u = -w) : u = w := by
  rcases h with h | h
  · exact h
  · rw [h] at hu; exact absurd hu (not_pos_neg hw)

section One

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ}

/-- a saddle connection is a geodesic at every interior time -/
lemma _root_.RationalBilliards.IsSaddleConnection.geoAt {γ : ℝ → S₀} {c : ℂ}
    (h : IsSaddleConnection α γ c) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : Sat18.GeoAt α γ c t :=
  ⟨h.interior t ht, h.mdifferentiableAt t ht, h.velocity t ht⟩

/-- a saddle connection in the natural coordinates -/
lemma _root_.RationalBilliards.IsSaddleConnection.sol {𝓛 : FlatLoc S₀ (range p₀)}
    (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀} {c : ℂ} (h : IsSaddleConnection α γ c) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : Sol 𝓛 γ (fun t => (t : ℂ) * c) t :=
  sol_of_vel h𝓛 (h.mdifferentiableAt t ht).continuousAt (h.interior t ht) (by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using
      ⟨h.mdifferentiableAt s hs, h.velocity s hs⟩)

/-- a path that is a solution of the natural coordinates and joins marked points -/
lemma isSaddleConnection_of_sol {𝓛 : FlatLoc S₀ (range p₀)} (h𝓛 : IsNatural α 𝓛) {γ : ℝ → S₀}
    {c : ℂ} (hc : c ≠ 0) (h0 : γ 0 ∈ range p₀) (h1 : γ 1 ∈ range p₀)
    (hγ : ContinuousOn γ (Icc 0 1))
    (hs : ∀ t ∈ Ioo (0 : ℝ) 1, Sol 𝓛 γ (fun t => (t : ℂ) * c) t) : IsSaddleConnection α γ c :=
  ⟨hγ, h0, h1, fun t ht => (hs t ht).notMem, hc, fun t ht => (vel_of_sol h𝓛 (hs t ht)).1,
    fun t ht => (vel_of_sol h𝓛 (hs t ht)).2⟩

/-- **the reversed saddle connection** -/
lemma _root_.RationalBilliards.IsSaddleConnection.neg {γ : ℝ → S₀} {c : ℂ}
    (h : IsSaddleConnection α γ c) : IsSaddleConnection α (fun t => γ (1 - t)) (-c) := by
  have hI : ∀ t ∈ Ioo (0 : ℝ) 1, 1 - t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 - t) (-1) t := fun t =>
    (hasDerivAt_id t).const_sub 1
  refine ⟨h.continuousOn.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    by simpa using h.right, by simpa using h.left, fun t ht => h.interior _ (hI t ht),
    neg_ne_zero.2 h.ne_zero, fun t ht => ?_, fun t ht => ?_⟩
  · exact (h.mdifferentiableAt _ (hI t ht)).comp t (hd t).differentiableAt.mdifferentiableAt
  · show pathVelocity α (γ ∘ fun t => 1 - t) t = -c
    rw [velocity_comp α (h.mdifferentiableAt _ (hI t ht)) (hd t), h.velocity _ (hI t ht)]
    simp

omit [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
lemma image_reverse (γ : ℝ → S₀) :
    (fun t => γ (1 - t)) '' Ioo (0 : ℝ) 1 = γ '' Ioo (0 : ℝ) 1 := by
  ext x
  constructor <;> rintro ⟨t, ht, rfl⟩
  · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩
  · exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩

/-- (D) the saddle connection, without orientation, of a parametrized one -/
noncomputable def mkSaddle {γ : ℝ → S₀} {c : ℂ} (h : IsSaddleConnection α γ c) : Saddle α := by
  classical
  exact if hc : Pos c then ⟨(c, γ '' Ioo (0 : ℝ) 1), hc, γ, h, rfl⟩
    else ⟨(-c, γ '' Ioo (0 : ℝ) 1), (pos_or h.ne_zero).resolve_left hc, _, h.neg,
      (image_reverse γ).symm⟩

lemma mkSaddle_vec {γ : ℝ → S₀} {c : ℂ} (h : IsSaddleConnection α γ c) :
    (mkSaddle h).vec = c ∨ (mkSaddle h).vec = -c := by
  unfold mkSaddle
  by_cases hc : Pos c
  · simp only [hc, ↓reduceDIte]; exact Or.inl rfl
  · simp only [hc, ↓reduceDIte]; exact Or.inr rfl

lemma mkSaddle_vec_of_pos {γ : ℝ → S₀} {c : ℂ} (h : IsSaddleConnection α γ c) (hc : Pos c) :
    (mkSaddle h).vec = c := (mkSaddle h).pos.eq_of_pm hc (mkSaddle_vec h)

lemma mkSaddle_seg {γ : ℝ → S₀} {c : ℂ} (h : IsSaddleConnection α γ c) :
    (mkSaddle h).seg = γ '' Ioo (0 : ℝ) 1 := by
  unfold mkSaddle
  by_cases hc : Pos c
  · simp only [hc, ↓reduceDIte]; rfl
  · simp only [hc, ↓reduceDIte]; rfl

lemma norm_mkSaddle_vec {γ : ℝ → S₀} {c : ℂ} (h : IsSaddleConnection α γ c) :
    ‖(mkSaddle h).vec‖ = ‖c‖ := by
  rcases mkSaddle_vec h with h1 | h1 <;> rw [h1]
  exact norm_neg c

lemma Saddle.nonempty_seg (c : Saddle α) : c.seg.Nonempty := by
  obtain ⟨γ, -, h⟩ := c.exists_param
  exact ⟨γ (1 / 2), by rw [h]; exact mem_image_of_mem _ ⟨by norm_num, by norm_num⟩⟩

/-- the holonomy of a saddle connection is one of the vectors `V(α)` -/
lemma Saddle.vec_mem (c : Saddle α) : c.vec ∈ saddleHol α := by
  obtain ⟨γ, h, -⟩ := c.exists_param
  exact ⟨γ, h⟩

/-- there is a saddle connection if the set of lengths is not empty -/
lemma nonempty_saddle_of_lengths (h : (saddleLengths α).Nonempty) : Nonempty (Saddle α) := by
  obtain ⟨_, γ, c, h, -⟩ := h
  exact ⟨mkSaddle h⟩

/-- **two saddle connections with the same holonomy and a common interior point are equal**, with
their parametrizations -/
theorem _root_.RationalBilliards.IsSaddleConnection.eqOn_of_eq {γ γ' : ℝ → S₀} {c : ℂ}
    (h : IsSaddleConnection α γ c) (h' : IsSaddleConnection α γ' c) {t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (e : γ t = γ' t') :
    t = t' ∧ EqOn γ γ' (Ioo 0 1) := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  -- the later one started at a marked point at an interior time of the other
  have key : ∀ {γ γ' : ℝ → S₀} {t t' : ℝ}, IsSaddleConnection α γ c → IsSaddleConnection α γ' c →
      t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 → γ t = γ' t' → t ≤ t' →
      EqOn γ (fun s => γ' (s + (t' - t))) (Ioo 0 (1 - (t' - t))) := by
    intro γ γ' t t' h h' ht ht' e hle
    refine Sol.eqOn' (𝓛 := 𝓛) isPreconnected_Ioo (-((t' - t : ℝ) : ℂ) * c)
      (Φ := fun s : ℝ => (s : ℂ) * c) (Φ₂ := fun s : ℝ => ((s + (t' - t) : ℝ) : ℂ) * c)
      (fun s hs => h.sol h𝓛 ⟨hs.1, by linarith [hs.2]⟩) (fun s hs => ?_)
      (fun s => by push_cast; ring) (s₀ := t) ⟨ht.1, by linarith [ht'.2]⟩ (by simpa using e)
    exact Sol.comp (g := fun s : ℝ => s + (t' - t)) (t' := s)
      (h'.sol h𝓛 ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by fun_prop)
  have key2 : ∀ {γ γ' : ℝ → S₀} {t t' : ℝ}, IsSaddleConnection α γ c → IsSaddleConnection α γ' c →
      t ∈ Ioo (0 : ℝ) 1 → t' ∈ Ioo (0 : ℝ) 1 → γ t = γ' t' → ¬ t < t' := by
    intro γ γ' t t' h h' ht ht' e hlt
    have h1 := key h h' ht ht' e hlt.le
    set d := t' - t with hd
    have hd0 : 0 < d := sub_pos.2 hlt
    have hd1 : d < 1 := by linarith [ht'.2, ht.1]
    have a1 : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := by
      refine (h.continuousOn 0 (left_mem_Icc.2 zero_le_one)).tendsto.mono_left
        (nhdsWithin_le_iff.2 ?_)
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with s hs using ⟨hs.1.le, hs.2.le⟩
    have a2 : Tendsto (fun s => γ' (s + d)) (𝓝[>] 0) (𝓝 (γ' d)) := by
      have b1 : ContinuousAt γ' (0 + d) := by
        rw [zero_add]; exact (h'.mdifferentiableAt d ⟨hd0, hd1⟩).continuousAt
      have b2 : ContinuousAt (fun s : ℝ => s + d) 0 := by fun_prop
      have := (ContinuousAt.comp (f := fun s : ℝ => s + d) (g := γ') b1 b2).tendsto
      simp only [Function.comp_def, zero_add] at this
      exact this.mono_left nhdsWithin_le_nhds
    have a3 := tendsto_nhds_unique (a1.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - d by linarith)] with s hs using h1 hs)) a2
    exact h'.interior d ⟨hd0, hd1⟩ (a3 ▸ h.left)
  have ht0 : t = t' :=
    le_antisymm (not_lt.1 (key2 h' h ht' ht e.symm)) (not_lt.1 (key2 h h' ht ht' e))
  subst ht0
  refine ⟨rfl, fun s hs => ?_⟩
  have := key h h' ht ht' e le_rfl (x := s) (by simpa using hs)
  simpa using this

/-- two saddle connections with the same holonomy and a common point are equal -/
theorem Saddle.eq_of_mem {c c' : Saddle α} (hv : c.vec = c'.vec) {x : S₀} (hx : x ∈ c.seg)
    (hx' : x ∈ c'.seg) : c = c' := by
  obtain ⟨γ, h, hs⟩ := c.exists_param
  obtain ⟨γ', h', hs'⟩ := c'.exists_param
  rw [hs] at hx
  rw [hs'] at hx'
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨t', ht', e⟩ := hx'
  rw [← hv] at h'
  exact Saddle.ext hv (by rw [hs, hs']; exact image_congr (h.eqOn_of_eq h' ht ht' e.symm).2)

end One

/-! ### Transport -/

/-- (D) `matAct g` as a linear equivalence -/
noncomputable def matActL (g : SL(2, ℝ)) : ℂ ≃ₗ[ℝ] ℂ where
  toFun := matAct g
  invFun := matAct g⁻¹
  map_add' u v := by apply Complex.ext <;> simp [matAct] <;> ring
  map_smul' r u := by
    rw [Complex.real_smul, matAct_smul, RingHom.id_apply, Complex.real_smul]
  left_inv u := by rw [← matAct_mul, inv_mul_cancel, matAct_one]
  right_inv u := by rw [← matAct_mul, mul_inv_cancel, matAct_one]

lemma matActL_apply (g : SL(2, ℝ)) (u : ℂ) : matActL g u = matAct g u := rfl

/-- the numbers of short saddle connections agree if a bijection changes all lengths by `r` -/
lemma encard_saddle_eq {ι ι' : Type} {v : ι → ℂ} {v' : ι' → ℂ} (e : ι' ≃ ι) {r : ℝ} (hr : 0 < r)
    (h : ∀ c, ‖v' c‖ = r * ‖v (e c)‖) (L : ℝ) :
    {c | ‖v' c‖ ≤ r * L}.encard = {c | ‖v c‖ ≤ L}.encard := by
  have : e '' {c | ‖v' c‖ ≤ r * L} = {c | ‖v c‖ ≤ L} := by
    ext c
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hc' : ‖v' c‖ ≤ r * L := hc
      rw [h] at hc'
      exact le_of_mul_le_mul_left hc' hr
    · intro hc
      refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
      show ‖v' (e.symm c)‖ ≤ r * L
      rw [h, e.apply_symm_apply]
      exact mul_le_mul_of_nonneg_left hc hr.le
  rw [← this, e.injective.encard_image]

section Two

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {m' : ℕ}
  {q₀ : Fin m' → T₀} {κ' : Fin m' → ℕ}
  {α : TranslationStructure S₀ p₀ κ} {β : TranslationStructure T₀ q₀ κ'}

/-- (D) the homeomorphism `f` carries the saddle connections of `α` to those of `β`, and the
holonomies by the linear map `L` -/
structure SadEquiv (α : TranslationStructure S₀ p₀ κ) (β : TranslationStructure T₀ q₀ κ')
    (f : S₀ ≃ₜ T₀) (L : ℂ ≃ₗ[ℝ] ℂ) : Prop where
  map : ∀ γ c, IsSaddleConnection α γ c → IsSaddleConnection β (fun t => f (γ t)) (L c)
  inv : ∀ γ c, IsSaddleConnection β γ c →
    IsSaddleConnection α (fun t => f.symm (γ t)) (L.symm c)

/-- a homeomorphism that preserves the marked points and carries geodesics to geodesics carries
saddle connections to saddle connections -/
lemma sadConn_map {f : S₀ → T₀} (hf : Continuous f) (hm : ∀ x ∈ range p₀, f x ∈ range q₀)
    {L : ℂ → ℂ} (hL : ∀ c, c ≠ 0 → L c ≠ 0) {γ : ℝ → S₀} {c : ℂ}
    (h : ∀ t, Sat18.GeoAt α γ c t → Sat18.GeoAt β (fun t => f (γ t)) (L c) t)
    (hγ : IsSaddleConnection α γ c) : IsSaddleConnection β (fun t => f (γ t)) (L c) where
  continuousOn := hf.comp_continuousOn hγ.continuousOn
  left := hm _ hγ.left
  right := hm _ hγ.right
  interior t ht := (h t (hγ.geoAt ht)).avoid
  ne_zero := hL c hγ.ne_zero
  mdifferentiableAt t ht := (h t (hγ.geoAt ht)).diff
  velocity t ht := (h t (hγ.geoAt ht)).vel

namespace SadEquiv

variable {f : S₀ ≃ₜ T₀} {L : ℂ ≃ₗ[ℝ] ℂ}

lemma symm (h : SadEquiv α β f L) : SadEquiv β α f.symm L.symm := ⟨h.inv, h.map⟩

/-- one direction: the image of a saddle connection -/
lemma exists_map (h : SadEquiv α β f L) (c : Saddle α) : ∃ c' : Saddle β,
    c'.seg = f '' c.seg ∧ (c'.vec = L c.vec ∨ c'.vec = -L c.vec) := by
  obtain ⟨γ, hγ, hs⟩ := c.exists_param
  exact ⟨mkSaddle (h.map _ _ hγ), by rw [mkSaddle_seg, hs, image_image], mkSaddle_vec _⟩

/-- **the saddle connections of `β` are the images of those of `α`**, with holonomies `± L v` -/
theorem exists_equiv (h : SadEquiv α β f L) : ∃ e : Saddle β ≃ Saddle α,
    ∀ c, c.seg = f '' (e c).seg ∧ (c.vec = L (e c).vec ∨ c.vec = -L (e c).vec) := by
  choose F hF1 hF2 using h.exists_map
  choose G hG1 hG2 using h.symm.exists_map
  refine ⟨⟨G, F, fun c => Saddle.ext ((F (G c)).pos.eq_of_pm c.pos ?_) ?_,
    fun c => Saddle.ext ((G (F c)).pos.eq_of_pm c.pos ?_) ?_⟩, fun c => ⟨?_, ?_⟩⟩
  · rcases hF2 (G c) with h1 | h1 <;> rcases hG2 c with h2 | h2 <;> rw [h1, h2] <;> simp
  · rw [hF1, hG1, ← image_comp]; simp
  · rcases hG2 (F c) with h1 | h1 <;> rcases hF2 c with h2 | h2 <;> rw [h1, h2] <;> simp
  · rw [hG1, hF1, ← image_comp]; simp
  · show c.seg = f '' (G c).seg
    rw [hG1, ← image_comp]; simp
  · show c.vec = L (G c).vec ∨ c.vec = -L (G c).vec
    rcases hG2 c with h2 | h2 <;> rw [h2] <;> simp

/-- the count changes by the scale of the linear part -/
theorem sadCount_eq (h : SadEquiv α β f L) {r : ℝ} (hr : 0 < r) (hL : ∀ v, ‖L v‖ = r * ‖v‖)
    (R : ℝ) : sadCount β (r * R) = sadCount α R := by
  obtain ⟨e, he⟩ := h.exists_equiv
  refine encard_saddle_eq e hr (fun c => ?_) R
  rcases (he c).2 with h1 | h1 <;> rw [h1]
  · exact hL _
  · rw [norm_neg]; exact hL _

/-- isomorphic surfaces have the same number of saddle connections of length at most `R` -/
theorem sadCount_eq_one (h : SadEquiv α β f (LinearEquiv.refl ℝ ℂ)) (R : ℝ) :
    sadCount β R = sadCount α R := by
  have := h.sadCount_eq one_pos (fun v => by simp) R
  rwa [one_mul] at this

end SadEquiv

/-- (D) the multiplication by a positive number -/
noncomputable def scaleL {r : ℝ} (hr : 0 < r) : ℂ ≃ₗ[ℝ] ℂ :=
  LinearEquiv.smulOfNeZero ℝ ℂ r hr.ne'

lemma scaleL_apply {r : ℝ} (hr : 0 < r) (v : ℂ) : scaleL hr v = (r : ℂ) * v := by
  simp [scaleL]

lemma scaleL_symm_apply {r : ℝ} (hr : 0 < r) (v : ℂ) :
    (scaleL hr).symm v = ((r⁻¹ : ℝ) : ℂ) * v := by
  rw [LinearEquiv.symm_apply_eq, scaleL_apply, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]

end Two

section Affine

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α β : TranslationStructure S₀ p₀ κ}

lemma sadEquiv_of_affine {g : SL(2, ℝ)} {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β g.val f) :
    SadEquiv α β f (matActL g) :=
  ⟨fun _ _ hγ => hγ.affine h (isUnit_det g),
    fun _ _ hγ => hγ.affine (affine_symm h) (isUnit_det g⁻¹)⟩

/-- **the saddle connections of `g X` are the images of those of `X`, with holonomies `± g v`** -/
theorem Saddle.exists_equiv {g : SL(2, ℝ)} {f : S₀ ≃ₜ S₀} (h : IsAffineHomeo α β g.val f) :
    ∃ e : Saddle β ≃ Saddle α, ∀ c, c.seg = f '' (e c).seg ∧
      (c.vec = matAct g (e c).vec ∨ c.vec = -matAct g (e c).vec) :=
  (sadEquiv_of_affine h).exists_equiv

/-- the saddle connections of isomorphic structures -/
lemma exists_saddle_equiv (h : α.IsMarkedDiffeoEquiv β) : ∃ e : Saddle α ≃ Saddle β,
    ∀ c, c.vec = (e c).vec := by
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  obtain ⟨e, he⟩ := Saddle.exists_equiv (g := 1) (f := f) (by simpa using hf)
  refine ⟨e.symm, fun c => ?_⟩
  have h1 := (he (e.symm c)).2
  rw [e.apply_symm_apply, matAct_one] at h1
  exact ((e.symm c).pos.eq_of_pm c.pos h1).symm

/-- **the count depends only on the marked translation surface** -/
theorem sadCount_congr (h : α.IsMarkedDiffeoEquiv β) (L : ℝ) : sadCount α L = sadCount β L := by
  obtain ⟨e, he⟩ := exists_saddle_equiv h
  have := encard_saddle_eq (v := Saddle.vec (α := β)) (v' := Saddle.vec (α := α)) e one_pos
    (fun c => by rw [he c, one_mul]) L
  rwa [one_mul] at this

/-- **the count after a change of all lengths by the factor `r`** (the form is multiplied by
`r`) -/
theorem sadCount_of_scale {r : ℝ} (hr : 0 < r)
    (h : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      β.complexCovector x v = (r : ℂ) * α.complexCovector x v) (R : ℝ) :
    sadCount β (r * R) = sadCount α R := by
  have key : ∀ {α β : TranslationStructure S₀ p₀ κ} {r : ℝ}, r ≠ 0 →
      (∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        β.complexCovector x v = (r : ℂ) * α.complexCovector x v) → ∀ γ c,
      IsSaddleConnection α γ c → IsSaddleConnection β γ ((r : ℂ) * c) := fun hr h γ c hγ =>
    ⟨hγ.continuousOn, hγ.left, hγ.right, hγ.interior,
      mul_ne_zero (by exact_mod_cast hr) hγ.ne_zero, hγ.mdifferentiableAt, fun t ht => by
        rw [← hγ.velocity t ht]; exact h _ _⟩
  have hE : SadEquiv α β (Homeomorph.refl S₀) (scaleL hr) := by
    refine ⟨fun γ c hγ => ?_, fun γ c hγ => ?_⟩
    · rw [scaleL_apply]; exact key hr.ne' h γ c hγ
    · rw [scaleL_symm_apply]
      refine key (inv_ne_zero hr.ne') (fun x v => ?_) γ c hγ
      rw [h, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
  refine hE.sadCount_eq hr (fun v => ?_) R
  rw [scaleL_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]

end Affine

end Sat18Cnt
end RationalBilliards
