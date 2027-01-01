/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddlesFiniteCharge
import RationalBilliards.Sec13_MarkedPoints.CylindersOfTripleCover

/-!
# Saddle connections of a cyclic triple cover

Paper, Section 13 and Section 14.1: the cyclic triple cover `X̃ → X` is branched over all marked
points, totally ramified there, and its lengths are divided by `√3`.  So every saddle connection of
`X` has exactly three lifts, which are saddle connections of `X̃`, and every saddle connection of
`X̃` is one of these lifts:

* `exists_saddle_lift`: a saddle connection downstairs lifts through any point above an interior
  point;
* `Saddle.down`: the image of a saddle connection upstairs; `down_eq_iff`: two of them have the same
  image if and only if a deck transformation carries one to the other; `down_surjective`;
* **`sadCount_triple`**: `N^sc_X̃(L) = 3 N^sc_X(√3 L)`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Moduli Sat11Top Sat12Com Sat13 Sec13

set_option linter.unusedSectionVars false

/-- a surjection whose fibres have three elements, permuted by `T` -/
lemma encard_preimage_three {A B : Type*} {D : A → B} (hD : Function.Surjective D) (T : A → A)
    (hf : ∀ a a', D a = D a' ↔ a' = a ∨ a' = T a ∨ a' = T (T a))
    (h1 : ∀ a, T a ≠ a) (h2 : ∀ a, T (T a) ≠ a) (s : Set B) :
    (D ⁻¹' s).encard = 3 * s.encard := by
  obtain ⟨g, hg⟩ := hD.hasRightInverse
  have hTD : ∀ a, D (T a) = D a := fun a => ((hf a (T a)).2 (Or.inr (Or.inl rfl))).symm
  let F : Fin 3 × B → A := fun x => ![g x.2, T (g x.2), T (T (g x.2))] x.1
  have hF : ∀ x, D (F x) = x.2 := by
    rintro ⟨k, b⟩
    fin_cases k
    · exact hg b
    · exact (hTD _).trans (hg b)
    · exact (hTD _).trans ((hTD _).trans (hg b))
  have hinj : Function.Injective F := by
    rintro ⟨k, b⟩ ⟨k', b'⟩ e
    have hb : b = b' := by have := congrArg D e; rwa [hF, hF] at this
    subst hb
    have n1 := h1 (g b)
    have n2 := h2 (g b)
    have n3 := h1 (T (g b))
    fin_cases k <;> fin_cases k' <;>
      first
        | rfl
        | exact absurd e n1
        | exact absurd e n1.symm
        | exact absurd e n2
        | exact absurd e n2.symm
        | exact absurd e n3
        | exact absurd e n3.symm
  have himg : F '' (univ ×ˢ s) = D ⁻¹' s := by
    ext a
    constructor
    · rintro ⟨x, ⟨-, hx⟩, rfl⟩
      show D (F x) ∈ s
      rw [hF]; exact hx
    · intro ha
      rcases (hf (g (D a)) a).1 (hg (D a)) with h | h | h
      · exact ⟨(0, D a), ⟨mem_univ _, ha⟩, h.symm⟩
      · exact ⟨(1, D a), ⟨mem_univ _, ha⟩, h.symm⟩
      · exact ⟨(2, D a), ⟨mem_univ _, ha⟩, h.symm⟩
  rw [← himg, hinj.encard_image, encard_prod, encard_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  rfl

variable {T₀ S₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]
  [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {q₀ : Fin m → T₀} {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {α' : TranslationStructure T₀ q₀ (upOrder κ)} {α : TranslationStructure S₀ p₀ κ}
  {π : T₀ → S₀} {τ : T₀ ≃ₜ T₀}

/-- **a saddle connection downstairs lifts** through any point above its middle point: `π` is a
covering map off the marked points and totally ramified at them -/
theorem exists_saddle_lift (h : IsTripleCover α' α π τ) {γ : ℝ → S₀} {c : ℂ}
    (hγ : IsSaddleConnection α γ c) {y : T₀} (hy : π y = γ (1 / 2)) :
    ∃ γ' : ℝ → T₀, IsSaddleConnection α' γ' (((√3 : ℝ) : ℂ)⁻¹ * c) ∧ γ' (1 / 2) = y ∧
      ∀ t ∈ Icc (0 : ℝ) 1, π (γ' t) = γ t := by
  classical
  obtain ⟨𝓛', h𝓛'⟩ := exists_natural α'
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  obtain ⟨i, hi⟩ := hγ.left
  obtain ⟨j, hj⟩ := hγ.right
  have hI : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
  have : ContractibleSpace (Ioo (0 : ℝ) 1) := (convex_Ioo (0 : ℝ) 1).contractibleSpace ⟨_, hI⟩
  have hc : Continuous fun t : Ioo (0 : ℝ) 1 => γ t :=
    continuousOn_iff_continuous_domRestrict.1 (hγ.continuousOn.mono Ioo_subset_Icc_self)
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := (isCoveringMapOn_triple h).existsUnique_continuousMap_lifts
    ⟨fun t : Ioo (0 : ℝ) 1 => γ t, hc⟩ (a₀ := ⟨1 / 2, hI⟩) (e₀ := y) hy
    (fun t => hγ.interior t t.2)
  have hF' : ∀ t : Ioo (0 : ℝ) 1, π (F t) = γ t := fun t => congrFun hF t
  let γ' : ℝ → T₀ := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then F ⟨t, ht⟩ else
    if t ≤ 0 then q₀ i else q₀ j
  have g1 : ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), γ' t = F ⟨t, ht⟩ := fun t ht => by
    simp only [γ', ht, ↓reduceDIte]
  have g2 : γ' 0 = q₀ i := by simp [γ']
  have g3 : γ' 1 = q₀ j := by simp [γ']
  have hπ : ∀ t ∈ Icc (0 : ℝ) 1, π (γ' t) = γ t := fun t ht => by
    rcases ht.1.eq_or_lt with h0 | h0
    · rw [← h0, g2, h.map_marked, hi]
    rcases ht.2.eq_or_lt with h1 | h1
    · rw [h1, g3, h.map_marked, hj]
    · rw [g1 t ⟨h0, h1⟩, hF']
  have hcont : ∀ t ∈ Ioo (0 : ℝ) 1, ContinuousAt γ' t := fun t ht => by
    have h1 : ContinuousOn γ' (Ioo 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact F.continuous.congr fun s => (g1 s s.2).symm
    exact h1.continuousAt (isOpen_Ioo.mem_nhds ht)
  -- continuity at the ends
  have hend : ∀ (t : ℝ) (k : Fin m), t ∈ Icc (0 : ℝ) 1 → γ t = p₀ k → γ' t = q₀ k →
      ContinuousWithinAt γ' (Icc 0 1) t := fun t k ht h1 h2 N hN => by
    rw [h2] at hN
    have h3 := (hγ.continuousOn t ht).tendsto
    rw [h1] at h3
    change ∀ᶠ s in 𝓝[Icc 0 1] t, γ' s ∈ N
    filter_upwards [h3.eventually (h.eventually_over k hN), self_mem_nhdsWithin] with s h4 h5
    exact h4 _ (hπ s h5)
  refine ⟨γ', isSaddleConnection_of_sol h𝓛' (mul_ne_zero (inv_ne_zero sqrt3_ne) hγ.ne_zero)
    ⟨i, g2.symm⟩ ⟨j, g3.symm⟩ (fun t ht => ?_) fun t ht => ?_, (g1 _ hI).trans hF0, hπ⟩
  · rcases ht.1.eq_or_lt with h0 | h0
    · subst h0; exact hend 0 i ht hi.symm g2
    rcases ht.2.eq_or_lt with h1 | h1
    · subst h1; exact hend 1 j ht hj.symm g3
    · exact (hcont t ⟨h0, h1⟩).continuousWithinAt
  · have h1 : Sol 𝓛 (fun s => π (γ' s)) (fun t : ℝ => (t : ℂ) * c) t := by
      refine (hγ.sol h𝓛 ht).congr ?_
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hπ s ⟨hs.1.le, hs.2.le⟩
    exact (sol_up h h𝓛' h𝓛 (hcont t ht) h1).congr_coord 0
      (Eventually.of_forall fun s => by ring)

/-- (D) the image downstairs of a saddle connection upstairs -/
noncomputable def Saddle.down (h : IsTripleCover α' α π τ) (c : Saddle α') : Saddle α :=
  mkSaddle (h.saddle_down c.exists_param.choose_spec.1)

lemma sqrt3_pos : 0 < (√3 : ℝ) := Real.sqrt_pos.2 (by norm_num)

lemma Pos.mul_left {v : ℂ} (hv : Pos v) {r : ℝ} (hr : 0 < r) : Pos ((r : ℂ) * v) := by
  rcases hv with h | ⟨h1, h2⟩
  · exact Or.inl (by rw [Complex.im_ofReal_mul]; exact mul_pos hr h)
  · exact Or.inr ⟨by rw [Complex.im_ofReal_mul, h1, mul_zero],
      by rw [Complex.re_ofReal_mul]; exact mul_pos hr h2⟩

lemma Saddle.down_vec (h : IsTripleCover α' α π τ) (c : Saddle α') :
    (c.down h).vec = ((√3 : ℝ) : ℂ) * c.vec :=
  mkSaddle_vec_of_pos _ (c.pos.mul_left sqrt3_pos)

lemma Saddle.down_seg (h : IsTripleCover α' α π τ) (c : Saddle α') :
    (c.down h).seg = π '' c.seg := by
  conv_rhs => rw [c.exists_param.choose_spec.2]
  rw [Saddle.down, mkSaddle_seg, image_image]

/-- **every saddle connection downstairs is the image of one upstairs** -/
theorem Saddle.down_surjective (h : IsTripleCover α' α π τ) :
    Function.Surjective (Saddle.down h) := fun c => by
  obtain ⟨γ, hγ, hs⟩ := c.exists_param
  obtain ⟨y, hy⟩ := h.surjective (γ (1 / 2))
  obtain ⟨γ', hγ', -, hπ⟩ := exists_saddle_lift h hγ hy
  have hp : Pos (((√3 : ℝ) : ℂ)⁻¹ * c.vec) := by
    have := c.pos.mul_left (inv_pos.2 sqrt3_pos)
    rwa [Complex.ofReal_inv] at this
  refine ⟨mkSaddle hγ', Saddle.ext ?_ ?_⟩
  · rw [Saddle.down_vec, mkSaddle_vec_of_pos _ hp, mul_inv_cancel_left₀ sqrt3_ne]
  · rw [Saddle.down_seg, mkSaddle_seg, hs, image_image]
    exact image_congr fun t ht => hπ t ⟨ht.1.le, ht.2.le⟩

/-- the deck transformation on the saddle connections upstairs -/
lemma exists_deck_saddle (h : IsTripleCover α' α π τ) : ∃ T : Saddle α' → Saddle α',
    ∀ c, (T c).seg = τ '' c.seg ∧ (T c).vec = c.vec := by
  have h1 : IsAffineHomeo α' α' (1 : SL(2, ℝ)).val τ := by simpa using h.deck.aut
  choose T hT hT' using (sadEquiv_of_affine h1).exists_map
  refine ⟨T, fun c => ⟨hT c, (T c).pos.eq_of_pm c.pos ?_⟩⟩
  have := hT' c
  rwa [matActL_apply, matAct_one] at this

/-- **each saddle connection downstairs has exactly three lifts**, so
`N^sc_X̃(L) = 3 N^sc_X(√3 L)`: lengths upstairs are divided by `√3` -/
theorem sadCount_triple (h : IsTripleCover α' α π τ) (L : ℝ) :
    sadCount α' L = 3 * sadCount α (√3 * L) := by
  obtain ⟨T, hT⟩ := exists_deck_saddle h
  have hcube := h.deck.cube
  -- a point and its image under `τ` on one segment
  have key : ∀ (c : Saddle α') (x : T₀), x ∈ c.seg → τ x ∉ c.seg := fun c x hx hx' => by
    obtain ⟨γ, hγ, hs⟩ := c.exists_param
    rw [hs] at hx hx'
    obtain ⟨t, ht, rfl⟩ := hx
    obtain ⟨s, hs, e⟩ := hx'
    have h1 : π (γ s) = π (γ t) := by rw [e]; exact ((h.fibre _ _).2 (Or.inr (Or.inl rfl))).symm
    have h2 := ((h.saddle_down hγ).eqOn_of_eq (h.saddle_down hγ) hs ht h1).1
    rw [h2] at e
    exact h.free _ (hγ.interior t ht) e.symm
  have hT1 : ∀ c, T c ≠ c := fun c e => by
    obtain ⟨x, hx⟩ := c.nonempty_seg
    refine key c x hx ?_
    have := mem_image_of_mem τ hx
    rwa [← (hT c).1, e] at this
  have hT2 : ∀ c, T (T c) ≠ c := fun c e => by
    obtain ⟨x, hx⟩ := c.nonempty_seg
    have h1 := mem_image_of_mem τ (mem_image_of_mem τ hx)
    rw [← (hT c).1, ← (hT (T c)).1, e] at h1
    exact key c _ h1 (by rw [hcube]; exact hx)
  have hseg : ∀ c, π '' (τ '' c.seg) = π '' (c : Saddle α').seg := fun c => by
    rw [image_image]
    exact image_congr fun x _ => ((h.fibre _ _).2 (Or.inr (Or.inl rfl))).symm
  have hTd : ∀ c, Saddle.down h (T c) = Saddle.down h c := fun c =>
    Saddle.ext (by rw [Saddle.down_vec, Saddle.down_vec, (hT c).2])
      (by rw [Saddle.down_seg, Saddle.down_seg, (hT c).1, hseg])
  have hf : ∀ c c', Saddle.down h c = Saddle.down h c' ↔ c' = c ∨ c' = T c ∨ c' = T (T c) := by
    intro c c'
    constructor
    · intro e
      have hv : c'.vec = c.vec := by
        have := congrArg Saddle.vec e
        rw [Saddle.down_vec, Saddle.down_vec] at this
        exact (mul_left_cancel₀ sqrt3_ne this).symm
      obtain ⟨x, hx⟩ := c'.nonempty_seg
      have h1 : π x ∈ (Saddle.down h c).seg := by
        rw [e, Saddle.down_seg]; exact mem_image_of_mem π hx
      rw [Saddle.down_seg] at h1
      obtain ⟨y, hy, hyx⟩ := h1
      rcases (h.fibre y x).1 hyx with h2 | h2 | h2
      · exact Or.inl (Saddle.eq_of_mem hv hx (by rw [h2]; exact hy))
      · refine Or.inr (Or.inl (Saddle.eq_of_mem (hv.trans (hT c).2.symm) hx ?_))
        rw [h2, (hT c).1]; exact mem_image_of_mem τ hy
      · refine Or.inr (Or.inr (Saddle.eq_of_mem
          (hv.trans ((hT c).2.symm.trans (hT (T c)).2.symm)) hx ?_))
        rw [h2, (hT (T c)).1, (hT c).1]; exact mem_image_of_mem τ (mem_image_of_mem τ hy)
    · rintro (rfl | rfl | rfl)
      · rfl
      · exact (hTd c).symm
      · rw [hTd, hTd]
  rw [sadCount, sadCount, ← encard_preimage_three (Saddle.down_surjective h) T hf hT1 hT2]
  congr 1
  ext c
  show ‖c.vec‖ ≤ L ↔ ‖(Saddle.down h c).vec‖ ≤ √3 * L
  rw [Saddle.down_vec, norm_mul, Complex.norm_real, Real.norm_of_nonneg sqrt3_pos.le]
  exact (mul_le_mul_iff_right₀ sqrt3_pos).symm

/-- the count downstairs from the count upstairs: `N^sc_X(L) = ⅓ N^sc_X̃(L/√3)` -/
theorem three_mul_sadCount (h : IsTripleCover α' α π τ) (L : ℝ) :
    3 * sadCount α L = sadCount α' (L / √3) := by
  rw [sadCount_triple h, mul_div_cancel₀ _ sqrt3_pos.ne']

end Sat18Cnt
end RationalBilliards
