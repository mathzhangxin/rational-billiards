/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddlesAlongSides
import RationalBilliards.Sec14_Billiards.GeneralizedDiagonals
import RationalBilliards.Sec14_Billiards.PolygonConstant

/-!
# The saddle connections of the unfolding and the generalized diagonals of the table

* `orSaddles α L`: (D) the saddle connections of `α` of length at most `L`, with orientation;
  `encard_orSaddles`: there are twice as many as without orientation;
* `Laid.orSaddles_near`: for a surface glued from polygonal pieces, the saddle connections with
  orientation are the trajectories from corner to corner, up to the finitely many saddle connections
  that run along sides;
* `Laid.sadCount_lt_top`: finitely many saddle connections of bounded length;
* `sadCount_scaled`: the count for the form `r ω`;
* **`Table.diagonal_unfolding`**: `D_Q(R)` is finite and `D_Q(R) = |G_Q|⁻¹ N^sc(R) + O_Q(1)`, for
  the unfolding of `Q` before the normalization of the area.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat18Cnt

open PolySystem Sat18 Moduli

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ} {s : ℝ} {ι : Type*}
  {P : PolySystem ι}

/-! ### Saddle connections with orientation -/

/-- (D) the saddle connections of length at most `L` with orientation: the holonomy and the open
segment -/
def orSaddles (α : TranslationStructure S₀ p₀ κ) (L : ℝ) : Set (ℂ × Set S₀) :=
  {c | (∃ γ, IsSaddleConnection α γ c.1 ∧ c.2 = γ '' Ioo (0 : ℝ) 1) ∧ ‖c.1‖ ≤ L}

/-- **each saddle connection has two orientations** -/
theorem encard_orSaddles (α : TranslationStructure S₀ p₀ κ) (L : ℝ) :
    (orSaddles α L).encard = 2 * sadCount α L := by
  set A : Set (ℂ × Set S₀) := {c ∈ orSaddles α L | Pos c.1} with hA
  set f : ℂ × Set S₀ → ℂ × Set S₀ := fun c => (-c.1, c.2) with hf
  have hrev : ∀ c ∈ orSaddles α L, f c ∈ orSaddles α L := by
    rintro ⟨v, S⟩ ⟨⟨γ, h1, h2⟩, h3⟩
    exact ⟨⟨_, h1.reverse, h2.trans (image_one_sub γ).symm⟩, by
      show ‖-v‖ ≤ L; rw [norm_neg]; exact h3⟩
  have hfi : Function.Injective f := by
    rintro ⟨v, S⟩ ⟨v', S'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (neg_injective h1) h2
  have h1 : orSaddles α L = A ∪ f '' A := by
    ext ⟨v, S⟩
    constructor
    · intro h
      obtain ⟨⟨γ, h1, -⟩, -⟩ := id h
      rcases pos_or h1.ne_zero with hv | hv
      · exact Or.inl ⟨h, hv⟩
      · exact Or.inr ⟨(-v, S), ⟨hrev _ h, hv⟩, by simp [hf]⟩
    · rintro (h | ⟨c, h, h2⟩)
      · exact h.1
      · rw [← h2]; exact hrev _ h.1
  have h2 : Disjoint A (f '' A) := by
    refine disjoint_left.2 ?_
    rintro _ h ⟨c, h', rfl⟩
    exact not_pos_neg h'.2 h.2
  have h3 : A = (fun c : Saddle α => c.1) '' {c : Saddle α | ‖c.vec‖ ≤ L} := by
    ext ⟨v, S⟩
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨(v, S), h3, h1⟩, h2, rfl⟩
    · rintro ⟨⟨c, h1, h2⟩, h3, rfl⟩; exact ⟨⟨h2, h3⟩, h1⟩
  have h4 : Function.Injective fun c : Saddle α => c.1 := fun _ _ h => Subtype.ext h
  rw [h1, encard_union_eq h2, hfi.encard_image, ← two_mul, h3, h4.encard_image, sadCount]

/-! ### Trajectories from corner to corner -/

namespace Laid

variable (H : Laid P α s)

/-- (D) the saddle connection of a trajectory from corner to corner that starts in the state `c` -/
def SaddleOf (c : State ι) (q : ℂ × Set S₀) : Prop :=
  ∃ k x ℓ γ, P.IsConn c k x ℓ ∧ IsSaddleConnection α γ q.1 ∧ q.1 = ℓ * (s • c.vel) ∧
    q.2 = γ '' Ioo (0 : ℝ) 1 ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t / ℓ ∈ Ioo (0 : ℝ) 1 ∧ c.pos + t • c.vel ∈ P.piece c.piece ∧
      γ (t / ℓ) = H.Φ c.piece (c.pos + t • c.vel)

variable {H}

lemma near_start {c x : State ι} {k : ℕ} {ℓ : ℝ} (h : P.IsConn c k x ℓ) (hℓ : 0 < ℓ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t / ℓ ∈ Ioo (0 : ℝ) 1 ∧ c.pos + t • c.vel ∈ P.piece c.piece := by
  filter_upwards [Ioo_mem_nhdsGT h.enter, Ioo_mem_nhdsGT hℓ] with t h1 h2
  exact ⟨⟨div_pos h2.1 hℓ, (div_lt_one hℓ).2 h2.2⟩, mem_piece_of_lt_hitTime c h1.1 h1.2⟩

variable (H) in
lemma exists_saddleOf (hM : ∀ i, P.marked i = ∅) {c x : State ι} {k : ℕ} {ℓ : ℝ}
    (h : P.IsConn c k x ℓ) : 0 < ℓ ∧ ∃ q, H.SaddleOf c q ∧ ‖q.1‖ = s * ℓ := by
  obtain ⟨hℓ, γ, h1, h2⟩ := H.exists_saddle hM h
  refine ⟨hℓ, (_, γ '' Ioo (0 : ℝ) 1), ⟨k, x, ℓ, γ, h, h1, rfl, rfl, ?_⟩, ?_⟩
  · filter_upwards [near_start h hℓ, Ioo_mem_nhdsGT h.enter] with t h3 h4
    exact ⟨h3.1, h3.2, h2 t h4⟩
  · show ‖(ℓ : ℂ) * (s • c.vel)‖ = _
    rw [norm_mul, norm_smul, h.norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hℓ.le,
      Real.norm_of_nonneg H.pos.le, mul_comm]

/-- the saddle connection determines the trajectory -/
lemma SaddleOf.inj (hM : ∀ i, P.marked i = ∅) {c c' : State ι} {q : ℂ × Set S₀}
    (h : H.SaddleOf c q) (h' : H.SaddleOf c' q) : c = c' := by
  obtain ⟨k, x, ℓ, γ, a1, a2, a3, a4, a5⟩ := h
  obtain ⟨k', x', ℓ', γ', b1, b2, b3, b4, b5⟩ := h'
  have hs := H.pos
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  obtain ⟨hℓ, -⟩ := H.exists_saddle hM a1
  obtain ⟨hℓ', -⟩ := H.exists_saddle hM b1
  have h1 : (ℓ : ℂ) * (s • c.vel) = ℓ' * (s • c'.vel) := a3.symm.trans b3
  have h2 : ℓ = ℓ' := by
    have := congrArg norm h1
    rw [norm_mul, norm_mul, norm_smul, norm_smul, a1.norm, b1.norm, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hℓ.le, Real.norm_of_nonneg hℓ'.le] at this
    exact mul_right_cancel₀ (mul_ne_zero (norm_ne_zero_iff.2 hs.ne') one_ne_zero) this
  subst h2
  have h3 : c.vel = c'.vel :=
    smul_right_injective ℂ hs.ne' (mul_left_cancel₀ (by exact_mod_cast hℓ.ne') h1)
  have h4 := saddle_param_unique a2 b2 (a4.symm.trans b4)
  have : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
  obtain ⟨t, ⟨c1, c2, c3⟩, d1, d2, d3⟩ := (a5.and b5).exists
  obtain ⟨e1, e2⟩ := H.inj _ _ _ ⟨c2, by rw [hM]; simp⟩ _ ⟨d2, by rw [hM]; simp⟩
    (c3.symm.trans ((h4 c1).trans d3))
  rw [h3] at e2
  exact State.ext e1 (add_right_cancel e2) h3

include H in
/-- **for a surface glued from polygonal pieces**: the saddle connections of length at most `L` with
orientation are finite in number, and up to a bounded number they are the trajectories from corner
to corner of length at most `L / s` -/
theorem orSaddles_near [Finite ι] (hM : ∀ i, P.marked i = ∅) :
    (∀ L, (orSaddles α L).Finite) ∧ ∃ K : ℕ, ∀ L,
      {c : State ι | ∃ k x ℓ, P.IsConn c k x ℓ ∧ ℓ ≤ L / s}.ncard ≤ (orSaddles α L).ncard ∧
      (orSaddles α L).ncard ≤
        {c : State ι | ∃ k x ℓ, P.IsConn c k x ℓ ∧ ℓ ≤ L / s}.ncard + K := by
  classical
  have hs := H.pos
  set B := {c : ℂ × Set S₀ | ∃ σ, IsSaddleConnection α σ c.1 ∧ c.2 = σ '' Ioo (0 : ℝ) 1 ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, ∀ i, ∀ z ∈ P.piece i, σ r ≠ H.Φ i z} with hB
  have hBf : B.Finite := H.finite_along hM
  set C : ℝ → Set (State ι) := fun L => {c | ∃ k x ℓ, P.IsConn c k x ℓ ∧ ℓ ≤ L / s} with hC
  have hCf : ∀ L, (C L).Finite := fun L => finite_isConn H.glued hM _
  have hex : ∀ c : State ι, ∃ q, (∃ k x ℓ, P.IsConn c k x ℓ) → H.SaddleOf c q := fun c => by
    by_cases h : ∃ k x ℓ, P.IsConn c k x ℓ
    · obtain ⟨k, x, ℓ, h⟩ := h
      obtain ⟨-, q, hq, -⟩ := H.exists_saddleOf hM h
      exact ⟨q, fun _ => hq⟩
    · exact ⟨(0, ∅), fun h' => absurd h' h⟩
  choose F hF using hex
  have hFC : ∀ L, ∀ c ∈ C L, H.SaddleOf c (F c) := fun L c ⟨k, x, ℓ, h, _⟩ => hF c ⟨k, x, ℓ, h⟩
  have hinj : ∀ L, InjOn F (C L) := fun L c hc c' hc' h =>
    SaddleOf.inj hM (hFC L c hc) (by rw [h]; exact hFC L c' hc')
  -- the saddle connections of the trajectories
  have hsub : ∀ L, F '' C L ⊆ orSaddles α L := by
    rintro L _ ⟨c, hc, rfl⟩
    obtain ⟨k, x, ℓ, h, hL⟩ := id hc
    obtain ⟨k', x', ℓ', γ, a1, a2, a3, a4, a5⟩ := hFC L c hc
    obtain ⟨-, -, rfl⟩ := h.unique H.glued.wellFormed hM a1
    obtain ⟨hℓ, -⟩ := H.exists_saddle hM h
    refine ⟨⟨γ, a2, a4⟩, ?_⟩
    rw [a3, norm_mul, norm_smul, h.norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hℓ.le,
      Real.norm_of_nonneg hs.le]
    exact (le_div_iff₀ hs).1 hL
  have hcov : ∀ L, orSaddles α L ⊆ F '' C L ∪ B := by
    rintro L ⟨v, S⟩ ⟨⟨σ, h1, h2⟩, h3⟩
    by_cases hout : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ i, ∀ z ∈ P.piece i, σ r ≠ H.Φ i z
    · exact Or.inr ⟨σ, h1, h2, hout⟩
    push Not at hout
    obtain ⟨r, hr, i, z, hz, hrz⟩ := hout
    obtain ⟨c, k, x, ℓ, b1, b2, b3⟩ := H.exists_isConn hM h1 hr hz hrz
    obtain ⟨hℓ, -⟩ := H.exists_saddle hM b1
    have h4 : ℓ ≤ L / s := by
      rw [le_div_iff₀ hs]
      have h5 : ‖v‖ = ℓ * s := by
        rw [show v = _ from b2, norm_mul, norm_smul, b1.norm, mul_one, Complex.norm_real,
          Real.norm_of_nonneg hℓ.le, Real.norm_of_nonneg hs.le]
      rw [← h5]; exact h3
    refine Or.inl ⟨c, ⟨k, x, ℓ, b1, h4⟩, ?_⟩
    obtain ⟨k', x', ℓ', γ, a1, a2, a3, a4, a5⟩ := hF c ⟨k, x, ℓ, b1⟩
    obtain ⟨-, -, rfl⟩ := b1.unique H.glued.wellFormed hM a1
    have hv : (F c).1 = v := a3.trans b2.symm
    rw [hv] at a2
    have : (𝓝[>] (0 : ℝ)).NeBot := inferInstance
    obtain ⟨t, ⟨c1, -, c3⟩, d3⟩ := (a5.and b3).exists
    have h5 := saddle_eqOn a2 h1 c1 c1 (c3.trans d3.symm)
    exact Prod.ext hv (by rw [a4, show (v, S).2 = _ from h2]; exact h5.image_eq)
  have hfin : ∀ L, (orSaddles α L).Finite := fun L =>
    (((hCf L).image F).union hBf).subset (hcov L)
  refine ⟨hfin, B.ncard, fun L => ⟨?_, ?_⟩⟩
  · rw [← (hinj L).ncard_image]; exact ncard_le_ncard (hsub L) (hfin L)
  · refine (ncard_le_ncard (hcov L) (((hCf L).image F).union hBf)).trans
      ((ncard_union_le _ _).trans ?_)
    rw [(hinj L).ncard_image]

include H in
/-- **finitely many saddle connections of bounded length** -/
theorem sadCount_lt_top [Finite ι] (hM : ∀ i, P.marked i = ∅) (L : ℝ) : sadCount α L < ⊤ := by
  have h1 := ((H.orSaddles_near hM).1 L).encard_lt_top
  rw [encard_orSaddles] at h1
  by_contra h
  rw [not_lt, top_le_iff] at h
  rw [h] at h1
  exact absurd h1 (by simp)

end Laid

/-! ### Division of the lengths -/

/-- the saddle connections of the form `r ω` -/
theorem sadCount_scaled {β : TranslationStructure S₀ p₀ κ} {r : ℝ} (hr : 0 < r)
    (h : ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      β.complexCovector x v = r * α.complexCovector x v) (L : ℝ) :
    sadCount β (r * L) = sadCount α L := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hvel : ∀ (γ : ℝ → S₀) t, pathVelocity β γ t = r * pathVelocity α γ t := fun γ t => h _ _
  have key : ∀ γ v, IsSaddleConnection α γ v ↔ IsSaddleConnection β γ (r * v) := fun γ v => by
    constructor
    · intro h1
      exact ⟨h1.continuousOn, h1.left, h1.right, h1.interior, mul_ne_zero hr' h1.ne_zero,
        h1.mdifferentiableAt, fun t ht => by rw [hvel, h1.velocity t ht]⟩
    · intro h1
      refine ⟨h1.continuousOn, h1.left, h1.right, h1.interior, right_ne_zero_of_mul h1.ne_zero,
        h1.mdifferentiableAt, fun t ht => ?_⟩
      have := h1.velocity t ht
      rw [hvel] at this
      exact mul_left_cancel₀ hr' this
  have hpos : ∀ v : ℂ, Pos ((r : ℂ) * v) ↔ Pos v := fun v => by
    simp only [Pos, Complex.im_ofReal_mul, Complex.re_ofReal_mul, mul_pos_iff_of_pos_left hr,
      mul_eq_zero, hr.ne', false_or]
  let f : Saddle α → Saddle β := fun c => ⟨(r * c.1.1, c.1.2), (hpos _).2 c.2.1, by
    obtain ⟨γ, h1, h2⟩ := c.2.2; exact ⟨γ, (key _ _).1 h1, h2⟩⟩
  have hf : Function.Injective f := fun c c' hcc => by
    have h1 := Prod.ext_iff.1 (congrArg Subtype.val hcc)
    exact Saddle.ext (mul_left_cancel₀ hr' h1.1) h1.2
  have hn : ∀ c, ‖(f c).vec‖ = r * ‖c.vec‖ := fun c => by
    show ‖(r : ℂ) * c.vec‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have him : f '' {c | ‖c.vec‖ ≤ L} = {c | ‖c.vec‖ ≤ r * L} := by
    ext c
    constructor
    · rintro ⟨c, hc, rfl⟩
      show ‖(f c).vec‖ ≤ _
      rw [hn]; exact mul_le_mul_of_nonneg_left hc hr.le
    · intro hc
      obtain ⟨γ, h1, h2⟩ := c.2.2
      have h3 : (r : ℂ) * ((r : ℂ)⁻¹ * c.1.1) = c.1.1 := mul_inv_cancel_left₀ hr' _
      let c' : Saddle α := ⟨((r : ℂ)⁻¹ * c.1.1, c.1.2), (hpos _).1 (by rw [h3]; exact c.2.1),
        γ, (key _ _).2 (by rw [h3]; exact h1), h2⟩
      have h4 : f c' = c := Saddle.ext h3 rfl
      refine ⟨c', ?_, h4⟩
      have h5 := hn c'
      rw [h4] at h5
      exact le_of_mul_le_mul_left (h5 ▸ hc) hr
  rw [sadCount, sadCount, ← him, hf.encard_image]

end Surface

end Sat18Cnt

namespace Table

open PolySystem Sat18Cnt

variable {Q : Table}

/-- **the unfolding identity for generalized diagonals**, before the normalization of the area:
`D_Q(R)` and the number `N^sc(R)` of saddle connections of the unfolding are finite, and
`D_Q(R) = |G_Q|⁻¹ N^sc(R) + O_Q(1)` -/
theorem diagonal_unfolding (hQ : Q.IsPolygonalDomain) (hr : Q.IsRational) :
    (∀ R, Q.diagonalCount R < ⊤) ∧ (∀ R, sadCount (xqTS hQ hr) R < ⊤) ∧
      ∃ K : ℝ, ∀ R, |((Q.diagonalCount R).toNat : ℝ) -
        ((sadCount (xqTS hQ hr) R).toNat : ℝ) / Q.groupOrder| ≤ K := by
  have : Finite Q.reflGroup := hr.to_subtype
  have hM := unfolding_marked Q
  have H := xq_laid hQ hr
  have hG : 0 < (Q.groupOrder : ℝ) := by
    have : 0 < Q.groupOrder := Nat.card_pos
    exact_mod_cast this
  obtain ⟨K₁, hK₁⟩ := diagonalCount_near hQ hr
  obtain ⟨-, K₂, hK₂⟩ := H.orSaddles_near hM
  have hfin := H.sadCount_lt_top hM
  refine ⟨diagonalCount_lt_top hQ hr, hfin, K₁ / 2 + K₂ / (2 * Q.groupOrder), fun R => ?_⟩
  have h1 := hK₁ R
  obtain ⟨h2, h3⟩ := hK₂ R
  rw [div_one, ncard_starts_unfolding hQ] at h2 h3
  have h4 : (orSaddles (xqTS hQ hr) R).ncard = 2 * (sadCount (xqTS hQ hr) R).toNat := by
    rw [ncard_def, encard_orSaddles, ENat.toNat_mul]; rfl
  rw [h4] at h2 h3
  have h2' : (Q.groupOrder : ℝ) * (Q.diagonalStarts R).ncard ≤
      2 * ((sadCount (xqTS hQ hr) R).toNat : ℝ) := by exact_mod_cast h2
  have h3' : 2 * ((sadCount (xqTS hQ hr) R).toNat : ℝ) ≤
      (Q.groupOrder : ℝ) * (Q.diagonalStarts R).ncard + K₂ := by exact_mod_cast h3
  set d := ((Q.diagonalCount R).toNat : ℝ)
  set n := ((sadCount (xqTS hQ hr) R).toNat : ℝ)
  set c := ((Q.diagonalStarts R).ncard : ℝ)
  set g := (Q.groupOrder : ℝ)
  have h5 : n / g - c / 2 = (2 * n - g * c) / (2 * g) := by field_simp
  have h6 : |n / g - c / 2| ≤ K₂ / (2 * g) := by
    rw [h5, abs_div, abs_of_pos (show 0 < 2 * g by linarith), abs_of_nonneg (by linarith)]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h7 : |d - c / 2| ≤ K₁ / 2 := by
    rw [abs_le] at h1 ⊢; constructor <;> linarith [h1.1, h1.2]
  calc |d - n / g| = |(d - c / 2) - (n / g - c / 2)| := by ring_nf
    _ ≤ |d - c / 2| + |n / g - c / 2| := abs_sub _ _
    _ ≤ _ := add_le_add h7 h6

end Table

end RationalBilliards
