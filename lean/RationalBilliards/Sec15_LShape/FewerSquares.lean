/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.SquaresUnderMoves

/-!
# Fewer squares after a linear map

* `exists_index`: a proper subgroup of `ℤ²` lies in a proper sublattice;
* **`exists_fewer`**: if the period lattice of a square-tiled surface of `H(2)` is not `ℤ²`, a
  linear map of positive determinant makes it a square-tiled surface with fewer squares.  So a
  surface with the smallest number of squares is primitive.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics Function Equiv
open scoped Manifold

namespace RationalBilliards
namespace OneH2

open Sec13 Sat12Com Sat13 Sat19 Sat20

/-! ### Sublattices of `ℤ²` -/

lemma exists_dvd {S : AddSubgroup ℤ} (h : (1 : ℤ) ∉ S) : ∃ l : ℤ, 2 ≤ l ∧ ∀ x ∈ S, l ∣ x := by
  obtain ⟨⟨b, hbS⟩, hb⟩ := (AddSubgroup.isAddCyclic S).exists_zsmul_surjective
  have h1 : ∀ x ∈ S, b ∣ x := fun x hx => by
    obtain ⟨n, hn⟩ := hb ⟨x, hx⟩
    have : n • b = x := congrArg Subtype.val hn
    exact ⟨n, by rw [← this, smul_eq_mul, mul_comm]⟩
  by_cases h0 : b = 0
  · refine ⟨2, le_rfl, fun x hx => ?_⟩
    have := h1 x hx
    rw [h0, zero_dvd_iff] at this
    rw [this]; exact dvd_zero _
  · refine ⟨|b|, ?_, fun x hx => (abs_dvd _ _).2 (h1 x hx)⟩
    by_contra h2
    have h3 : 0 < |b| := abs_pos.2 h0
    have h4 : |b| = 1 := by omega
    rcases (abs_eq zero_le_one).1 h4 with h5 | h5
    · exact h (h5 ▸ hbS)
    · refine h ?_
      have := S.neg_mem hbS
      rwa [h5, neg_neg] at this

/-- the action of an integral matrix on `ℤ²` -/
def ap (N : Matrix (Fin 2) (Fin 2) ℤ) (w : ℤ × ℤ) : ℤ × ℤ :=
  (N 0 0 * w.1 + N 0 1 * w.2, N 1 0 * w.1 + N 1 1 * w.2)

/-- a proper subgroup of `ℤ²` lies in a proper sublattice -/
theorem exists_index {L : AddSubgroup (ℤ × ℤ)} (h : L ≠ ⊤) : ∃ N : Matrix (Fin 2) (Fin 2) ℤ,
    0 < N.det ∧ (∀ v ∈ L, ∃ w, v = ap N w) ∧ ∃ e, ∀ w, e ≠ ap N w := by
  by_cases h1 : (1 : ℤ) ∈ L.map (AddMonoidHom.snd ℤ ℤ)
  · obtain ⟨⟨c, d⟩, hc, hd⟩ := h1
    obtain rfl : d = 1 := hd
    let A : AddSubgroup ℤ := L.comap (AddMonoidHom.inl ℤ ℤ)
    have hA : ∀ v ∈ L, v.1 - c * v.2 ∈ A := fun v hv => by
      change ((v.1 - c * v.2, 0) : ℤ × ℤ) ∈ L
      have h2 := L.sub_mem hv (L.zsmul_mem hc v.2)
      convert h2 using 1
      refine Prod.ext ?_ ?_ <;> simp [mul_comm]
    by_cases h2 : (1 : ℤ) ∈ A
    · refine absurd (eq_top_iff.2 fun v _ => ?_) h
      have h3 : ((1, 0) : ℤ × ℤ) ∈ L := h2
      have h4 := L.add_mem (L.zsmul_mem h3 (v.1 - c * v.2)) (L.zsmul_mem hc v.2)
      convert h4 using 1
      refine Prod.ext ?_ ?_ <;> simp [mul_comm]
    · obtain ⟨l, hl, hd⟩ := exists_dvd h2
      refine ⟨!![l, c; 0, 1], by simp [Matrix.det_fin_two]; omega, fun v hv => ?_, (1, 0),
        fun w hw => ?_⟩
      · obtain ⟨k, hk⟩ := hd _ (hA v hv)
        refine ⟨(k, v.2), Prod.ext ?_ ?_⟩
        · simp [ap]; linarith
        · simp [ap]
      · have e1 := congrArg Prod.fst hw
        have e2 := congrArg Prod.snd hw
        simp [ap] at e1 e2
        rw [← e2, mul_zero, add_zero] at e1
        have := Int.le_of_dvd one_pos ⟨w.1, e1⟩
        omega
  · obtain ⟨l, hl, hd⟩ := exists_dvd h1
    refine ⟨!![1, 0; 0, l], by simp [Matrix.det_fin_two]; omega, fun v hv => ?_, (0, 1),
      fun w hw => ?_⟩
    · obtain ⟨k, hk⟩ := hd v.2 ⟨v, hv, rfl⟩
      exact ⟨(v.1, k), Prod.ext (by simp [ap]) (by simp [ap, hk])⟩
    · have e2 := congrArg Prod.snd hw
      simp [ap] at e2
      have := Int.le_of_dvd one_pos ⟨w.2, e2⟩
      omega

/-- (D) a Gaussian integer -/
def gi (v : ℤ × ℤ) : ℂ := v.1 + v.2 * Complex.I

lemma gi_add (v w : ℤ × ℤ) : gi (v + w) = gi v + gi w := by simp [gi]; ring
lemma gi_neg (v : ℤ × ℤ) : gi (-v) = - gi v := by simp [gi]; ring
lemma q_gi (v : ℤ × ℤ) : q (gi v) = 0 := q_eq_zero.2 ⟨v.1, v.2, rfl⟩

lemma lm_gi (N : Matrix (Fin 2) (Fin 2) ℤ) (w : ℤ × ℤ) : lm (rl N) (gi w) = gi (ap N w) :=
  Complex.ext (by simp [lm_re, rl, gi, ap]) (by simp [lm_im, rl, gi, ap])

lemma gi_inj {v w : ℤ × ℤ} (h : gi v = gi w) : v = w := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [gi] at h1 h2
  exact Prod.ext h1 h2

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {p₀ : Fin 1 → S₀} {a : TranslationStructure S₀ p₀ (![2] : Fin 1 → ℕ)} {F : S₀ → T}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- **a map with fewer squares.**  If the period lattice of the squares is not `ℤ²`, there is a
map twisted by a linear map of positive determinant that has fewer squares. -/
theorem exists_fewer (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (P : Pre F)
    (hL : Sq.lattice P.r P.u ≠ ⊤) : ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (G : S₀ → T), 0 < B.det ∧
      TorM a (lm B) G ∧ ∀ P' : Pre G, Nat.card P'.I < Nat.card P.I := by
  classical
  have := P.finI
  obtain ⟨N, hN, hLN, e, he⟩ := exists_index hL
  have hNd : (rl N).det = (N.det : ℝ) := by simp [rl, Matrix.det_fin_two]
  have hNu : IsUnit (rl N).det := by
    rw [hNd]; exact (by exact_mod_cast hN.ne' : (N.det : ℝ) ≠ 0).isUnit
  set B := (rl N)⁻¹ with hB
  have hBd : 0 < B.det := by
    rw [hB, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', hNd]
    exact inv_pos.2 (by exact_mod_cast hN)
  have hNB : ∀ z, lm (rl N) (lm B z) = z := fun z => by
    rw [← lm_mul, hB, Matrix.mul_nonsing_inv _ hNu, lm_one]
  have hBN : ∀ z, lm B (lm (rl N) z) = z := fun z => by
    rw [← lm_mul, hB, Matrix.nonsing_inv_mul _ hNu, lm_one]
  -- the potential
  obtain ⟨i₀⟩ := P.neI
  have hH := isH2_pre H h𝓛 P
  choose v hv using hH.1 i₀
  have hdiff : ∀ {i w}, Sq.Walk P.r P.u i₀ i w → q (lm B (gi w)) = q (lm B (gi (v i))) := by
    intro i w hw
    have h1 := hw.trans (hv i).symm
    obtain ⟨u, hu⟩ := hLN _ (AddSubgroup.subset_closure ⟨i₀, h1⟩)
    have h2 : lm B (gi w) = lm B (gi (v i)) + gi u := by
      rw [← hBN (gi u), lm_gi, ← hu, gi_add, gi_neg, map_add, map_neg]; ring
    rw [h2, map_add, q_gi, add_zero]
  obtain ⟨G, hG0, hNG, hGl⟩ := exists_twist H h𝓛 P (M := lm B) (N := N) hNB
    (σ := fun i => q (lm B (gi (v i))))
    (fun i => by
      rw [← hdiff (hv i).right, gi_add, map_add, map_add]; congr 3; simp [gi])
    (fun i => by
      rw [← hdiff (hv i).up, gi_add, map_add, map_add]; congr 3; simp [gi])
    (fun i => by rw [nb_q, hNB, q_gi]) (H.marked 0)
  refine ⟨B, G, hBd, ⟨fun i => by rw [Subsingleton.elim i 0, hG0], hGl⟩, fun P' => ?_⟩
  -- two fibres of `G` in one fibre of `F`
  have hfib : ∀ t : T, Nb N t = q ctr → ∃ f : P'.I → P.I, Injective f ∧
      ∀ i, G (P.J (f i) ctr) = t := fun t ht => by
    have ht0 : t ≠ 0 := fun h => dm_ne ctr_mem (by rw [← ht, h, map_zero])
    obtain ⟨z, hz, -, -, hzt⟩ := exists_rep ht0
    have h1 : ∀ i, ∃ j, P.J j ctr = P'.J i z := fun i =>
      P.ex _ ctr_mem _ (by rw [← hNG, P'.proj i z hz, hzt, ht])
    choose f hf using h1
    exact ⟨f, fun i j hij => P'.uniq i j z hz (by rw [← hf, ← hf, hij]),
      fun i => by rw [hf, P'.proj i z hz, hzt]⟩
  have ht₂ : q (lm B (gi e)) ≠ 0 := fun h => by
    obtain ⟨m, n, h1⟩ := q_eq_zero.1 h
    refine he (m, n) (gi_inj ?_)
    rw [← lm_gi, ← hNB (gi e), h1]; rfl
  obtain ⟨f₁, hf₁, hf₁'⟩ := hfib (q (lm B ctr)) (by rw [nb_q, hNB])
  obtain ⟨f₂, hf₂, hf₂'⟩ := hfib (q (lm B ctr) + q (lm B (gi e))) (by
    rw [map_add, nb_q, nb_q, hNB, hNB, q_gi, add_zero])
  have hinj : Injective (Sum.elim f₁ f₂) := by
    refine hf₁.sumElim hf₂ fun i j hij => ht₂ ?_
    have h1 := (hf₁' i).symm.trans ((congrArg (fun k => G (P.J k ctr)) hij).trans (hf₂' j))
    exact (left_eq_add.1 h1)
  have := P'.finI
  have := P'.neI
  have h1 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_sum] at h1
  have h2 : 0 < Nat.card P'.I := Nat.card_pos
  omega

end OneH2
end RationalBilliards
