/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.TwistFromPotential
import RationalBilliards.Sec15_LShape.TwoCylindersInOrbit
import RationalBilliards.Sec15_LShape.LatticeDirections

/-!
# The squares of a map to the torus: the shear, the quarter turn, and `H(2)`

`F` is the map of a structure `a` to the torus `ℂ/ℤ[i]`, `P : Sat20.Pre F` its squares, with the
right and the upper neighbours `r`, `u`.

* `exists_corr`: the squares of `Φ ∘ F`, for `Φ` induced by an affine map of the plane;
* **`shear_corr`**, **`turn_corr`**: for the linear maps `(x, y) ↦ (x + y, y)` and `(-y, x)` the
  pair `(r, u)` becomes `(r, u r⁻¹)` and `(u⁻¹, r)`, the moves `Sq.shear` and `Sq.turn`;
* **`isH2_pre`**: for one double zero the pair `(r, u)` is a surface of `H(2)` in the sense of
  `Sec15_LShape/SquareTiled.lean`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics Function Equiv
open scoped Manifold

namespace RationalBilliards
namespace OneH2

open Sec13 Sat12Com Sat13 Sat19 Sat20

section Pull

variable {S S' : Type} [TopologicalSpace S] [TopologicalSpace S'] {F : S → T} {F' : S' → T}

/-- (D) the squares carried by a homeomorphism -/
noncomputable def pull (P : Pre F) (f : S' ≃ₜ S) (h : ∀ x, F (f x) = F' x) : Pre F' where
  I := P.I
  finI := P.finI
  neI := P.neI
  J i z := f.symm (P.J i z)
  cont i := f.symm.continuous.comp_continuousOn (P.cont i)
  proj i z hz := by rw [← h, f.apply_symm_apply, P.proj i z hz]
  uniq i j z hz e := P.uniq i j z hz (f.symm.injective e)
  ex z hz x hx := by
    obtain ⟨i, hi⟩ := P.ex z hz (f x) (by rw [h, hx])
    exact ⟨i, by rw [hi, f.symm_apply_apply]⟩
  r := P.r
  u := P.u
  right i z h1 h2 := congrArg f.symm (P.right i z h1 h2)
  up i z h1 h2 := congrArg f.symm (P.up i z h1 h2)
  cr i α β := f.symm (P.cr i α β)
  crV i α β := by rw [← h, f.apply_symm_apply, P.crV]
  crT i α β := (f.symm.continuous.tendsto _).comp (P.crT i α β)

end Pull

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]

section Moves

variable {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ} {F F' : S₀ → T}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- **the squares of an image of the map** -/
theorem exists_corr (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (P : Pre F) (P' : Pre F')
    {Φ : T → T} (hΦ : Injective Φ) (h : ∀ x, F' x = Φ (F x)) {A : ℂ → ℂ} (hAc : Continuous A)
    (hA : ∀ z, q (A z) = Φ (q z)) (hconv : Convex ℝ (A ⁻¹' Dm)) (hne : ∃ z ∈ Dm, A z ∈ Dm) :
    ∃ e : P.I ≃ P'.I, ∀ i z, z ∈ Dm → A z ∈ Dm → P'.J (e i) (A z) = P.J i z := by
  obtain ⟨z₀, h0, h0'⟩ := hne
  have hC : IsPreconnected (Dm ∩ A ⁻¹' Dm) := (convex_dm.inter hconv).isPreconnected
  have h1 : ∀ i, ∃ j, P'.J j (A z₀) = P.J i z₀ := fun i =>
    P'.ex _ h0' _ (by rw [h, P.proj i z₀ h0, hA])
  have h2 : ∀ j, ∃ i, P.J i z₀ = P'.J j (A z₀) := fun j =>
    P.ex _ h0 _ (hΦ (by rw [← h, P'.proj j _ h0', hA]))
  choose e he using h1
  choose e' he' using h2
  refine ⟨⟨e, e', fun i => P.uniq _ _ z₀ h0 (by rw [he', he]),
    fun j => P'.uniq _ _ _ h0' (by rw [he, he'])⟩, fun i z hz hz' => ?_⟩
  refine H.lift_unique h𝓛 hC (J := fun z => P'.J (e i) (A z)) (J' := P.J i)
    ((P'.cont _).comp hAc.continuousOn fun z hz => hz.2) ((P.cont i).mono inter_subset_left)
    (fun w hw => hΦ ?_) (fun w hw => ?_) ⟨h0, h0'⟩ (he i) z ⟨hz, hz'⟩
  · rw [← h, P'.proj _ _ hw.2, P.proj _ _ hw.1, hA]
  · have h3 : F (P'.J (e i) (A w)) = q w := hΦ (by rw [← h, P'.proj _ _ hw.2, hA])
    rw [h3]; exact dm_ne hw.1

/-- the map twisted by an integral matrix -/
lemma torM_nb (H : TorMap a F) (N : Matrix (Fin 2) (Fin 2) ℤ) :
    TorM a (lm (rl N)) fun x => Nb N (F x) where
  marked i := by rw [H.marked, map_zero]
  loc x g hg := by
    filter_upwards [H.loc x g hg] with y hy
    rw [hy, map_add, nb_q]

/-- **the shear** -/
theorem shear_corr (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (P : Pre F)
    (P' : Pre fun x => Nb !![1, 1; 0, 1] (F x)) :
    ∃ e : P.I ≃ P'.I, Sq.Conj P.r (P.u * P.r⁻¹) P'.r P'.u e := by
  have hAe : ∀ z : ℂ, lm (rl !![1, 1; 0, 1]) z = ⟨z.re + z.im, z.im⟩ := fun z =>
    Complex.ext (by simp [lm_re, rl]) (by simp [lm_im, rl])
  have hΦ : Injective (Nb !![1, 1; 0, 1]) := fun s t h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Nb, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, zero_smul, zero_add,
      Matrix.cons_val_fin_one] at h1 h2
    rw [h2] at h1
    exact Prod.ext (add_right_cancel h1) h2
  obtain ⟨e, he⟩ := exists_corr H h𝓛 P P' hΦ (fun _ => rfl)
    (A := lm (rl !![1, 1; 0, 1])) (lm _).continuous (fun z => (nb_q _ z).symm)
    (convex_dm.linear_preimage (lm (rl !![1, 1; 0, 1])).toLinearMap)
    ⟨⟨1 / 4, 1 / 2⟩, by rw [mem_dm]; norm_num, by rw [mem_dm, hAe]; norm_num⟩
  -- one square contains also a part of the left neighbour
  have he' : ∀ i z, z ∈ Dm → lm (rl !![1, 1; 0, 1]) (z - 1) ∈ Dm →
      P'.J (e (P.r i)) (lm (rl !![1, 1; 0, 1]) (z - 1)) = P.J i z := fun i z hz hz' => by
    have hC : Convex ℝ (Dm ∩ (fun z => z - 1) ⁻¹' (lm (rl !![1, 1; 0, 1]) ⁻¹' Dm)) := by
      refine convex_dm.inter ?_
      have := (convex_dm.linear_preimage
        (lm (rl !![1, 1; 0, 1])).toLinearMap).translate_preimage_left (-1 : ℂ)
      simpa [sub_eq_add_neg] using this
    have h1 : (⟨1, 1 / 2⟩ : ℂ) ∈ Dm := by rw [mem_dm]; norm_num
    have h2 : lm (rl !![1, 1; 0, 1]) (⟨1, 1 / 2⟩ - 1) ∈ Dm := by
      rw [mem_dm, hAe]; norm_num
    have h3 : (⟨1, 1 / 2⟩ - 1 : ℂ) ∈ Dm := by rw [mem_dm]; norm_num
    refine H.lift_unique h𝓛 hC.isPreconnected
      (J := fun z => P'.J (e (P.r i)) (lm (rl !![1, 1; 0, 1]) (z - 1))) (J' := P.J i)
      ((P'.cont _).comp (by fun_prop) fun z hz => hz.2) ((P.cont i).mono inter_subset_left)
      (fun w hw => hΦ ?_) (fun w hw => ?_) ⟨h1, h2⟩ ?_ z ⟨hz, hz'⟩
    · rw [P'.proj _ _ hw.2, P.proj _ _ hw.1, ← nb_q, map_sub,
        show q 1 = 0 from q_eq_zero.2 ⟨1, 0, by simp⟩, sub_zero]
    · have h4 : F (P'.J (e (P.r i)) (lm (rl !![1, 1; 0, 1]) (w - 1))) = q w := hΦ (by
        rw [P'.proj _ _ hw.2, ← nb_q, map_sub,
          show q 1 = 0 from q_eq_zero.2 ⟨1, 0, by simp⟩, sub_zero])
      rw [h4]; exact dm_ne hw.1
    · rw [he _ _ h3 h2, ← P.right i _ h3 (by rw [sub_add_cancel]; exact h1), sub_add_cancel]
  refine ⟨e, fun i => ?_, fun i => ?_⟩
  · have h1 : (⟨-1 / 4, 1 / 2⟩ : ℂ) ∈ Dm := by rw [mem_dm]; norm_num [abs_of_neg]
    have h2 : (⟨-1 / 4, 1 / 2⟩ + 1 : ℂ) ∈ Dm := by rw [mem_dm]; norm_num [abs_of_pos]
    have h3 : lm (rl !![1, 1; 0, 1]) ⟨-1 / 4, 1 / 2⟩ ∈ Dm := by
      rw [mem_dm, hAe]; norm_num [abs_of_neg]
    have h5 : lm (rl !![1, 1; 0, 1]) (⟨-1 / 4, 1 / 2⟩ + 1) =
      lm (rl !![1, 1; 0, 1]) ⟨-1 / 4, 1 / 2⟩ + 1 := by
      rw [hAe, hAe]; exact Complex.ext (by simp; ring) (by simp)
    have h4 : lm (rl !![1, 1; 0, 1]) (⟨-1 / 4, 1 / 2⟩ + 1) ∈ Dm := by
      rw [mem_dm, hAe]; norm_num [abs_of_pos]
    refine P'.uniq _ _ _ h3 ?_
    rw [he _ _ h1 h3, ← P.right i _ h1 h2, ← he i _ h2 h4, h5]
    exact P'.right _ _ h3 (h5 ▸ h4)
  · obtain ⟨j, rfl⟩ := P.r.surjective i
    rw [Perm.mul_apply, Sq.ia]
    have h1 : (⟨1 / 2, 0⟩ : ℂ) ∈ Dm := by rw [mem_dm]; norm_num
    have h2 : (⟨1 / 2, 0⟩ + Complex.I : ℂ) ∈ Dm := by rw [mem_dm]; norm_num
    have h3 : lm (rl !![1, 1; 0, 1]) ⟨1 / 2, 0⟩ ∈ Dm := by rw [mem_dm, hAe]; norm_num
    have h5 : lm (rl !![1, 1; 0, 1]) (⟨1 / 2, 0⟩ + Complex.I - 1) =
      lm (rl !![1, 1; 0, 1]) ⟨1 / 2, 0⟩ + Complex.I := by
      rw [hAe, hAe]; exact Complex.ext (by simp) (by simp)
    have h4 : lm (rl !![1, 1; 0, 1]) (⟨1 / 2, 0⟩ + Complex.I - 1) ∈ Dm := by
      rw [mem_dm, hAe]; norm_num
    refine P'.uniq _ _ _ h3 ?_
    rw [he _ _ h1 h3, ← P.up j _ h1 h2, ← he' j _ h2 h4, h5]
    exact P'.up _ _ h3 (h5 ▸ h4)

/-- **the quarter turn** -/
theorem turn_corr (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (P : Pre F)
    (P' : Pre fun x => Nb !![0, -1; 1, 0] (F x)) :
    ∃ e : P.I ≃ P'.I, Sq.Conj P.u⁻¹ P.r P'.r P'.u e := by
  have hAe : ∀ z : ℂ, lm (rl !![0, -1; 1, 0]) z = ⟨-z.im, z.re⟩ := fun z =>
    Complex.ext (by simp [lm_re, rl]) (by simp [lm_im, rl])
  have hΦ : Injective (Nb !![0, -1; 1, 0]) := fun s t h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Nb, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_smul, zero_smul, zero_add, add_zero, neg_smul,
      Matrix.cons_val_fin_one, neg_inj] at h1 h2
    exact Prod.ext h2 h1
  let A : ℂ → ℂ := fun z => lm (rl !![0, -1; 1, 0]) z + 1
  have hAA : ∀ z, A z = ⟨1 - z.im, z.re⟩ := fun z => by
    change lm (rl !![0, -1; 1, 0]) z + 1 = _
    rw [hAe]; exact Complex.ext (by simp; ring) (by simp)
  have hAD : ∀ z, A z ∈ Dm ↔ z ∈ Dm := fun z => by
    rw [hAA, mem_dm, mem_dm]
    change |1 - z.im - 1 / 2| + |z.re - 1 / 2| < 1 ↔ _
    rw [show 1 - z.im - 1 / 2 = -(z.im - 1 / 2) by ring, abs_neg, add_comm]
  have hpre : A ⁻¹' Dm = Dm := Set.ext hAD
  obtain ⟨e, he⟩ := exists_corr H h𝓛 P P' hΦ (fun _ => rfl) (A := A)
    ((lm _).continuous.add continuous_const) (fun z => by
      change q (lm (rl !![0, -1; 1, 0]) z + 1) = _
      rw [map_add, show q 1 = 0 from q_eq_zero.2 ⟨1, 0, by simp⟩, add_zero, nb_q])
    (by rw [hpre]; exact convex_dm) ⟨ctr, ctr_mem, (hAD _).2 ctr_mem⟩
  have he : ∀ i z, z ∈ Dm → P'.J (e i) (A z) = P.J i z := fun i z hz => he i z hz ((hAD z).2 hz)
  refine ⟨e, fun i => ?_, fun i => ?_⟩
  · obtain ⟨j, rfl⟩ := P.u.surjective i
    rw [Sq.ia]
    obtain ⟨z, hz, hz'⟩ := Pre.ex_up
    have h5 : A z = A (z + Complex.I) + 1 := by
      rw [hAA, hAA]; exact Complex.ext (by simp; ring) (by simp)
    refine P'.uniq _ _ _ ((hAD _).2 hz') ?_
    rw [← P'.right _ _ ((hAD _).2 hz') (h5 ▸ (hAD _).2 hz), ← h5, he _ _ hz, he _ _ hz',
      P.up j z hz hz']
  · obtain ⟨z, hz, hz'⟩ := Pre.ex_right
    have h5 : A (z + 1) = A z + Complex.I := by
      rw [hAA, hAA]; exact Complex.ext (by simp) (by simp)
    refine P'.uniq _ _ _ ((hAD _).2 hz) ?_
    rw [← P'.up _ _ ((hAD _).2 hz) (h5 ▸ (hAD _).2 hz'), ← h5, he _ _ hz, he _ _ hz',
      P.right i z hz hz']

end Moves

section Comb

variable {p₀ : Fin 1 → S₀} {a : TranslationStructure S₀ p₀ (![2] : Fin 1 → ℕ)} {F : S₀ → T}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- **the pair of permutations lies in `H(2)`** -/
theorem isH2_pre (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (P : Pre F) : Sq.IsH2 P.r P.u := by
  refine ⟨fun i j => ?_, ?_⟩
  · refine P.conn H h𝓛 (A := {j | ∃ v, Sq.Walk P.r P.u i j v}) (fun j => ?_) (fun j => ?_)
      (i := i) ⟨0, Sq.Walk.refl⟩ j
    · refine ⟨fun ⟨v, hv⟩ => ⟨v - (1, 0), ?_⟩, fun ⟨v, hv⟩ => ⟨_, hv.right⟩⟩
      have := hv.left; rwa [Sq.ia] at this
    · refine ⟨fun ⟨v, hv⟩ => ⟨v - (0, 1), ?_⟩, fun ⟨v, hv⟩ => ⟨_, hv.up⟩⟩
      have := hv.down; rwa [Sq.ia] at this
  · have hinj : Injective p₀ := fun i j _ => Subsingleton.elim i j
    have hk0 : 𝓛.k (p₀ 0) = 2 := by
      rw [h𝓛.1, ordFun_marked hinj]; rfl
    have hc0 : Nat.card {i : P.I // P.cr i false false = p₀ 0} = 3 := by
      rw [P.card_at H h𝓛 (H.marked 0), hk0]
    have hcr : ∀ i, P.cr (P.r (P.u i)) false false = P.cr (P.u (P.r i)) false false := fun i => by
      rw [← P.cr_r, ← P.cr_u, ← P.cr_u, ← P.cr_r]
    have key : ∀ j, Sq.Sing P.r P.u j ↔ P.cr j false false = p₀ 0 := fun j => by
      constructor
      · intro hs
        by_contra hj
        have hr : P.cr j false false ∉ range p₀ := fun ⟨i, hi⟩ => hj (by
          rw [← hi, Subsingleton.elim i 0])
        have h1 := P.card_at H h𝓛 (P.crV j false false)
        rw [𝓛.k_zero _ hr, zero_add] at h1
        have h2 := (Nat.card_eq_one_iff_unique.1 h1).1
        refine hs ?_
        set b := P.r⁻¹ (P.u⁻¹ j) with hb
        have h3 : P.u (P.r b) = j := by rw [hb, Sq.ai, Sq.ai]
        have h4 : P.r (P.u b) = j := congrArg Subtype.val
          (h2.elim (⟨_, (hcr b).trans (by rw [h3])⟩ : {i // P.cr i false false = _}) ⟨j, rfl⟩)
        rw [← h4, Sq.ia, Sq.ia]
      · intro hj hs
        have h1 : ∀ i, P.r (P.u i) ∈ ({j} : Set P.I) ↔ P.u (P.r i) ∈ ({j} : Set P.I) := fun i => by
          rw [mem_singleton_iff, mem_singleton_iff, ← Perm.eq_inv_iff_eq, ← Perm.eq_inv_iff_eq,
            ← Perm.eq_inv_iff_eq, ← Perm.eq_inv_iff_eq, hs]
        have h2 : ∀ i : {i : P.I // P.cr i false false = p₀ 0}, i = ⟨j, hj⟩ := fun i =>
          Subtype.ext (P.turn H h𝓛 h1 (hj.trans i.2.symm) rfl)
        have h3 : Nat.card {i : P.I // P.cr i false false = p₀ 0} = 1 :=
          Nat.card_eq_one_iff_unique.2 ⟨⟨fun a b => by rw [h2 a, h2 b]⟩, ⟨⟨j, hj⟩⟩⟩
        omega
    have h5 : {j | Sq.Sing P.r P.u j} = {j | P.cr j false false = p₀ 0} := Set.ext key
    rw [h5]; exact hc0

end Comb
end OneH2
end RationalBilliards
