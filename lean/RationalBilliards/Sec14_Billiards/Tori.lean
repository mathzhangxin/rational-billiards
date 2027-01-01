/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import PaperLib.Dynamics.Teichmuller.LatticeCounting
import PaperLib.Dynamics.Teichmuller.SiegelVeech.Formula
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Tori with one marked point (Lemma 14.2)

Lemma 14.2: for a lattice `Λ ⊂ ℝ²` of covolume one, `½ #{v ∈ Λ primitive : |v| ≤ L} = (π / (2
ζ(2))) L² + O_Λ(L log 2L)` (`Torus.cylCount_sub_le`), and the Siegel–Veech formula for the
invariant probability measure on the space of lattices, with constant `1 / (2 ζ(2)) = 3 / π²`. The
lattice is given by a basis `v₁, v₂`. That the cylinders of the marked torus correspond to the
pairs `±v` of primitive vectors is proved in `Sec14_Billiards/TorusOnePoint.lean`.
-/

open MeasureTheory Filter Topology Set Dynamics
open scoped ENNReal MatrixGroups RealInnerProductSpace

namespace RationalBilliards

namespace Torus

/-- A finite set on which a real function is injective, takes values in an interval of
length `ℓ ≥ 0`, and has integer differences, has at most `ℓ + 1` elements. -/
private lemma card_le_of_int_diff {α : Type*} (S : Finset α) (f : α → ℝ) (a ℓ : ℝ) (hℓ : 0 ≤ ℓ)
    (hinj : Set.InjOn f S) (hint : ∀ x ∈ S, ∀ y ∈ S, ∃ n : ℤ, f x - f y = n)
    (hmem : ∀ x ∈ S, a ≤ f x ∧ f x ≤ a + ℓ) :
    (S.card : ℝ) ≤ ℓ + 1 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    linarith
  -- the integer coordinate relative to `x₀`
  let g : α → ℤ := fun x => round (f x - f x₀)
  have hg : ∀ x ∈ S, (g x : ℝ) = f x - f x₀ := fun x hx => by
    obtain ⟨n, hn⟩ := hint x hx x₀ hx₀
    simp only [g, hn, round_intCast]
  have hmaps : Set.MapsTo g S (Finset.Icc ⌈a - f x₀⌉ ⌊a + ℓ - f x₀⌋) := fun x hx => by
    have hx' : x ∈ S := hx
    simp only [Finset.coe_Icc, Set.mem_Icc]
    obtain ⟨h1, h2⟩ := hmem x hx'
    refine ⟨Int.ceil_le.2 ?_, Int.le_floor.2 ?_⟩ <;> rw [hg x hx'] <;> linarith
  have hginj : Set.InjOn g S := fun x hx y hy hxy => by
    have := hg x hx
    have := hg y hy
    have hxy' : (g x : ℝ) = g y := by rw [hxy]
    exact hinj hx hy (by linarith)
  have hcard := Finset.card_le_card_of_injOn g hmaps hginj
  rw [Int.card_Icc] at hcard
  have hcard' : (S.card : ℝ) ≤ ((⌊a + ℓ - f x₀⌋ + 1 - ⌈a - f x₀⌉).toNat : ℝ) := by
    exact_mod_cast hcard
  refine hcard'.trans ?_
  rcases le_total 0 (⌊a + ℓ - f x₀⌋ + 1 - ⌈a - f x₀⌉) with h | h
  · have h' : (((⌊a + ℓ - f x₀⌋ + 1 - ⌈a - f x₀⌉).toNat : ℤ) : ℝ) =
        ((⌊a + ℓ - f x₀⌋ + 1 - ⌈a - f x₀⌉ : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h]
    rw [Int.cast_natCast] at h'
    rw [h']
    push_cast
    have h1 := Int.floor_le (a + ℓ - f x₀)
    have h2 := Int.le_ceil (a - f x₀)
    linarith
  · rw [Int.toNat_of_nonpos h]
    simp only [Nat.cast_zero]
    linarith

section Lattice

variable {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}

private lemma inner_eq_coords (w u : EuclideanSpace ℝ (Fin 2)) :
    ⟪w, u⟫ = w.ofLp 0 * u.ofLp 0 + w.ofLp 1 * u.ofLp 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
  ring

private lemma norm_sq_eq_coords (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coords]
  ring

/-- A vector with vanishing determinant against a nonzero `u` is a multiple of `u`. -/
lemma eq_smul_of_det_eq_zero {u w : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (h : planarBasisDet u w = 0) : w = (⟪w, u⟫ / ‖u‖ ^ 2) • u := by
  have hn : ‖u‖ ^ 2 ≠ 0 := by positivity
  rw [planarBasisDet_def] at h
  rw [norm_sq_eq_coords] at hn
  ext i
  fin_cases i
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.isValue]
    rw [inner_eq_coords, norm_sq_eq_coords]
    field_simp
    linear_combination (-(u.ofLp 1)) * h
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Fin.mk_one, Fin.isValue]
    rw [inner_eq_coords, norm_sq_eq_coords]
    field_simp
    linear_combination (u.ofLp 0) * h

/-- The lattice has a shortest nonzero vector. -/
lemma exists_shortest (hdet : planarBasisDet v₁ v₂ ≠ 0) :
    ∃ p₀ : ℤ × ℤ, planarLatticeVec v₁ v₂ p₀ ≠ 0 ∧
      ∀ p, planarLatticeVec v₁ v₂ p ≠ 0 →
        ‖planarLatticeVec v₁ v₂ p₀‖ ≤ ‖planarLatticeVec v₁ v₂ p‖ := by
  classical
  have h10 : planarLatticeVec v₁ v₂ (1, 0) = v₁ := by simp
  have hv₁ : v₁ ≠ 0 := ne_zero_left_of_planarBasisDet_ne_zero hdet
  have hfin : {p : ℤ × ℤ | ‖planarLatticeVec v₁ v₂ p‖ ≤ ‖v₁‖}.Finite := by
    refine ((finite_planarLatticeSet_inter_closedBall hdet ‖v₁‖).preimage
      (planarLatticeVec_injective hdet).injOn).subset ?_
    intro p hp
    exact ⟨⟨p, rfl⟩, by simpa using hp⟩
  let A := (hfin.toFinset.filter fun p => planarLatticeVec v₁ v₂ p ≠ 0)
  have hA : A.Nonempty := ⟨(1, 0), by simp [A, hv₁]⟩
  obtain ⟨p₀, hp₀A, hmin⟩ := A.exists_min_image (fun p => ‖planarLatticeVec v₁ v₂ p‖) hA
  simp only [A, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hp₀A
  refine ⟨p₀, hp₀A.2, fun p hp => ?_⟩
  by_cases hle : ‖planarLatticeVec v₁ v₂ p‖ ≤ ‖v₁‖
  · exact hmin p (by simp [A, hle, hp])
  · exact hp₀A.1.trans (le_of_lt (not_le.mp hle))

/-- A lattice vector parallel to a shortest nonzero vector `u` is an integer multiple of `u`. -/
lemma int_of_smul_shortest {p₀ : ℤ × ℤ} (hu : planarLatticeVec v₁ v₂ p₀ ≠ 0)
    (hmin : ∀ p, planarLatticeVec v₁ v₂ p ≠ 0 →
      ‖planarLatticeVec v₁ v₂ p₀‖ ≤ ‖planarLatticeVec v₁ v₂ p‖)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ planarLatticeSet v₁ v₂) {t : ℝ}
    (hwt : w = t • planarLatticeVec v₁ v₂ p₀) : ∃ n : ℤ, t = n := by
  set u := planarLatticeVec v₁ v₂ p₀ with hu_def
  refine ⟨round t, ?_⟩
  obtain ⟨q, hq⟩ := mem_planarLatticeSet_iff.mp hw
  have hmem : (t - round t) • u = planarLatticeVec v₁ v₂ (q - round t • p₀) := by
    rw [planarLatticeVec_sub, planarLatticeVec_zsmul, hq, hwt, sub_smul]
  by_contra hne
  have hne' : t - round t ≠ 0 := sub_ne_zero.mpr hne
  have h0 : planarLatticeVec v₁ v₂ (q - round t • p₀) ≠ 0 := by
    rw [← hmem]; exact smul_ne_zero hne' hu
  have h1 := hmin _ h0
  rw [← hmem, norm_smul, Real.norm_eq_abs] at h1
  have h2 := abs_sub_round t
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  nlinarith

/-- The integer determinant `det(p₀, p)` of two coordinate vectors. -/
private def intDet (p₀ p : ℤ × ℤ) : ℤ := p₀.1 * p.2 - p₀.2 * p.1

private lemma abs_intDet_le (hdet : |planarBasisDet v₁ v₂| = 1) (p₀ p : ℤ × ℤ) :
    |(intDet p₀ p : ℝ)| ≤ ‖planarLatticeVec v₁ v₂ p₀‖ * ‖planarLatticeVec v₁ v₂ p‖ := by
  have h := abs_planarBasisDet_le_mul_norm (planarLatticeVec v₁ v₂ p₀) (planarLatticeVec v₁ v₂ p)
  rwa [planarBasisDet_planarLatticeVec, abs_mul, hdet, mul_one] at h

/-- **Counting lattice points along the lines parallel to a shortest vector** (proof of
Lemma 14.2): if `u` is a shortest nonzero vector of a lattice of covolume one, the disk of radius
`L` contains at most `(1 + 2 L |u|)(1 + 2 L / |u|)` lattice points. -/
theorem ncard_lattice_ball_le (hdet : |planarBasisDet v₁ v₂| = 1) {p₀ : ℤ × ℤ}
    (hu : planarLatticeVec v₁ v₂ p₀ ≠ 0)
    (hmin : ∀ p, planarLatticeVec v₁ v₂ p ≠ 0 →
      ‖planarLatticeVec v₁ v₂ p₀‖ ≤ ‖planarLatticeVec v₁ v₂ p‖)
    {L : ℝ} (hL : 0 ≤ L) :
    ((planarLatticeSet v₁ v₂ ∩ Metric.closedBall 0 L).ncard : ℝ) ≤
      (1 + 2 * L * ‖planarLatticeVec v₁ v₂ p₀‖) * (1 + 2 * L / ‖planarLatticeVec v₁ v₂ p₀‖) := by
  classical
  have hdet0 : planarBasisDet v₁ v₂ ≠ 0 := fun h => by simp [h] at hdet
  set u := planarLatticeVec v₁ v₂ p₀ with hu_def
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hT : {p : ℤ × ℤ | ‖planarLatticeVec v₁ v₂ p‖ ≤ L}.Finite := by
    refine ((finite_planarLatticeSet_inter_closedBall hdet0 L).preimage
      (planarLatticeVec_injective hdet0).injOn).subset ?_
    intro p hp
    exact ⟨⟨p, rfl⟩, by simpa using hp⟩
  have himg : planarLatticeSet v₁ v₂ ∩ Metric.closedBall 0 L =
      planarLatticeVec v₁ v₂ '' {p : ℤ × ℤ | ‖planarLatticeVec v₁ v₂ p‖ ≤ L} := by
    ext w
    simp only [Set.mem_inter_iff, mem_planarLatticeSet_iff, Metric.mem_closedBall,
      dist_zero_right, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨p, rfl⟩, h⟩; exact ⟨p, h, rfl⟩
    · rintro ⟨p, h, rfl⟩; exact ⟨⟨p, rfl⟩, h⟩
  rw [himg, Set.ncard_image_of_injective _ (planarLatticeVec_injective hdet0),
    Set.ncard_eq_toFinset_card _ hT]
  set T := hT.toFinset with hT_def
  have hmemT : ∀ p, p ∈ T ↔ ‖planarLatticeVec v₁ v₂ p‖ ≤ L := fun p => by
    simp [T]
  -- the line index `k(p) = det(u, v)`
  set K : ℤ := ⌊L * ‖u‖⌋ with hK
  have hK0 : 0 ≤ K := Int.floor_nonneg.2 (mul_nonneg hL hupos.le)
  have hmaps : Set.MapsTo (intDet p₀) T (Finset.Icc (-K) K) := fun p hp => by
    have hp' := (hmemT p).1 hp
    have h := abs_intDet_le hdet p₀ p
    have h' : |(intDet p₀ p : ℝ)| ≤ L * ‖u‖ := by
      calc |(intDet p₀ p : ℝ)| ≤ ‖u‖ * ‖planarLatticeVec v₁ v₂ p‖ := h
        _ ≤ ‖u‖ * L := mul_le_mul_of_nonneg_left hp' hupos.le
        _ = L * ‖u‖ := mul_comm _ _
    rw [abs_le] at h'
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · have : -intDet p₀ p ≤ K := Int.le_floor.2 (by push_cast; linarith)
      linarith
    · exact Int.le_floor.2 (by linarith)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  -- the count on each line
  have hfib : ∀ b ∈ Finset.Icc (-K) K,
      (({p ∈ T | intDet p₀ p = b}).card : ℝ) ≤ 2 * L / ‖u‖ + 1 := by
    intro b _
    let f : ℤ × ℤ → ℝ := fun p => ⟪planarLatticeVec v₁ v₂ p, u⟫ / ‖u‖ ^ 2
    have hdiff : ∀ p q, intDet p₀ p = intDet p₀ q →
        planarLatticeVec v₁ v₂ p - planarLatticeVec v₁ v₂ q = (f p - f q) • u := by
      intro p q hpq
      have hd : planarBasisDet u (planarLatticeVec v₁ v₂ p - planarLatticeVec v₁ v₂ q) = 0 := by
        rw [planarBasisDet_sub_right, hu_def, planarBasisDet_planarLatticeVec,
          planarBasisDet_planarLatticeVec]
        have : p₀.1 * p.2 - p₀.2 * p.1 = p₀.1 * q.2 - p₀.2 * q.1 := hpq
        rw [this, sub_self]
      rw [eq_smul_of_det_eq_zero hu hd, inner_sub_left, sub_div]
    refine card_le_of_int_diff _ f (-(L / ‖u‖)) (2 * L / ‖u‖) (by positivity) ?_ ?_ ?_
    · intro p hp q hq hfpq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      have h := hdiff p q (hp.2.trans hq.2.symm)
      rw [hfpq, sub_self, zero_smul, sub_eq_zero] at h
      exact planarLatticeVec_injective hdet0 h
    · intro p hp q hq
      simp only [Finset.mem_filter] at hp hq
      have h := hdiff p q (hp.2.trans hq.2.symm)
      exact int_of_smul_shortest hu hmin (by
        rw [← planarLatticeVec_sub]; exact ⟨_, rfl⟩) h
    · intro p hp
      simp only [Finset.mem_filter] at hp
      have hp' := (hmemT p).1 hp.1
      have hcs := abs_real_inner_le_norm (planarLatticeVec v₁ v₂ p) u
      have hbound : |f p| ≤ L / ‖u‖ := by
        simp only [f, abs_div, abs_of_pos (pow_pos hupos 2)]
        rw [div_le_div_iff₀ (pow_pos hupos 2) hupos]
        nlinarith [norm_nonneg (planarLatticeVec v₁ v₂ p)]
      rw [abs_le] at hbound
      constructor
      · linarith
      · have : -(L / ‖u‖) + 2 * L / ‖u‖ = L / ‖u‖ := by ring
        linarith
  calc ((∑ b ∈ Finset.Icc (-K) K, ({p ∈ T | intDet p₀ p = b}).card : ℕ) : ℝ)
      = ∑ b ∈ Finset.Icc (-K) K, (({p ∈ T | intDet p₀ p = b}).card : ℝ) := by push_cast; rfl
    _ ≤ ∑ _b ∈ Finset.Icc (-K) K, (2 * L / ‖u‖ + 1) := Finset.sum_le_sum hfib
    _ = ((Finset.Icc (-K) K).card : ℝ) * (2 * L / ‖u‖ + 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + 2 * L * ‖u‖) * (1 + 2 * L / ‖u‖) := by
        have hc : ((Finset.Icc (-K) K).card : ℝ) = 2 * K + 1 := by
          rw [Int.card_Icc]
          have : K + 1 - -K = 2 * K + 1 := by ring
          rw [this, ← Int.cast_natCast, Int.toNat_of_nonneg (by linarith)]
          push_cast; ring
        have hKle : (K : ℝ) ≤ L * ‖u‖ := Int.floor_le _
        rw [hc, add_comm (2 * L / ‖u‖) 1]
        have : 0 ≤ 1 + 2 * L / ‖u‖ := by positivity
        nlinarith

/-- The number of primitive vectors of length at most `L`, halved: by the first equality of
Lemma 14.2 this is the number `N_X(L)` of cylinders of circumference at most `L` on the torus
`ℝ² / Λ` marked at the origin, `Λ = ℤ v₁ + ℤ v₂`. -/
noncomputable def cylCount (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (L : ℝ) : ℝ :=
  ((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 L).ncard : ℝ) / 2

/-- **Lemma 14.2, the uniform bound**: for a lattice of covolume one and `L ≥ 1`,
`N_Y(L) ≤ 9 L²`.  As in the paper: let `u` be a shortest nonzero vector.  If all lattice vectors
of length at most `L` are multiples of `u`, at most two of them are primitive.  Otherwise some `w`
of length at most `L` is independent of `u`, and `1 ≤ |det(u, w)| ≤ |u| L` gives
`1/L ≤ |u| ≤ L`; the lines parallel to `u` give at most `(1 + 2L|u|)(1 + 2L/|u|) ≤ 9 L²` lattice
points in the disk (`ncard_lattice_ball_le`). -/
theorem cylCount_le (hdet : |planarBasisDet v₁ v₂| = 1) {L : ℝ} (hL : 1 ≤ L) :
    cylCount v₁ v₂ L ≤ 9 * L ^ 2 := by
  classical
  have hdet0 : planarBasisDet v₁ v₂ ≠ 0 := fun h => by simp [h] at hdet
  obtain ⟨p₀, hu, hmin⟩ := exists_shortest hdet0
  set u := planarLatticeVec v₁ v₂ p₀ with hu_def
  have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  unfold cylCount
  by_cases hcase : ∀ p, ‖planarLatticeVec v₁ v₂ p‖ ≤ L → intDet p₀ p = 0
  · -- all short lattice vectors are multiples of `u`: at most two primitive ones
    have hcol : ∀ w ∈ planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 L,
        planarBasisDet u w = 0 := by
      rintro w ⟨hw, hwL⟩
      obtain ⟨p, -, rfl⟩ := mem_planarLatticePrim_iff.mp hw
      rw [hu_def, planarBasisDet_planarLatticeVec]
      have := hcase p (by simpa using hwL)
      simp only [intDet] at this
      rw [this, Int.cast_zero, zero_mul]
    have h2 : (planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 L).ncard ≤ 2 := by
      rcases (planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 L).eq_empty_or_nonempty with
        h | ⟨w₀, hw₀⟩
      · rw [h, Set.ncard_empty]; norm_num
      · have hsub : planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 L ⊆ {w₀, -w₀} := by
          intro w hw
          have hw₀' := eq_smul_of_det_eq_zero hu (hcol w₀ hw₀)
          have hw' := eq_smul_of_det_eq_zero hu (hcol w hw)
          have hd : planarBasisDet w₀ w = 0 := by
            rw [hw₀', hw', planarBasisDet_smul_left, planarBasisDet_smul_right,
              planarBasisDet_self, mul_zero, mul_zero]
          rcases eq_or_eq_neg_of_mem_planarLatticePrim_of_planarBasisDet_eq_zero hdet0 hw₀.1 hw.1
            hd with h | h
          · exact Or.inl h
          · exact Or.inr h
        exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    have h2' : ((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 L).ncard : ℝ) ≤ 2 := by
      exact_mod_cast h2
    nlinarith
  · -- some short lattice vector is independent of `u`
    push Not at hcase
    obtain ⟨p, hpL, hp0⟩ := hcase
    have hk1 : (1 : ℝ) ≤ |(intDet p₀ p : ℝ)| := by
      have : (1 : ℤ) ≤ |intDet p₀ p| := Int.one_le_abs hp0
      exact_mod_cast this
    have hk := abs_intDet_le hdet p₀ p
    have hvp : planarLatticeVec v₁ v₂ p ≠ 0 := by
      intro h
      rw [h, norm_zero, mul_zero] at hk
      linarith
    have hs1 : ‖u‖ ≤ L := (hmin p hvp).trans hpL
    have hs2 : 1 ≤ ‖u‖ * L := by
      calc (1 : ℝ) ≤ ‖u‖ * ‖planarLatticeVec v₁ v₂ p‖ := hk1.trans hk
        _ ≤ ‖u‖ * L := mul_le_mul_of_nonneg_left hpL hupos.le
    have hcount := ncard_lattice_ball_le hdet hu hmin (L := L) (by linarith)
    have hsub : ((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 L).ncard : ℝ) ≤
        ((planarLatticeSet v₁ v₂ ∩ Metric.closedBall 0 L).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard
        (Set.inter_subset_inter_left _ (planarLatticePrim_subset_planarLatticeSet v₁ v₂))
        (finite_planarLatticeSet_inter_closedBall hdet0 L)
    have hprod : (1 + 2 * L * ‖u‖) * (1 + 2 * L / ‖u‖) ≤ 6 * L ^ 2 + 3 := by
      have hexp : (1 + 2 * L * ‖u‖) * (1 + 2 * L / ‖u‖) =
          1 + 4 * L ^ 2 + 2 * L * (‖u‖ + 1 / ‖u‖) := by
        field_simp
        ring
      have hkey : L * (‖u‖ + 1 / ‖u‖) ≤ L ^ 2 + 1 := by
        have h' : L * (‖u‖ + 1 / ‖u‖) * ‖u‖ ≤ (L ^ 2 + 1) * ‖u‖ := by
          have : L * (‖u‖ + 1 / ‖u‖) * ‖u‖ = L * ‖u‖ ^ 2 + L := by field_simp
          rw [this]
          nlinarith [mul_nonneg (sub_nonneg.2 hs2) (sub_nonneg.2 hs1)]
        exact le_of_mul_le_mul_right h' hupos
      rw [hexp]
      nlinarith
    nlinarith

/-- **Lemma 14.2, the asymptotic** (limit form): for a lattice of covolume one,
`N_X(L) / L² → π / (2 ζ(2)) = 3 / π`.  Möbius inversion of the lattice point count is
PaperLib's `tendsto_ncard_planarLatticePrim_div_pi_sq` (proved there, no axiom). -/
theorem tendsto_cylCount (hdet : |planarBasisDet v₁ v₂| = 1) :
    Tendsto (fun L => cylCount v₁ v₂ L / L ^ 2) atTop (𝓝 (3 / Real.pi)) := by
  have h := (tendsto_ncard_planarLatticePrim_div_pi_sq hdet).mul_const (Real.pi / 2)
  have hlim : 6 / Real.pi ^ 2 * (Real.pi / 2) = 3 / Real.pi := by
    field_simp
    ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
  unfold cylCount
  field_simp

section ErrorTerm

open scoped ArithmeticFunction.Moebius

/-- The tail of `Σ μ(d)/d²` beyond `N ≥ 1` is at most `1/N` (as in PaperLib's
`abs_summatory_id_mul_sub_le`). -/
lemma abs_tsum_moebius_sub_le {N : ℕ} (hN1 : 1 ≤ N) :
    |6 / Real.pi ^ 2 - ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 2| ≤ 1 / (N : ℝ) := by
  have hc := PaperLib.ArithmeticFunction.hasSum_moebius_div_sq
  have hsum_split := hc.summable.sum_add_tsum_nat_add (N + 1)
  rw [hc.tsum_eq] at hsum_split
  have hrange_eq : ∑ d ∈ Finset.range (N + 1), (μ d : ℝ) / (d : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 2 := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
      Finset.sum_insert (by simp)]
    simp
  have hsub : 6 / Real.pi ^ 2 - ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 2 =
      ∑' k : ℕ, (μ (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    linarith [hsum_split, hrange_eq]
  have hnorm_summable : Summable (fun k : ℕ ↦
      ‖(μ (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖) :=
    ((summable_nat_add_iff (N + 1)).mpr hc.summable).norm
  have hmaj_summable : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr hasSum_zeta_two.summable
  rw [hsub, ← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, (μ (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖
      ≤ ∑' k : ℕ, ‖(μ (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
        norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
        refine hnorm_summable.tsum_le_tsum (fun k ↦ ?_) hmaj_summable
        rw [Real.norm_eq_abs, abs_div, abs_sq]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        have := ArithmeticFunction.abs_moebius_le_one (n := k + (N + 1))
        exact_mod_cast this
    _ = ∑' k : ℕ, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 :=
        tsum_congr fun k ↦ by rw [add_comm k (N + 1)]
    _ ≤ 1 / (N : ℝ) := by
        refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun M ↦ ?_
        have hstep : ∀ k : ℕ, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤
            1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ) := by
          intro k
          have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by
            have : 0 < N + k := by omega
            exact_mod_cast this
          have heq1 : ((N + 1 + k : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
          have heq2 : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [heq1, heq2, div_sub_div _ _ hpos1.ne' (by linarith), one_mul, mul_one,
            add_sub_cancel_left]
          exact one_div_le_one_div_of_le (mul_pos hpos1 (by linarith)) (by nlinarith)
        calc ∑ k ∈ Finset.range M, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2
            ≤ ∑ k ∈ Finset.range M,
                (1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun k _ ↦ hstep k
          _ = 1 / ((N + 0 : ℕ) : ℝ) - 1 / ((N + M : ℕ) : ℝ) :=
              Finset.sum_range_sub' (fun k ↦ 1 / ((N + k : ℕ) : ℝ)) M
          _ ≤ 1 / (N : ℝ) := by
              have hpos : (0 : ℝ) ≤ 1 / ((N + M : ℕ) : ℝ) := by positivity
              simp only [Nat.add_zero]
              linarith

/-- The Gauss error for all lattice points: `|N_all(r) − π r²| ≤ A (r + 1)`. -/
lemma abs_ncard_all_sub_le (hdet : |planarBasisDet v₁ v₂| = 1) {r : ℝ} (hr : 0 ≤ r) :
    |((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r).ncard : ℝ) - Real.pi * r ^ 2| ≤
      (2 * Real.pi * (‖v₁‖ + ‖v₂‖) + Real.pi * (‖v₁‖ + ‖v₂‖) ^ 2 + 1) * (r + 1) := by
  set D := ‖v₁‖ + ‖v₂‖ with hD
  have hD0 : 0 ≤ D := by positivity
  have hπ := Real.pi_pos
  have hup := ncard_planarLatticeAll_inter_closedBall_le_pi_mul_sq hdet hr
  set n := ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 r).ncard : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  rw [← hD] at hup
  have h1 := mul_nonneg (mul_nonneg hπ.le (sq_nonneg D)) hr
  have h2 := mul_nonneg hπ.le hD0
  have h3 := mul_nonneg (mul_nonneg hπ.le hD0) hr
  have h4 := mul_nonneg hπ.le (sq_nonneg D)
  rw [abs_le]
  constructor
  · rcases le_total D r with hDr | hrD
    · have hlow := pi_mul_sq_le_ncard_planarLatticeAll_inter_closedBall hdet hDr
      rw [← hD] at hlow
      nlinarith
    · have h5 := mul_nonneg (mul_nonneg hπ.le hr) (sub_nonneg.2 hrD)
      nlinarith
  · nlinarith

/-- **Lemma 14.2, the error term**: for a lattice of covolume one, the number of primitive
vectors of length at most `L` is `(6/π) L² + O_Λ(L log 2L)` for `L ≥ 1`.  As in the paper: the
lattice point count is `π r² + O_Λ(r + 1)` (Gauss), and Möbius inversion
`N_prim(L) = Σ_{k ≤ LD} μ(k) N_all(L/k)` gives the main term `π L² Σ_{k ≤ M} μ(k)/k²`, the error
`O(L Σ_{k ≤ M} 1/k + M) = O(L log 2L)` and the tail `π L² Σ_{k > M} μ(k)/k² = O(L)`. -/
theorem abs_ncard_prim_sub_le (hdet : |planarBasisDet v₁ v₂| = 1) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L →
      |((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 L).ncard : ℝ) - 6 / Real.pi * L ^ 2| ≤
        C * (L * Real.log (2 * L)) := by
  have hdet0 : planarBasisDet v₁ v₂ ≠ 0 := fun h => by simp [h] at hdet
  set D := ‖v₁‖ + ‖v₂‖ with hD_def
  have hD : 0 < D := add_pos_of_pos_of_nonneg
    (norm_pos_iff.mpr (ne_zero_left_of_planarBasisDet_ne_zero hdet0)) (norm_nonneg _)
  set A := 2 * Real.pi * D + Real.pi * D ^ 2 + 1 with hA_def
  have hπ := Real.pi_pos
  have hA : 0 ≤ A := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₀ := A * (1 + |Real.log D| + D) + 2 * Real.pi / D + 6 / (Real.pi * D) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  refine ⟨C₀ / Real.log 2 + A, fun L hL => ?_⟩
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hlogL : Real.log L ≤ Real.log (2 * L) :=
    Real.log_le_log hL0 (by linarith)
  have hlog2L : Real.log 2 ≤ Real.log (2 * L) := Real.log_le_log two_pos (by linarith)
  have hlogL0 : 0 ≤ Real.log L := Real.log_nonneg hL
  -- `L ≤ L log(2L) / log 2`
  have hLle : L ≤ L * Real.log (2 * L) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlog2L hL0.le
  have hfinal : ∀ B : ℝ, 0 ≤ B → B ≤ C₀ * L + A * (L * Real.log L) →
      B ≤ (C₀ / Real.log 2 + A) * (L * Real.log (2 * L)) := by
    intro B _ hB
    have h1 : C₀ * L ≤ C₀ / Real.log 2 * (L * Real.log (2 * L)) := by
      calc C₀ * L ≤ C₀ * (L * Real.log (2 * L) / Real.log 2) :=
            mul_le_mul_of_nonneg_left hLle hC₀0
        _ = C₀ / Real.log 2 * (L * Real.log (2 * L)) := by ring
    have h2 : A * (L * Real.log L) ≤ A * (L * Real.log (2 * L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogL hL0.le) hA
    nlinarith
  -- Möbius inversion
  have hmob := ncard_planarLatticePrim_eq_sum_moebius_mul_planarLatticeAll hdet0 hL0.le
  rw [hdet, ← hD_def, div_div_eq_mul_div, div_one] at hmob
  set M := ⌊L * D⌋₊ with hM_def
  rcases Nat.eq_zero_or_pos M with hM | hM
  · -- `L D < 1`: no primitive vector
    have hLD : L * D < 1 := Nat.floor_eq_zero.mp hM
    rw [hM, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty] at hmob
    rw [hmob, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    refine hfinal _ (by positivity) ?_
    have h1 : 6 / Real.pi * L ^ 2 ≤ 6 / (Real.pi * D) * L := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ hπ (by positivity)]
      nlinarith [mul_pos hL0 hπ]
    have h2 : 6 / (Real.pi * D) * L ≤ C₀ * L := by
      refine mul_le_mul_of_nonneg_right ?_ hL0.le
      rw [hC₀]
      have : 0 ≤ A * (1 + |Real.log D| + D) + 2 * Real.pi / D := by positivity
      linarith
    have h3 : 0 ≤ A * (L * Real.log L) := by positivity
    linarith
  · have hM1 : 1 ≤ M := hM
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hMle : (M : ℝ) ≤ L * D := Nat.floor_le (by positivity)
    have hMgt : L * D < M + 1 := Nat.lt_floor_add_one _
    -- splitting the difference
    set S := ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) / (d : ℝ) ^ 2 with hS
    have hsplit : ((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 L).ncard : ℝ) -
        6 / Real.pi * L ^ 2 =
        ∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) *
          (((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (L / (k : ℝ))).ncard : ℝ) -
            Real.pi * (L / (k : ℝ)) ^ 2) -
        Real.pi * L ^ 2 * (6 / Real.pi ^ 2 - S) := by
      have e2 : ∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) * (Real.pi * (L / (k : ℝ)) ^ 2) =
          Real.pi * L ^ 2 * S := by
        rw [hS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      have e1 : ∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) *
          (((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (L / (k : ℝ))).ncard : ℝ) -
            Real.pi * (L / (k : ℝ)) ^ 2) =
          ∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) *
            ((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (L / (k : ℝ))).ncard : ℝ) -
          ∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) * (Real.pi * (L / (k : ℝ)) ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      have h6 : 6 / Real.pi * L ^ 2 = Real.pi * L ^ 2 * (6 / Real.pi ^ 2) := by
        field_simp
      rw [hmob, e1, e2, h6]
      ring
    -- the first error
    have herr1 : |∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) *
          (((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (L / (k : ℝ))).ncard : ℝ) -
            Real.pi * (L / (k : ℝ)) ^ 2)| ≤ A * L * (1 + Real.log M) + A * M := by
      calc _ ≤ ∑ k ∈ Finset.Icc 1 M, |(μ k : ℝ) *
              (((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (L / (k : ℝ))).ncard : ℝ) -
                Real.pi * (L / (k : ℝ)) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 M, (A * L * (1 / (k : ℝ)) + A) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            rw [abs_mul]
            have hμ : |(μ k : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
            have he := abs_ncard_all_sub_le hdet (r := L / (k : ℝ)) (by positivity)
            rw [← hD_def, ← hA_def] at he
            calc |(μ k : ℝ)| * |((planarLatticeAll v₁ v₂ ∩
                  Metric.closedBall 0 (L / (k : ℝ))).ncard : ℝ) - Real.pi * (L / (k : ℝ)) ^ 2|
                ≤ 1 * (A * (L / (k : ℝ) + 1)) :=
                  mul_le_mul hμ he (abs_nonneg _) zero_le_one
              _ = A * L * (1 / (k : ℝ)) + A := by ring
        _ = A * L * (harmonic M : ℝ) + A * M := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc,
              nsmul_eq_mul]
            simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div,
              Nat.add_sub_cancel]
            ring
        _ ≤ A * L * (1 + Real.log M) + A * M := by
            have hh := harmonic_le_one_add_log M
            have : 0 ≤ A * L := by positivity
            nlinarith
    -- the tail
    have herr2 : |Real.pi * L ^ 2 * (6 / Real.pi ^ 2 - S)| ≤ 2 * Real.pi / D * L := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc Real.pi * L ^ 2 * |6 / Real.pi ^ 2 - S| ≤ Real.pi * L ^ 2 * (1 / (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (abs_tsum_moebius_sub_le hM1) (by positivity)
        _ ≤ 2 * Real.pi / D * L := by
            rw [mul_one_div, div_le_iff₀ hMpos]
            have hM2 : L * D ≤ 2 * M := by
              have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
              linarith
            have : Real.pi * L ^ 2 * D ≤ 2 * Real.pi * L * M := by
              have h := mul_le_mul_of_nonneg_left hM2 (le_of_lt (mul_pos hπ hL0))
              calc Real.pi * L ^ 2 * D = Real.pi * L * (L * D) := by ring
                _ ≤ Real.pi * L * (2 * M) := h
                _ = 2 * Real.pi * L * M := by ring
            calc Real.pi * L ^ 2 = Real.pi * L ^ 2 * D / D := by field_simp
              _ ≤ 2 * Real.pi * L * M / D := div_le_div_of_nonneg_right this hD.le
              _ = 2 * Real.pi / D * L * M := by ring
    rw [hsplit]
    refine hfinal _ (abs_nonneg _) ?_
    have hlogM : Real.log M ≤ Real.log L + Real.log D := by
      rw [← Real.log_mul hL0.ne' hD.ne']
      exact Real.log_le_log hMpos hMle
    have habs : Real.log D ≤ |Real.log D| := le_abs_self _
    calc _ ≤ |∑ k ∈ Finset.Icc 1 M, (μ k : ℝ) *
            (((planarLatticeAll v₁ v₂ ∩ Metric.closedBall 0 (L / (k : ℝ))).ncard : ℝ) -
              Real.pi * (L / (k : ℝ)) ^ 2)| + |Real.pi * L ^ 2 * (6 / Real.pi ^ 2 - S)| :=
          abs_sub _ _
      _ ≤ A * L * (1 + Real.log M) + A * M + 2 * Real.pi / D * L := add_le_add herr1 herr2
      _ ≤ C₀ * L + A * (L * Real.log L) := by
          rw [hC₀]
          have h1 : A * L * (1 + Real.log M) ≤ A * L * (1 + Real.log L + |Real.log D|) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have h2 : A * (M : ℝ) ≤ A * (L * D) := mul_le_mul_of_nonneg_left hMle hA
          have h3 : 0 ≤ 6 / (Real.pi * D) * L := by positivity
          nlinarith

/-- **Lemma 14.2, second equality**: `N_X(L) = π / (2 ζ(2)) L² + O_Λ(L log 2L)` for `L ≥ 1`
(`π / (2 ζ(2)) = 3 / π`). -/
theorem cylCount_sub_le (hdet : |planarBasisDet v₁ v₂| = 1) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L →
      |cylCount v₁ v₂ L - 3 / Real.pi * L ^ 2| ≤ C * (L * Real.log (2 * L)) := by
  obtain ⟨C, hC⟩ := abs_ncard_prim_sub_le hdet
  refine ⟨C / 2, fun L hL => ?_⟩
  have h := hC L hL
  have heq : cylCount v₁ v₂ L - 3 / Real.pi * L ^ 2 =
      (((planarLatticePrim v₁ v₂ ∩ Metric.closedBall 0 L).ncard : ℝ) -
        6 / Real.pi * L ^ 2) / 2 := by
    unfold cylCount; ring
  rw [heq, abs_div, abs_two]
  linarith

end ErrorTerm

end Lattice

/-! ### The space of tori with one marked point -/

section Space

/-- The image of a lattice under `g ∈ SL(2, ℝ)` is the lattice spanned by the images. -/
lemma image_planarLatticeSet (g : SL(2, ℝ)) (a b : EuclideanSpace ℝ (Fin 2)) :
    sl2PlanarAct g '' planarLatticeSet a b =
      planarLatticeSet (sl2PlanarAct g a) (sl2PlanarAct g b) := by
  ext w
  simp only [Set.mem_image, mem_planarLatticeSet_iff]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    exact ⟨p, by simp [planarLatticeVec]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, ⟨p, rfl⟩, by simp [planarLatticeVec]⟩

lemma image_planarLatticePrim (g : SL(2, ℝ)) (a b : EuclideanSpace ℝ (Fin 2)) :
    sl2PlanarAct g '' planarLatticePrim a b =
      planarLatticePrim (sl2PlanarAct g a) (sl2PlanarAct g b) := by
  ext w
  simp only [Set.mem_image, mem_planarLatticePrim_iff]
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, by simp [planarLatticeVec]⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, ⟨p, hp, rfl⟩, by simp [planarLatticeVec]⟩

lemma planarBasisDet_sl2PlanarAct (g : SL(2, ℝ)) (a b : EuclideanSpace ℝ (Fin 2)) :
    planarBasisDet (sl2PlanarAct g a) (sl2PlanarAct g b) = planarBasisDet a b := by
  have hg := g.prop
  rw [Matrix.det_fin_two] at hg
  simp only [planarBasisDet, ofLp_sl2PlanarAct, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (a.ofLp 0 * b.ofLp 1 - a.ofLp 1 * b.ofLp 0) * hg

/-- Primitivity is intrinsic to the lattice. -/
lemma planarLatticePrim_eq_of_set_eq {a b c d : EuclideanSpace ℝ (Fin 2)}
    (hab : planarBasisDet a b ≠ 0) (hcd : planarBasisDet c d ≠ 0)
    (h : planarLatticeSet a b = planarLatticeSet c d) :
    planarLatticePrim a b = planarLatticePrim c d := by
  ext w
  rw [mem_planarLatticePrim_iff_forall_nat_smul hab, mem_planarLatticePrim_iff_forall_nat_smul hcd,
    planarLatticeAll_def, planarLatticeAll_def, h]

variable {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]
  {v₁ v₂ : Y → EuclideanSpace ℝ (Fin 2)} {v₁' v₂' : EuclideanSpace ℝ (Fin 2)}

/-- The sum over the primitive vectors, reindexed by their coprime coordinates. -/
lemma tsum_prim_eq {a b : EuclideanSpace ℝ (Fin 2)} (hdet : planarBasisDet a b ≠ 0)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) :
    ∑' w : planarLatticePrim a b, f w =
      ∑' p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1}, f (planarLatticeVec a b p) := by
  let g : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1} → planarLatticePrim a b :=
    fun p => ⟨planarLatticeVec a b p, mem_planarLatticePrim_iff.2 ⟨p, p.2, rfl⟩⟩
  have hg : Function.Injective g := fun p q hpq =>
    Subtype.ext (planarLatticeVec_injective hdet (congrArg Subtype.val hpq))
  refine (hg.tsum_eq (f := fun w : planarLatticePrim a b => f w) ?_).symm
  intro w _
  obtain ⟨p, hp, hpw⟩ := mem_planarLatticePrim_iff.1 w.2
  exact ⟨⟨p, hp⟩, Subtype.ext hpw⟩

omit [MulAction SL(2, ℝ) Y] in
lemma measurable_tsum_prim (hdet : ∀ y, planarBasisDet (v₁ y) (v₂ y) ≠ 0)
    (hm₁ : Measurable v₁) (hm₂ : Measurable v₂) {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : MeasurableSet B) :
    Measurable fun y => ∑' w : planarLatticePrim (v₁ y) (v₂ y),
      B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) w := by
  have h : (fun y => ∑' w : planarLatticePrim (v₁ y) (v₂ y),
      B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) w) = fun y =>
      ∑' p : {p : ℤ × ℤ // Int.gcd p.1 p.2 = 1},
        B.indicator (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) (planarLatticeVec (v₁ y) (v₂ y) p) :=
    funext fun y => tsum_prim_eq (hdet y) _
  rw [h]
  refine Measurable.tsum fun p => ?_
  refine (measurable_const.indicator hB).comp ?_
  simp only [planarLatticeVec]
  exact (hm₁.const_smul ((p.1.1 : ℤ) : ℝ)).add (hm₂.const_smul ((p.1.2 : ℤ) : ℝ))

omit [MulAction SL(2, ℝ) Y] in
lemma ncard_prim_eq_toReal {a b : EuclideanSpace ℝ (Fin 2)} (hdet : planarBasisDet a b ≠ 0)
    (R : ℝ) :
    ((planarLatticePrim a b ∩ Metric.closedBall 0 R).ncard : ℝ) =
      ENNReal.toReal (∑' w : planarLatticePrim a b,
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞) w) := by
  have h := siegelVeechENNReal_indicator_one (Y := Unit) (S := fun _ => planarLatticePrim a b)
    (Metric.closedBall 0 R) ()
  rw [siegelVeechENNReal_def] at h
  rw [h, ← (finite_planarLatticePrim_inter_closedBall hdet R).cast_ncard_eq]
  simp

omit [MulAction SL(2, ℝ) Y] in
lemma measurable_ncard_prim (hdet : ∀ y, planarBasisDet (v₁ y) (v₂ y) ≠ 0)
    (hm₁ : Measurable v₁) (hm₂ : Measurable v₂) (R : ℝ) :
    Measurable fun y => ((planarLatticePrim (v₁ y) (v₂ y) ∩ Metric.closedBall 0 R).ncard : ℝ) := by
  simp_rw [ncard_prim_eq_toReal (hdet _)]
  exact (measurable_tsum_prim hdet hm₁ hm₂ Metric.isClosed_closedBall.measurableSet).ennreal_toReal

lemma ncard_prim_le (hdet : |planarBasisDet v₁' v₂'| = 1) (R : ℝ) :
    ((planarLatticePrim v₁' v₂' ∩ Metric.closedBall 0 R).ncard : ℝ) ≤ 18 * max R 1 ^ 2 := by
  have hdet0 : planarBasisDet v₁' v₂' ≠ 0 := fun h => by simp [h] at hdet
  have h1 : ((planarLatticePrim v₁' v₂' ∩ Metric.closedBall 0 R).ncard : ℝ) ≤
      ((planarLatticePrim v₁' v₂' ∩ Metric.closedBall 0 (max R 1)).ncard : ℝ) := by
    exact_mod_cast Set.ncard_le_ncard
      (Set.inter_subset_inter_right _ (Metric.closedBall_subset_closedBall (le_max_left _ _)))
      (finite_planarLatticePrim_inter_closedBall hdet0 _)
  have h2 := cylCount_le hdet (le_max_right R 1)
  unfold cylCount at h2
  linarith

/-- The primitive vectors of the lattices form an equivariant holonomy configuration in the
sense of PaperLib.  This is where the uniform bound `cylCount_le` is used: it makes the ball
counts integrable ("the mean measure is locally finite"). -/
theorem isEquivariantHolonomyConfig_prim
    (hdet : ∀ y, |planarBasisDet (v₁ y) (v₂ y)| = 1)
    (hm₁ : Measurable v₁) (hm₂ : Measurable v₂)
    (hequiv : ∀ (g : SL(2, ℝ)) (y : Y), planarLatticeSet (v₁ (g • y)) (v₂ (g • y)) =
      sl2PlanarAct g '' planarLatticeSet (v₁ y) (v₂ y))
    (ν : Measure Y) [IsFiniteMeasure ν] :
    IsEquivariantHolonomyConfig (fun y => planarLatticePrim (v₁ y) (v₂ y)) ν := by
  have hdet0 : ∀ y, planarBasisDet (v₁ y) (v₂ y) ≠ 0 := fun y h => by
    have := hdet y; simp [h] at this
  refine ⟨fun y => zero_notMem_planarLatticePrim (hdet0 y),
    fun y => countable_planarLatticePrim _ _, fun g y => ?_,
    fun B hB _ => measurable_tsum_prim hdet0 hm₁ hm₂ hB,
    fun R _ => ae_of_all _ fun y => finite_planarLatticePrim_inter_closedBall (hdet0 y) R,
    fun R _ => ?_⟩
  · rw [image_planarLatticePrim]
    refine planarLatticePrim_eq_of_set_eq (hdet0 _) ?_ ((hequiv g y).trans
      (image_planarLatticeSet g _ _))
    rw [planarBasisDet_sl2PlanarAct]; exact hdet0 y
  · refine Integrable.of_bound (measurable_ncard_prim hdet0 hm₁ hm₂ R).aestronglyMeasurable
      (18 * max R 1 ^ 2) (ae_of_all _ fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact ncard_prim_le (hdet y) R

/-- **Lemma 14.2, the Siegel–Veech formula for tori.**  `Y` is the space of tori of area one with
one marked point, i.e. of lattices `Λ_y = ℤ v₁(y) + ℤ v₂(y)` of covolume one, with
`Λ_{g y} = g Λ_y`; `ν` is an `SL(2, ℝ)`-invariant probability measure on `Y` (the measure
`μ_X`).  Then `∫ N_Y(L) dν(Y) = π c L²` for all `L > 0`, with `c = 1 / (2 ζ(2)) = 3 / π²`, and the
mean of `ξ_Y = ½ Σ_{v primitive} δ_v` is `c` times plane area.

As in the paper: the uniform bound `N_Y(L) ≤ 9 L²` (`cylCount_le`) makes the mean measure locally
finite; it is invariant and has no atom at the origin, hence a multiple `c` of area
(PaperLib's `existsUnique_siegelVeechConst`, proved there from the uniqueness of invariant Radon
measures on the punctured plane); dividing by `L²` and letting `L → ∞`, dominated convergence and
the pointwise asymptotic `tendsto_cylCount` give `π c = 3 / π`.

Hypotheses: `hdet`, `hequiv` (D) — "The space of such tori is the space `SL(2,ℝ)/SL(2,ℤ)` of
lattices of covolume one"; `hm₁`, `hm₂` (D) — a Borel choice of basis (a Borel section of
`SL(2,ℝ) → SL(2,ℝ)/SL(2,ℤ)`); `hν` (D) — "`μ_X` is the `SL(2,ℝ)`-invariant probability measure on
it" (only invariance is used: the conclusion holds for every invariant probability measure; its
existence, finiteness of the covolume of `SL(2,ℤ)`, is not needed here).  The first equality of
Lemma 14.2 (cylinders ↔ `±v`) is the flat-geometry input that makes `cylCount` the cylinder count
`N_Y(L)` and `½ Σ_{v primitive} δ_v` the measure `ξ_Y`. -/
theorem siegelVeech_torus
    (hdet : ∀ y, |planarBasisDet (v₁ y) (v₂ y)| = 1)
    (hm₁ : Measurable v₁) (hm₂ : Measurable v₂)
    (hequiv : ∀ (g : SL(2, ℝ)) (y : Y), planarLatticeSet (v₁ (g • y)) (v₂ (g • y)) =
      sl2PlanarAct g '' planarLatticeSet (v₁ y) (v₂ y))
    (ν : Measure Y) [IsProbabilityMeasure ν]
    (hν : ∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν) :
    (∀ L : ℝ, 0 < L → ∫ y, cylCount (v₁ y) (v₂ y) L ∂ν = Real.pi * (3 / Real.pi ^ 2) * L ^ 2) ∧
      ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞, Measurable f →
        ∫⁻ y, 2⁻¹ * ∑' w : planarLatticePrim (v₁ y) (v₂ y), f w ∂ν =
          ENNReal.ofReal (3 / Real.pi ^ 2) * ∫⁻ v, f v := by
  have hS := isEquivariantHolonomyConfig_prim hdet hm₁ hm₂ hequiv ν
  set c := siegelVeechConst (fun y => planarLatticePrim (v₁ y) (v₂ y)) ν with hc
  have hdet0 : ∀ y, planarBasisDet (v₁ y) (v₂ y) ≠ 0 := fun y h => by
    have := hdet y; simp [h] at this
  -- the mean count is `π (c / 2) L²`
  have hint : ∀ L : ℝ, 0 < L → ∫ y, cylCount (v₁ y) (v₂ y) L ∂ν = Real.pi * (c / 2) * L ^ 2 := by
    intro L hL
    have h := integral_holonomyBallCount hS hν hL
    simp only [holonomyBallCount_def] at h
    simp only [cylCount]
    rw [integral_div, h]
    ring
  -- identification of the constant
  have hc2 : c / 2 = 3 / Real.pi ^ 2 := by
    have hF : Tendsto (fun L => ∫ y, cylCount (v₁ y) (v₂ y) L / L ^ 2 ∂ν) atTop
        (𝓝 (∫ _y, 3 / Real.pi ∂ν)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 9) ?_ ?_
        (integrable_const _) (ae_of_all _ fun y => tendsto_cylCount (hdet y))
      · refine Eventually.of_forall fun L => ?_
        exact (((measurable_ncard_prim hdet0 hm₁ hm₂ L).div_const 2).div_const
          _).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
        refine ae_of_all _ fun y => ?_
        have h0 : 0 ≤ cylCount (v₁ y) (v₂ y) L := by unfold cylCount; positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
        exact cylCount_le (hdet y) hL
    have hconst : Tendsto (fun L => ∫ y, cylCount (v₁ y) (v₂ y) L / L ^ 2 ∂ν) atTop
        (𝓝 (Real.pi * (c / 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
      rw [integral_div, hint L hL]
      field_simp
    have h := tendsto_nhds_unique hconst hF
    simp only [integral_const, probReal_univ, one_smul] at h
    have hπ := Real.pi_pos
    field_simp at h ⊢
    linarith
  refine ⟨fun L hL => by rw [hint L hL, hc2], fun f hf => ?_⟩
  rw [lintegral_const_mul _ ?_]
  · have h := lintegral_siegelVeechENNReal hS hν hf
    simp only [siegelVeechENNReal_def] at h
    rw [h, ← mul_assoc, ← hc2, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat,
      div_eq_mul_inv,
      mul_comm (ENNReal.ofReal c)]
  · exact measurable_siegelVeechENNReal hS hf

end Space

end Torus

end RationalBilliards
