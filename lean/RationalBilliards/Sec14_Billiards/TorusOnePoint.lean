/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.ZerosMarked
import RationalBilliards.Sec14_Billiards.Tori

/-!
# Theorem 1.3 for tori with one marked point (Lemma 14.2)

Paper, tex 277–278 ("If `X` is a torus with one marked point, then `μ_X` is the invariant
probability measure on the space `SL/SL₂(ℤ)` of such tori"), Lemma 14.2 (tex 5465–5502): "In the
direction of a primitive vector `v ∈ Λ`, the closed geodesics parallel to `v` foliate the torus.
Removing the leaf through the marked point leaves a single cylinder, of circumference `|v|`, and
every cylinder arises in this way from exactly one pair `±v`."

* `IsTorus α v₁ v₂ P`: `(S₀, α)` is the torus `ℂ/Λ`, `Λ = ℤ v₁ + ℤ v₂`, marked at the origin:
  `P : ℂ → S₀` is the quotient map and `P^* ω = dz`;
* `two_mul_cylCount`: **the first equality of Lemma 14.2**;
* `theorem_1_3_torus`: Theorem 1.3 with its constant for tori with one marked point.
-/

open MeasureTheory Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat18Cnt

open Sat13

/-- (D) the plane of PaperLib's lattices as the complex plane -/
noncomputable def toC : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm

lemma toC_apply (w : EuclideanSpace ℝ (Fin 2)) : toC w = ⟨w.ofLp 0, w.ofLp 1⟩ := by
  have h : toC w = ∑ i, w.ofLp i • Complex.orthonormalBasisOneI i :=
    (Complex.orthonormalBasisOneI.sum_repr_symm w).symm
  rw [h, Fin.sum_univ_two]
  apply Complex.ext <;> simp

/-- (D) the lattice vectors, as complex numbers -/
noncomputable def lat (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) : ℂ :=
  toC (planarLatticeVec v₁ v₂ p)

lemma lat_eq (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (p : ℤ × ℤ) :
    lat v₁ v₂ p = p.1 * toC v₁ + p.2 * toC v₂ := by
  simp [lat, planarLatticeVec]

variable {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}

/-- the two basis vectors are independent -/
lemma indep (hdet : planarBasisDet v₁ v₂ ≠ 0) {s t s' t' : ℝ}
    (h : (s : ℂ) * toC v₁ + t * toC v₂ = s' * toC v₁ + t' * toC v₂) : s = s' ∧ t = t' := by
  rw [toC_apply, toC_apply] at h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  rw [planarBasisDet_def] at hdet
  constructor <;> refine mul_right_cancel₀ hdet ?_
  · linear_combination v₂.ofLp 1 * h1 - v₂.ofLp 0 * h2
  · linear_combination v₁.ofLp 0 * h2 - v₁.ofLp 1 * h1

lemma exists_coord (hdet : planarBasisDet v₁ v₂ ≠ 0) (z : ℂ) :
    ∃ s t : ℝ, z = s * toC v₁ + t * toC v₂ := by
  rw [planarBasisDet_def] at hdet
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s * (v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0) =
      z.re * v₂.ofLp 1 - z.im * v₂.ofLp 0 := ⟨_, div_mul_cancel₀ _ hdet⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (v₁.ofLp 0 * v₂.ofLp 1 - v₁.ofLp 1 * v₂.ofLp 0) =
      z.im * v₁.ofLp 0 - z.re * v₁.ofLp 1 := ⟨_, div_mul_cancel₀ _ hdet⟩
  refine ⟨s, t, ?_⟩
  rw [toC_apply, toC_apply]
  apply Complex.ext
  · simp
    refine mul_right_cancel₀ hdet ?_
    linear_combination -v₁.ofLp 0 * hs - v₂.ofLp 0 * ht
  · simp
    refine mul_right_cancel₀ hdet ?_
    linear_combination -v₁.ofLp 1 * hs - v₂.ofLp 1 * ht

/-- a primitive vector is part of a basis: `z = s u + t v` -/
lemma exists_basis (hdet : planarBasisDet v₁ v₂ ≠ 0) {p : ℤ × ℤ} (hp : Int.gcd p.1 p.2 = 1) :
    ∃ q : ℤ × ℤ, (∀ z : ℂ, ∃ s t : ℝ, z = s * lat v₁ v₂ q + t * lat v₁ v₂ p) ∧
      (∀ s t s' t' : ℝ, (s : ℂ) * lat v₁ v₂ q + t * lat v₁ v₂ p =
        s' * lat v₁ v₂ q + t' * lat v₁ v₂ p → s = s' ∧ t = t') ∧
      (∀ r : ℤ × ℤ, ∃ n k : ℤ, lat v₁ v₂ r = n * lat v₁ v₂ q + k * lat v₁ v₂ p) ∧
      ∀ n k : ℤ, ∃ r : ℤ × ℤ, lat v₁ v₂ r = n * lat v₁ v₂ q + k * lat v₁ v₂ p := by
  obtain ⟨a, b, hab⟩ := Int.isCoprime_iff_gcd_eq_one.2 hp
  have hab' : (a : ℂ) * p.1 + b * p.2 = 1 := by exact_mod_cast hab
  have habR : (a : ℝ) * p.1 + b * p.2 = 1 := by exact_mod_cast hab
  refine ⟨(-b, a), fun z => ?_, fun s t s' t' h => ?_, fun r => ?_, fun n k => ?_⟩
  · obtain ⟨x, y, rfl⟩ := exists_coord hdet z
    refine ⟨p.1 * y - p.2 * x, a * x + b * y, ?_⟩
    simp only [lat_eq]; push_cast
    linear_combination (-(x : ℂ) * toC v₁ - y * toC v₂) * hab'
  · simp only [lat_eq] at h
    have h1 := indep hdet (s := -b * s + t * p.1) (t := a * s + t * p.2) (s' := -b * s' + t' * p.1)
      (t' := a * s' + t' * p.2) (by push_cast at h ⊢; linear_combination h)
    constructor
    · linear_combination p.1 * h1.2 - p.2 * h1.1 - (s - s') * habR
    · linear_combination a * h1.1 + b * h1.2 - (t - t') * habR
  · refine ⟨p.1 * r.2 - p.2 * r.1, a * r.1 + b * r.2, ?_⟩
    simp only [lat_eq]; push_cast
    linear_combination (-(r.1 : ℂ) * toC v₁ - r.2 * toC v₂) * hab'
  · refine ⟨(-b * n + k * p.1, a * n + k * p.2), ?_⟩
    simp only [lat_eq]; push_cast; ring

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) **the torus `ℝ²/Λ` marked at the origin** (tex 277, 5465–5467), `Λ = ℤ v₁ + ℤ v₂`:
`P : ℂ → S₀` is the quotient map, the marked point is the image of `0`, and `P^* ω = dz`: the
straight line with velocity `v` in the plane maps to a path with velocity `v` -/
structure IsTorus (α : TranslationStructure S₀ p₀ κ) (v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (P : ℂ → S₀) : Prop where
  det : planarBasisDet v₁ v₂ ≠ 0
  cont : Continuous P
  surj : Function.Surjective P
  fiber : ∀ z w, P z = P w ↔ ∃ r : ℤ × ℤ, w = z + lat v₁ v₂ r
  marked : range p₀ = {P 0}
  mdiff : ∀ (z v : ℂ) (t : ℝ), MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => P (z + s * v)) t
  vel : ∀ (z v : ℂ) (t : ℝ), pathVelocity α (fun s : ℝ => P (z + s * v)) t = v

variable {α : TranslationStructure S₀ p₀ κ} {P : ℂ → S₀}

/-- a geodesic of the torus is the image of a straight line -/
lemma IsTorus.geo_eq (h : IsTorus α v₁ v₂ P) {γ : ℝ → S₀} {v z : ℂ} (hγ : IsGeo α γ v)
    (h0 : γ 0 = P z) (t : ℝ) : γ t = P (z + t * v) := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  have hℓ : Continuous fun s : ℝ => P (z + s * v) := h.cont.comp (by fun_prop)
  have hcl : IsClosed {t : ℝ | γ t = P (z + t * v)} := isClosed_eq hγ.cont hℓ
  have hop : IsOpen {t : ℝ | γ t = P (z + t * v)} := by
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have ht' : γ t = P (z + t * v) := ht
    have h1 := sol_of_geo h𝓛 hγ t
    have h2 := sol_of_vel h𝓛 (γ := fun s : ℝ => P (z + s * v)) (v := v) (t := t) hℓ.continuousAt
      (by rw [← ht']; exact hγ.notMem t)
      (Eventually.of_forall fun s => ⟨h.mdiff z v s, h.vel z v s⟩)
    have a1 := h1.cont.tendsto.eventually ((𝓛.c (γ t)).open_source.mem_nhds (𝓛.mem _))
    have a2 := h2.cont.tendsto.eventually ((𝓛.c (P (z + t * v))).open_source.mem_nhds (𝓛.mem _))
    filter_upwards [a1, a2, h1.dev, h2.dev] with s b1 b2 b3 b4
    rw [← ht'] at b2 b4
    exact (𝓛.c (γ t)).injOn b1 b2 (b3.trans b4.symm)
  have h3 := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, by simpa using h0⟩
  exact h3.ge (mem_univ t)

/-- period vectors of closed geodesics are primitive -/
lemma IsTorus.exists_prim (h : IsTorus α v₁ v₂ P) {γ : ℝ → S₀} {v : ℂ} (hγ : IsClosedGeo α γ v) :
    ∃ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧ v = lat v₁ v₂ p := by
  obtain ⟨z, hz⟩ := h.surj (γ 0)
  have hl := h.geo_eq hγ.toIsGeo hz.symm
  have h1 : P z = P (z + v) := by
    have h2 := hl 1
    rw [show γ 1 = γ 0 by simpa using hγ.periodic 0, ← hz] at h2
    simpa using h2
  obtain ⟨p, hp⟩ := (h.fiber _ _).1 h1
  have hv : v = lat v₁ v₂ p := add_left_cancel hp
  refine ⟨p, ?_, hv⟩
  have hd0 : Int.gcd p.1 p.2 ≠ 0 := fun hd => by
    rw [Int.gcd_eq_zero_iff] at hd
    refine hγ.ne_zero ?_
    rw [hv, lat_eq, hd.1, hd.2]; simp
  by_contra hd1
  set d := Int.gcd p.1 p.2 with hd
  have hd2 : 2 ≤ d := by omega
  obtain ⟨a, ha⟩ : (d : ℤ) ∣ p.1 := Int.gcd_dvd_left ..
  obtain ⟨b, hb⟩ : (d : ℤ) ∣ p.2 := Int.gcd_dvd_right ..
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
  refine hγ.primitive (1 / d) ⟨by positivity, ?_⟩ ?_
  · rw [div_lt_one (by linarith)]; linarith
  rw [hl, ← hz]
  refine ((h.fiber _ _).2 ⟨(a, b), ?_⟩).symm
  have ha' : (p.1 : ℂ) = d * a := by exact_mod_cast ha
  have hb' : (p.2 : ℂ) = d * b := by exact_mod_cast hb
  rw [hv, lat_eq, lat_eq, ha', hb']
  push_cast
  field_simp

/-- **the closed geodesics in the class of a primitive vector form one band**, the image of an open
strip between two consecutive lines through lattice points -/
lemma IsTorus.core_eq (h : IsTorus α v₁ v₂ P) {p : ℤ × ℤ} (hp : Int.gcd p.1 p.2 = 1) :
    ∃ u : ℂ, core α (lat v₁ v₂ p) =
      P '' ((fun x : ℝ × ℝ => (x.1 : ℂ) * u + x.2 * lat v₁ v₂ p) '' (Ioo 0 1 ×ˢ univ)) := by
  obtain ⟨q, h1, h2, h3, h4⟩ := exists_basis h.det hp
  obtain ⟨u, hu⟩ : ∃ u, u = lat v₁ v₂ q := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = lat v₁ v₂ p := ⟨_, rfl⟩
  rw [← hv]
  simp only [← hu, ← hv] at h1 h2 h3 h4
  have hv0 : v ≠ 0 := fun h0 => by
    have := (h2 0 0 0 1 (by simp [h0])).2
    norm_num at this
  refine ⟨u, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨γ, hγ, rfl⟩
    obtain ⟨z, hz⟩ := h.surj (γ 0)
    have hl := h.geo_eq hγ.toIsGeo hz.symm
    obtain ⟨s, t, rfl⟩ := h1 z
    obtain ⟨r, hr⟩ := h4 (-⌊s⌋) 0
    have hs : Int.fract s ≠ 0 := fun hs0 => by
      refine hγ.notMem (-t) ?_
      rw [h.marked, hl, mem_singleton_iff]
      refine (h.fiber _ _).2 ⟨r, ?_⟩
      have h5 : (s : ℂ) = (⌊s⌋ : ℂ) := by
        have := Int.self_sub_floor s
        rw [hs0] at this
        exact_mod_cast (sub_eq_zero.1 this)
      rw [hr, h5]; push_cast; ring
    refine ⟨_, ⟨(Int.fract s, t), ⟨⟨(Int.fract_nonneg s).lt_of_ne' hs, Int.fract_lt_one s⟩,
      mem_univ _⟩, rfl⟩, ?_⟩
    rw [← hz]
    refine ((h.fiber _ _).2 ⟨r, ?_⟩).symm
    rw [hr, ← Int.self_sub_floor]; push_cast; ring
  · rintro _ ⟨_, ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩, rfl⟩
    have hs' : (0 : ℝ) < s ∧ s < 1 := hs
    simp only
    refine ⟨fun τ : ℝ => P (s * u + t * v + τ * v), ⟨⟨h.cont.comp (by fun_prop), fun τ hτ => ?_,
      h.mdiff _ _, h.vel _ _⟩, hv0, fun τ => ?_, fun τ hτ e => ?_⟩, by simp⟩
    · rw [h.marked, mem_singleton_iff] at hτ
      obtain ⟨r, hr⟩ := (h.fiber _ _).1 hτ.symm
      obtain ⟨n, k, hnk⟩ := h3 r
      have h5 := (h2 s (t + τ) n k
        (by rw [zero_add, hnk] at hr; push_cast; linear_combination hr)).1
      rw [h5] at hs'
      have h6 : (0 : ℤ) < n ∧ n < 1 := by exact_mod_cast hs'
      omega
    · exact ((h.fiber _ _).2 ⟨p, by rw [← hv]; push_cast; ring⟩).symm
    · obtain ⟨r, hr⟩ := (h.fiber _ _).1 e.symm
      obtain ⟨n, k, hnk⟩ := h3 r
      have h5 := (h2 0 τ n k (by rw [hnk] at hr; push_cast at hr ⊢; linear_combination hr)).2
      rw [h5] at hτ
      have h7 : (0 : ℝ) < k ∧ (k : ℝ) < 1 := hτ
      have h6 : (0 : ℤ) < k ∧ k < 1 := by exact_mod_cast h7
      omega

/-- each primitive vector gives a nonempty connected band -/
lemma IsTorus.isConnected_core (h : IsTorus α v₁ v₂ P) {p : ℤ × ℤ} (hp : Int.gcd p.1 p.2 = 1) :
    IsConnected (core α (lat v₁ v₂ p)) := by
  obtain ⟨u, hu⟩ := h.core_eq hp
  rw [hu]
  have h1 : IsConnected (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :=
    (isConnected_Ioo one_pos).prod isConnected_univ
  exact (h1.image _ (by fun_prop)).image _ h.cont.continuousOn

/-- **the cylinders of the marked torus are the primitive vectors up to sign** -/
lemma IsTorus.vec_bijOn (h : IsTorus α v₁ v₂ P) : BijOn (Cylinder.vec (α := α)) univ
    {v | v ∈ toC '' planarLatticePrim v₁ v₂ ∧ Pos v} := by
  have hprim : ∀ v, v ∈ toC '' planarLatticePrim v₁ v₂ ↔
      ∃ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧ v = lat v₁ v₂ p := fun v => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, rfl⟩ := mem_planarLatticePrim_iff.1 hw
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, mem_planarLatticePrim_iff.2 ⟨p, hp, rfl⟩, rfl⟩
  have hc : ∀ c : Cylinder α, ∃ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧ c.vec = lat v₁ v₂ p := fun c => by
    obtain ⟨x, hx⟩ := c.nonempty
    obtain ⟨γ, hγ, -⟩ := (c.band_eq hx).1
    exact h.exists_prim hγ
  refine ⟨fun c _ => ⟨(hprim _).2 (hc c), c.pos⟩, fun c _ c' _ he => ?_, fun v hv => ?_⟩
  · have key : ∀ c : Cylinder α, c.band = core α c.vec := fun c => by
      obtain ⟨p, hp, hcp⟩ := hc c
      obtain ⟨x, hx⟩ := c.nonempty
      obtain ⟨h1, h2⟩ := c.band_eq hx
      rw [h2]
      rw [hcp] at h1 ⊢
      exact (h.isConnected_core hp).isPreconnected.connectedComponentIn h1
    exact Cylinder.ext he (by rw [key, key]; exact congrArg _ he)
  · obtain ⟨h1, h2⟩ := hv
    obtain ⟨p, hp, rfl⟩ := (hprim _).1 h1
    obtain ⟨x, hx⟩ := (h.isConnected_core hp).nonempty
    refine ⟨mkCyl h2.ne_zero hx, mem_univ _, (mkCyl_vec h2.ne_zero hx).resolve_right fun h3 => ?_⟩
    have h4 := (mkCyl h2.ne_zero hx).pos
    rw [h3] at h4
    exact not_pos_neg h2 h4

/-- **the first equality of Lemma 14.2** (tex 5468, 5476–5481):
`N_X(L) = ½ #{v ∈ Λ primitive : |v| ≤ L}` -/
theorem IsTorus.two_mul_cylCount (h : IsTorus α v₁ v₂ P) (L : ℝ) :
    2 * cylCount α L = (planarLatticePrim v₁ v₂ ∩ closedBall 0 L).encard := by
  set A : Set ℂ := {v | (v ∈ toC '' planarLatticePrim v₁ v₂ ∧ Pos v) ∧ ‖v‖ ≤ L} with hA
  have hb := h.vec_bijOn
  have h1 : cylCount α L = A.encard := by
    have h2 : A = Cylinder.vec (α := α) '' {c | ‖c.vec‖ ≤ L} := by
      ext v
      constructor
      · rintro ⟨hv, hL⟩
        obtain ⟨c, -, rfl⟩ := hb.surjOn hv
        exact ⟨c, hL, rfl⟩
      · rintro ⟨c, hL, rfl⟩
        exact ⟨hb.mapsTo (mem_univ c), hL⟩
    rw [h2, ((injOn_univ.1 hb.injOn).injOn).encard_image]
    rfl
  have hneg : ∀ v, v ∈ toC '' planarLatticePrim v₁ v₂ → -v ∈ toC '' planarLatticePrim v₁ v₂ := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_planarLatticePrim_iff.1 hw
    refine ⟨planarLatticeVec v₁ v₂ (-p.1, -p.2), mem_planarLatticePrim_iff.2 ⟨_, by simpa, rfl⟩, ?_⟩
    rw [← map_neg]; congr 1
    simp [planarLatticeVec]; abel
  have h3 : toC '' (planarLatticePrim v₁ v₂ ∩ closedBall 0 L) = A ∪ Neg.neg '' A := by
    ext v
    constructor
    · rintro ⟨w, ⟨hw, hL⟩, rfl⟩
      have hL' : ‖toC w‖ ≤ L := by rw [toC.norm_map]; simpa using hL
      have h0 : toC w ≠ 0 := by
        intro h0
        have : w = 0 := by simpa using h0
        exact zero_notMem_planarLatticePrim h.det (this ▸ hw)
      rcases pos_or h0 with h4 | h4
      · exact Or.inl ⟨⟨mem_image_of_mem _ hw, h4⟩, hL'⟩
      · exact Or.inr ⟨-toC w, ⟨⟨hneg _ (mem_image_of_mem _ hw), h4⟩, by rwa [norm_neg]⟩, neg_neg _⟩
    · have key : ∀ v ∈ toC '' planarLatticePrim v₁ v₂, ‖v‖ ≤ L →
          v ∈ toC '' (planarLatticePrim v₁ v₂ ∩ closedBall 0 L) := by
        rintro _ ⟨w, hw, rfl⟩ hL
        exact ⟨w, ⟨hw, by simpa using hL⟩, rfl⟩
      rintro (hv | ⟨v, hv, rfl⟩)
      · exact key _ hv.1.1 hv.2
      · exact key _ (hneg _ hv.1.1) (by rw [norm_neg]; exact hv.2)
  have h4 : Disjoint A (Neg.neg '' A) := by
    rw [Set.disjoint_left]
    rintro _ h5 ⟨v, hv, rfl⟩
    exact not_pos_neg hv.1.2 h5.1.2
  rw [h1, ← (toC.injective.injOn).encard_image, h3, encard_union_eq h4,
    (neg_injective.injOn).encard_image, two_mul]

/-- `N_X(L)` as a real number -/
theorem IsTorus.toNat_cylCount (h : IsTorus α v₁ v₂ P) (L : ℝ) :
    cylCount α L < ⊤ ∧ ((cylCount α L).toNat : ℝ) = Torus.cylCount v₁ v₂ L := by
  have h1 := h.two_mul_cylCount L
  have h2 := finite_planarLatticePrim_inter_closedBall h.det L
  have h3 : cylCount α L ≠ ⊤ := fun h3 => by
    rw [h3, ← h2.cast_ncard_eq] at h1
    exact absurd h1 (by simp)
  refine ⟨lt_top_iff_ne_top.2 h3, ?_⟩
  lift cylCount α L to ℕ using h3 with n
  rw [← h2.cast_ncard_eq] at h1
  have h4 : 2 * n = (planarLatticePrim v₁ v₂ ∩ closedBall 0 L).ncard := by exact_mod_cast h1
  rw [Torus.cylCount, ← h4, ENat.toNat_natCast]
  push_cast; ring

/-- **Theorem 1.3 for tori with one marked point** (tex 277–278, 294–303, Lemma 14.2).  `Y` is the
space of tori of area one with one marked point, `y` the torus of `Λ_y = ℤ v₁(y) + ℤ v₂(y)`, with
`Λ_{g y} = g Λ_y`, and `ν = μ_X` its invariant probability measure.  Then `N_Y(L)`, the number of
cylinders, satisfies Theorem 1.3 at every `y`, and `c_cyl(ν) = 3/π² = 1/(2 ζ(2))`. -/
theorem theorem_1_3_torus {Y : Type*} [MeasurableSpace Y] [MulAction SL(2, ℝ) Y]
    {v₁ v₂ : Y → EuclideanSpace ℝ (Fin 2)} {α : Y → TranslationStructure S₀ p₀ κ} {P : Y → ℂ → S₀}
    (h : ∀ y, IsTorus (α y) (v₁ y) (v₂ y) (P y))
    (hdet : ∀ y, |planarBasisDet (v₁ y) (v₂ y)| = 1) (hm₁ : Measurable v₁) (hm₂ : Measurable v₂)
    (hequiv : ∀ (g : SL(2, ℝ)) (y : Y), planarLatticeSet (v₁ (g • y)) (v₂ (g • y)) =
      sl2PlanarAct g '' planarLatticeSet (v₁ y) (v₂ y))
    (ν : Measure Y) [IsProbabilityMeasure ν] (hν : ∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν)
    (y : Y) :
    CylAsymptotics ν (fun y => cylCount (α y)) y ∧
      ccyl ν (fun y => cylCount (α y)) = ENNReal.ofReal (3 / π ^ 2) := by
  have hπ := Real.pi_pos
  have hval : ∀ (y : Y) (L : ℝ), ((cylCount (α y) L : ℕ∞) : ℝ≥0∞) =
      ENNReal.ofReal (Torus.cylCount (v₁ y) (v₂ y) L) := fun y L => by
    obtain ⟨h1, h2⟩ := (h y).toNat_cylCount L
    rw [← h2, ENNReal.ofReal_natCast]
    lift cylCount (α y) L to ℕ using h1.ne with n
    rw [ENat.toNat_natCast]; simp
  have hmean : ∀ L : ℝ, 0 < L → ∫⁻ y, ((cylCount (α y) L : ℕ∞) : ℝ≥0∞) ∂ν =
      ENNReal.ofReal (π * L ^ 2) * ENNReal.ofReal (3 / π ^ 2) := fun L hL => by
    have h1 := (Torus.siegelVeech_torus hdet hm₁ hm₂ hequiv ν hν).1 L hL
    have hmeas : Measurable fun y => Torus.cylCount (v₁ y) (v₂ y) L :=
      (Torus.measurable_ncard_prim (fun y => (h y).det) hm₁ hm₂ L).div_const 2
    have hb : ∀ y, ‖Torus.cylCount (v₁ y) (v₂ y) L‖ ≤ 9 * max L 1 ^ 2 := fun y => by
      have h2 := Torus.ncard_prim_le (hdet y) L
      rw [Torus.cylCount, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      linarith
    simp_rw [hval]
    rw [← ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound hmeas.aestronglyMeasurable _ (ae_of_all _ hb))
      (ae_of_all _ fun y => by simp only [Torus.cylCount, Pi.zero_apply]; positivity), h1,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hc : ccyl ν (fun y => cylCount (α y)) = ENNReal.ofReal (3 / π ^ 2) := by
    rw [ccyl, hmean 1 one_pos]
    simp only [one_pow, mul_one]
    rw [← ENNReal.ofReal_mul hπ.le, ← ENNReal.ofReal_div_of_pos hπ]
    congr 1; field_simp
  refine ⟨⟨?_, ?_, fun L hL => ?_, fun L => ((h y).toNat_cylCount L).1, ?_⟩, hc⟩
  · rw [hc]; exact ENNReal.ofReal_pos.2 (by positivity)
  · rw [hc]; exact ENNReal.ofReal_lt_top
  · rw [hc]; exact hmean L hL
  · rw [hc, ENNReal.toReal_ofReal (by positivity), show π * (3 / π ^ 2) = 3 / π by field_simp]
    refine (Torus.tendsto_cylCount (hdet y)).congr fun L => ?_
    rw [((h y).toNat_cylCount L).2]

end Surface

end Sat18Cnt
end RationalBilliards
