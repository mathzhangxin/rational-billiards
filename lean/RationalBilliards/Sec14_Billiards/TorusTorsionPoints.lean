/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.TorusSpace
import RationalBilliards.Sec14_Billiards.RectangleConstant

/-!
# Theorem 1.3 for tori marked at the points of order dividing `n`

Remark 1.5 (3) and Example 14.4 (tex 360–363, 5603–5613): "`X_Q` is a torus with four marked points.
Here `c_cyl(μ_{X_Q}) = 6/π²`, which is twice the constant `1/(2ζ(2)) = 3/π²` of a torus with one
marked point"; "Each primitive integer direction has exactly two marked leaves …, hence two bands."

* `IsTorusN α v₁ v₂ P n`: the torus `ℂ/Λ` marked at the points `x` with `n x = 0`;
* `IsTorusN.cylCount_eq`: `N_X(L)` is `n` times the number for one marked point: `n` bands
  in each direction;
* `torTSN g n`: these tori as translation structures on one smooth torus;
* **`theorem_1_3_torsion`**: Theorem 1.3 for them, for the invariant probability measure on
  `SL(2, ℝ)/SL(2, ℤ)` (the orbit of such a torus is this space: the marked points are determined by
  the lattice), with `c_cyl = 3n/π²`; for `n = 2` this is `6/π²`;
* `theorem_1_3_two_torsion`: the value `6/π²` of Remark 1.5 (3).

That `X_Q` for the `a × b` rectangle is such a torus with `n = 2` is `rect_laid` in
`Sec14_Billiards/RectangleUnfolding.lean`.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat18Cnt

open Sat13 Sat18 Sat12Com

section Surface

variable {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
  {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) the torus `ℝ²/Λ` marked at the points of order dividing `n` -/
structure IsTorusN (α : TranslationStructure S₀ p₀ κ) (v₁ v₂ : EuclideanSpace ℝ (Fin 2))
    (P : ℂ → S₀) (n : ℕ) : Prop where
  hn : n ≠ 0
  det : planarBasisDet v₁ v₂ ≠ 0
  cont : Continuous P
  surj : Function.Surjective P
  opn : IsOpenMap P
  fiber : ∀ z w, P z = P w ↔ ∃ r : ℤ × ℤ, w = z + lat v₁ v₂ r
  marked : ∀ z, P z ∈ range p₀ ↔ ∃ r : ℤ × ℤ, n * z = lat v₁ v₂ r
  mdiff : ∀ (z v : ℂ) (t : ℝ), MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => P (z + s * v)) t
  vel : ∀ (z v : ℂ) (t : ℝ), pathVelocity α (fun s : ℝ => P (z + s * v)) t = v

variable {α : TranslationStructure S₀ p₀ κ} {P : ℂ → S₀} {n : ℕ}

/-- a geodesic of the torus is the image of a straight line -/
lemma IsTorusN.geo_eq (h : IsTorusN α v₁ v₂ P n) {γ : ℝ → S₀} {v z : ℂ} (hγ : IsGeo α γ v)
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
lemma IsTorusN.exists_prim (h : IsTorusN α v₁ v₂ P n) {γ : ℝ → S₀} {v : ℂ}
    (hγ : IsClosedGeo α γ v) :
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

/-- (D) the `j`-th open strip between consecutive lines through marked points -/
noncomputable def strN (n : ℕ) (u v : ℂ) (j : ℕ) : Set ℂ :=
  (fun x : ℝ × ℝ => (x.1 : ℂ) * u + x.2 * v) '' (Ioo ((j : ℝ) / n) ((j + 1) / n) ×ˢ univ)

/-- **`n` bands in each primitive direction** (tex 5605–5607 for `n = 2`) -/
lemma IsTorusN.core_eq (h : IsTorusN α v₁ v₂ P n) {p : ℤ × ℤ} (hp : Int.gcd p.1 p.2 = 1) :
    ∃ u : ℂ, core α (lat v₁ v₂ p) = ⋃ j : Fin n, P '' strN n u (lat v₁ v₂ p) j ∧
      (∀ j : Fin n, IsOpen (P '' strN n u (lat v₁ v₂ p) j)) ∧
      (∀ j : Fin n, IsConnected (P '' strN n u (lat v₁ v₂ p) j)) ∧
      Pairwise fun i j : Fin n =>
        Disjoint (P '' strN n u (lat v₁ v₂ p) i) (P '' strN n u (lat v₁ v₂ p) j) := by
  obtain ⟨q, h1, h2, h3, h4⟩ := exists_basis h.det hp
  obtain ⟨u, hu⟩ : ∃ u, u = lat v₁ v₂ q := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = lat v₁ v₂ p := ⟨_, rfl⟩
  rw [← hv]
  simp only [← hu, ← hv] at h1 h2 h3 h4
  have hv0 : v ≠ 0 := fun h0 => by
    have := (h2 0 0 0 1 (by simp [h0])).2
    norm_num at this
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h.hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast h.hn
  -- the marked points are on the lines `s ∈ ℤ / n`
  have hmk : ∀ s t : ℝ, P (s * u + t * v) ∈ range p₀ → ∃ k : ℤ, n * s = k := fun s t hst => by
    obtain ⟨r, hr⟩ := (h.marked _).1 hst
    obtain ⟨a, b, hab⟩ := h3 r
    refine ⟨a, (h2 (n * s) (n * t) a b ?_).1⟩
    rw [hab] at hr; push_cast; linear_combination hr
  have hmk' : ∀ (s : ℝ) (k : ℤ), n * s = k → ∃ t : ℝ, P (s * u + t * v) ∈ range p₀ :=
    fun s k hk => by
    obtain ⟨r, hr⟩ := h4 k 0
    refine ⟨0, (h.marked _).2 ⟨r, ?_⟩⟩
    have hk' : (n : ℂ) * s = k := by exact_mod_cast hk
    rw [hr]; push_cast; linear_combination u * hk'
  refine ⟨u, Subset.antisymm ?_ ?_, fun j => ?_, fun j => ?_, fun i j hij => ?_⟩
  · rintro x ⟨γ, hγ, rfl⟩
    obtain ⟨z, hz⟩ := h.surj (γ 0)
    have hl := h.geo_eq hγ.toIsGeo hz.symm
    obtain ⟨s, t, rfl⟩ := h1 z
    obtain ⟨r, hr⟩ := h4 (-⌊s⌋) 0
    set f := Int.fract s with hf
    have hf0 : 0 ≤ f := Int.fract_nonneg s
    have hf1 : f < 1 := Int.fract_lt_one s
    have hsf : (f : ℂ) = s - (⌊s⌋ : ℂ) := by rw [hf, ← Int.self_sub_floor]; push_cast; ring
    set j := ⌊n * f⌋₊ with hj
    have hnf : 0 ≤ n * f := mul_nonneg hn0.le hf0
    have hj1 : (j : ℝ) ≤ n * f := Nat.floor_le hnf
    have hj2 : n * f < j + 1 := Nat.lt_floor_add_one _
    have hjn : j < n := by
      have : (j : ℝ) < n := by nlinarith
      exact_mod_cast this
    have hne : (j : ℝ) ≠ n * f := fun he => by
      obtain ⟨t', ht'⟩ := hmk' s (j + n * ⌊s⌋) (by
        have h5 : f = s - ⌊s⌋ := (Int.self_sub_floor s).symm
        rw [h5] at he; push_cast; linear_combination -he)
      refine hγ.notMem (t' - t) ?_
      rw [hl]
      convert ht' using 2; push_cast; ring
    refine mem_iUnion.2 ⟨⟨j, hjn⟩, f * u + t * v, ⟨(f, t), ⟨⟨?_, ?_⟩, mem_univ _⟩, rfl⟩, ?_⟩
    · rw [div_lt_iff₀ hn0]; exact lt_of_le_of_ne (by linarith) (by rw [mul_comm]; exact hne)
    · rw [lt_div_iff₀ hn0]; linarith
    · rw [← hz]
      refine ((h.fiber _ _).2 ⟨r, ?_⟩).symm
      rw [hr, hsf]; push_cast; ring
  · refine iUnion_subset fun j => ?_
    rintro _ ⟨_, ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩, rfl⟩
    have hs' : (j.1 : ℝ) / n < s ∧ s < (j.1 + 1) / n := hs
    simp only
    refine ⟨fun τ : ℝ => P (s * u + t * v + τ * v), ⟨⟨h.cont.comp (by fun_prop), fun τ hτ => ?_,
      h.mdiff _ _, h.vel _ _⟩, hv0, fun τ => ?_, fun τ hτ e => ?_⟩, by simp⟩
    · obtain ⟨k, hk⟩ := hmk s (t + τ) (by convert hτ using 2; push_cast; ring)
      have h5 : (j.1 : ℝ) < k ∧ (k : ℝ) < j.1 + 1 := by
        rw [← hk]
        exact ⟨by have := (div_lt_iff₀ hn0).1 hs'.1; linarith,
          by have := (lt_div_iff₀ hn0).1 hs'.2; linarith⟩
      have h6 : (j.1 : ℤ) < k ∧ k < j.1 + 1 := by exact_mod_cast h5
      omega
    · exact ((h.fiber _ _).2 ⟨p, by rw [← hv]; push_cast; ring⟩).symm
    · obtain ⟨r, hr⟩ := (h.fiber _ _).1 e.symm
      obtain ⟨n', k, hnk⟩ := h3 r
      have h5 := (h2 0 τ n' k (by rw [hnk] at hr; push_cast at hr ⊢; linear_combination hr)).2
      rw [h5] at hτ
      have h7 : (0 : ℝ) < k ∧ (k : ℝ) < 1 := hτ
      have h6 : (0 : ℤ) < k ∧ k < 1 := by exact_mod_cast h7
      omega
  · refine h.opn _ ?_
    -- the strip is the preimage of an interval under the coordinate `s`
    have h5 : strN n u v j = {z | ∀ s t : ℝ, z = s * u + t * v →
        s ∈ Ioo ((j.1 : ℝ) / n) ((j.1 + 1) / n)} := by
      ext z
      constructor
      · rintro ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩ s' t' he
        obtain ⟨rfl, -⟩ := h2 s t s' t' he
        exact hs
      · intro hz
        obtain ⟨s, t, rfl⟩ := h1 z
        exact ⟨(s, t), ⟨hz s t rfl, mem_univ _⟩, rfl⟩
    -- the coordinates are a linear homeomorphism
    let e : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun x => (x.1 : ℂ) * u + x.2 * v
        map_add' := fun x y => by simp; ring
        map_smul' := fun c x => by simp; ring }
    have hei : Function.Injective e := fun x y hxy => by
      obtain ⟨a1, a2⟩ := h2 x.1 x.2 y.1 y.2 hxy
      exact Prod.ext a1 a2
    have hes : Function.Surjective e := fun z => by
      obtain ⟨s, t, rfl⟩ := h1 z; exact ⟨(s, t), rfl⟩
    let E := (LinearEquiv.ofBijective e ⟨hei, hes⟩).toContinuousLinearEquiv
    exact E.toHomeomorph.isOpenMap _ (isOpen_Ioo.prod isOpen_univ)
  · have h5 : IsConnected (Ioo ((j.1 : ℝ) / n) ((j.1 + 1) / n) ×ˢ (univ : Set ℝ)) :=
      (isConnected_Ioo (by gcongr; linarith)).prod isConnected_univ
    exact (h5.image _ (by fun_prop)).image _ h.cont.continuousOn
  · refine disjoint_left.2 ?_
    rintro _ ⟨_, ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨s', t'⟩, ⟨hs', -⟩, rfl⟩, he⟩
    have a1 : (i.1 : ℝ) / n < s ∧ s < (i.1 + 1) / n := hs
    have a2 : (j.1 : ℝ) / n < s' ∧ s' < (j.1 + 1) / n := hs'
    rw [div_lt_iff₀ hn0, lt_div_iff₀ hn0] at a1 a2
    obtain ⟨r, hr⟩ := (h.fiber _ _).1 he
    obtain ⟨a, b, hab⟩ := h3 r
    have h5 := (h2 s t (s' + a) (t' + b) (by
      rw [hab] at hr; push_cast; linear_combination hr)).1
    have hi : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have hj : (j.1 : ℝ) + 1 ≤ n := by exact_mod_cast j.2
    have hi0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j.1 := Nat.cast_nonneg _
    have h6 : (a : ℝ) < 1 ∧ (-1 : ℝ) < a := by constructor <;> nlinarith
    have h7 : a < 1 ∧ -1 < a := by exact_mod_cast h6
    have h8 : a = 0 := by omega
    rw [h8, Int.cast_zero, add_zero] at h5
    subst h5
    have h9 : (i.1 : ℝ) < j.1 + 1 ∧ (j.1 : ℝ) < i.1 + 1 := by constructor <;> linarith
    have h10 : i.1 < j.1 + 1 ∧ j.1 < i.1 + 1 := by exact_mod_cast h9
    exact hij (Fin.ext (by omega))

/-- the components of a disjoint union of open connected sets -/
lemma component_iUnion {X ι : Type*} [TopologicalSpace X] {B : ι → Set X} (ho : ∀ j, IsOpen (B j))
    (hc : ∀ j, IsConnected (B j)) (hd : Pairwise fun i j => Disjoint (B i) (B j)) {j : ι} {x : X}
    (hx : x ∈ B j) : connectedComponentIn (⋃ i, B i) x = B j := by
  refine Subset.antisymm ?_ ((hc j).isPreconnected.subset_connectedComponentIn hx
    (subset_iUnion B j))
  have hxU : x ∈ ⋃ i, B i := mem_iUnion.2 ⟨j, hx⟩
  have h1 := isPreconnected_connectedComponentIn (F := ⋃ i, B i) (x := x)
  refine h1.subset_left_of_subset_union (ho j)
    (v := ⋃ i ∈ {i | i ≠ j}, B i) (isOpen_biUnion fun i _ => ho i) ?_ ?_
    ⟨x, mem_connectedComponentIn hxU, hx⟩
  · exact disjoint_iUnion₂_right.2 fun i hi => hd (Ne.symm hi)
  · refine (connectedComponentIn_subset _ _).trans (iUnion_subset fun i => ?_)
    by_cases hi : i = j
    · subst hi; exact subset_union_left
    · exact (subset_biUnion_of_mem (u := fun i => B i) (show i ∈ {i | i ≠ j} from hi)).trans
        subset_union_right

/-- **`N_X(L)` is `n` times the number of the torus with one marked point** (Lemma 14.2 and
tex 5605–5607) -/
theorem IsTorusN.cylCount_eq (h : IsTorusN α v₁ v₂ P n) {m' : ℕ} {p₀' : Fin m' → S₀}
    {κ' : Fin m' → ℕ} {β : TranslationStructure S₀ p₀' κ'} {P' : ℂ → S₀}
    (h' : IsTorus β v₁ v₂ P') (L : ℝ) : cylCount α L = n * cylCount β L := by
  set A : Set ℂ := {v | (v ∈ toC '' planarLatticePrim v₁ v₂ ∧ Pos v) ∧ ‖v‖ ≤ L} with hA
  have hb := h'.vec_bijOn
  have hA1 : cylCount β L = A.encard := by
    have h2 : A = Cylinder.vec (α := β) '' {c | ‖c.vec‖ ≤ L} := by
      ext v
      constructor
      · rintro ⟨hv, hL⟩
        obtain ⟨c, -, rfl⟩ := hb.surjOn hv
        exact ⟨c, hL, rfl⟩
      · rintro ⟨c, hL, rfl⟩
        exact ⟨hb.mapsTo (mem_univ c), hL⟩
    rw [h2, ((injOn_univ.1 hb.injOn).injOn).encard_image]
    rfl
  have hcore : ∀ v ∈ toC '' planarLatticePrim v₁ v₂, ∃ u : ℂ,
      core α v = ⋃ j : Fin n, P '' strN n u v j ∧ (∀ j : Fin n, IsOpen (P '' strN n u v j)) ∧
      (∀ j : Fin n, IsConnected (P '' strN n u v j)) ∧
      Pairwise fun i j : Fin n => Disjoint (P '' strN n u v i) (P '' strN n u v j) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨p, hp, rfl⟩ := mem_planarLatticePrim_iff.1 hw
    exact h.core_eq hp
  choose! u h1 h2 h3 h4 using hcore
  -- the cylinders are the pairs of a primitive vector up to sign and a strip
  have hset : (fun c : Cylinder α => (c.vec, c.band)) '' {c | ‖c.vec‖ ≤ L} =
      (fun x : ℂ × Fin n => (x.1, P '' strN n (u x.1) x.1 x.2)) '' (A ×ˢ univ) := by
    ext ⟨v, B⟩
    constructor
    · rintro ⟨c, hc, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨x, hx⟩ := c.nonempty
      obtain ⟨hxc, hb⟩ := c.band_eq hx
      have hxc' := hxc
      obtain ⟨γ, hγ, hγ0⟩ := hxc'
      obtain ⟨p', hp', hv'⟩ := h.exists_prim hγ
      have hv : c.vec ∈ toC '' planarLatticePrim v₁ v₂ :=
        ⟨_, mem_planarLatticePrim_iff.2 ⟨p', hp', rfl⟩, hv'.symm⟩
      rw [h1 _ hv] at hxc
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxc
      refine ⟨(c.vec, j), ⟨⟨⟨hv, c.pos⟩, hc⟩, mem_univ _⟩, ?_⟩
      refine Prod.ext rfl ?_
      change P '' strN n (u c.vec) c.vec j = c.band
      rw [hb, h1 _ hv, component_iUnion (h2 _ hv) (h3 _ hv) (h4 _ hv) hj]
    · rintro ⟨⟨w, j⟩, ⟨⟨⟨hw, hpos⟩, hL⟩, -⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨x, hx⟩ := (h3 _ hw j).nonempty
      have hxc : x ∈ core α w := by rw [h1 _ hw]; exact mem_iUnion.2 ⟨j, hx⟩
      let c : Cylinder α := ⟨(w, P '' strN n (u w) w j), hpos, x, hxc, by
        change _ = connectedComponentIn (core α w) x
        rw [h1 _ hw, component_iUnion (h2 _ hw) (h3 _ hw) (h4 _ hw) hx]⟩
      exact ⟨c, hL, rfl⟩
  have hinj : Function.Injective fun c : Cylinder α => (c.vec, c.band) := fun c c' hcc =>
    Cylinder.ext (Prod.mk.inj hcc).1 (Prod.mk.inj hcc).2
  have hinj' : InjOn (fun x : ℂ × Fin n => (x.1, P '' strN n (u x.1) x.1 x.2)) (A ×ˢ univ) := by
    rintro ⟨v, i⟩ hv ⟨v', j⟩ hv' he
    obtain ⟨rfl, he'⟩ := Prod.mk.inj he
    refine Prod.ext rfl ?_
    by_contra hij
    have hv1 := hv.1.1.1
    have h5 : Disjoint (P '' strN n (u v) v i) (P '' strN n (u v) v j) := h4 _ hv1 hij
    change P '' strN n (u v) v i = P '' strN n (u v) v j at he'
    rw [he', disjoint_self] at h5
    exact (h3 _ hv1 j).nonempty.ne_empty h5
  rw [cylCount, ← hinj.injOn.encard_image, hset, hinj'.encard_image, encard_prod, hA1, mul_comm]
  simp

end Surface

/-- `CylAsymptotics` for a multiple of the counting function -/
lemma CylAsymptotics.const_mul {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {N : Y → ℝ → ℕ∞}
    {y : Y} (h : CylAsymptotics ν N y) {n : ℕ} (hn : n ≠ 0) :
    CylAsymptotics ν (fun y L => n * N y L) y ∧ ccyl ν (fun y L => n * N y L) = n * ccyl ν N := by
  have hint : ∀ L, ∫⁻ y, (((n * N y L : ℕ∞)) : ℝ≥0∞) ∂ν = n * ∫⁻ y, ((N y L : ℕ∞) : ℝ≥0∞) ∂ν :=
    fun L => by
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
    simp
  have hc : ccyl ν (fun y L => n * N y L) = n * ccyl ν N := by
    rw [ccyl, ccyl, hint, mul_div_assoc]
  refine ⟨⟨?_, ?_, fun L hL => ?_, fun L => ?_, ?_⟩, hc⟩
  · rw [hc]; exact ENNReal.mul_pos (by exact_mod_cast hn) h.pos.ne'
  · rw [hc]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top n) h.lt_top
  · rw [hint, h.mean L hL, hc]; ring
  · exact WithTop.mul_lt_top (WithTop.coe_lt_top n) (h.finite L)
  · rw [hc, ENNReal.toReal_mul, ENNReal.toReal_natCast]
    refine ((h.asymptotic.const_mul (n : ℝ)).congr fun L => ?_).trans (le_of_eq ?_)
    · rw [ENat.toNat_mul, ENat.toNat_natCast]; push_cast; ring
    · congr 1; ring

/-! ### The surfaces -/

/-- (D) the points of order dividing `n` -/
noncomputable def orgN (n : ℕ) (k : Fin (n * n)) : Tor :=
  torQ ⟨((finProdFinEquiv.symm k).1 : ℕ) / n, ((finProdFinEquiv.symm k).2 : ℕ) / n⟩

lemma orgN_injective (n : ℕ) : Function.Injective (orgN n) := by
  intro k l hkl
  have hn0 : (0 : ℝ) < n := by
    have h0 := k.2
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at h0
    · exact_mod_cast h
  obtain ⟨r, hr⟩ := torQ_eq.1 hkl
  have key : ∀ (a b : Fin n) (c : ℤ), ((b : ℕ) : ℝ) / n = ((a : ℕ) : ℝ) / n + c → a = b :=
    fun a b c hc => by
    have h1 : ((b : ℕ) : ℝ) = (a : ℕ) + c * n := by field_simp at hc; linarith
    have h2 : ((b : ℕ) : ℤ) = (a : ℕ) + c * n := by exact_mod_cast h1
    have ha := a.2
    have hb := b.2
    have h3 : c < 1 := by by_contra h; nlinarith
    have h4 : -1 < c := by by_contra h; nlinarith
    have h5 : c = 0 := by omega
    rw [h5] at h2
    exact Fin.ext (by omega)
  have e1 := key (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm l).1 r.1 (congrArg Complex.re hr)
  have e2 := key (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm l).2 r.2 (congrArg Complex.im hr)
  exact finProdFinEquiv.symm.injective (Prod.ext e1 e2)

/-- (D) **the torus `ℂ/Λ` marked at the points of order dividing `n`** -/
noncomputable def torTSN (g : SL(2, ℝ)) (n : ℕ) :
    TranslationStructure Tor (orgN n) fun _ => 0 where
  complexCharts := (torMap g).atlas.charted
  isRiemannSurface := (torMap g).atlas.isManifold 1
  contMDiff_id_toComplex :=
    contMDiff_id_of (torMap 1) (torMap g) (contDiff_vec g 1) (torP_one_eq g)
  contMDiff_id_fromComplex :=
    contMDiff_id_of (torMap g) (torMap 1) (contDiff_crd g 1) (torP_eq_one g)
  ω := (torMap g).atlas.form
  holomorphic := (torMap g).atlas.holomorphicAt_form
  ne_zero :=
    have : Nonempty Tor := ⟨torQ 0⟩
    (torMap g).atlas.exists_form_ne
  divisor_eq := by
    let _ := (torMap g).atlas.charted
    have _ := (torMap g).atlas.isManifold_real ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact ((torMap g).atlas.translationStructure (p₀ := orgN n) (κ := fun _ => 0)
      (orgN_injective n) (fun _ => rfl) fun _ _ => rfl).divisor_eq

/-- `torTSN g n` is the torus of the lattice of the columns, marked at the points of order dividing
`n` -/
theorem isTorusN_torTSN (g : SL(2, ℝ)) {n : ℕ} (hn : n ≠ 0) :
    IsTorusN (torTSN g n) (col g 0) (col g 1) (torP g) n := by
  have hmd : ∀ (z v : ℂ) (t : ℝ),
      MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun s : ℝ => torP g (z + s * v)) t := fun z v t => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (torP 1) (crd g (z + t * v)) :=
      ((torMap 1).contMDiff 1).mdifferentiable one_ne_zero _
    have h2 : DifferentiableAt ℝ (fun s : ℝ => crd g (z + s * v)) t :=
      ((contDiff_crd g 1).differentiable one_ne_zero _).comp t
        (((Complex.ofRealCLM.differentiableAt).mul_const v).const_add z)
    have h3 := h1.comp t h2.mdifferentiableAt
    exact h3.congr_of_eventuallyEq (Eventually.of_forall fun s => torP_eq_one g _)
  refine ⟨hn, by rw [planarBasisDet_col]; exact one_ne_zero, (torMap g).cont, (torMap g).surj,
    (torMap g).opn, fun z w => torP_eq g, fun z => ?_, hmd, fun z v t => ?_⟩
  · have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have hcr : crd g (n * z) = ⟨n * (crd g z).re, n * (crd g z).im⟩ := by
      apply Complex.ext <;> simp [crd] <;> ring
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨r, hr⟩ := torQ_eq.1 hk
      set a := (finProdFinEquiv.symm k).1
      set b := (finProdFinEquiv.symm k).2
      refine ⟨((a : ℕ) + n * r.1, (b : ℕ) + n * r.2), ?_⟩
      rw [lat_col, ← vec_crd g (n * z), hcr, hr]
      congr 1
      apply Complex.ext
      · simp only [Complex.add_re]; push_cast; field_simp
      · simp only [Complex.add_im]; push_cast; field_simp
    · rintro ⟨r, hr⟩
      have h1 : crd g (n * z) = ⟨r.1, r.2⟩ := by rw [hr, lat_col, crd_vec]
      rw [hcr] at h1
      have hn1 : (0 : ℤ) < n := by omega
      have hm : ∀ x : ℤ, (((x % n).toNat : ℕ) : ℝ) / n + ((x / n : ℤ) : ℝ) = x / n := fun x => by
        have h2 : (((x % n).toNat : ℕ) : ℤ) = x % n :=
          Int.toNat_of_nonneg (Int.emod_nonneg _ hn1.ne')
        have h3 : (((x % n).toNat : ℕ) : ℝ) = ((x % n : ℤ) : ℝ) := by exact_mod_cast h2
        have h4 : ((x % n : ℤ) : ℝ) + n * ((x / n : ℤ) : ℝ) = x := by
          exact_mod_cast Int.emod_add_mul_ediv x n
        rw [h3]; field_simp; linarith
      have hlt : ∀ x : ℤ, (x % n).toNat < n := fun x => by
        have := Int.emod_lt_of_pos x hn1
        have := Int.emod_nonneg x hn1.ne'
        omega
      refine ⟨finProdFinEquiv (⟨_, hlt r.1⟩, ⟨_, hlt r.2⟩), ?_⟩
      rw [orgN, Equiv.symm_apply_apply]
      refine torQ_eq.2 ⟨(r.1 / n, r.2 / n), ?_⟩
      apply Complex.ext
      · have h5 := congrArg Complex.re h1
        simp only [Complex.add_re] at h5 ⊢
        rw [hm]; field_simp; linarith
      · have h5 := congrArg Complex.im h1
        simp only [Complex.add_im] at h5 ⊢
        rw [hm]; field_simp; linarith
  · set h := torMap g
    set γ : ℝ → Tor := fun s => torP g (z + s * v) with hγ
    set x := γ t with hx
    have hm : x ∈ (h.cht x).source := (h.cht_spec x).2.1
    have hc : h.cht x ∈ @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 Tor _
        (torTSN g n).complexCharts :=
      @IsManifold.subset_maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 Tor _ h.atlas.charted
        (h.atlas.isManifold 1) _ (mem_range_self x)
    obtain ⟨w', hw', hη⟩ := exists_vel_chart (torTSN g n) hc (hmd z v t) hm
    have h1 : HasDerivAt (fun s : ℝ => h.cht x (γ s)) v t := by
      have h2 : HasDerivAt (fun s : ℝ => z + s * v - (z + t * v) + h.cht x x) v t := by
        have h3 := ((((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const v).const_add z).sub_const
          (z + t * v)).add_const (h.cht x x)
        simpa using h3
      refine h2.congr_of_eventuallyEq ?_
      have h4 : ContinuousAt (fun s : ℝ => z + s * v) t := by fun_prop
      exact h4.eventually (h.cht_near x (z := z + t * v) hm)
    have h5 := hη (torTSN g n).ω
    rw [formVel_ω, hw'.unique h1] at h5
    have h6 := h.atlas.coeff_form x (z := h.cht x x) ((h.cht x).map_source hm)
    change pathVelocity (torTSN g n) γ t = _
    rw [h5]
    refine (congrArg (· * v) h6).trans ?_
    change ((1 : ℕ) : ℂ) * (h.cht x x) ^ 0 * v = v
    simp

/-! ### Theorem 1.3 -/

lemma cylCount_torTSN (g : SL(2, ℝ)) {n : ℕ} (hn : n ≠ 0) (L : ℝ) :
    cylCount (torTSN g n) L = n * torCyl (g : Haar.Lat) L :=
  (isTorusN_torTSN g hn).cylCount_eq (isTorus_torTS g) L

/-- (D) the number of cylinders on the space `SL(2, ℝ)/SL(2, ℤ)` of the tori marked at the points of
order dividing `n`: the marked points are determined by the lattice -/
noncomputable def torCylN (n : ℕ) [NeZero n] (y : Haar.Lat) (L : ℝ) : ℕ∞ :=
  Quotient.liftOn' y (fun g => cylCount (torTSN g n) L) fun a b h => by
    have h1 : (a : Haar.Lat) = b := Quotient.sound' h
    simp only [cylCount_torTSN _ (NeZero.ne n), h1]

lemma torCylN_coe (n : ℕ) [NeZero n] (g : SL(2, ℝ)) (L : ℝ) :
    torCylN n (g : Haar.Lat) L = cylCount (torTSN g n) L := rfl

/-- **Theorem 1.3 for the tori marked at the points of order dividing `n`** (tex 360–363, 5605–5613
for `n = 2`), without hypotheses: for the invariant probability measure `ν` on `SL(2, ℝ)/SL(2, ℤ)`
and every `g`, the torus `X = torTSN g n` satisfies `N_X(L)/L² → π c_cyl(ν)`, with
`∫ N_Y(L) dν(Y) = π c_cyl(ν) L²` for all `L > 0`, and `c_cyl(ν) = 3n/π²`. -/
theorem theorem_1_3_torsion (n : ℕ) [NeZero n] : ∃ ν : Measure Haar.Lat, IsProbabilityMeasure ν ∧
    (∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν) ∧
    (∀ g : SL(2, ℝ), CylAsymptotics ν (torCylN n) (g : Haar.Lat)) ∧
    ccyl ν (torCylN n) = ENNReal.ofReal (3 * n / π ^ 2) := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := theorem_1_3_space_of_tori
  have h5 : torCylN n = fun y L => n * torCyl y L := by
    funext y L
    induction y using QuotientGroup.induction_on with
    | H g => exact cylCount_torTSN g (NeZero.ne n) L
  rw [h5]
  refine ⟨ν, h1, h2, fun g => ((h3 g).const_mul (NeZero.ne n)).1, ?_⟩
  rw [((h3 1).const_mul (NeZero.ne n)).2, h4, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  congr 1; ring

/-- **the constant of a torus marked at its four points of order dividing two is `6/π²`** (Remark
1.5 (3), tex 360–363) -/
theorem theorem_1_3_two_torsion : ∃ ν : Measure Haar.Lat, IsProbabilityMeasure ν ∧
    (∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν) ∧
    (∀ g : SL(2, ℝ), CylAsymptotics ν (torCylN 2) (g : Haar.Lat)) ∧
    ccyl ν (torCylN 2) = ENNReal.ofReal (6 / π ^ 2) := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := theorem_1_3_torsion 2
  exact ⟨ν, h1, h2, h3, h4.trans (by congr 1; norm_num)⟩

end Sat18Cnt
end RationalBilliards
