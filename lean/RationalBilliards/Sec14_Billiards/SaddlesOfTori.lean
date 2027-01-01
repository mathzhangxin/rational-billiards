/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.SaddlesTransport
import RationalBilliards.Sec14_Billiards.TorusTorsionPoints

/-!
# The saddle connections of a torus marked at the points of order dividing `n`

For the torus `ℂ/Λ` marked at the points `x` with `n x = 0`, a saddle connection has a holonomy `v`
with `n v ∈ Λ` primitive, and for every such `v` there is one saddle connection that starts at each
of the `n²` marked points:

* `IsTorusN.exists_line`, `IsTorusN.isSaddleConnection_line`: the saddle connections are the
  segments `t ↦ x + t v`;
* **`IsTorusN.sadCount_eq`**: `N^sc(L) = n² N(n L)`, where `N` is the number of cylinders of the
  torus of the same lattice with one marked point, the number of primitive vectors up to sign;
* **`IsTorus.sadCount_eq`**: for one marked point `N^sc(L) = N(L)`; so `c_sc = 3/π²`;
* **`saddles_torsion`**: `c_sc = 3 n⁴/π²` for the invariant probability measure on the space
  `SL(2, ℝ)/SL(2, ℤ)` of these tori; `saddles_two_torsion`: `48/π²` for the four points of order
  dividing two.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold MatrixGroups ENNReal Real

namespace RationalBilliards
namespace Sat18Cnt

open Moduli Sat13 Sat18 Sat12Com

section Surface

variable {v₁ v₂ : EuclideanSpace ℝ (Fin 2)}
  {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {α : TranslationStructure S₀ p₀ κ} {P : ℂ → S₀} {n : ℕ}

lemma lat_add_mul (r s : ℤ × ℤ) (k : ℤ) :
    lat v₁ v₂ (r.1 + k * s.1, r.2 + k * s.2) = lat v₁ v₂ r + k * lat v₁ v₂ s := by
  simp only [lat_eq]; push_cast; ring

lemma lat_injective (hdet : planarBasisDet v₁ v₂ ≠ 0) {r s : ℤ × ℤ}
    (h : lat v₁ v₂ r = lat v₁ v₂ s) : r = s := by
  rw [lat_eq, lat_eq] at h
  obtain ⟨h1, h2⟩ := indep hdet (s := r.1) (t := r.2) (s' := s.1) (t' := s.2)
    (by push_cast; exact h)
  exact Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2)

/-- a saddle connection of the torus is a straight segment between marked points -/
lemma IsTorusN.exists_line (h : IsTorusN α v₁ v₂ P n) {γ : ℝ → S₀} {v : ℂ}
    (hγ : IsSaddleConnection α γ v) : ∃ z : ℂ, (∃ r : ℤ × ℤ, n * z = lat v₁ v₂ r) ∧
      (∃ r : ℤ × ℤ, Int.gcd r.1 r.2 = 1 ∧ n * v = lat v₁ v₂ r) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, γ t = P (z + t * v) := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural α
  have hI : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨w, hw⟩ := h.surj (γ (1 / 2))
  obtain ⟨z, hz⟩ : ∃ z : ℂ, w = z + ((1 / 2 : ℝ) : ℂ) * v := ⟨w - ((1 / 2 : ℝ) : ℂ) * v, by ring⟩
  have hℓ : Continuous fun s : ℝ => P (z + s * v) := h.cont.comp (by fun_prop)
  -- the two paths agree at the interior times
  have h1 : ∀ t ∈ Ioo (0 : ℝ) 1, γ t = P (z + t * v) := by
    have key : Ioo (0 : ℝ) 1 ⊆ {t | t ∈ Ioo (0 : ℝ) 1 ∧ γ t = P (z + t * v)} := by
      refine isPreconnected_Ioo.subset_left_of_subset_union (u := {t | t ∈ Ioo (0 : ℝ) 1 ∧
        γ t = P (z + t * v)}) (v := {t | t ∈ Ioo (0 : ℝ) 1 ∧ γ t ≠ P (z + t * v)}) ?_ ?_ ?_ ?_
        ⟨1 / 2, hI, hI, by rw [← hw, hz]⟩
      · refine isOpen_iff_mem_nhds.2 fun t ht => ?_
        obtain ⟨ht1, ht'⟩ := ht
        have h1 := hγ.sol h𝓛 ht1
        have h2 := sol_of_vel h𝓛 (γ := fun s : ℝ => P (z + s * v)) (v := v) (t := t) hℓ.continuousAt
          (by rw [← ht']; exact hγ.interior t ht1)
          (Eventually.of_forall fun s => ⟨h.mdiff z v s, h.vel z v s⟩)
        have a1 := h1.cont.tendsto.eventually ((𝓛.c (γ t)).open_source.mem_nhds (𝓛.mem _))
        have a2 := h2.cont.tendsto.eventually
          ((𝓛.c (P (z + t * v))).open_source.mem_nhds (𝓛.mem _))
        filter_upwards [a1, a2, h1.dev, h2.dev, Ioo_mem_nhds ht1.1 ht1.2] with s b1 b2 b3 b4 b5
        rw [← ht'] at b2 b4
        exact ⟨b5, (𝓛.c (γ t)).injOn b1 b2 (b3.trans b4.symm)⟩
      · refine isOpen_iff_mem_nhds.2 fun t ht => ?_
        obtain ⟨ht1, ht'⟩ := ht
        filter_upwards [((hγ.mdifferentiableAt t ht1).continuousAt).ne_iff_eventually_ne
          hℓ.continuousAt |>.1 ht', Ioo_mem_nhds ht1.1 ht1.2] with s b1 b2 using ⟨b2, b1⟩
      · exact disjoint_left.2 fun t a b => b.2 a.2
      · intro t ht
        by_cases e : γ t = P (z + t * v)
        · exact Or.inl ⟨ht, e⟩
        · exact Or.inr ⟨ht, e⟩
    exact fun t ht => (key ht).2
  have h2 : EqOn γ (fun t : ℝ => P (z + t * v)) (Icc 0 1) := by
    have h3 : Icc (0 : ℝ) 1 ⊆ closure (Ioo 0 1) := by rw [closure_Ioo zero_ne_one]
    exact EqOn.of_subset_closure h1 hγ.continuousOn hℓ.continuousOn Ioo_subset_Icc_self h3
  have h0 := hγ.left
  rw [h2 (left_mem_Icc.2 zero_le_one)] at h0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
  obtain ⟨r, hr⟩ := (h.marked z).1 h0
  have h3 := hγ.right
  rw [h2 (right_mem_Icc.2 zero_le_one)] at h3
  obtain ⟨s, hs⟩ := (h.marked _).1 h3
  have hnv : (n : ℂ) * v = lat v₁ v₂ (s.1 + (-1 : ℤ) * r.1, s.2 + (-1 : ℤ) * r.2) := by
    rw [lat_add_mul, ← hs, ← hr]; push_cast; ring
  refine ⟨z, ⟨r, hr⟩, ⟨_, ?_, hnv⟩, h2⟩
  set p : ℤ × ℤ := (s.1 + (-1 : ℤ) * r.1, s.2 + (-1 : ℤ) * r.2) with hp
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast h.hn
  have hd0 : Int.gcd p.1 p.2 ≠ 0 := fun hd => by
    rw [Int.gcd_eq_zero_iff] at hd
    rw [lat_eq, hd.1, hd.2] at hnv
    simp only [Int.cast_zero, zero_mul, add_zero, mul_eq_zero] at hnv
    exact hγ.ne_zero (hnv.resolve_left hnC)
  by_contra hd1
  set d := Int.gcd p.1 p.2 with hd
  have hd2 : 2 ≤ d := by omega
  obtain ⟨a, ha⟩ : (d : ℤ) ∣ p.1 := Int.gcd_dvd_left ..
  obtain ⟨b, hb⟩ : (d : ℤ) ∣ p.2 := Int.gcd_dvd_right ..
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hdC : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
  have hdI : (1 / d : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  refine hγ.interior (1 / d) hdI ?_
  rw [h1 _ hdI]
  refine (h.marked _).2 ⟨(r.1 + (1 : ℤ) * a, r.2 + (1 : ℤ) * b), ?_⟩
  have ha' : (p.1 : ℂ) = d * a := by exact_mod_cast ha
  have hb' : (p.2 : ℂ) = d * b := by exact_mod_cast hb
  have e1 : (n : ℂ) * v = d * lat v₁ v₂ (a, b) := by
    rw [hnv, lat_eq, lat_eq, ha', hb']; ring
  rw [lat_add_mul r (a, b), ← hr, mul_add]
  push_cast
  field_simp
  linear_combination e1

/-- the segments between marked points in the direction of a primitive vector are saddle
connections -/
lemma IsTorusN.isSaddleConnection_line (h : IsTorusN α v₁ v₂ P n) {z v : ℂ} {r s : ℤ × ℤ}
    (hz : n * z = lat v₁ v₂ r) (hs : Int.gcd s.1 s.2 = 1) (hv : n * v = lat v₁ v₂ s) :
    IsSaddleConnection α (fun t : ℝ => P (z + t * v)) v := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast h.hn
  obtain ⟨q, -, h2, h3, -⟩ := exists_basis h.det hs
  refine ⟨(h.cont.comp (by fun_prop)).continuousOn, ?_, ?_, fun t ht hm => ?_, fun h0 => ?_,
    fun t _ => h.mdiff z v t, fun t _ => h.vel z v t⟩
  · exact (h.marked _).2 ⟨r, by simpa using hz⟩
  · refine (h.marked _).2 ⟨(r.1 + (1 : ℤ) * s.1, r.2 + (1 : ℤ) * s.2), ?_⟩
    rw [lat_add_mul, ← hz, ← hv]; push_cast; ring
  · obtain ⟨u, hu⟩ := (h.marked _).1 hm
    obtain ⟨a, b, hab⟩ := h3 (u.1 + (-1 : ℤ) * r.1, u.2 + (-1 : ℤ) * r.2)
    rw [lat_add_mul, ← hz, ← hu, ← hv] at hab
    have h5 := (h2 0 t a b (by rw [← hv]; push_cast at hab ⊢; linear_combination hab)).2
    rw [h5] at ht
    have h6 : (0 : ℝ) < b ∧ (b : ℝ) < 1 := ht
    have h7 : (0 : ℤ) < b ∧ b < 1 := by exact_mod_cast h6
    omega
  · have := (h2 0 0 0 1 (by rw [← hv, h0]; simp)).2
    norm_num at this

/-- (D) the segment that starts at the marked point `(a v₁ + b v₂)/n` with the holonomy `w/n` -/
noncomputable def torSeg (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) (P : ℂ → S₀) (n : ℕ)
    (x : (Fin n × Fin n) × ℂ) (t : ℝ) : S₀ :=
  P (lat v₁ v₂ ((x.1.1 : ℕ), (x.1.2 : ℕ)) / n + t * (x.2 / n))

/-- **`N^sc(L) = n² N(n L)`** for the torus marked at the points of order dividing `n`; `N` is the
number of cylinders of a torus of the same lattice with one marked point, the number of primitive
vectors of the lattice up to sign -/
theorem IsTorusN.sadCount_eq (h : IsTorusN α v₁ v₂ P n) {T₀ : Type} [TopologicalSpace T₀]
    [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀] [ChartedSpace ℂ T₀]
    [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀] {m' : ℕ} {p₀' : Fin m' → T₀}
    {κ' : Fin m' → ℕ} {β : TranslationStructure T₀ p₀' κ'} {P' : ℂ → T₀}
    (h' : IsTorus β v₁ v₂ P') (L : ℝ) : sadCount α L = (n ^ 2 : ℕ) * cylCount β (n * L) := by
  set A : Set ℂ := {v | (v ∈ toC '' planarLatticePrim v₁ v₂ ∧ Pos v) ∧ ‖v‖ ≤ n * L} with hA
  have hb := h'.vec_bijOn
  have hA1 : cylCount β (n * L) = A.encard := by
    have h2 : A = Cylinder.vec (α := β) '' {c | ‖c.vec‖ ≤ n * L} := by
      ext v
      constructor
      · rintro ⟨hv, hL⟩
        obtain ⟨c, -, rfl⟩ := hb.surjOn hv
        exact ⟨c, hL, rfl⟩
      · rintro ⟨c, hL, rfl⟩
        exact ⟨hb.mapsTo (mem_univ c), hL⟩
    rw [h2, ((injOn_univ.1 hb.injOn).injOn).encard_image]
    rfl
  have hprim : ∀ v, v ∈ toC '' planarLatticePrim v₁ v₂ ↔
      ∃ p : ℤ × ℤ, Int.gcd p.1 p.2 = 1 ∧ v = lat v₁ v₂ p := fun v => by
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, rfl⟩ := mem_planarLatticePrim_iff.1 hw
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, mem_planarLatticePrim_iff.2 ⟨p, hp, rfl⟩, rfl⟩
  have hn1 : (0 : ℤ) < n := by have := h.hn; omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast h.hn
  have hnorm : ∀ w : ℂ, ‖w / n‖ ≤ L ↔ ‖w‖ ≤ n * L := fun w => by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ hn0, mul_comm]
  have hpos : ∀ w : ℂ, Pos w → Pos (w / n) := fun w hw => by
    have h1 : w / n = (((n : ℝ)⁻¹ : ℝ) : ℂ) * w := by push_cast; field_simp
    rw [h1]
    rcases hw with h | ⟨h1, h2⟩
    · exact Or.inl (by rw [Complex.im_ofReal_mul]; positivity)
    · exact Or.inr ⟨by rw [Complex.im_ofReal_mul, h1, mul_zero],
        by rw [Complex.re_ofReal_mul]; positivity⟩
  -- the segments are saddle connections
  have hsad : ∀ x : (Fin n × Fin n) × ℂ, x.2 ∈ toC '' planarLatticePrim v₁ v₂ →
      IsSaddleConnection α (torSeg v₁ v₂ P n x) (x.2 / n) := fun x hx => by
    obtain ⟨p, hp, hxp⟩ := (hprim _).1 hx
    exact h.isSaddleConnection_line (mul_div_cancel₀ _ hnC) hp
      ((mul_div_cancel₀ _ hnC).trans hxp)
  -- the saddle connections are the pairs of a marked point and a primitive vector up to sign
  have hset : (fun c : Saddle α => (c.vec, c.seg)) '' {c | ‖c.vec‖ ≤ L} =
      (fun x : (Fin n × Fin n) × ℂ => (x.2 / (n : ℂ), torSeg v₁ v₂ P n x '' Ioo (0 : ℝ) 1)) ''
        (univ ×ˢ A) := by
    ext ⟨v, B⟩
    constructor
    · rintro ⟨c, hc, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨γ, hγ, hs⟩ := c.exists_param
      obtain ⟨z, ⟨r, hr⟩, ⟨s, hs1, hs2⟩, hl⟩ := h.exists_line hγ
      have hlt : ∀ x : ℤ, (x % n).toNat < n := fun x => by
        have := Int.emod_lt_of_pos x hn1
        have := Int.emod_nonneg x hn1.ne'
        omega
      have hr' : r = (((r.1 % n).toNat : ℤ) + (n : ℤ) * (r.1 / n),
          ((r.2 % n).toNat : ℤ) + (n : ℤ) * (r.2 / n)) := by
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn1.ne'),
          Int.toNat_of_nonneg (Int.emod_nonneg _ hn1.ne'), Int.emod_add_mul_ediv,
          Int.emod_add_mul_ediv]
      refine ⟨((⟨_, hlt r.1⟩, ⟨_, hlt r.2⟩), n * c.vec), ⟨mem_univ _, ⟨⟨(hprim _).2 ⟨s, hs1, hs2⟩,
        ?_⟩, ?_⟩⟩, Prod.ext (mul_div_cancel_left₀ _ hnC) ?_⟩
      · have := c.pos
        rcases this with h1 | ⟨h1, h2⟩
        · refine Or.inl ?_
          rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul]; positivity
        · refine Or.inr ?_
          rw [← Complex.ofReal_natCast, Complex.im_ofReal_mul, Complex.re_ofReal_mul, h1]
          exact ⟨mul_zero _, by positivity⟩
      · rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left hc hn0.le
      · change _ = c.seg
        rw [hs]
        refine image_congr fun t ht => ?_
        rw [hl t ⟨ht.1.le, ht.2.le⟩]
        refine (h.fiber _ _).2 ⟨(r.1 / n, r.2 / n), ?_⟩
        rw [hr', lat_add_mul (((r.1 % n).toNat : ℤ), ((r.2 % n).toNat : ℤ)) (r.1 / n, r.2 / n)
          (n : ℤ)] at hr
        dsimp only
        have hz : z = (n * z) / n := (mul_div_cancel_left₀ _ hnC).symm
        rw [hz, hr, mul_div_cancel_left₀ _ hnC]
        push_cast
        field_simp
        ring
    · rintro ⟨x, ⟨-, ⟨hx, hxp⟩, hxL⟩, he⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      refine ⟨mkSaddle (hsad x hx), ?_, Prod.ext (mkSaddle_vec_of_pos _ (hpos _ hxp))
        (mkSaddle_seg _)⟩
      show ‖(mkSaddle (hsad x hx)).vec‖ ≤ L
      rw [mkSaddle_vec_of_pos _ (hpos _ hxp)]
      exact (hnorm _).2 hxL
  have hinj : Function.Injective fun c : Saddle α => (c.vec, c.seg) := fun c c' hcc =>
    Saddle.ext (Prod.mk.inj hcc).1 (Prod.mk.inj hcc).2
  have hinj' : InjOn (fun x : (Fin n × Fin n) × ℂ =>
      (x.2 / (n : ℂ), torSeg v₁ v₂ P n x '' Ioo (0 : ℝ) 1)) (univ ×ˢ A) := by
    rintro ⟨⟨a, b⟩, w⟩ hx ⟨⟨a', b'⟩, w'⟩ hx' he
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    have hw : w = w' := by simpa [hnC] using e1
    subst hw
    have s1 := hsad ((a, b), w) hx.2.1.1
    have s2 := hsad ((a', b'), w) hx'.2.1.1
    have hI : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hmem : torSeg v₁ v₂ P n ((a, b), w) (1 / 2) ∈
        torSeg v₁ v₂ P n ((a', b'), w) '' Ioo (0 : ℝ) 1 := by
      have := mem_image_of_mem (torSeg v₁ v₂ P n ((a, b), w)) hI
      rwa [e2] at this
    obtain ⟨t, ht, e3⟩ := hmem
    obtain ⟨-, e4⟩ := s1.eqOn_of_eq s2 hI ht e3.symm
    obtain ⟨r, hr⟩ := (h.fiber _ _).1 (e4 hI)
    dsimp only at hr
    have e5 : lat v₁ v₂ ((a' : ℕ), (b' : ℕ)) =
        lat v₁ v₂ (((a : ℕ) : ℤ) + (n : ℤ) * r.1, ((b : ℕ) : ℤ) + (n : ℤ) * r.2) := by
      rw [lat_add_mul (((a : ℕ) : ℤ), ((b : ℕ) : ℤ)) r (n : ℤ)]
      push_cast
      field_simp at hr
      linear_combination hr
    have e6 := lat_injective h.det e5
    have key : ∀ (a b : Fin n) (k : ℤ), ((b : ℕ) : ℤ) = (a : ℕ) + (n : ℤ) * k → a = b :=
      fun a b k hk => by
        have ha := a.2
        have hb := b.2
        have h3 : k < 1 := by by_contra h; nlinarith
        have h4 : -1 < k := by by_contra h; nlinarith
        have h5 : k = 0 := by omega
        rw [h5] at hk
        exact Fin.ext (by omega)
    have k1 := key a a' r.1 (congrArg Prod.fst e6)
    have k2 := key b b' r.2 (congrArg Prod.snd e6)
    rw [k1, k2]
  rw [sadCount, ← hinj.injOn.encard_image, hset, hinj'.encard_image, encard_prod, hA1, encard_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin, sq]

/-- the quotient map of a torus is open -/
lemma IsTorus.isOpenMap (h : IsTorus α v₁ v₂ P) : IsOpenMap P := by
  intro U hU
  -- the parallelogram is compact and covers the torus
  obtain ⟨e, hed⟩ : ∃ e : ℝ × ℝ → ℂ, ∀ x, e x = (x.1 : ℂ) * toC v₁ + x.2 * toC v₂ :=
    ⟨_, fun _ => rfl⟩
  have he : Continuous e := by
    rw [show e = fun x : ℝ × ℝ => (x.1 : ℂ) * toC v₁ + x.2 * toC v₂ from funext hed]
    exact ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  set K : Set ℂ := e '' (Icc 0 1 ×ˢ Icc 0 1) with hK
  have hKc : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image he
  have hKs : ∀ z, ∃ w ∈ K, P w = P z := fun z => by
    obtain ⟨s, t, rfl⟩ := exists_coord h.det z
    refine ⟨_, ⟨(Int.fract s, Int.fract t), ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, rfl⟩, (h.fiber _ _).2 ⟨(⌊s⌋, ⌊t⌋), ?_⟩⟩
    rw [hed, lat_eq, ← Int.self_sub_floor, ← Int.self_sub_floor]; push_cast; ring
  have hpre : IsOpen (P ⁻¹' (P '' U)) := by
    have h1 : P ⁻¹' (P '' U) = ⋃ r : ℤ × ℤ, (fun z => z + lat v₁ v₂ r) ⁻¹' U := by
      ext z
      constructor
      · rintro ⟨w, hw, hwz⟩
        obtain ⟨r, rfl⟩ := (h.fiber z w).1 hwz.symm
        exact mem_iUnion.2 ⟨r, hw⟩
      · intro hz
        obtain ⟨r, hr⟩ := mem_iUnion.1 hz
        exact ⟨_, hr, ((h.fiber _ _).2 ⟨r, rfl⟩).symm⟩
    rw [h1]
    exact isOpen_iUnion fun r => hU.preimage (by fun_prop)
  have h2 : (P '' U)ᶜ = P '' (K ∩ (P ⁻¹' (P '' U))ᶜ) := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, rfl⟩ := h.surj x
      obtain ⟨w, hw, hwz⟩ := hKs z
      exact ⟨w, ⟨hw, fun h3 => hx (by rw [← hwz]; exact h3)⟩, hwz⟩
    · rintro ⟨w, ⟨-, hw⟩, rfl⟩
      exact hw
  rw [← isClosed_compl_iff, h2]
  exact ((hKc.inter_right hpre.isClosed_compl).image h.cont).isClosed

/-- a torus with one marked point is marked at the point of order one -/
lemma IsTorus.isTorusN_one (h : IsTorus α v₁ v₂ P) : IsTorusN α v₁ v₂ P 1 where
  hn := one_ne_zero
  det := h.det
  cont := h.cont
  surj := h.surj
  opn := h.isOpenMap
  fiber := h.fiber
  marked z := by
    rw [h.marked, mem_singleton_iff, eq_comm, h.fiber]
    simp
  mdiff := h.mdiff
  vel := h.vel

/-- **the saddle connections of a torus with one marked point are the primitive vectors of its
lattice up to sign**, and so are its cylinders: `N^sc(L) = N(L)` -/
theorem IsTorus.sadCount_eq (h : IsTorus α v₁ v₂ P) (L : ℝ) : sadCount α L = cylCount α L := by
  rw [h.isTorusN_one.sadCount_eq h L]; simp

end Surface

/-! ### The constants -/

/-- the statement for `n² N(n L)` from that for `N(L)`, with `n⁴` times the constant -/
theorem CylAsymptotics.sq_mul_dilate {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {N : Y → ℝ → ℕ∞} {y : Y} (h : CylAsymptotics ν N y) {n : ℕ} (hn : n ≠ 0) :
    CylAsymptotics ν (fun y L => (n ^ 2 : ℕ) * N y (n * L)) y ∧
      ccyl ν (fun y L => (n ^ 2 : ℕ) * N y (n * L)) = (n ^ 4 : ℕ) * ccyl ν N := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hsq : ∀ L : ℝ, ENNReal.ofReal (π * (n * L) ^ 2) =
      (n ^ 2 : ℕ) * ENNReal.ofReal (π * L ^ 2) := fun L => by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; push_cast; ring
  -- the dilated count
  have hint : ∀ L : ℝ, 0 < L → ∫⁻ y, ((N y (n * L) : ℕ∞) : ℝ≥0∞) ∂ν =
      ENNReal.ofReal (π * L ^ 2) * ((n ^ 2 : ℕ) * ccyl ν N) := fun L hL => by
    rw [h.mean _ (mul_pos hn0 hL), hsq]; ring
  have hπ : ENNReal.ofReal π ≠ 0 := (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
  have hc : ccyl ν (fun y L => N y (n * L)) = (n ^ 2 : ℕ) * ccyl ν N := by
    rw [ccyl, hint 1 one_pos, one_pow, mul_one, mul_comm,
      ENNReal.mul_div_cancel_right hπ ENNReal.ofReal_ne_top]
  have hn2 : ((n ^ 2 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hn
  have h1 : CylAsymptotics ν (fun y L => N y (n * L)) y := by
    refine ⟨?_, ?_, fun L hL => ?_, fun L => h.finite _, ?_⟩
    · rw [hc]; exact ENNReal.mul_pos hn2 h.pos.ne'
    · rw [hc]; exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) h.lt_top
    · rw [hc]; exact hint L hL
    · have h2 : Tendsto (fun L : ℝ => (n : ℝ) * L) atTop atTop :=
        tendsto_id.const_mul_atTop hn0
      have h3 := (h.asymptotic.comp h2).const_mul ((n : ℝ) ^ 2)
      rw [hc, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      refine (h3.congr fun L => ?_).trans (le_of_eq ?_)
      · simp only [Function.comp_apply]; field_simp
      · congr 1; push_cast; ring
  obtain ⟨h2, h3⟩ := h1.const_mul (n := n ^ 2) (pow_ne_zero 2 hn)
  refine ⟨h2, h3.trans ?_⟩
  rw [hc, ← mul_assoc, ← Nat.cast_mul, ← pow_add]

lemma sadCount_torTSN (g : SL(2, ℝ)) {n : ℕ} (hn : n ≠ 0) (L : ℝ) :
    sadCount (torTSN g n) L = (n ^ 2 : ℕ) * torCyl (g : Haar.Lat) (n * L) :=
  (isTorusN_torTSN g hn).sadCount_eq (isTorus_torTS g) L

/-- (D) the number of saddle connections on the space `SL(2, ℝ)/SL(2, ℤ)` of the tori marked at the
points of order dividing `n` -/
noncomputable def torSadN (n : ℕ) [NeZero n] (y : Haar.Lat) (L : ℝ) : ℕ∞ :=
  Quotient.liftOn' y (fun g => sadCount (torTSN g n) L) fun a b h => by
    have h1 : (a : Haar.Lat) = b := Quotient.sound' h
    simp only [sadCount_torTSN _ (NeZero.ne n), h1]

lemma torSadN_coe (n : ℕ) [NeZero n] (g : SL(2, ℝ)) (L : ℝ) :
    torSadN n (g : Haar.Lat) L = sadCount (torTSN g n) L := rfl

/-- **the saddle connections of the tori marked at the points of order dividing `n`**: for the
invariant probability measure `ν` on `SL(2, ℝ)/SL(2, ℤ)` and every `g`, the torus `X = torTSN g n`
satisfies `N^sc_X(L)/L² → π c_sc(ν)`, `∫ N^sc_Y(L) dν(Y) = π c_sc(ν) L²` for all `L > 0`, and
`c_sc(ν) = 3 n⁴/π²`. -/
theorem saddles_torsion (n : ℕ) [NeZero n] : ∃ ν : Measure Haar.Lat, IsProbabilityMeasure ν ∧
    (∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν) ∧
    (∀ g : SL(2, ℝ), CylAsymptotics ν (torSadN n) (g : Haar.Lat)) ∧
    ccyl ν (torSadN n) = ENNReal.ofReal (3 * n ^ 4 / π ^ 2) := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := theorem_1_3_space_of_tori
  have h5 : torSadN n = fun y L => (n ^ 2 : ℕ) * torCyl y (n * L) := by
    funext y L
    induction y using QuotientGroup.induction_on with
    | H g => exact sadCount_torTSN g (NeZero.ne n) L
  rw [h5]
  refine ⟨ν, h1, h2, fun g => ((h3 g).sq_mul_dilate (NeZero.ne n)).1, ?_⟩
  rw [((h3 1).sq_mul_dilate (NeZero.ne n)).2, h4, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; push_cast; ring

/-- **for the four points of order dividing two the constant is `48/π²`** -/
theorem saddles_two_torsion : ∃ ν : Measure Haar.Lat, IsProbabilityMeasure ν ∧
    (∀ g : SL(2, ℝ), MeasurePreserving (g • ·) ν ν) ∧
    (∀ g : SL(2, ℝ), CylAsymptotics ν (torSadN 2) (g : Haar.Lat)) ∧
    ccyl ν (torSadN 2) = ENNReal.ofReal (48 / π ^ 2) := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := saddles_torsion 2
  exact ⟨ν, h1, h2, h3, h4.trans (by congr 1; norm_num)⟩

end Sat18Cnt
end RationalBilliards
