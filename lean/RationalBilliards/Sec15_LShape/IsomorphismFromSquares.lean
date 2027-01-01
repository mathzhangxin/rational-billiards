/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.TwistFromPotential
import RationalBilliards.Sec15_LShape.SquareTiled
import RationalBilliards.Strata.C04_SmallDifference

/-!
# Square-tiled surfaces with the same squares are isomorphic

`a`, `b` are structures on two smooth surfaces, `F`, `F'` their maps to the torus `ℂ/ℤ[i]`, `P`,
`P'` the squares, and `e` is a bijection of the squares that respects the right and the upper
neighbours.

* `exists_map`: the map that is the identity in the coordinates of the squares extends to the
  vertices;
* **`iso_of_conj`**: for one double zero it is an isomorphism `a ≅ b`.

`Strata/C32_SurfaceFromTiling.lean` has the same for two structures on one smooth surface and any
number of marked points.  No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics Function Equiv
open scoped Manifold

namespace RationalBilliards
namespace OneH2

open Sec13 Sat12Com Sat13 Sat19 Sat20

section TwoSurfaces

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀]
  {T₀ : Type} [TopologicalSpace T₀] [T2Space T₀] [CompactSpace T₀] [ConnectedSpace T₀]
  [ChartedSpace ℂ T₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) T₀]

section Map

variable {m : ℕ} {p₀ : Fin m → S₀} {q₀ : Fin m → T₀} {κ : Fin m → ℕ}
  {a : TranslationStructure S₀ p₀ κ} {b : TranslationStructure T₀ q₀ κ} {F : S₀ → T} {F' : T₀ → T}
  {𝓛 : FlatLoc S₀ (range p₀)} {𝓛' : FlatLoc T₀ (range q₀)}

/-- near a point there are no other vertices -/
lemma ev_ne (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (x : S₀) :
    ∀ᶠ y in 𝓝 x, y ≠ x → F y ≠ 0 := by
  have : ∀ᶠ y in 𝓝 x, y ∉ F ⁻¹' {0} \ {x} :=
    ((H.finite_V h𝓛).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [this] with y hy h1 h2 using hy ⟨h2, h1⟩

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- the offset on the torus tends to zero -/
lemma tendsto_pow (𝓛 : FlatLoc S₀ (range p₀)) (x : S₀) :
    Tendsto (fun y => 𝓛.c x y ^ (𝓛.k x + 1)) (𝓝 x) (𝓝 0) := by
  have h : Tendsto (𝓛.c x) (𝓝 x) (𝓝 0) := by
    have := ((𝓛.c x).continuousAt (𝓛.mem x)).tendsto
    rwa [𝓛.c_self] at this
  have h1 := h.pow (𝓛.k x + 1)
  rwa [zero_pow (Nat.succ_ne_zero _)] at h1

/-- **the map given by the squares** -/
theorem exists_map (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (P : Pre F) (H' : TorMap b F')
    (h𝓛' : IsNatural b 𝓛') (P' : Pre F') {e : P.I ≃ P'.I} (he : Sq.Conj P.r P.u P'.r P'.u e) :
    ∃ φ : S₀ → T₀, Continuous φ ∧ (∀ i, ∀ z ∈ Dm, φ (P.J i z) = P'.J (e i) z) ∧
      ∀ x, F' (φ x) = F x := by
  classical
  have hwd : ∀ i j z w, z ∈ Dm → w ∈ Dm → P.J i z = P.J j w →
      P'.J (e i) z = P'.J (e j) w := by
    have k1 : ∀ i j w, w ∈ Dm → w + 1 ∈ Dm → P.J i (w + 1) = P.J j w →
        P'.J (e i) (w + 1) = P'.J (e j) w := fun i j w h1 h2 h => by
      rw [P.right i w h1 h2] at h
      rw [← P.uniq _ _ w h1 h, he.1, P'.right _ w h1 h2]
    have k2 : ∀ i j w, w ∈ Dm → w + Complex.I ∈ Dm → P.J i (w + Complex.I) = P.J j w →
        P'.J (e i) (w + Complex.I) = P'.J (e j) w := fun i j w h1 h2 h => by
      rw [P.up i w h1 h2] at h
      rw [← P.uniq _ _ w h1 h, he.2, P'.up _ w h1 h2]
    intro i j z w hz hw h
    have h0 := congrArg F h
    rw [P.proj i z hz, P.proj j w hw] at h0
    obtain ⟨m, n, h1⟩ := q_eq.1 h0
    rcases dm_sub hz hw h1 with rfl | rfl | rfl | rfl | rfl
    · rw [P.uniq _ _ z hz h]
    · exact k1 i j w hw hz h
    · exact (k1 j i z hz hw h.symm).symm
    · exact k2 i j w hw hz h
    · exact (k2 j i z hz hw h.symm).symm
  obtain ⟨i₀⟩ := P'.neI
  let φ₀ : S₀ → T₀ := fun x =>
    if h : ∃ i, ∃ z ∈ Dm, P.J i z = x then P'.J (e h.choose) h.choose_spec.choose else P'.J i₀ ctr
  have h1 : ∀ i z, z ∈ Dm → φ₀ (P.J i z) = P'.J (e i) z := fun i z hz => by
    have h : ∃ i', ∃ z' ∈ Dm, P.J i' z' = P.J i z := ⟨i, z, hz, rfl⟩
    have e' : φ₀ (P.J i z) = P'.J (e h.choose) h.choose_spec.choose := dite_eq_left h
    rw [e']
    exact hwd _ _ _ _ h.choose_spec.choose_spec.1 hz h.choose_spec.choose_spec.2
  have hF₀ : ∀ x, F x ≠ 0 → F' (φ₀ x) = F x := fun x hx => by
    obtain ⟨i, z, hz, rfl⟩ := exists_sq P hx
    rw [h1 i z hz, P'.proj _ z hz, P.proj i z hz]
  have hc₀ : ∀ x, F x ≠ 0 → ContinuousAt φ₀ x := fun x hx => by
    obtain ⟨i, z, hz, rfl⟩ := exists_sq P hx
    have h2 : φ₀ =ᶠ[𝓝 (P.J i z)] fun y => P'.J (e i) (z + 𝓛.c (P.J i z) y) := by
      filter_upwards [near_pos H h𝓛 P i hz] with y ⟨b1, b2⟩
      conv_lhs => rw [← b2]
      exact h1 i _ b1
    refine ContinuousAt.congr ?_ h2.symm
    have h3 : ContinuousAt (P'.J (e i)) (z + 𝓛.c (P.J i z) (P.J i z)) := by
      rw [𝓛.c_self, add_zero]; exact (P'.cont _).continuousAt (isOpen_dm.mem_nhds hz)
    exact ContinuousAt.comp (g := P'.J (e i)) h3
      (continuousAt_const.add ((𝓛.c _).continuousAt (𝓛.mem _)))
  -- the limits at the vertices
  obtain ⟨U, hU, -, hd, ρ, hρ, hb⟩ := H'.exists_sep h𝓛' (fun _ => univ) fun _ => univ_mem
  have hlim : ∀ x, ∃ y, F x = 0 → F' y = 0 ∧ Tendsto φ₀ (𝓝[≠] x) (𝓝 y) := fun x => by
    by_cases hx : F x = 0
    swap
    · exact ⟨P'.J i₀ ctr, fun h => absurd h hx⟩
    have hN := neBot_punct x
    have hU1 : ∀ᶠ y in 𝓝 x, y ≠ x → ∃ v, F' v = 0 ∧ φ₀ y ∈ U v := by
      have h3 := tendsto_pow 𝓛 x
      filter_upwards [H.near h𝓛 x, h3.eventually (ball_mem_nhds 0 hρ), ev_ne H h𝓛 x]
        with y b1 b2 b3 b4
      obtain ⟨v, hv, h4⟩ := hb _ (mem_ball_zero_iff.1 b2) (φ₀ y) (by
        rw [hF₀ y (b3 b4), b1, hx, zero_add])
      exact ⟨v, hv, h4⟩
    let D : S₀ → T₀ := fun y => if h : ∃ v, F' v = 0 ∧ φ₀ y ∈ U v then h.choose else P'.J i₀ ctr
    have hDe : ∀ y v, F' v = 0 → φ₀ y ∈ U v → D y = v := fun y v hv hy => by
      have h : ∃ v, F' v = 0 ∧ φ₀ y ∈ U v := ⟨v, hv, hy⟩
      have e' : D y = h.choose := dite_eq_left h
      rw [e']
      by_contra hne
      exact disjoint_left.1 (hd h.choose_spec.1 hv hne) h.choose_spec.2 hy
    obtain ⟨v, hv⟩ := punct_const (D := D) (x := x) (by
      filter_upwards [hU1, ev_ne H h𝓛 x] with y₀ b1 b2 b3
      obtain ⟨v, hv, h4⟩ := b1 b3
      filter_upwards [(hc₀ y₀ (b2 b3)).eventually ((hU v).2.mem_nhds h4)] with y hy
      rw [hDe y v hv hy, hDe y₀ v hv h4])
    have hv' : ∀ᶠ y in 𝓝[≠] x, F' v = 0 ∧ φ₀ y ∈ U v := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds hv, mem_nhdsWithin_of_mem_nhds hU1,
        self_mem_nhdsWithin] with y b1 b2 b3
      obtain ⟨v', hv', h4⟩ := b2 b3
      have h5 := (hDe y v' hv' h4).symm.trans (b1 b3)
      subst h5; exact ⟨hv', h4⟩
    obtain ⟨-, hv0, -⟩ := hv'.exists
    refine ⟨v, fun _ => ⟨hv0, ?_⟩⟩
    refine isCompact_univ.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun _ => mem_univ _) fun y _ hy => ?_
    have h5 : F' y = 0 := by
      have h6 : MapClusterPt (F' y) (𝓝[≠] x) (fun y => F' (φ₀ y)) :=
        hy.continuousAt_comp H'.continuous.continuousAt
      have h7 : Tendsto (fun y => F' (φ₀ y)) (𝓝[≠] x) (𝓝 0) := by
        have h8 : Tendsto F (𝓝[≠] x) (𝓝 0) := by
          have := (H.continuous.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))
          rwa [hx] at this
        refine h8.congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (ev_ne H h𝓛 x), self_mem_nhdsWithin]
          with y b1 b2 using (hF₀ y (b1 b2)).symm
      exact (eq_of_nhds_neBot (h6.clusterPt.mono h7)).symm.symm
    by_contra hne
    have h6 := hy.frequently ((hU y).2.mem_nhds (hU y).1)
    obtain ⟨y', a1, a2⟩ := (h6.and_eventually hv').exists
    exact disjoint_left.1 (hd h5 hv0 hne) a1 a2.2
  choose L hL using hlim
  let φ : S₀ → T₀ := fun x => if F x = 0 then L x else φ₀ x
  have hφ1 : ∀ x, F x ≠ 0 → φ x = φ₀ x := fun x hx => ite_eq_right hx
  have hφ2 : ∀ x, F x = 0 → φ x = L x := fun x hx => ite_eq_left hx
  refine ⟨φ, continuous_iff_continuousAt.2 fun x => ?_, fun i z hz => ?_, fun x => ?_⟩
  · by_cases hx : F x = 0
    · rw [continuousAt_iff_punctured_nhds, hφ2 x hx]
      refine (hL x hx).2.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ev_ne H h𝓛 x), self_mem_nhdsWithin]
        with y b1 b2 using (hφ1 y (b1 b2)).symm
    · refine (hc₀ x hx).congr ?_
      filter_upwards [H.continuous.continuousAt.eventually_ne hx] with y hy using (hφ1 y hy).symm
  · rw [hφ1 _ (by rw [P.proj i z hz]; exact dm_ne hz), h1 i z hz]
  · by_cases hx : F x = 0
    · rw [hφ2 x hx, (hL x hx).1, hx]
    · rw [hφ1 x hx, hF₀ x hx]

/-- two continuous maps that agree off the vertices agree -/
lemma eq_of_off (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {φ ψ : S₀ → Y} (hφ : Continuous φ) (hψ : Continuous ψ) (h : ∀ x, F x ≠ 0 → φ x = ψ x) (x : S₀) :
    φ x = ψ x := by
  have := neBot_punct x
  refine tendsto_nhds_unique_of_eventuallyEq ((hφ.tendsto x).mono_left nhdsWithin_le_nhds)
    ((hψ.tendsto x).mono_left (nhdsWithin_le_nhds (s := {x}ᶜ))) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ev_ne H h𝓛 x), self_mem_nhdsWithin] with y b1 b2
    using h y (b1 b2)

/-- **a homeomorphism that matches the squares**; the statement says only that it carries one map to
the torus to the other, which is what is used -/
theorem exists_homeo (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (P : Pre F) (H' : TorMap b F')
    (h𝓛' : IsNatural b 𝓛') (P' : Pre F') {e : P.I ≃ P'.I} (he : Sq.Conj P.r P.u P'.r P'.u e) :
    ∃ Φ : S₀ ≃ₜ T₀, ∀ x, F' (Φ x) = F x := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_map H h𝓛 P H' h𝓛' P' he
  obtain ⟨ψ, k1, k2, k3⟩ := exists_map H' h𝓛' P' H h𝓛 P he.symm
  have l1 : ∀ x, ψ (φ x) = x := eq_of_off H h𝓛 (k1.comp h1) continuous_id fun x hx => by
    obtain ⟨i, z, hz, rfl⟩ := exists_sq P hx
    rw [h2 i z hz, k2 _ z hz, e.symm_apply_apply]
  have l2 : ∀ x, φ (ψ x) = x := eq_of_off H' h𝓛' (h1.comp k1) continuous_id fun x hx => by
    obtain ⟨i, z, hz, rfl⟩ := exists_sq P' hx
    rw [k2 i z hz, h2 _ z hz, e.apply_symm_apply]
  exact ⟨⟨⟨φ, ψ, l1, l2⟩, h1, k1⟩, h3⟩

/-- the map is a translation in the flat coordinates -/
lemma dev_of_torus (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (H' : TorMap b F')
    (h𝓛' : IsNatural b 𝓛') {φ : S₀ → T₀} (hφ : Continuous φ) (hF : ∀ x, F' (φ x) = F x) (x : S₀) :
    ∀ᶠ y in 𝓝 x, φ y ∈ (𝓛'.c (φ x)).source ∧
      𝓛'.c (φ x) (φ y) ^ (𝓛'.k (φ x) + 1) = 𝓛.c x y ^ (𝓛.k x + 1) := by
  have h3 := tendsto_pow 𝓛 x
  filter_upwards [H.near h𝓛 x, h3.eventually (ball_mem_nhds 0 (half_pos one_pos)),
    (hφ.tendsto x).eventually (H'.near_inj h𝓛' (φ x))] with y b1 b2 b3
  exact ⟨b3.1, b3.2.2 _ (mem_ball_zero_iff.1 b2) (by rw [hF, hF, b1])⟩

/-- a map with the right flat coordinate is `C¹` and pulls the form back -/
lemma hd_of_dev (h𝓛 : IsNatural a 𝓛) (h𝓛' : IsNatural b 𝓛') {φ : S₀ → T₀} {x : S₀}
    (hx : x ∉ range p₀) (hfx : φ x ∉ range q₀) (hc : ContinuousAt φ x)
    (hd : ∀ᶠ y in 𝓝 x, 𝓛'.c (φ x) (φ y) = 𝓛.c x y) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ x ∧ (cv b (φ x)).comp (dm φ x) = cv a x := by
  have h1 : φ =ᶠ[𝓝 x] fun y => (𝓛'.c (φ x)).symm (𝓛.c x y) := by
    filter_upwards [hd, hc.eventually ((𝓛'.c (φ x)).open_source.mem_nhds (𝓛'.mem _))] with y b1 b2
    rw [← b1, (𝓛'.c (φ x)).left_inv b2]
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ x := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
    refine ContMDiffAt.comp (g := (𝓛'.c (φ x)).symm) (f := 𝓛.c x) x ?_ (c1_flat h𝓛 x).1
    rw [𝓛.c_self]; exact (c1_flat h𝓛' (φ x)).2
  refine ⟨h3, ?_⟩
  have h4 := (hd_flat h𝓛' hfx).self_of_nhds.comp (HD.of_contMDiffAt h3)
  exact h4.unique ((hd_flat h𝓛 hx).self_of_nhds.congr hd)

end Map

variable {p₀ : Fin 1 → S₀} {q₀ : Fin 1 → T₀}
  {a : TranslationStructure S₀ p₀ (![2] : Fin 1 → ℕ)}
  {b : TranslationStructure T₀ q₀ (![2] : Fin 1 → ℕ)} {F : S₀ → T} {F' : T₀ → T}

/-- the double zero goes to the double zero -/
lemma mark_of_homeo {𝓛 : FlatLoc S₀ (range p₀)} {𝓛' : FlatLoc T₀ (range q₀)} (H : TorMap a F)
    (h𝓛 : IsNatural a 𝓛) (H' : TorMap b F') (h𝓛' : IsNatural b 𝓛') {φ : S₀ → T₀}
    (hφ : Continuous φ) (hi : Injective φ) (hF : ∀ x, F' (φ x) = F x) : φ (p₀ 0) = q₀ 0 := by
  by_contra hne
  have hx : φ (p₀ 0) ∉ range q₀ := fun ⟨i, hi⟩ => hne (by rw [← hi, Subsingleton.elim i 0])
  set x := p₀ 0 with hxd
  have hk : 𝓛.k x = 2 := by
    rw [h𝓛.1, ordFun_marked fun i j _ => Subsingleton.elim i j]; rfl
  have h1 := dev_of_torus H h𝓛 H' h𝓛' hφ hF x
  rw [hk, 𝓛'.k_zero _ hx] at h1
  have h2 : Tendsto (𝓛.c x).symm (𝓝 0) (𝓝 x) := by
    have := (𝓛.continuousAt_symm x (mem_ball_self (𝓛.δ_pos x))).tendsto
    rwa [𝓛.symm_zero] at this
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    ((h2.eventually h1).and (isOpen_ball.mem_nhds (mem_ball_self (𝓛.δ_pos x) : (0 : ℂ) ∈ _)))
  have hp := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  set ω := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ)) with hω
  have hω3 : ω ^ 3 = 1 := hp.pow_eq_one
  have hω1 : ω ≠ 1 := hp.ne_one (by norm_num)
  have hωn : ‖ω‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hω3 (by norm_num)
  let w : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hw0 : w ≠ 0 := by simp only [w, ne_eq, Complex.ofReal_eq_zero]; linarith
  have hw : w ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
  have hw' : ω * w ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, hωn, one_mul]; exact mem_ball_zero_iff.1 hw
  obtain ⟨⟨a1, a2⟩, a3⟩ := hb _ hw
  obtain ⟨⟨b1, b2⟩, b3⟩ := hb _ hw'
  have t1 := 𝓛.ball_sub x a3
  have t2 := 𝓛.ball_sub x b3
  rw [(𝓛.c x).right_inv t1] at a2
  rw [(𝓛.c x).right_inv t2, mul_pow, hω3, one_mul, ← a2] at b2
  simp only [zero_add, pow_one] at b2
  have h5 := (𝓛.c x).symm.injOn t2 t1 (hi ((𝓛'.c (φ x)).injOn b1 a1 b2))
  exact hω1 (mul_right_cancel₀ hw0 (h5.trans (one_mul w).symm))

/-- **the same squares, isomorphic surfaces of `H(2)`** -/
theorem iso_of_conj (H : TorMap a F) (P : Pre F) (H' : TorMap b F') (P' : Pre F')
    {e : P.I ≃ P'.I} (he : Sq.Conj P.r P.u P'.r P'.u e) : ∃ Φ : S₀ ≃ₜ T₀, IsoTS a b Φ := by
  obtain ⟨𝓛, h𝓛⟩ := exists_natural a
  obtain ⟨𝓛', h𝓛'⟩ := exists_natural b
  obtain ⟨Φ, hΦ⟩ := exists_homeo H h𝓛 P H' h𝓛' P' he
  have hm : Φ (p₀ 0) = q₀ 0 := mark_of_homeo H h𝓛 H' h𝓛' Φ.continuous Φ.injective hΦ
  have hΦ' : ∀ y, F (Φ.symm y) = F' y := fun y => by rw [← hΦ, Φ.apply_symm_apply]
  have hr : ∀ x, x ∉ range p₀ → Φ x ∉ range q₀ := fun x hx ⟨i, hi⟩ => hx ⟨0, Φ.injective (by
    rw [hm, ← hi, Subsingleton.elim i 0])⟩
  have hr' : ∀ y, y ∉ range q₀ → Φ.symm y ∉ range p₀ := fun y hy ⟨i, hi⟩ => hy ⟨0, by
    rw [← hm, ← Φ.apply_symm_apply y, ← hi, Subsingleton.elim i 0]⟩
  have key : ∀ x, x ∉ range p₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ x ∧
      (cv b (Φ x)).comp (dm Φ x) = cv a x := fun x hx => by
    refine hd_of_dev h𝓛 h𝓛' hx (hr x hx) Φ.continuous.continuousAt ?_
    filter_upwards [dev_of_torus H h𝓛 H' h𝓛' Φ.continuous hΦ x] with y hy
    simpa [𝓛.k_zero x hx, 𝓛'.k_zero _ (hr x hx)] using hy.2
  have key' : ∀ y, y ∉ range q₀ → ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 Φ.symm y := fun y hy => by
    refine (hd_of_dev h𝓛' h𝓛 hy (hr' y hy) Φ.symm.continuous.continuousAt ?_).1
    filter_upwards [dev_of_torus H' h𝓛' H h𝓛 Φ.symm.continuous hΦ' y] with z hz
    simpa [𝓛'.k_zero y hy, 𝓛.k_zero _ (hr' y hy)] using hz.2
  exact ⟨Φ, fun i => by rw [Subsingleton.elim i 0, hm], fun x hx => (key x hx).1.contMDiffWithinAt,
    fun y hy => (key' y hy).contMDiffWithinAt, fun x hx v =>
      congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (key x hx).2⟩

end TwoSurfaces
end OneH2
end RationalBilliards
