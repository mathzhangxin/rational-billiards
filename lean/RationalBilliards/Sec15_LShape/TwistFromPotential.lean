/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec15_LShape.TwistedTorusMaps

/-!
# Twisted maps from a potential on the squares

* `Nb N`: (D) the endomorphism of the torus `ℂ/ℤ[i]` given by an integral matrix;
* `near_pos`, `exists_sq`: the flat coordinate in a square;
* **`exists_twist`**: a function on the squares of a square-tiled surface with constant increments
  gives a map to the torus twisted by a linear map.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric Dynamics Function
open scoped Manifold

namespace RationalBilliards
namespace OneH2

open Sec13 Sat12Com Sat13 Sat19 Sat20

/-- (D) the homomorphism of the torus given by an integral matrix -/
def Nb (N : Matrix (Fin 2) (Fin 2) ℤ) : T →+ T where
  toFun t := (N 0 0 • t.1 + N 0 1 • t.2, N 1 0 • t.1 + N 1 1 • t.2)
  map_zero' := by simp
  map_add' s t := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel
    · simp only [Prod.fst_add, Prod.snd_add, smul_add]; abel

/-- (D) the real matrix -/
def rl (N : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℝ := N.map (Int.cast : ℤ → ℝ)

lemma nb_q (N : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) : Nb N (q z) = q (lm (rl N) z) := by
  refine Prod.ext ?_ ?_
  · change N 0 0 • ((z.re : ℝ) : AddCircle (1 : ℝ)) + N 0 1 • ((z.im : ℝ) : AddCircle (1 : ℝ)) =
      (((lm (rl N) z).re : ℝ) : AddCircle (1 : ℝ))
    rw [lm_re, AddCircle.coe_add, ← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul]
    simp [rl]
  · change N 1 0 • ((z.re : ℝ) : AddCircle (1 : ℝ)) + N 1 1 • ((z.im : ℝ) : AddCircle (1 : ℝ)) =
      (((lm (rl N) z).im : ℝ) : AddCircle (1 : ℝ))
    rw [lm_im, AddCircle.coe_add, ← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul]
    simp [rl]

lemma continuous_nb (N : Matrix (Fin 2) (Fin 2) ℤ) : Continuous (Nb N) := by
  change Continuous fun t : T => (N 0 0 • t.1 + N 0 1 • t.2, N 1 0 • t.1 + N 1 1 • t.2)
  fun_prop

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a : TranslationStructure S₀ p₀ κ} {F : S₀ → T}
  {𝓛 : FlatLoc S₀ (range p₀)}

/-- near a point of a square the flat coordinate is the position -/
lemma near_pos (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (P : Pre F) (i : P.I) {z : ℂ}
    (hz : z ∈ Dm) : ∀ᶠ y in 𝓝 (P.J i z), z + 𝓛.c (P.J i z) y ∈ Dm ∧
      P.J i (z + 𝓛.c (P.J i z) y) = y := by
  have hs := H.sol h𝓛 (P.cont i) (P.proj i) hz
  set x := P.J i z
  have hx : x ∈ (𝓛.c x).source := 𝓛.mem x
  have h1 : Tendsto (fun y => z + 𝓛.c x y) (𝓝 x) (𝓝 z) := by
    have h : ContinuousAt (fun y => z + 𝓛.c x y) x :=
      continuousAt_const.add ((𝓛.c x).continuousAt hx)
    have h' := h.tendsto
    simp only [𝓛.c_self, add_zero] at h'
    exact h'
  have h2 : ∀ᶠ z' in 𝓝 z, P.J i z' ∈ (𝓛.c x).source :=
    hs.cont.eventually ((𝓛.c x).open_source.mem_nhds hx)
  filter_upwards [h1.eventually hs.dev, h1.eventually h2, h1.eventually (isOpen_dm.mem_nhds hz),
    (𝓛.c x).open_source.mem_nhds hx] with y b1 b2 b3 b4
  refine ⟨b3, (𝓛.c x).injOn b2 b4 ?_⟩
  rw [b1]; ring

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- every point off the vertices is in a square -/
lemma exists_sq (P : Pre F) {x : S₀} (hx : F x ≠ 0) : ∃ i, ∃ z ∈ Dm, P.J i z = x := by
  obtain ⟨z, hz, -, -, h⟩ := exists_rep hx
  obtain ⟨i, hi⟩ := P.ex z hz x h.symm
  exact ⟨i, z, hz, hi⟩

/-- **a twisted map from a potential.**  `M` is a linear map, `σ` a function on the squares with
the increments `M 1` to the right and `M i` upwards, modulo `ℤ[i]`; `N` is integral, `N M = 1` and
`N σ = 0`.  There is a map `G` twisted by `M`, zero at a given vertex `p`, with `N G = F`. -/
theorem exists_twist (H : TorMap a F) (h𝓛 : IsNatural a 𝓛) (P : Pre F) {M : ℂ →L[ℝ] ℂ}
    {N : Matrix (Fin 2) (Fin 2) ℤ} (hNM : ∀ z, lm (rl N) (M z) = z) {σ : P.I → T}
    (hr : ∀ i, σ (P.r i) = σ i + q (M 1)) (hu : ∀ i, σ (P.u i) = σ i + q (M Complex.I))
    (hσ : ∀ i, Nb N (σ i) = 0) {p : S₀} (hp : F p = 0) :
    ∃ G : S₀ → T, G p = 0 ∧ (∀ x, Nb N (G x) = F x) ∧
      ∀ x, ∀ g : S₀ → ℂ, (∀ᶠ y in 𝓝 x, HD g (cv a y) y) →
        ∀ᶠ y in 𝓝 x, G y = G x + q (M (g y - g x)) := by
  classical
  -- the function off the vertices
  have hwd : ∀ i j z w, z ∈ Dm → w ∈ Dm → P.J i z = P.J j w → q (M z) + σ i = q (M w) + σ j := by
    have k1 : ∀ i j w, w ∈ Dm → w + 1 ∈ Dm → P.J i (w + 1) = P.J j w →
        q (M (w + 1)) + σ i = q (M w) + σ j := fun i j w h1 h2 h => by
      rw [P.right i w h1 h2] at h
      rw [← P.uniq _ _ w h1 h, hr, map_add, map_add]; abel
    have k2 : ∀ i j w, w ∈ Dm → w + Complex.I ∈ Dm → P.J i (w + Complex.I) = P.J j w →
        q (M (w + Complex.I)) + σ i = q (M w) + σ j := fun i j w h1 h2 h => by
      rw [P.up i w h1 h2] at h
      rw [← P.uniq _ _ w h1 h, hu, map_add, map_add]; abel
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
  let G₀ : S₀ → T := fun x =>
    if h : ∃ i, ∃ z ∈ Dm, P.J i z = x then q (M h.choose_spec.choose) + σ h.choose else 0
  have hG₀ : ∀ i z, z ∈ Dm → G₀ (P.J i z) = q (M z) + σ i := fun i z hz => by
    have h : ∃ i', ∃ z' ∈ Dm, P.J i' z' = P.J i z := ⟨i, z, hz, rfl⟩
    have e : G₀ (P.J i z) = q (M h.choose_spec.choose) + σ h.choose := dite_eq_left h
    rw [e]
    exact hwd _ _ _ _ h.choose_spec.choose_spec.1 hz h.choose_spec.choose_spec.2
  have hNG₀ : ∀ x, F x ≠ 0 → Nb N (G₀ x) = F x := fun x hx => by
    obtain ⟨i, z, hz, rfl⟩ := exists_sq P hx
    rw [hG₀ i z hz, map_add, hσ, add_zero, nb_q, hNM, P.proj i z hz]
  have hloc : ∀ x, F x ≠ 0 → ∀ g : S₀ → ℂ, (∀ᶠ y in 𝓝 x, HD g (cv a y) y) →
      ∀ᶠ y in 𝓝 x, G₀ y = G₀ x + q (M (g y - g x)) := fun x hx => by
    refine loc_of_near ⟨𝓛.c x, hd_flat h𝓛 (H.notMem hx), ?_⟩
    obtain ⟨i, z, hz, rfl⟩ := exists_sq P hx
    filter_upwards [near_pos H h𝓛 P i hz] with y ⟨b1, b2⟩
    conv_lhs => rw [← b2]
    rw [hG₀ i _ b1, hG₀ i z hz, 𝓛.c_self, sub_zero, map_add, map_add]; abel
  -- the values at the vertices
  have hVf := H.finite_V h𝓛
  have hV : ∀ x, ∀ᶠ y in 𝓝 x, y ≠ x → F y ≠ 0 := fun x => by
    have : ∀ᶠ y in 𝓝 x, y ∉ F ⁻¹' {0} \ {x} :=
      (hVf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [this] with y hy h1 h2 using hy ⟨h2, h1⟩
  choose g hg hgd using isCl_cv a
  have hD : ∀ x, ∃ e : T, ∀ᶠ y in 𝓝 x, y ≠ x → G₀ y - q (M (g x y)) = e := fun x => by
    refine punct_const ?_
    filter_upwards [hV x, (hgd x).eventually_nhds] with y₀ b1 b2 b3
    filter_upwards [hloc y₀ (b1 b3) (g x) b2] with y hy
    rw [hy, map_sub, map_sub]; abel
  choose e he using hD
  let G : S₀ → T := fun x => if F x = 0 then e x + q (M (g x x)) else G₀ x
  have hG1 : ∀ x, F x ≠ 0 → G x = G₀ x := fun x hx => ite_eq_right hx
  have hG2 : ∀ x, F x = 0 → G x = e x + q (M (g x x)) := fun x hx => ite_eq_left hx
  have hGl : ∀ x, ∀ g : S₀ → ℂ, (∀ᶠ y in 𝓝 x, HD g (cv a y) y) →
      ∀ᶠ y in 𝓝 x, G y = G x + q (M (g y - g x)) := fun x => by
    refine loc_of_near ⟨g x, hgd x, ?_⟩
    by_cases hx : F x = 0
    · filter_upwards [he x, hV x] with y b1 b2
      by_cases hy : y = x
      · subst hy; simp
      · rw [hG1 y (b2 hy), hG2 x hx, sub_eq_iff_eq_add.1 (b1 hy), map_sub, map_sub]; abel
    · filter_upwards [hloc x hx (g x) (hgd x), H.continuous.continuousAt.eventually_ne hx]
        with y b1 b2
      rw [hG1 y b2, hG1 x hx, b1]
  have hNG : ∀ x, Nb N (G x) = F x := fun x => by
    by_cases hx : F x = 0
    · have := neBot_punct x
      have c1 : Tendsto (fun y => Nb N (G y)) (𝓝[≠] x) (𝓝 (Nb N (G x))) :=
        ((continuous_nb N).continuousAt.comp (cont_of_loc (hGl x))).tendsto.mono_left
          nhdsWithin_le_nhds
      have c2 : Tendsto F (𝓝[≠] x) (𝓝 (F x)) :=
        (H.continuous.tendsto x).mono_left nhdsWithin_le_nhds
      refine tendsto_nhds_unique_of_eventuallyEq c1 c2 ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hV x), self_mem_nhdsWithin] with y b1 b2
      rw [hG1 y (b1 b2), hNG₀ y (b1 b2)]
    · rw [hG1 x hx, hNG₀ x hx]
  refine ⟨fun x => G x - G p, sub_self _, fun x => ?_, fun x g hg => ?_⟩
  · rw [map_sub, hNG, hNG, hp, sub_zero]
  · filter_upwards [hGl x g hg] with y hy
    rw [hy]; abel

end OneH2
end RationalBilliards
