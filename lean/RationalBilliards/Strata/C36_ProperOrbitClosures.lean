/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C34_FiniteVolume

/-!
# Construction of a stratum, 36: proper orbit closures exist

Every component of the constructed space contains a surface of area one whose `SL(2, ℝ)`-orbit
closure is not everything (complex dimension at least three): a square-tiled surface.

* `mn z w = Im (conj z * w)`: the minors of the two rows of real and imaginary parts of the periods;
* `KN γ θ N y`: in every period chart `N` times each minor is an integral multiple of the area; this
  is closed (`isClosed_kn`), invariant under `SL(2, ℝ)` and scaling (`kn_slm`, `kn_rsm`), and fails
  at some point of every non-empty open set (`exists_not_kn`);
* `kn_gauss`: it holds for a structure with Gaussian integral periods, `N` its area;
* **`exists_proper_cp`**: the point.

So the measures of the paper with support an orbit closure include some with proper support.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold ENNReal MatrixGroups

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat19

set_option linter.unusedSectionVars false

/-! ### Minors -/

/-- (D) the area of the parallelogram of two vectors -/
def mn (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

lemma mn_sum {ι ι' : Type*} (s : Finset ι) (t : Finset ι') (f : ι → ℂ) (g : ι' → ℂ) :
    mn (∑ i ∈ s, f i) (∑ j ∈ t, g j) = ∑ i ∈ s, ∑ j ∈ t, mn (f i) (g j) := by
  simp only [mn, Complex.re_sum, Complex.im_sum, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]

lemma mn_int (m n : ℤ) (z w : ℂ) : mn (m * z) (n * w) = m * n * mn z w := by
  simp [mn]; ring

lemma mn_real (r : ℝ) (z w : ℂ) : mn (r * z) (r * w) = r ^ 2 * mn z w := by
  simp [mn]; ring

lemma mn_lm (B : SL(2, ℝ)) (z w : ℂ) : mn (lm B.val z) (lm B.val w) = mn z w := by
  have h := B.2
  rw [Matrix.det_fin_two] at h
  simp only [mn, lm_re, lm_im]
  linear_combination (z.re * w.im - z.im * w.re) * h

lemma continuous_mn : Continuous fun p : ℂ × ℂ => mn p.1 p.2 := by
  unfold mn; fun_prop

/-- **the minors are not integral multiples of one function** near any vector -/
lemma no_int {d : ℕ} (h3 : 3 ≤ d) {A : (Fin d → ℂ) → ℝ} {z₀ : Fin d → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hA : ContinuousOn A (ball z₀ ρ)) (hpos : ∀ z ∈ ball z₀ ρ, 0 < A z) {N : ℝ} (hN : 0 < N)
    (h : ∀ z ∈ ball z₀ ρ, ∀ i j, ∃ n : ℤ, N * mn (z i) (z j) = n * A z) : False := by
  classical
  -- the quotients are constant
  have h1 : ∀ i j, ∃ c : ℝ, ∀ z ∈ ball z₀ ρ, N * mn (z i) (z j) = c * A z := fun i j => by
    have hd : DiscreteTopology (range ((↑) : ℤ → ℝ)) :=
      Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
    have hc : ContinuousOn (fun z => N * mn (z i) (z j) / A z) (ball z₀ ρ) := by
      refine ContinuousOn.div (Continuous.continuousOn ?_) hA fun z hz => (hpos z hz).ne'
      exact continuous_const.mul
        (continuous_mn.comp (f := fun z : Fin d → ℂ => (z i, z j))
          ((continuous_apply i).prodMk (continuous_apply j)))
    obtain ⟨c, -, h2⟩ := (convex_ball z₀ ρ).isPreconnected.eqOn_const_of_mapsTo
      (T := range ((↑) : ℤ → ℝ)) ⟨hd⟩ hc (fun z hz => by
        obtain ⟨n, hn⟩ := h z hz i j
        refine ⟨n, ?_⟩
        change (n : ℝ) = N * mn (z i) (z j) / A z
        rw [hn, mul_div_cancel_right₀ _ (hpos z hz).ne']) ⟨0, 0, by simp⟩
    refine ⟨c, fun z hz => ?_⟩
    have h4 : N * mn (z i) (z j) / A z = c := h2 hz
    rw [← h4, div_mul_cancel₀ _ (hpos z hz).ne']
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  let i₂ : Fin d := ⟨2, by omega⟩
  have e01 : i₀ ≠ i₁ := fun h => by simpa [i₀, i₁] using congrArg Fin.val h
  have e02 : i₀ ≠ i₂ := fun h => by simpa [i₀, i₂] using congrArg Fin.val h
  have e12 : i₁ ≠ i₂ := fun h => by simpa [i₁, i₂] using congrArg Fin.val h
  -- small changes of one coordinate
  have key : ∀ z ∈ ball z₀ ρ, ∀ (i : Fin d) (u : ℂ), ∃ t : ℝ, t ≠ 0 ∧
      Function.update z i (z i + (t : ℂ) * u) ∈ ball z₀ ρ := fun z hz i u => by
    have hc : Continuous fun t : ℝ => Function.update z i (z i + (t : ℂ) * u) :=
      continuous_const.update i (by fun_prop)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, Function.update z i (z i + (t : ℂ) * u) ∈ ball z₀ ρ := by
      refine hc.continuousAt.eventually (isOpen_ball.mem_nhds ?_)
      simpa using hz
    obtain ⟨t, ht, ht0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ))).exists
    exact ⟨t, ht0, ht⟩
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ ball z₀ ρ, z i₀ ≠ 0 := by
    by_cases h0 : z₀ i₀ = 0
    · obtain ⟨t, ht, hzt⟩ := key z₀ (mem_ball_self hρ) i₀ 1
      exact ⟨_, hzt, by simp [h0, ht]⟩
    · exact ⟨z₀, mem_ball_self hρ, h0⟩
  have hsq : 0 < (z i₀).re ^ 2 + (z i₀).im ^ 2 := by
    have := Complex.normSq_pos.2 hz0
    rw [Complex.normSq_apply] at this; nlinarith
  have hmn : ∀ (w : ℂ) (t : ℝ), mn (z i₀) (w + (t : ℂ) * (Complex.I * z i₀)) =
      mn (z i₀) w + t * ((z i₀).re ^ 2 + (z i₀).im ^ 2) := fun w t => by
    simp [mn]; ring
  obtain ⟨c, hc⟩ := h1 i₀ i₁
  obtain ⟨c', hc'⟩ := h1 i₀ i₂
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨t, ht, hzt⟩ := key z hz i₁ (Complex.I * z i₀)
    have a1 := hc z hz
    have a2 := hc _ hzt
    rw [Function.update_self, Function.update_of_ne e01, hmn, zero_mul] at a2
    rw [zero_mul] at a1
    have a3 : N * (t * ((z i₀).re ^ 2 + (z i₀).im ^ 2)) = 0 := by linear_combination a2 - a1
    simp [hN.ne', ht, hsq.ne'] at a3
  obtain ⟨t, ht, hzt⟩ := key z hz i₂ (Complex.I * z i₀)
  have a1 := hc z hz
  have a2 := hc _ hzt
  rw [Function.update_of_ne e02, Function.update_of_ne e12] at a2
  have a3 : A (Function.update z i₂ (z i₂ + (t : ℂ) * (Complex.I * z i₀))) = A z :=
    mul_left_cancel₀ hc0 (a2.symm.trans a1)
  have b1 := hc' z hz
  have b2 := hc' _ hzt
  rw [Function.update_self, Function.update_of_ne e02, hmn, a3] at b2
  have a4 : N * (t * ((z i₀).re ^ 2 + (z i₀).im ^ 2)) = 0 := by linear_combination b2 - b1
  simp [hN.ne', ht, hsq.ne'] at a4

/-! ### The invariant condition -/

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {d : ℕ} {γ : Fin d → ℝ → S₀} {θ : Fin d → FF S₀}

/-- (D) `N` times each minor of the periods is an integral multiple of the area -/
def KN (γ : Fin d → ℝ → S₀) (θ : Fin d → FF S₀) (N : ℝ) (y : Sp p₀ κ) : Prop :=
  ∀ e, IsPC γ θ e → y ∈ e.source → ∀ i j, ∃ n : ℤ, N * mn (e y i) (e y j) = n * ar y

/-- one chart is enough -/
lemma kn_of_one (C : Coord p₀ γ θ) {N : ℝ} {y : Sp p₀ κ}
    {e : OpenPartialHomeomorph (Sp p₀ κ) (Fin d → ℂ)} (he : IsPC γ θ e) (hy : y ∈ e.source)
    (h : ∀ i j, ∃ n : ℤ, N * mn (e y i) (e y j) = n * ar y) : KN γ θ N y := by
  intro e' he' hy' i j
  obtain ⟨M, hM⟩ := he.transition C he' hy hy'
  have h1 := hM.self_of_nhds
  choose n hn using h
  refine ⟨∑ k, ∑ l, M.val i k * M.val j l * n k l, ?_⟩
  rw [h1 i, h1 j, mn_sum, Finset.mul_sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mn_int]
  linear_combination ((M.val i k : ℤ) : ℝ) * ((M.val j l : ℤ) : ℝ) * hn k l

/-- a condition that is locally invariant under a connected group is invariant -/
lemma inv_of_local {G X : Type*} [Group G] [TopologicalSpace G] [PreconnectedSpace G]
    (hc : ∀ g₀ : G, Tendsto (fun g => g * g₀⁻¹) (𝓝 g₀) (𝓝 1)) {act : G → X → X}
    (h1 : ∀ x, act 1 x = x) (hm : ∀ g g' x, act (g * g') x = act g (act g' x)) {P : X → Prop}
    (hl : ∀ x, ∀ᶠ g in 𝓝 (1 : G), (P (act g x) ↔ P x)) {x : X} (hx : P x) (g : G) :
    P (act g x) := by
  have key : ∀ g₀ : G, ∀ᶠ g in 𝓝 g₀, (P (act g x) ↔ P (act g₀ x)) := fun g₀ => by
    filter_upwards [(hc g₀).eventually (hl (act g₀ x))] with g hg
    rwa [← hm, inv_mul_cancel_right] at hg
  have h2 : IsClopen {g : G | P (act g x)} := by
    constructor
    · refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun g₀ hg₀ => ?_)
      filter_upwards [key g₀] with g hg h using hg₀ (hg.1 h)
    · refine isOpen_iff_mem_nhds.2 fun g₀ hg₀ => ?_
      filter_upwards [key g₀] with g hg using hg.2 hg₀
  exact (h2.eq_univ ⟨1, by rw [mem_ofPred_eq, h1]; exact hx⟩).ge (mem_univ g)

/-- the condition is invariant under `SL(2, ℝ)` -/
lemma kn_slm (C : Coord p₀ γ θ) {N : ℝ} {y : Sp p₀ κ} (h : KN γ θ N y) (B : SL(2, ℝ)) :
    KN γ θ N (slm C.hm C.inj B y) := by
  have : ConnectedSpace SL(2, ℝ) := Sat19Com.connectedSpace_sl2
  refine inv_of_local (G := SL(2, ℝ)) (act := slm C.hm C.inj) (P := KN γ θ N) (fun g₀ => ?_)
    (slAct C.hm C.inj).one_smul (slm_mul C.hm C.inj) (fun x => ?_) h B
  · have h1 : Continuous fun g : SL(2, ℝ) => g * g₀⁻¹ := continuous_mul_const _
    simpa using h1.tendsto g₀
  · obtain ⟨e, he, hx⟩ := exists_isPC C x
    have h1 : Tendsto (fun g : SL(2, ℝ) => (g, x)) (𝓝 1) (𝓝 (1, x)) :=
      (continuous_id.prodMk continuous_const).tendsto 1
    filter_upwards [h1.eventually (he.slm_linear C hx)] with g ⟨h2, h3⟩
    have h4 : ∀ i j, mn (e (slm C.hm C.inj g x) i) (e (slm C.hm C.inj g x) j) =
        mn (e x i) (e x j) := fun i j => by rw [h3]; exact mn_lm g _ _
    constructor
    · intro h
      refine kn_of_one C he hx fun i j => ?_
      have := h e he h2 i j
      rwa [h4, ar_slm] at this
    · intro h
      refine kn_of_one C he h2 fun i j => ?_
      rw [h4, ar_slm]; exact h e he hx i j

/-- the condition is invariant under scaling -/
lemma kn_rsm (C : Coord p₀ γ θ) {N : ℝ} {y : Sp p₀ κ} (h : KN γ θ N y) (r : {r : ℝ // 0 < r}) :
    KN γ θ N (rsm C.inj r y) := by
  have : PreconnectedSpace {r : ℝ // 0 < r} :=
    Subtype.preconnectedSpace (s := Ioi (0 : ℝ)) isPreconnected_Ioi
  refine inv_of_local (G := {r : ℝ // 0 < r}) (act := rsm C.inj) (P := KN γ θ N) (fun g₀ => ?_)
    (rsAct C.inj).one_smul (rsAct C.inj).mul_smul (fun x => ?_) h r
  · have h1 : Continuous fun g : {r : ℝ // 0 < r} => g * g₀⁻¹ :=
      Continuous.subtype_mk (continuous_subtypeVal.mul continuous_const) _
    simpa using h1.tendsto g₀
  · obtain ⟨e, he, hx⟩ := exists_isPC C x
    filter_upwards [he.rsm_linear C hx] with g ⟨h2, h3⟩
    have h4 : ∀ i j, mn (e (rsm C.inj g x) i) (e (rsm C.inj g x) j) =
        (g : ℝ) ^ 2 * mn (e x i) (e x j) := fun i j => by rw [h3]; exact mn_real g _ _
    have hg : ((g : ℝ) ^ 2) ≠ 0 := (pow_pos g.2 2).ne'
    constructor
    · intro h
      refine kn_of_one C he hx fun i j => ?_
      obtain ⟨n, hn⟩ := h e he h2 i j
      rw [h4, ar_rsm] at hn
      exact ⟨n, mul_left_cancel₀ hg (by linear_combination hn)⟩
    · intro h
      refine kn_of_one C he h2 fun i j => ?_
      obtain ⟨n, hn⟩ := h e he hx i j
      rw [h4, ar_rsm]
      exact ⟨n, by linear_combination (g : ℝ) ^ 2 * hn⟩

/-- **the condition is closed** -/
lemma isClosed_kn (C : Coord p₀ γ θ) (N : ℝ) : IsClosed {y : Sp p₀ κ | KN γ θ N y} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  have hy' : ¬ KN γ θ N y := hy
  simp only [KN, not_forall] at hy'
  obtain ⟨e, he, hye, i, j, h⟩ := hy'
  have hc : ContinuousAt (fun y => N * mn (e y i) (e y j) / ar y) y := by
    have h1 := e.continuousAt hye
    refine ContinuousAt.div (continuousAt_const.mul (continuous_mn.continuousAt.comp
      (f := fun y => (e y i, e y j)) (((continuous_apply i).continuousAt.comp h1).prodMk
        ((continuous_apply j).continuousAt.comp h1)))) (continuous_ar C).continuousAt (ar_pos y).ne'
  have h2 : N * mn (e y i) (e y j) / ar y ∈ (range ((↑) : ℤ → ℝ))ᶜ := by
    rintro ⟨n, hn⟩
    exact h ⟨n, by rw [hn, div_mul_cancel₀ _ (ar_pos y).ne']⟩
  filter_upwards [e.open_source.mem_nhds hye, hc.eventually
    (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds h2)] with y' h3 h4 h5
  obtain ⟨n, hn⟩ := h5 e he h3 i j
  exact h4 ⟨n, by rw [hn, mul_div_cancel_right₀ _ (ar_pos y').ne']⟩

/-- **the condition fails at some point of every open set** -/
lemma exists_not_kn (C : Coord p₀ γ θ) (h3 : 3 ≤ d) {N : ℝ} (hN : 0 < N) {O : Set (Sp p₀ κ)}
    (hO : IsOpen O) (hne : O.Nonempty) : ∃ y ∈ O, ¬ KN γ θ N y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy⟩ := hne
  obtain ⟨e, he, hye⟩ := exists_isPC C y
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hO) (e y)
    ⟨e.map_source hye, by rw [mem_preimage, e.left_inv hye]; exact hy⟩
  refine no_int h3 (z₀ := e y) (A := fun z => ar (e.symm z)) hρ ?_ (fun z _ => ar_pos _) hN
    fun z hz i j => ?_
  · exact (continuous_ar C).comp_continuousOn (e.continuousOn_symm.mono fun z hz => (hb hz).1)
  · obtain ⟨h1, h2⟩ := hb hz
    have h4 := hcon _ h2 e he (e.map_target h1) i j
    rwa [e.right_inv h1] at h4

/-- **a structure with Gaussian integral periods satisfies the condition**, `N` its area -/
lemma kn_gauss (C : Coord p₀ γ θ) {b : TranslationStructure S₀ p₀ κ} (hG : Gauss b) :
    KN γ θ (ar (mkS b)) (mkS b) := by
  intro e he hb i j
  obtain ⟨a, ε, ρ, F, hF, hρ, hρε, hs, hp⟩ := he
  obtain ⟨v, hv, hvb⟩ := hs ▸ hb
  have hvb : mkS (F v) = mkS b := hvb
  obtain ⟨g, hg, -⟩ := mkS_eq.1 hvb
  have h1 : ∀ j, ∃ x y : ℤ, e (mkS b) j = x + y * Complex.I := fun j => by
    obtain ⟨x, y, h⟩ := hG _ ((C.gens.adm j).comp hg)
    refine ⟨x, y, ?_⟩
    rw [← h, ← fP_pul (aff_c1 hg).1 (C.gens.adm j).1, (aff_c1 hg).2, ← hvb, hp v hv]
    rfl
  obtain ⟨x, y, h2⟩ := h1 i
  obtain ⟨x', y', h3⟩ := h1 j
  refine ⟨x * y' - y * x', ?_⟩
  rw [h2, h3]
  simp [mn]; ring

/-- **proper orbit closures exist**: a component contains a surface `x` of area one whose orbit lies
in a closed set `W` that misses another surface of area one -/
theorem exists_proper_cp (C : Coord p₀ γ θ) (x₀ : Sp p₀ κ) (h3 : 3 ≤ d) :
    ∃ (x : Cp C x₀) (W : Set (Cp C x₀)), cpAr C x₀ x = 1 ∧ IsClosed W ∧
      (∀ B : SL(2, ℝ), B • x ∈ W) ∧ ∃ z, cpAr C x₀ z = 1 ∧ z ∉ W := by
  have hQ : IsQuadraticConeScaling (cpAr C x₀) := (cpManifold C x₀).isQuadraticConeScaling
  obtain ⟨a, ha⟩ := mkS_surj x₀
  obtain ⟨b, hb, hG⟩ := exists_gauss C.inj a
  rw [ha] at hb
  set N : ℝ := ar (mkS b) with hN
  have hNp : 0 < N := ar_pos _
  let y : Cp C x₀ := ⟨mkS b, hb⟩
  have hscale : ∀ y : Cp C x₀, ∃ (r : {r : ℝ // 0 < r}), cpAr C x₀ (r • y) = 1 := fun y =>
    ⟨_, inv_sqrt_smul_mem_unitAreaLocus (cpAr C x₀) y⟩
  obtain ⟨r, hr⟩ := hscale y
  refine ⟨r • y, {u | KN γ θ N u.1}, hr, (isClosed_kn C N).preimage (continuous_pt C x₀),
    fun B => kn_slm C (kn_rsm C (kn_gauss C hG) r) B, ?_⟩
  obtain ⟨z, hz, hzn⟩ := exists_not_kn C h3 hNp (isOpen_cp C x₀) ⟨x₀, mem_connectedComponent⟩
  obtain ⟨s, hs⟩ := hscale ⟨z, hz⟩
  refine ⟨_, hs, fun h2 => hzn ?_⟩
  have h2 : KN γ θ N (rsm C.inj s z) := h2
  have h4 := kn_rsm C h2 s⁻¹
  have h5 : rsm C.inj s⁻¹ (rsm C.inj s z) = z := by
    let _ := rsAct (κ := κ) C.inj
    exact inv_smul_smul s z
  rwa [h5] at h4

end Sat20
end RationalBilliards
