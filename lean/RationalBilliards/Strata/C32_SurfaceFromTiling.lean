/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.E5_Tiling
import RationalBilliards.Strata.C04_SmallDifference

/-!
# Construction of a stratum, 32: the combinatorics determines the surface

`τ`, `τ'` are tilings of two structures `a`, `a'` on one surface `S₀`, and `g` is a bijection of
the squares that respects the right and the upper neighbours (`Tile.Eqv`).

* `Tile.Eqv.exists_map`: the map `φ` that is the identity in the coordinates of the squares;
* `Tile.Eqv.continuous`: it is continuous (also at the vertices);
* **`Tile.Eqv.aff`**: if it fixes the marked points, it is an isomorphism `a ≅ a'`.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat19

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a a' : TranslationStructure S₀ p₀ κ}
  {𝓛 𝓛' : FlatLoc S₀ (range p₀)}

/-- (D) the closed unit square -/
def Qc : Set ℂ := {z | z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1}

lemma isCompact_qc : IsCompact Qc := by
  have h1 : Qc = Complex.equivRealProdCLM.symm '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    ext z
    constructor
    · intro hz
      exact ⟨(z.re, z.im), ⟨hz.1, hz.2⟩, Complex.equivRealProdCLM.symm_apply_apply z⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hw.1, hw.2⟩
  rw [h1]
  exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous

/-- a point of the closed square is a corner or in `Dm` -/
lemma qc_cases {z : ℂ} (hz : z ∈ Qc) : z ∈ Dm ∨ ∃ α β, z = cp α β := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have e1 : |z.re - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have e2 : |z.im - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
  by_cases h : z ∈ Dm
  · exact Or.inl h
  · rw [mem_dm, not_lt] at h
    have e3 : |z.re - 1 / 2| = 1 / 2 := by linarith
    have e4 : |z.im - 1 / 2| = 1 / 2 := by linarith
    have a1 : z.re = 0 ∨ z.re = 1 := by
      rcases (abs_eq (by norm_num)).1 e3 with h | h
      · right; linarith
      · left; linarith
    have a2 : z.im = 0 ∨ z.im = 1 := by
      rcases (abs_eq (by norm_num)).1 e4 with h | h
      · right; linarith
      · left; linarith
    right
    rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
    · exact ⟨false, false, Complex.ext (by simp [cp, a1]) (by simp [cp, a2])⟩
    · exact ⟨false, true, Complex.ext (by simp [cp, a1]) (by simp [cp, a2])⟩
    · exact ⟨true, false, Complex.ext (by simp [cp, a1]) (by simp [cp, a2])⟩
    · exact ⟨true, true, Complex.ext (by simp [cp, a1]) (by simp [cp, a2])⟩

/-- two points of `Dm` that differ by a Gaussian integer -/
lemma dm_int {z w : ℂ} (hz : z ∈ Dm) (hw : w ∈ Dm) {m n : ℤ} (h : z = w + m + n * Complex.I) :
    z = w ∨ z = w + 1 ∨ w = z + 1 ∨ z = w + Complex.I ∨ w = z + Complex.I := by
  have h1 : (m : ℝ) = (z.re - 1 / 2) - (w.re - 1 / 2) := by rw [h]; simp
  have h2 : (n : ℝ) = (z.im - 1 / 2) - (w.im - 1 / 2) := by rw [h]; simp
  rw [mem_dm] at hz hw
  have h3 : |(m : ℝ)| + |(n : ℝ)| < 2 := by
    rw [h1, h2]
    linarith [abs_sub (z.re - 1 / 2) (w.re - 1 / 2), abs_sub (z.im - 1 / 2) (w.im - 1 / 2)]
  have h4 : |m| + |n| < 2 := by exact_mod_cast h3
  have h5 : (m = 0 ∧ n = 0) ∨ (m = 1 ∧ n = 0) ∨ (m = -1 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨
      (m = 0 ∧ n = -1) := by
    have e1 := neg_abs_le m
    have e2 := le_abs_self m
    have e3 := neg_abs_le n
    have e4 := le_abs_self n
    have e5 := abs_nonneg m
    have e6 := abs_nonneg n
    rcases abs_choice m with e7 | e7 <;> rcases abs_choice n with e8 | e8 <;> omega
  rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left; simpa using h
  · right; left; simpa using h
  · right; right; left; rw [h]; push_cast; ring
  · right; right; right; left; simpa using h
  · right; right; right; right; rw [h]; push_cast; ring

/-- a locally constant function on a punctured disc with the limit zero at the centre vanishes -/
lemma punct_zero {G : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (h : ∀ w₀ : ℂ, ‖w₀‖ < ρ → w₀ ≠ 0 → ∀ᶠ w in 𝓝 w₀, G w = G w₀)
    (h0 : Tendsto G (𝓝[≠] 0) (𝓝 0)) {w₁ : ℂ} (h1 : ‖w₁‖ < ρ) (h2 : w₁ ≠ 0) : G w₁ = 0 := by
  set P : Set ℂ := {z : ℂ | 0 < ‖z‖ ^ 1 ∧ ‖z‖ ^ 1 < ρ} with hP
  have hPm : ∀ {z : ℂ}, z ∈ P ↔ z ≠ 0 ∧ ‖z‖ < ρ := fun {z} => by
    rw [hP, mem_ofPred_eq, pow_one, norm_pos_iff]
  have hPo : IsOpen P := by
    have a1 : P = {0}ᶜ ∩ ball 0 ρ := by
      ext z; rw [hPm, mem_inter_iff, mem_compl_singleton_iff, mem_ball_zero_iff]
    rw [a1]; exact isOpen_compl_singleton.inter isOpen_ball
  have hA : ∀ Q : Set ℂ, IsOpen {w | w ∈ P ∧ G w ∈ Q} := fun Q =>
    isOpen_iff_mem_nhds.2 fun w ⟨b1, b2⟩ => by
      filter_upwards [hPo.mem_nhds b1, h w (hPm.1 b1).2 (hPm.1 b1).1] with w' c1 c2
      exact ⟨c1, by rw [c2]; exact b2⟩
  have h3 : P ⊆ {w | w ∈ P ∧ G w ∈ ({G w₁} : Set ℂ)} :=
    (isPreconnected_annulus 0 ρ).subset_left_of_subset_union (hA {G w₁}) (hA {G w₁}ᶜ)
      (disjoint_left.2 fun w b1 b2 => b2.2 b1.2)
      (fun w hw => by
        by_cases b : G w ∈ ({G w₁} : Set ℂ)
        · exact Or.inl ⟨hw, b⟩
        · exact Or.inr ⟨hw, b⟩)
      ⟨w₁, hPm.2 ⟨h2, h1⟩, hPm.2 ⟨h2, h1⟩, rfl⟩
  have h4 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), G w = G w₁ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℂ) hρ)]
      with w b1 b2
    exact (h3 (hPm.2 ⟨b1, mem_ball_zero_iff.1 b2⟩)).2
  exact (tendsto_nhds_unique h0 (tendsto_const_nhds.congr' (h4.mono fun w hw => hw.symm))).symm

namespace Tile

variable (τ : Tile a 𝓛) (τ' : Tile a' 𝓛')

lemma notV' (i : τ.I) {z : ℂ} (hz : z ∈ Dm) : τ.J i z ∉ range τ.vx := fun ⟨v, h⟩ =>
  τ.notV i z hz v h.symm

lemma surj' (x : S₀) (hx : x ∉ range τ.vx) :
    ∃ i, ∃ z ∈ Dm, z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1 ∧ τ.J i z = x :=
  (τ.surj x).resolve_left hx

lemma contJ (i : τ.I) {z : ℂ} (hz : z ∈ Dm) : ContinuousAt (τ.J i) z := (τ.sol i z hz).cont

/-- every point is a vertex or in a square -/
lemma cases_pt (x : S₀) : (∃ i, x = τ.vx (τ.S.vt i)) ∨
    ∃ i, ∃ z ∈ Dm, z ∈ Qc ∧ x = τ.J i z := by
  by_cases h : x ∈ range τ.vx
  · obtain ⟨v, rfl⟩ := h
    obtain ⟨i, rfl⟩ := τ.S.surj v
    exact Or.inl ⟨i, rfl⟩
  · obtain ⟨i, z, hz, h1, h2, h3⟩ := τ.surj' x h
    exact Or.inr ⟨i, z, hz, ⟨h1, h2⟩, h3.symm⟩

/-- (D) a bijection of the squares that respects the neighbours -/
structure Eqv where
  /-- the bijection -/
  g : τ.I ≃ τ'.I
  r : ∀ i, g (τ.S.r i) = τ'.S.r (g i)
  u : ∀ i, g (τ.S.u i) = τ'.S.u (g i)

variable {τ τ'}

namespace Eqv

/-- (D) the inverse -/
def symm (E : Eqv τ τ') : Eqv τ' τ where
  g := E.g.symm
  r i := by rw [Equiv.symm_apply_eq, E.r, Equiv.apply_symm_apply]
  u i := by rw [Equiv.symm_apply_eq, E.u, Equiv.apply_symm_apply]

variable (E : Eqv τ τ')

lemma vt {i j : τ.I} (h : τ.S.vt i = τ.S.vt j) : τ'.S.vt (E.g i) = τ'.S.vt (E.g j) :=
  τ.S.turn_eq (s := fun i => τ'.S.vt (E.g i)) (fun i => by
    rw [E.r, E.u, E.u, E.r]; exact τ'.S.comm _) h

lemma cn_eq (i : τ.I) (α β : Bool) : ∃ j, τ.S.cr i α β = τ.S.vt j ∧
    τ'.S.cr (E.g i) α β = τ'.S.vt (E.g j) := by
  cases α <;> cases β
  · exact ⟨i, rfl, rfl⟩
  · exact ⟨τ.S.u i, rfl, by rw [E.u]; rfl⟩
  · exact ⟨τ.S.r i, rfl, by rw [E.r]; rfl⟩
  · exact ⟨τ.S.u (τ.S.r i), rfl, by rw [E.u, E.r]; rfl⟩

lemma glue {i j : τ.I} {z w : ℂ} (hz : z ∈ Dm) (hw : w ∈ Dm) (h : τ.J i z = τ.J j w) :
    τ'.J (E.g i) z = τ'.J (E.g j) w := by
  have key1 : ∀ {i j : τ.I} {w : ℂ}, w ∈ Dm → w + 1 ∈ Dm → τ.J i (w + 1) = τ.J j w →
      τ'.J (E.g i) (w + 1) = τ'.J (E.g j) w := fun {i j w} h1 h2 h => by
    rw [τ.right i w h1 h2] at h
    rw [τ'.right _ w h1 h2, ← E.r, τ.inj' _ _ w h1 h]
  have key2 : ∀ {i j : τ.I} {w : ℂ}, w ∈ Dm → w + Complex.I ∈ Dm →
      τ.J i (w + Complex.I) = τ.J j w → τ'.J (E.g i) (w + Complex.I) = τ'.J (E.g j) w :=
    fun {i j w} h1 h2 h => by
      rw [τ.up i w h1 h2] at h
      rw [τ'.up _ w h1 h2, ← E.u, τ.inj' _ _ w h1 h]
  obtain ⟨m, n, h1⟩ := τ.inj i j z w hz hw h
  rcases dm_int hz hw h1 with rfl | rfl | rfl | rfl | rfl
  · rw [τ.inj' _ _ _ hz h]
  · exact key1 hw hz h
  · exact (key1 hz hw h.symm).symm
  · exact key2 hw hz h
  · exact (key2 hz hw h.symm).symm

/-- (D) `φ` is the map given by `E` -/
structure Mp (φ : S₀ → S₀) : Prop where
  sq : ∀ i, ∀ z ∈ Dm, φ (τ.J i z) = τ'.J (E.g i) z
  vx : ∀ i, φ (τ.vx (τ.S.vt i)) = τ'.vx (τ'.S.vt (E.g i))

/-- **the map** -/
theorem exists_map : ∃ φ, E.Mp φ := by
  have h1 : ∀ x : S₀, ∃ y, (∀ i, ∀ z ∈ Dm, x = τ.J i z → y = τ'.J (E.g i) z) ∧
      ∀ i, x = τ.vx (τ.S.vt i) → y = τ'.vx (τ'.S.vt (E.g i)) := fun x => by
    rcases τ.cases_pt x with ⟨i, rfl⟩ | ⟨i, z, hz, -, rfl⟩
    · refine ⟨τ'.vx (τ'.S.vt (E.g i)), fun j z hz h => ?_, fun j h => ?_⟩
      · exact absurd ⟨_, h⟩ (τ.notV' j hz)
      · exact congrArg τ'.vx (E.vt (τ.vx_inj h))
    · exact ⟨_, fun j w hw h => E.glue hz hw h, fun j h => absurd ⟨_, h.symm⟩ (τ.notV' i hz)⟩
  choose φ h2 h3 using h1
  exact ⟨φ, fun i z hz => h2 _ i z hz rfl, fun i => h3 _ i rfl⟩

namespace Mp

variable {E} {φ ψ : S₀ → S₀} (H : E.Mp φ)

include H

lemma corner (i : τ.I) (α β : Bool) :
    φ (τ.vx (τ.S.cr i α β)) = τ'.vx (τ'.S.cr (E.g i) α β) := by
  obtain ⟨j, h1, h2⟩ := E.cn_eq i α β
  rw [h1, h2, H.vx]

lemma leftInv (H' : E.symm.Mp ψ) (x : S₀) : ψ (φ x) = x := by
  rcases τ.cases_pt x with ⟨i, rfl⟩ | ⟨i, z, hz, -, rfl⟩
  · rw [H.vx, H'.vx]; exact congrArg (fun j => τ.vx (τ.S.vt j)) (E.g.symm_apply_apply i)
  · rw [H.sq i z hz, H'.sq _ z hz]; exact congrArg (fun j => τ.J j z) (E.g.symm_apply_apply i)

/-- **the map is continuous** -/
theorem continuous : Continuous φ := by
  classical
  refine continuous_iff_ultrafilter.2 fun x 𝒰 hx => ?_
  by_cases hV : range τ.vx ∈ (𝒰 : Filter S₀)
  · obtain ⟨y, ⟨v, rfl⟩, hy⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_range τ.vx)
      (P := fun y x => x = y)).1 (by filter_upwards [hV] with y hy using ⟨y, hy, rfl⟩)
    have h1 : x = τ.vx v := by
      have h2 : Tendsto (fun y => y) (𝒰 : Filter S₀) (𝓝 (τ.vx v)) :=
        tendsto_const_nhds.congr' (by filter_upwards [hy] with y hy using hy.symm)
      exact tendsto_nhds_unique (tendsto_id'.2 hx) h2
    subst h1
    exact tendsto_const_nhds.congr' (by filter_upwards [hy] with y hy; rw [hy])
  · have hV' : (range τ.vx)ᶜ ∈ (𝒰 : Filter S₀) := Ultrafilter.compl_mem_iff_notMem.2 hV
    have hne : Nonempty τ.I := τ.neI
    choose! i z hz h1 h2 h3 using τ.surj'
    obtain ⟨j, hj⟩ : ∃ j, ∀ᶠ y in (𝒰 : Filter S₀), i y = j := by
      obtain ⟨j, -, hj⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_univ (α := τ.I))
        (P := fun j y => i y = j) (f := 𝒰)).1 (Eventually.of_forall fun y => ⟨i y, mem_univ _, rfl⟩)
      exact ⟨j, hj⟩
    obtain ⟨z₀, hz₀, hzz⟩ := isCompact_qc.ultrafilter_le_nhds (𝒰.map z) (by
      rw [le_principal_iff]
      change z ⁻¹' Qc ∈ (𝒰 : Filter S₀)
      filter_upwards [hV'] with y hy using ⟨h1 y hy, h2 y hy⟩)
    have hzt : Tendsto z (𝒰 : Filter S₀) (𝓝 z₀) := hzz
    have e1 : ∀ᶠ y in (𝒰 : Filter S₀), τ.J j (z y) = y := by
      filter_upwards [hV', hj] with y hy hy'
      rw [← hy']; exact h3 y hy
    have e2 : ∀ᶠ y in (𝒰 : Filter S₀), τ'.J (E.g j) (z y) = φ y := by
      filter_upwards [hV', e1] with y hy hy'
      rw [← H.sq j _ (hz y hy), hy']
    rcases qc_cases hz₀ with h4 | ⟨α, β, rfl⟩
    · have h5 : x = τ.J j z₀ := tendsto_nhds_unique (tendsto_id'.2 hx)
        (((τ.contJ j h4).tendsto.comp hzt).congr' e1)
      rw [h5, H.sq j z₀ h4]
      exact ((τ'.contJ (E.g j) h4).tendsto.comp hzt).congr' e2
    · have h6 : Tendsto z (𝒰 : Filter S₀) (𝓝[Dm] (cp α β)) :=
        tendsto_nhdsWithin_iff.2 ⟨hzt, by filter_upwards [hV'] with y hy using hz y hy⟩
      have h5 : x = τ.vx (τ.S.cr j α β) := tendsto_nhds_unique (tendsto_id'.2 hx)
        (((τ.corner j α β).comp h6).congr' e1)
      rw [h5, H.corner]
      exact ((τ'.corner (E.g j) α β).comp h6).congr' e2

/-- at a point of a square the map preserves the flat coordinate -/
lemma dev_sq (i : τ.I) {z : ℂ} (hz : z ∈ Dm) :
    ∀ᶠ y in 𝓝 (τ.J i z), 𝓛'.c (φ (τ.J i z)) (φ y) = 𝓛.c (τ.J i z) y := by
  set x := τ.J i z with hx
  have hS := τ.sol i z hz
  have hS' := τ'.sol (E.g i) z hz
  have h0 : Tendsto (fun y => z + 𝓛.c x y) (𝓝 x) (𝓝 z) := by
    have h1 := ((𝓛.c x).continuousAt (𝓛.mem x)).const_add z
    have h2 : z + 𝓛.c x x = z := by rw [𝓛.c_self, add_zero]
    have h3 : Tendsto (fun y => z + 𝓛.c x y) (𝓝 x) (𝓝 (z + 𝓛.c x x)) := h1
    rwa [h2] at h3
  have h1 : ∀ᶠ w in 𝓝 z, τ.J i w ∈ (𝓛.c x).source :=
    hS.cont.eventually ((𝓛.c x).open_source.mem_nhds (𝓛.mem x))
  filter_upwards [h0.eventually (hS.dev.and (h1.and (hS'.dev.and (isOpen_dm.mem_nhds hz)))),
    (𝓛.c x).open_source.mem_nhds (𝓛.mem x)] with y ⟨b1, b2, b3, b4⟩ b5
  have h2 : τ.J i (z + 𝓛.c x y) = y := by
    refine (𝓛.c x).injOn b2 b5 ?_
    refine b1.trans ?_
    ring
  have h3 : φ y = τ'.J (E.g i) (z + 𝓛.c x y) := by
    conv_lhs => rw [← h2]
    exact H.sq i _ b4
  rw [h3, hx, H.sq i z hz]
  refine b3.trans ?_
  ring

/-- **off the marked points the map preserves the flat coordinate** -/
lemma dev (hφi : Function.Injective φ) {x : S₀} (hx : x ∉ range p₀) (hx' : φ x ∉ range p₀) :
    ∀ᶠ y in 𝓝 x, 𝓛'.c (φ x) (φ y) = 𝓛.c x y := by
  have hc := H.continuous
  set c := 𝓛.c x with hcd
  set c' := 𝓛'.c (φ x) with hcd'
  have hk := 𝓛.k_zero x hx
  have hk' := 𝓛'.k_zero _ hx'
  have h0t : (0 : ℂ) ∈ c.target := 𝓛.ball_sub x (mem_ball_self (𝓛.δ_pos x))
  have hs0 : c.symm 0 = x := 𝓛.symm_zero x
  have hsc : Tendsto c.symm (𝓝 0) (𝓝 x) := by
    have := (c.continuousAt_symm h0t).tendsto; rwa [hs0] at this
  have hφc : Tendsto (fun w => φ (c.symm w)) (𝓝 0) (𝓝 (φ x)) := (hc.tendsto x).comp hsc
  have hW : Tendsto (fun w => c' (φ (c.symm w))) (𝓝 0) (𝓝 0) := by
    have h1 := (c'.continuousAt (𝓛'.mem (φ x))).tendsto.comp hφc
    rwa [hcd', 𝓛'.c_self] at h1
  have hfin : (range τ.vx \ {x}).Finite := (finite_range τ.vx).subset diff_subset
  have h1 : ∀ᶠ w in 𝓝 (0 : ℂ), c.symm w ∉ range τ.vx \ {x} :=
    hsc.eventually (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), φ (c.symm w) ∈ c'.source :=
    hφc.eventually (c'.open_source.mem_nhds (𝓛'.mem _))
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), c' (φ (c.symm w)) ∈ ball (0 : ℂ) (𝓛'.δ (φ x)) :=
    hW.eventually (ball_mem_nhds _ (𝓛'.δ_pos _))
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (h1.and (h2.and (h3.and (ball_mem_nhds (0 : ℂ) (𝓛.δ_pos x)))))
  have key : ∀ w : ℂ, ‖w‖ < ρ → c' (φ (c.symm w)) = w := fun w hw => by
    by_cases hw0 : w = 0
    · rw [hw0, hs0]; exact 𝓛'.c_self _
    refine sub_eq_zero.1 (punct_zero (G := fun w => c' (φ (c.symm w)) - w) hρ
      (fun w₀ e1 e2 => ?_) ?_ hw hw0)
    · obtain ⟨b1, b2, b3, b4⟩ := hb w₀ (mem_ball_zero_iff.2 e1)
      have hy : c.symm w₀ ≠ x := fun h => e2 (by
        rw [← c.right_inv (𝓛.ball_sub x b4), h]; exact 𝓛.c_self x)
      obtain ⟨i, z, hz, -, -, hJ⟩ := τ.surj' (c.symm w₀) fun h => b1 ⟨h, hy⟩
      have d1 := H.dev_sq i hz
      rw [hJ] at d1
      have d2 := 𝓛.trans x w₀ b4 e2
      rw [hk] at d2
      have hW0 : c' (φ (c.symm w₀)) ≠ 0 := fun h => hy (hφi (by
        refine c'.injOn b2 (𝓛'.mem _) ?_
        rw [h]; exact (𝓛'.c_self _).symm))
      have d3 := 𝓛'.trans (φ x) _ b3 hW0
      rw [hk'] at d3
      have hcw : ContinuousAt c.symm w₀ := 𝓛.continuousAt_symm x b4
      have hcW : ContinuousAt (fun w => c' (φ (c.symm w))) w₀ :=
        (c'.continuousAt b2).comp (f := fun w => φ (c.symm w)) (hc.continuousAt.comp hcw)
      filter_upwards [hcw.eventually d1, d2, hcW.eventually d3,
        (hc.continuousAt.comp hcw).eventually (c'.open_source.mem_nhds b2)] with w f1 f2 f3 f4
      rw [← hcd', c'.left_inv b2, c'.left_inv (show φ (c.symm w) ∈ c'.source from f4), f1] at f3
      rw [← hcd] at f2
      rw [f2] at f3
      simp only [zero_add, pow_one] at f3
      change c' (φ (c.symm w)) - w = c' (φ (c.symm w₀)) - w₀
      linear_combination -f3
    · have h5 := (hW.sub (tendsto_id (x := 𝓝 (0 : ℂ)))).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa using h5
  have h6 : ∀ᶠ y in 𝓝 x, ‖c y‖ < ρ := by
    have := (c.continuousAt (𝓛.mem x)).norm.eventually (gt_mem_nhds (by
      change ‖c x‖ < ρ
      rw [hcd, 𝓛.c_self, norm_zero]; exact hρ))
    exact this
  filter_upwards [h6, c.open_source.mem_nhds (𝓛.mem x)] with y b1 b2
  have := key _ b1
  rwa [c.left_inv b2] at this

end Mp

/-- **equal combinatorics, isomorphic structures** -/
theorem aff (h𝓛 : IsNatural a 𝓛) (h𝓛' : IsNatural a' 𝓛')
    (hmk : ∀ k i, τ.vx (τ.S.vt i) = p₀ k → τ'.vx (τ'.S.vt (E.g i)) = p₀ k) :
    ∃ f : S₀ ≃ₜ S₀, IsAffineHomeo a a' 1 f := by
  obtain ⟨φ, H⟩ := E.exists_map
  obtain ⟨ψ, H'⟩ := E.symm.exists_map
  have hψ : E.symm.symm.Mp φ := ⟨H.sq, H.vx⟩
  let e : S₀ ≃ S₀ := ⟨φ, ψ, H.leftInv H', H'.leftInv hψ⟩
  let f : S₀ ≃ₜ S₀ := ⟨e, H.continuous, H'.continuous⟩
  have hp : ∀ k, φ (p₀ k) = p₀ k := fun k => by
    obtain ⟨v, hv⟩ := τ.marked k
    obtain ⟨i, rfl⟩ := τ.S.surj v
    rw [← hv, H.vx, hmk k i hv, hv]
  have hreg : ∀ x, x ∉ range p₀ → φ x ∉ range p₀ := by
    rintro x hx ⟨k, hk⟩
    exact hx ⟨k, e.injective ((hp k).trans hk)⟩
  exact ⟨f, Pr.aff_of_dev h𝓛 h𝓛' hp hreg fun x hx => H.dev e.injective hx (hreg x hx)⟩

end Eqv

end Tile

end Sat20
end RationalBilliards
