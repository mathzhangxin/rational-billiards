/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.C32_SurfaceFromTiling
import RationalBilliards.Strata.C30_SquareTiled
import RationalBilliards.Strata.C20_AreaContinuous

/-!
# Construction of a stratum, 33: a tiling gives a combinatorial surface with at most `area` squares

* **`Tile.card_le`**: the number of the squares is at most the area;
* `Tile.ori`: the combinatorial surface (`Ori`) of a tiling, with the `κ_k + 1` squares that have
  the marked point `p_k` at the upper right corner as marked squares;
* **`aff_of_iso`**: isomorphic combinatorial surfaces come from isomorphic structures.

No `sorry`, no axiom.
-/

open Set Filter Topology Metric MeasureTheory Dynamics
open scoped Manifold ENNReal

namespace RationalBilliards
namespace Sat20

open Sec13 Sat12Com Sat13 Sat19

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ} {a a' : TranslationStructure S₀ p₀ κ}
  {𝓛 𝓛' : FlatLoc S₀ (range p₀)}

/-- (D) the open unit square -/
def Qo : Set ℂ := {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1}

lemma qo_eq : Qo = Complex.measurableEquivRealProd ⁻¹' (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := rfl

lemma isOpen_qo : IsOpen Qo :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

lemma volume_qo : volume Qo = 1 := by
  rw [qo_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  simp

lemma qo_dm {z : ℂ} (hz : z ∈ Qo) : z ∈ Dm := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
  have e1 : |z.re - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have e2 : |z.im - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  rw [mem_dm]; linarith

/-- a flat disk is `C¹` -/
lemma c1_sol (h𝓛 : IsNatural a 𝓛) {F : ℂ → S₀} {w : ℂ} (h : Sol 𝓛 F (fun w => w) w) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F w := by
  have h0 := c1_flat h𝓛 (F w)
  have h1 : F =ᶠ[𝓝 w] fun s => (𝓛.c (F w)).symm (s - w) := by
    filter_upwards [h.dev, h.cont.eventually ((𝓛.c (F w)).open_source.mem_nhds (𝓛.mem _))]
      with s b1 b2
    rw [← b1, (𝓛.c (F w)).left_inv b2]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ h1
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (𝓛.c (F w)).symm (w - w) := by
    rw [sub_self]; exact h0.2
  exact ContMDiffAt.comp (g := (𝓛.c (F w)).symm) (f := fun s : ℂ => s - w) w h3
    ((by fun_prop : ContDiff ℝ 1 fun s : ℂ => s - w).contMDiff.contMDiffAt)

namespace Tile

variable (τ : Tile a 𝓛) (τ' : Tile a' 𝓛')

/-- the coordinates of a square are open maps -/
lemma map_nhds (i : τ.I) {z : ℂ} (hz : z ∈ Dm) {V : Set ℂ} (hV : V ∈ 𝓝 z) :
    τ.J i '' V ∈ 𝓝 (τ.J i z) := by
  set x := τ.J i z with hx
  have hS := τ.sol i z hz
  have h0 : Tendsto (fun y => z + 𝓛.c x y) (𝓝 x) (𝓝 z) := by
    have h1 := ((𝓛.c x).continuousAt (𝓛.mem x)).const_add z
    have h2 : z + 𝓛.c x x = z := by rw [𝓛.c_self, add_zero]
    have h3 : Tendsto (fun y => z + 𝓛.c x y) (𝓝 x) (𝓝 (z + 𝓛.c x x)) := h1
    rwa [h2] at h3
  have h1 : ∀ᶠ w in 𝓝 z, τ.J i w ∈ (𝓛.c x).source :=
    hS.cont.eventually ((𝓛.c x).open_source.mem_nhds (𝓛.mem x))
  filter_upwards [h0.eventually (hS.dev.and (h1.and hV)),
    (𝓛.c x).open_source.mem_nhds (𝓛.mem x)] with y ⟨b1, b2, b3⟩ b5
  refine ⟨_, b3, (𝓛.c x).injOn b2 b5 ?_⟩
  refine b1.trans ?_
  ring

lemma injOn_qo {i j : τ.I} {z w : ℂ} (hz : z ∈ Qo) (hw : w ∈ Qo) (h : τ.J i z = τ.J j w) :
    i = j ∧ z = w := by
  obtain ⟨m, n, h1⟩ := τ.inj i j z w (qo_dm hz) (qo_dm hw) h
  have e1 : (m : ℝ) = z.re - w.re := by rw [h1]; simp
  have e2 : (n : ℝ) = z.im - w.im := by rw [h1]; simp
  have e3 : m = 0 := by
    have a1 : (m : ℝ) < 1 := by rw [e1]; linarith [hz.1.2, hw.1.1]
    have a2 : (-1 : ℝ) < m := by rw [e1]; linarith [hz.1.1, hw.1.2]
    have a3 : m < 1 := by exact_mod_cast a1
    have a4 : -1 < m := by exact_mod_cast a2
    omega
  have e4 : n = 0 := by
    have a1 : (n : ℝ) < 1 := by rw [e2]; linarith [hz.2.2, hw.2.1]
    have a2 : (-1 : ℝ) < n := by rw [e2]; linarith [hz.2.1, hw.2.2]
    have a3 : n < 1 := by exact_mod_cast a1
    have a4 : -1 < n := by exact_mod_cast a2
    omega
  have h2 : z = w := by rw [h1, e3, e4]; simp
  subst h2
  exact ⟨τ.inj' _ _ _ (qo_dm hz) h, rfl⟩

/-- (D) the coordinates of the open square as a chart -/
noncomputable def sqc (i : τ.I) : OpenPartialHomeomorph S₀ ℂ := by
  classical
  have : Nonempty ℂ := ⟨0⟩
  have hi : InjOn (τ.J i) Qo := fun z hz w hw h => (τ.injOn_qo hz hw h).2
  exact (OpenPartialHomeomorph.ofContinuousOpenRestrict (hi.toPartialEquiv (τ.J i) Qo)
    (fun z hz => (τ.contJ i (qo_dm hz)).continuousWithinAt) (fun V hV => by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
      refine mem_of_superset (τ.map_nhds i (qo_dm z.2)
        ((hW.inter isOpen_qo).mem_nhds ⟨hz, z.2⟩)) ?_
      rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨w, h2⟩, h1, rfl⟩) isOpen_qo).symm

lemma sqc_target (i : τ.I) : (τ.sqc i).target = Qo := rfl
lemma sqc_source (i : τ.I) : (τ.sqc i).source = τ.J i '' Qo := rfl
lemma sqc_symm (i : τ.I) : ⇑(τ.sqc i).symm = τ.J i := rfl

/-- **the number of the squares is at most the area** -/
theorem card_le (h𝓛 : IsNatural a 𝓛) : (Fintype.card τ.I : ℝ≥0∞) ≤ flatArea a := by
  letI : MeasurableSpace S₀ := borel S₀
  haveI : BorelSpace S₀ := ⟨rfl⟩
  have h1 : ∀ i, energyMeas a a.ω (τ.J i '' Qo) = 1 := fun i => by
    have hs : ∀ z ∈ (τ.sqc i).target, HD (τ.J i) (dm (τ.J i) z) z ∧
        ∀ v, cv a (τ.J i z) (dm (τ.J i) z v) = v := fun z hz => Sat19.Sol.hd h𝓛 (τ.sol i z (qo_dm hz))
    have ho : IsOpen (τ.J i '' Qo) := (τ.sqc i).open_source
    have h2 := meas_chart' a (c := τ.sqc i) (fun z hz => (?_ :
      ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (τ.J i) z)) (s := τ.J i '' Qo) subset_rfl ho.measurableSet
    · have h3 : τ.sqc i '' (τ.J i '' Qo) = Qo := (τ.sqc i).image_source_eq_target
      rw [h2, h3, ← volume_qo, ← setLIntegral_one]
      refine setLIntegral_congr_fun isOpen_qo.measurableSet fun z hz => ?_
      have h4 : cvL a (τ.sqc i) z = ContinuousLinearMap.id ℝ ℂ :=
        ContinuousLinearMap.ext fun v => (hs z hz).2 v
      change ENNReal.ofReal |(cvL a (τ.sqc i) z).det| = 1
      rw [h4]
      simp [ContinuousLinearMap.det]
    · exact c1_sol h𝓛 (τ.sol i z (qo_dm hz))
  calc (Fintype.card τ.I : ℝ≥0∞) = ∑ i : τ.I, energyMeas a a.ω (τ.J i '' Qo) := by simp [h1]
    _ = energyMeas a a.ω (⋃ i, τ.J i '' Qo) := by
        rw [measure_iUnion (f := fun i => τ.J i '' Qo) (fun i j hij => disjoint_left.2 ?_) fun i =>
          ((τ.sqc i).open_source : IsOpen (τ.J i '' Qo)).measurableSet, tsum_fintype]
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
        exact hij (τ.injOn_qo hw hz h).1.symm
    _ ≤ _ := measure_mono (subset_univ _)

/-! ### The combinatorial surface -/

lemma exists_labels : ∃ c : (Σ k : Fin m, Fin (κ k + 1)) → τ.I,
    ∀ (hp : Function.Injective p₀), Function.Injective c ∧
      (∀ e, τ.vx (τ.S.vt (τ.S.u (τ.S.r (c e)))) = p₀ e.1) ∧
      ∀ i k, τ.vx (τ.S.vt (τ.S.u (τ.S.r i))) = p₀ k → i ∈ range c := by
  classical
  by_cases hp : Function.Injective p₀
  swap
  · exact ⟨fun _ => τ.neI.some, fun h => absurd h hp⟩
  choose v hv using τ.marked
  have h1 : ∀ k, Nat.card {i // τ.S.vt i = v k} = κ k + 1 := fun k => by
    rw [τ.count, hv, ordFun_marked hp]
  let e : ∀ k, {i // τ.S.vt i = v k} ≃ Fin (κ k + 1) := fun k => Finite.equivFinOfCardEq (h1 k)
  let b : Equiv.Perm τ.I := τ.S.r.trans τ.S.u
  refine ⟨fun x => b.symm ((e x.1).symm x.2).1, fun _ => ⟨?_, fun x => ?_, fun i k h => ?_⟩⟩
  · rintro ⟨k, j⟩ ⟨k', j'⟩ h
    have h2 : (((e k).symm j).1 : τ.I) = ((e k').symm j').1 := b.symm.injective h
    have h3 : v k = v k' := by rw [← ((e k).symm j).2, h2, ((e k').symm j').2]
    obtain rfl : k = k' := hp (by rw [← hv, ← hv, h3])
    have h4 : j = j' := (e k).symm.injective (Subtype.ext h2)
    rw [h4]
  · have h2 : τ.S.u (τ.S.r (b.symm ((e x.1).symm x.2).1)) = ((e x.1).symm x.2).1 :=
      b.apply_symm_apply _
    change τ.vx (τ.S.vt (τ.S.u (τ.S.r (b.symm ((e x.1).symm x.2).1)))) = _
    rw [h2, ((e x.1).symm x.2).2, hv]
  · have h2 : τ.S.vt (τ.S.u (τ.S.r i)) = v k := τ.vx_inj (h.trans (hv k).symm)
    refine ⟨⟨k, e k ⟨_, h2⟩⟩, ?_⟩
    change b.symm ((e k).symm (e k ⟨_, h2⟩)).1 = i
    rw [Equiv.symm_apply_apply]
    exact b.symm_apply_apply i

/-- (D) **the combinatorial surface of a tiling** -/
noncomputable def ori (hp : Function.Injective p₀) : Ori (Σ k : Fin m, Fin (κ k + 1)) where
  I := τ.I
  r := τ.S.r
  u := τ.S.u
  c := τ.exists_labels.choose
  inj := (τ.exists_labels.choose_spec hp).1
  comm x hx := by
    have h1 : τ.vx (τ.S.vt (τ.S.u (τ.S.r x))) ∉ range p₀ := by
      rintro ⟨k, hk⟩
      exact hx ((τ.exists_labels.choose_spec hp).2.2 x k hk.symm)
    have h2 := τ.count (τ.S.vt (τ.S.u (τ.S.r x)))
    rw [ordFun_unmarked h1, zero_add, Nat.card_eq_one_iff_unique] at h2
    obtain ⟨h2, -⟩ := h2
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨τ.S.u (τ.S.r x), rfl⟩ : {i // τ.S.vt i = τ.S.vt (τ.S.u (τ.S.r x))})
      ⟨τ.S.r (τ.S.u x), τ.S.comm x⟩)
  trans P hP h := by
    have key : ∀ f : Equiv.Perm τ.I, (∀ x ∈ P, f x ∈ P) → ∀ x, f x ∈ P ↔ x ∈ P := fun f hf x => by
      refine ⟨fun hx => ?_, hf x⟩
      have h1 : f '' P = P := eq_of_subset_of_ncard_le (image_subset_iff.2 hf)
        (ncard_image_of_injective P f.injective).ge
      obtain ⟨y, hy, hyx⟩ := h1.ge hx
      rwa [← f.injective hyx]
    obtain ⟨i, hi⟩ := hP
    exact eq_univ_of_forall fun j => τ.S.conn P (key _ fun x hx => (h x hx).1)
      (key _ fun x hx => (h x hx).2) i j hi

variable {τ τ'}

/-- **isomorphic combinatorial surfaces come from isomorphic structures** -/
theorem aff_of_iso (hp : Function.Injective p₀) (h𝓛 : IsNatural a 𝓛) (h𝓛' : IsNatural a' 𝓛')
    (h : Nonempty (Ori.Iso (τ.ori hp) (τ'.ori hp))) : ∃ f : S₀ ≃ₜ S₀, IsAffineHomeo a a' 1 f := by
  obtain ⟨φ⟩ := h
  let E : Eqv τ τ' := ⟨φ.g, φ.map_r, φ.map_u⟩
  refine E.aff h𝓛 h𝓛' fun k i hi => ?_
  let e : Σ k : Fin m, Fin (κ k + 1) := ⟨k, 0⟩
  have h1 := (τ.exists_labels.choose_spec hp).2.1 e
  have h2 := (τ'.exists_labels.choose_spec hp).2.1 e
  have h3 : τ.S.vt i = τ.S.vt (τ.S.u (τ.S.r (τ.exists_labels.choose e))) :=
    τ.vx_inj (hi.trans h1.symm)
  have h4 := E.vt h3
  rw [h4, E.u, E.r]
  have h5 : E.g (τ.exists_labels.choose e) = τ'.exists_labels.choose e := φ.map_c e
  rw [h5]
  exact h2

end Tile

end Sat20
end RationalBilliards
