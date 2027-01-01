/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Homomorphisms from the fundamental group to `ℤ/p`, and covers

* `Hm x₀ p`: (D) the homomorphisms `π₁(X, x₀) → ℤ/p`, the group `H¹(X; 𝔽_p)` of tex 6117;
* `mon hf x₀`: (D) the homomorphism of a cover with the deck group `ℤ/p`: a lift of the loop `γ`
  moves its end by `mon hf x₀ [γ]` (`mon_spec`);
* `val χ a`: (D) the value of `χ` on the class `a` of a path between any two points, with a chosen
  path from `x₀` to every point; it is additive (`val_trans`) and equal to `χ` on loops at `x₀`;
* `exists_simple_nhds`: every point of a surface has a neighbourhood in which paths with the same
  ends are homotopic;
* `patch g`: (D) the class of the image of a path in a convex set.

No `sorry`, no axiom.
-/

open Set Filter Topology Function unitInterval

namespace RationalBilliards
namespace Sat22

section General

variable {X : Type*} [TopologicalSpace X] (x₀ : X) (p : ℕ)

/-- (D) **the homomorphisms `π₁(X, x₀) → ℤ/p`** -/
abbrev Hm : Type _ := FundamentalGroup X x₀ →* Multiplicative (ZMod p)

variable {x₀ p} {E : Type*} [TopologicalSpace E] {f : E → X} [AddAction (ZMod p) E]

/-- (D) **the homomorphism of a cover with the deck group `ℤ/p`** -/
noncomputable def mon (hf : IsAddQuotientCoveringMap f (ZMod p)) (x₀ : X) : Hm x₀ p :=
  (MulOpposite.opMulEquiv (M := Multiplicative (ZMod p))).symm.toMonoidHom.comp
    (hf.fundamentalGroupToMulOpposite ⟨(hf.surjective x₀).choose, (hf.surjective x₀).choose_spec⟩)

/-- **a lift of a loop moves its end by the value of the homomorphism** -/
theorem mon_spec (hf : IsAddQuotientCoveringMap f (ZMod p)) (γ : Path x₀ x₀) (Γ : C(I, E))
    (h : f ∘ Γ = γ) : Γ 1 = (mon hf x₀ (.of (.mk γ))).toAdd +ᵥ Γ 0 := by
  have h0 : f (Γ 0) = x₀ := (congrFun h 0).trans γ.source
  have h1 : f (Γ 1) = x₀ := (congrFun h 1).trans γ.target
  obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.1 (h1.trans h0.symm)
  have hg : g +ᵥ Γ 0 = Γ 1 := hg
  have h2 := hf.fundamentalGroupToMulOpposite_apply_mk_eq (e := ⟨Γ 0, h0⟩)
    (g := Multiplicative.ofAdd g) h rfl hg.symm
  have h3 : mon hf x₀ (.of (.mk γ)) = Multiplicative.ofAdd g := by
    rw [hf.fundamentalGroupToMulOpposite_eq _
      ⟨(hf.surjective x₀).choose, (hf.surjective x₀).choose_spec⟩] at h2
    exact congrArg (MulOpposite.opMulEquiv (M := Multiplicative (ZMod p))).symm h2
  rw [h3]; exact hg.symm

/-- the homomorphism is determined by the lifts -/
theorem mon_eq_of (hf : IsAddQuotientCoveringMap f (ZMod p)) {χ : Hm x₀ p}
    (h : ∀ (γ : Path x₀ x₀) (Γ : C(I, E)), f ∘ Γ = γ → Γ 1 = (χ (.of (.mk γ))).toAdd +ᵥ Γ 0) :
    mon hf x₀ = χ := by
  refine MonoidHom.ext fun g => ?_
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  have hg : g = .of (.mk γ) := by rw [hγ]
  obtain ⟨e, he⟩ := hf.surjective x₀
  obtain ⟨Γ, h1, h2⟩ := hf.isCoveringMap.exists_path_lifts γ.toContinuousMap e
    (γ.source.trans he.symm)
  have h3 := (mon_spec hf γ Γ h1).symm.trans (h γ Γ h1)
  rw [hg]
  exact Multiplicative.toAdd.injective (hf.isCancelVAdd.right_cancel _ _ _ h3)

/-! ### Values on paths -/

variable [PathConnectedSpace X]

variable (x₀) in
/-- (D) a chosen class of paths to every point -/
noncomputable def pth (y : X) : Path.Homotopic.Quotient x₀ y :=
  .mk (PathConnectedSpace.somePath x₀ y)

/-- (D) **the value of `χ` on a class of paths** -/
noncomputable def val (χ : Hm x₀ p) {y z : X} (a : Path.Homotopic.Quotient y z) : ZMod p :=
  (χ (.of ((pth x₀ y).trans (a.trans (pth x₀ z).symm)))).toAdd

omit [PathConnectedSpace X] in
lemma hom_trans (χ : Hm x₀ p) (a b : Path.Homotopic.Quotient x₀ x₀) :
    (χ (.of (a.trans b))).toAdd = (χ (.of a)).toAdd + (χ (.of b)).toAdd := by
  have h : FundamentalGroup.fromPath (a.trans b) =
      FundamentalGroup.fromPath b * FundamentalGroup.fromPath a := rfl
  rw [← toAdd_mul, mul_comm, ← map_mul]
  exact congrArg (fun g => (χ g).toAdd) h

lemma val_trans (χ : Hm x₀ p) {y z w : X} (a : Path.Homotopic.Quotient y z)
    (b : Path.Homotopic.Quotient z w) : val χ (a.trans b) = val χ a + val χ b := by
  unfold val
  rw [← hom_trans]
  refine congrArg (fun q => (χ (.of q)).toAdd) ?_
  have h : (pth x₀ z).symm.trans ((pth x₀ z).trans (b.trans (pth x₀ w).symm)) =
      b.trans (pth x₀ w).symm := by
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc, h]

lemma val_refl (χ : Hm x₀ p) (y : X) : val χ (.refl y) = 0 := by
  have h := val_trans χ (.refl y) (.refl y)
  rw [Path.Homotopic.Quotient.refl_trans] at h
  exact left_eq_add.1 h

lemma val_symm (χ : Hm x₀ p) {y z : X} (a : Path.Homotopic.Quotient y z) :
    val χ a.symm = -val χ a := by
  have h := val_trans χ a a.symm
  rw [Path.Homotopic.Quotient.trans_symm, val_refl] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

lemma val_loop (χ : Hm x₀ p) (a : Path.Homotopic.Quotient x₀ x₀) :
    val χ a = (χ (.of a)).toAdd := by
  have h1 := hom_trans χ (pth x₀ x₀) (pth x₀ x₀).symm
  rw [Path.Homotopic.Quotient.trans_symm] at h1
  have h2 : (χ (.of (Path.Homotopic.Quotient.refl x₀))).toAdd = 0 := by
    have : χ (.of (Path.Homotopic.Quotient.refl x₀)) = 1 := map_one χ
    rw [this]; rfl
  rw [h2] at h1
  unfold val
  rw [hom_trans, hom_trans]
  linear_combination -h1

lemma val_cast (χ : Hm x₀ p) {y z y' z' : X} (a : Path.Homotopic.Quotient y z) (hy : y' = y)
    (hz : z' = z) : val χ (a.cast hy hz) = val χ a := by
  subst hy hz; rw [Path.Homotopic.Quotient.cast_rfl_rfl]

lemma val_mul (χ χ' : Hm x₀ p) {y z : X} (a : Path.Homotopic.Quotient y z) :
    val (χ * χ') a = val χ a + val χ' a := by
  unfold val; rw [MonoidHom.mul_apply, toAdd_mul]

lemma val_inv (χ : Hm x₀ p) {y z : X} (a : Path.Homotopic.Quotient y z) :
    val χ⁻¹ a = -val χ a := by
  unfold val; rw [MonoidHom.inv_apply, toAdd_inv]

lemma val_mk_congr (χ : Hm x₀ p) {y z y' z' : X} (γ : Path y z) (γ' : Path y' z')
    (h : ∀ t, γ t = γ' t) : val χ (.mk γ) = val χ (.mk γ') := by
  have h0 : y = y' := by have := h 0; rwa [γ.source, γ'.source] at this
  have h1 : z = z' := by have := h 1; rwa [γ.target, γ'.target] at this
  subst h0 h1
  rw [show γ = γ' from Path.ext (funext h)]

/-- **lifts of paths**: with a chosen point over every point, the end of a lift of a path is moved
by the value of the homomorphism of the cover on the path -/
theorem exists_transport (hf : IsAddQuotientCoveringMap f (ZMod p)) (x₀ : X) :
    ∃ T : X → E, (∀ y, f (T y) = y) ∧ ∀ {y z : X} (γ : Path y z) (Γ : C(I, E)), f ∘ Γ = γ →
      ∀ k : ZMod p, Γ 0 = k +ᵥ T y → Γ 1 = (val (mon hf x₀) (.mk γ) + k) +ᵥ T z := by
  obtain ⟨e₀, he₀⟩ := hf.surjective x₀
  have h1 : ∀ y, ∃ δ : C(I, E), f ∘ δ = PathConnectedSpace.somePath x₀ y ∧ δ 0 = e₀ := fun y =>
    hf.isCoveringMap.exists_path_lifts (PathConnectedSpace.somePath x₀ y).toContinuousMap e₀
      ((Path.source _).trans he₀.symm)
  choose δ hδ hδ0 using h1
  have hT : ∀ y, f (δ y 1) = y := fun y => (congrFun (hδ y) 1).trans (Path.target _)
  have hfv : ∀ (k : ZMod p) e, f (k +ᵥ e) = f e := fun k e =>
    hf.apply_eq_iff_mem_orbit.2 ⟨k, rfl⟩
  have := hf.toContinuousConstVAdd
  refine ⟨fun y => δ y 1, hT, fun {y z} γ Γ hΓ k hk => ?_⟩
  -- the end of the lift
  have h2 : f (Γ 1) = f (δ z 1) := (congrFun hΓ 1).trans (γ.target.trans (hT z).symm)
  obtain ⟨m, hm⟩ := hf.apply_eq_iff_mem_orbit.1 h2
  have hm : m +ᵥ δ z 1 = Γ 1 := hm
  -- the three lifts, one after the other
  let a : Path (k +ᵥ e₀) (Γ 0) := ⟨⟨fun t => k +ᵥ δ y t, by fun_prop⟩, by simp [hδ0], hk.symm⟩
  let b : Path (Γ 0) (Γ 1) := ⟨Γ, rfl, rfl⟩
  let c : Path (m +ᵥ e₀) (Γ 1) := ⟨⟨fun t => m +ᵥ δ z t, by fun_prop⟩, by simp [hδ0], hm⟩
  let L : Path (k +ᵥ e₀) (m +ᵥ e₀) := a.trans (b.trans c.symm)
  let M : Path x₀ x₀ := (PathConnectedSpace.somePath x₀ y).trans
    (γ.trans (PathConnectedSpace.somePath x₀ z).symm)
  have hLM : f ∘ L = M := by
    funext t
    have ha : ∀ s, f (a s) = PathConnectedSpace.somePath x₀ y s := fun s =>
      (hfv _ _).trans (congrFun (hδ y) s)
    have hb : ∀ s, f (b s) = γ s := fun s => congrFun hΓ s
    have hc : ∀ s, f (c.symm s) = (PathConnectedSpace.somePath x₀ z).symm s := fun s =>
      (hfv _ _).trans (congrFun (hδ z) _)
    simp only [L, M, Function.comp_apply, Path.trans_apply]
    split_ifs
    · exact ha _
    · exact hb _
    · exact hc _
  have h3 := mon_spec hf M L.toContinuousMap hLM
  have h4 : L.toContinuousMap 1 = m +ᵥ e₀ := L.target
  have h5 : L.toContinuousMap 0 = k +ᵥ e₀ := L.source
  rw [h4, h5, vadd_vadd] at h3
  have h6 : m = (mon hf x₀ (.of (.mk M))).toAdd + k := hf.isCancelVAdd.right_cancel _ _ _ h3
  rw [← hm, h6]
  rfl

/-! ### Small neighbourhoods and convex sets -/

omit [PathConnectedSpace X] in
/-- **small neighbourhoods**: paths in them with the same ends are homotopic -/
theorem exists_simple_nhds [ChartedSpace ℂ X] (y : X) {W : Set X} (hW : W ∈ 𝓝 y) :
    ∃ U ∈ 𝓝 y, U ⊆ W ∧ ∀ (a b : X) (γ γ' : Path a b), (∀ t, γ t ∈ U) → (∀ t, γ' t ∈ U) →
      γ.Homotopic γ' := by
  set c := chartAt ℂ y
  have hy : y ∈ c.source := mem_chart_source ℂ y
  have h1 : c.target ∩ c.symm ⁻¹' W ∈ 𝓝 (c y) := by
    refine inter_mem (c.open_target.mem_nhds (c.map_source hy)) ?_
    refine (c.continuousAt_symm (c.map_source hy)).preimage_mem_nhds ?_
    rwa [c.left_inv hy]
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1 h1
  let B := Metric.ball (c y) r
  have hBc : Convex ℝ B := convex_ball _ _
  have hne : B.Nonempty := ⟨c y, Metric.mem_ball_self hr⟩
  have : ContractibleSpace B := hBc.contractibleSpace hne
  let g : C(B, X) := ⟨fun z => c.symm z,
    (c.continuousOn_symm.mono fun z hz => (hb hz).1).comp_continuous continuous_subtypeVal
      fun z => z.2⟩
  refine ⟨c.source ∩ c ⁻¹' B, (c.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
    ⟨hy, show c y ∈ B from Metric.mem_ball_self hr⟩, fun z hz => ?_, fun a b γ γ' h h' => ?_⟩
  · have := (hb hz.2).2
    rwa [mem_preimage, c.left_inv hz.1] at this
  · have key : ∀ γ : Path a b, (∀ t, γ t ∈ c.source ∩ c ⁻¹' B) → ∃ (ha : c a ∈ B) (hb : c b ∈ B)
        (δ : Path (⟨c a, ha⟩ : B) ⟨c b, hb⟩), ∀ t, g (δ t) = γ t := fun γ h => by
      have ha : c a ∈ B := by have := (h 0).2; rwa [mem_preimage, γ.source] at this
      have hb' : c b ∈ B := by have := (h 1).2; rwa [mem_preimage, γ.target] at this
      refine ⟨ha, hb', ⟨⟨fun t => ⟨c (γ t), (h t).2⟩, ?_⟩, ?_, ?_⟩, fun t => c.left_inv (h t).1⟩
      · refine Continuous.subtype_mk ?_ _
        exact c.continuousOn.comp_continuous γ.continuous fun t => (h t).1
      · exact Subtype.ext (by simp)
      · exact Subtype.ext (by simp)
    obtain ⟨ha, hb', δ, hδ⟩ := key γ h
    obtain ⟨ha', hb'', δ', hδ'⟩ := key γ' h'
    have h2 := (SimplyConnectedSpace.paths_homotopic δ δ').map g
    have e1 : a = g ⟨c a, ha⟩ := by have := hδ 0; rw [δ.source, γ.source] at this; exact this.symm
    have e2 : b = g ⟨c b, hb'⟩ := by
      have := hδ 1; rw [δ.target, γ.target] at this; exact this.symm
    have e3 : γ = (δ.map g.continuous).cast e1 e2 := Path.ext (funext fun t => (hδ t).symm)
    have e4 : γ' = (δ'.map g.continuous).cast e1 e2 := Path.ext (funext fun t => (hδ' t).symm)
    rw [e3, e4]; exact h2

section Patch

variable {C : Type*} [TopologicalSpace C] [ContractibleSpace C] (g : C(C, X))

omit [PathConnectedSpace X] in
/-- (D) the class of the image of a path in a contractible space, such as a convex set -/
noncomputable def patch (z w : C) : Path.Homotopic.Quotient (g z) (g w) :=
  .mk ((PathConnectedSpace.somePath z w).map g.continuous)

omit [PathConnectedSpace X] in
lemma patch_eq {z w : C} (γ : Path z w) : patch g z w = .mk (γ.map g.continuous) :=
  Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic _ γ).map g)

omit [PathConnectedSpace X] in
lemma patch_trans (z w u : C) : (patch g z w).trans (patch g w u) = patch g z u := by
  rw [patch_eq g ((PathConnectedSpace.somePath z w).trans (PathConnectedSpace.somePath w u)),
    Path.map_trans]
  rfl

lemma val_patch_add (χ : Hm x₀ p) (z w u : C) :
    val χ (patch g z w) + val χ (patch g w u) = val χ (patch g z u) := by
  rw [← patch_trans g z w u, val_trans]

end Patch

end General

end Sat22
end RationalBilliards
