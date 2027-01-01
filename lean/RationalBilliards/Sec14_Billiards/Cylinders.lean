/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec14_Billiards.CylinderMeasureMean
import RationalBilliards.Strata.SystoleDistortion
import RationalBilliards.Strata.FlatDistance

/-!
# The cylinders of a marked translation surface

"A *cylinder* of `X` is a maximal open band of parallel closed geodesics that avoid `Σ` … Each
cylinder is counted once, without orientation and whatever its width, and distinct cylinders in the
same direction are counted separately."

For a translation structure `α` with marked points `p₀` (zeros or regular points, tex 258–262):
* `IsClosedGeo α γ v`: `γ` is a closed regular geodesic that avoids the marked points, run once
  with the period vector `v ≠ 0`;
* `core α v`: the union of these geodesics; `core α (-v) = core α v`;
* `Cylinder α`: the pairs of a vector `v`, normalized up to sign, and a connected component of
  `core α v`: the maximal open bands.  `Cylinder.vec` is "either primitive core vector" (tex 5289);
* `cylCount α L`: the number `N_X(L)` of cylinders of circumference at most `L`.

`Cylinder.exists_equiv`: an affine homeomorphism with linear part `g` in `SL(2, ℝ)` carries
cylinders to cylinders and core vectors `v` to `± g v`; so `N` is a function on the stratum and
`ξ_{gY} = g_* ξ_Y` (tex 5433).
-/

open Set Filter Topology Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

section Surface

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) a regular geodesic with velocity `v`, avoiding the marked points -/
structure IsGeo (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) (v : ℂ) : Prop where
  cont : Continuous γ
  notMem : ∀ t, γ t ∉ range p₀
  mdiff : ∀ t, MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t
  vel : ∀ t, pathVelocity α γ t = v

/-- (D) a closed regular geodesic avoiding the marked points, run once in time one -/
structure IsClosedGeo (α : TranslationStructure S₀ p₀ κ) (γ : ℝ → S₀) (v : ℂ) : Prop
    extends IsGeo α γ v where
  ne_zero : v ≠ 0
  periodic : Function.Periodic γ 1
  primitive : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ γ 0

/-- (D) the union of the closed geodesics with period vector `v` -/
def core (α : TranslationStructure S₀ p₀ κ) (v : ℂ) : Set S₀ :=
  {x | ∃ γ, IsClosedGeo α γ v ∧ γ 0 = x}

/-- reparametrization at one time -/
lemma velocity_comp (α : TranslationStructure S₀ p₀ κ) {γ : ℝ → S₀} {σ : ℝ → ℝ} {t s' : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) γ (σ t)) (hσ : HasDerivAt σ s' t) :
    pathVelocity α (γ ∘ σ) t = s' • pathVelocity α γ (σ t) := by
  obtain ⟨f, hf⟩ := Sat10Top.exists_local_prim α (γ (σ t))
  have h2 := (Sat12Com.hasDerivAt_prim (t := σ t) hf.self_of_nhds hγ).scomp t hσ
  exact (Sat12Com.hasDerivAt_prim (γ := γ ∘ σ) hf.self_of_nhds
    (hγ.comp t hσ.differentiableAt.mdifferentiableAt)).unique h2

lemma IsGeo.neg {α : TranslationStructure S₀ p₀ κ} {γ : ℝ → S₀} {v : ℂ} (h : IsGeo α γ v) :
    IsGeo α (fun t => γ (-t)) (-v) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => -t) (-1) t := fun t => (hasDerivAt_id t).neg
  refine ⟨h.cont.comp continuous_neg, fun t => h.notMem _, fun t => ?_, fun t => ?_⟩
  · exact (h.mdiff (-t)).comp t (hd t).differentiableAt.mdifferentiableAt
  · show pathVelocity α (γ ∘ fun t => -t) t = -v
    rw [velocity_comp α (h.mdiff (-t)) (hd t), h.vel]
    simp

lemma IsClosedGeo.neg {α : TranslationStructure S₀ p₀ κ} {γ : ℝ → S₀} {v : ℂ}
    (h : IsClosedGeo α γ v) : IsClosedGeo α (fun t => γ (-t)) (-v) where
  toIsGeo := h.toIsGeo.neg
  ne_zero := neg_ne_zero.2 h.ne_zero
  periodic := fun t => by
    show γ (-(t + 1)) = γ (-t)
    rw [neg_add, ← sub_eq_add_neg]
    exact h.periodic.sub_eq _
  primitive := fun t ht => by
    show γ (-t) ≠ γ (-0)
    rw [neg_zero, ← h.periodic (-t)]
    exact h.primitive _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

lemma core_neg (α : TranslationStructure S₀ p₀ κ) (v : ℂ) : core α (-v) = core α v := by
  have key : ∀ v, core α v ⊆ core α (-v) := by
    rintro v x ⟨γ, hγ, rfl⟩
    exact ⟨_, hγ.neg, by simp⟩
  refine Subset.antisymm ?_ (key v)
  have := key (-v)
  rwa [neg_neg] at this

/-- **affine homeomorphisms carry geodesics to geodesics** -/
lemma IsGeo.affine {α β : TranslationStructure S₀ p₀ κ} {g : SL(2, ℝ)} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo α β g.val f) {γ : ℝ → S₀} {v : ℂ} (hγ : IsGeo α γ v) :
    IsGeo β (f ∘ γ) (matAct g v) := by
  refine ⟨f.continuous.comp hγ.cont, fun t => h.notMem (hγ.notMem t),
    fun t => (h.mdifferentiableAt (hγ.notMem t)).comp t (hγ.mdiff t), fun t => ?_⟩
  have h1 := h.form (γ t) (hγ.notMem t)
    (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))
  have e0 := congrFun h1 0
  have e1 := congrFun h1 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at e0 e1
  have hβ : pathVelocity β (f ∘ γ) t = β.complexCovector (f (γ t))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (γ t)
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℂ) γ t ((NormedSpace.fromTangentSpace t).symm 1))) := by
    simp only [pathVelocity]
    rw [mfderiv_comp t (h.mdifferentiableAt (hγ.notMem t)) (hγ.mdiff t)]
    rfl
  rw [← hγ.vel t, hβ]
  exact Complex.ext e0 e1

lemma matAct_ne_zero (g : SL(2, ℝ)) {v : ℂ} (hv : v ≠ 0) : matAct g v ≠ 0 := by
  intro h
  refine hv ?_
  rw [← matAct_one v, ← inv_mul_cancel g, matAct_mul, h]
  apply Complex.ext <;> simp [matAct]

lemma IsClosedGeo.affine {α β : TranslationStructure S₀ p₀ κ} {g : SL(2, ℝ)} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo α β g.val f) {γ : ℝ → S₀} {v : ℂ} (hγ : IsClosedGeo α γ v) :
    IsClosedGeo β (f ∘ γ) (matAct g v) where
  toIsGeo := hγ.toIsGeo.affine h
  ne_zero := matAct_ne_zero g hγ.ne_zero
  periodic := fun t => congrArg f (hγ.periodic t)
  primitive := fun t ht e => hγ.primitive t ht (f.injective e)

lemma isUnit_det (g : SL(2, ℝ)) : IsUnit g.val.det := by rw [g.2]; exact isUnit_one

lemma affine_symm {α β : TranslationStructure S₀ p₀ κ} {g : SL(2, ℝ)} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo α β g.val f) : IsAffineHomeo β α (g⁻¹).val f.symm := by
  have h1 := h.symm (isUnit_det g)
  have h2 : g.val⁻¹ = (g⁻¹).val := by
    rw [Matrix.inv_def, g.2, Ring.inverse_one, one_smul]
    exact (Matrix.SpecialLinearGroup.coe_inv g).symm
  rwa [h2] at h1

lemma core_affine {α β : TranslationStructure S₀ p₀ κ} {g : SL(2, ℝ)} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo α β g.val f) (v : ℂ) : f '' core α v = core β (matAct g v) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨_, hγ.affine h, rfl⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    have h1 := hγ.affine (affine_symm h)
    rw [← matAct_mul, inv_mul_cancel, matAct_one] at h1
    exact ⟨_, ⟨_, h1, rfl⟩, f.apply_symm_apply _⟩

/-! ### Cylinders -/

/-- (D) one of the two vectors `± v` -/
def Pos (v : ℂ) : Prop := 0 < v.im ∨ v.im = 0 ∧ 0 < v.re

lemma pos_or {v : ℂ} (hv : v ≠ 0) : Pos v ∨ Pos (-v) := by
  simp only [Pos, Complex.neg_im, Complex.neg_re, Left.neg_pos_iff, neg_eq_zero]
  rcases lt_trichotomy v.im 0 with h | h | h
  · exact Or.inr (Or.inl h)
  · rcases lt_trichotomy v.re 0 with h' | h' | h'
    · exact Or.inr (Or.inr ⟨h, h'⟩)
    · exact absurd (Complex.ext h' h) hv
    · exact Or.inl (Or.inr ⟨h, h'⟩)
  · exact Or.inl (Or.inl h)

lemma not_pos_neg {v : ℂ} (h : Pos v) : ¬ Pos (-v) := by
  simp only [Pos, Complex.neg_im, Complex.neg_re, Left.neg_pos_iff, neg_eq_zero] at h ⊢
  rintro (h' | ⟨h', h''⟩) <;> rcases h with h | ⟨h1, h2⟩ <;> linarith

lemma Pos.ne_zero {v : ℂ} (h : Pos v) : v ≠ 0 := by
  rintro rfl
  simp [Pos] at h

/-- **(D) the cylinders** (tex 262–267): a core vector up to sign and a connected component of the
union of the closed geodesics with that period -/
def Cylinder (α : TranslationStructure S₀ p₀ κ) : Type :=
  {c : ℂ × Set S₀ // Pos c.1 ∧ ∃ x ∈ core α c.1, c.2 = connectedComponentIn (core α c.1) x}

/-- (D) a primitive core vector (tex 5289) -/
def Cylinder.vec {α : TranslationStructure S₀ p₀ κ} (c : Cylinder α) : ℂ := c.1.1

/-- (D) the band as a subset of the surface -/
def Cylinder.band {α : TranslationStructure S₀ p₀ κ} (c : Cylinder α) : Set S₀ := c.1.2

/-- (D) **`N_X(L)`**, the number of cylinders of circumference at most `L` (tex 263–265) -/
noncomputable def cylCount (α : TranslationStructure S₀ p₀ κ) (L : ℝ) : ℕ∞ :=
  {c : Cylinder α | ‖c.vec‖ ≤ L}.encard

lemma Cylinder.pos {α : TranslationStructure S₀ p₀ κ} (c : Cylinder α) : Pos c.vec := c.2.1

lemma Cylinder.vec_ne {α : TranslationStructure S₀ p₀ κ} (c : Cylinder α) : c.vec ≠ 0 :=
  c.pos.ne_zero

lemma Cylinder.ext {α : TranslationStructure S₀ p₀ κ} {c c' : Cylinder α} (h : c.vec = c'.vec)
    (h' : c.band = c'.band) : c = c' := Subtype.ext (Prod.ext h h')

/-- the band is the component of each of its points -/
lemma Cylinder.band_eq {α : TranslationStructure S₀ p₀ κ} (c : Cylinder α) {x : S₀}
    (hx : x ∈ c.band) : x ∈ core α c.vec ∧ c.band = connectedComponentIn (core α c.vec) x := by
  obtain ⟨y, hy, h⟩ := c.2.2
  have h1 : c.band = connectedComponentIn (core α c.vec) y := h
  rw [h1] at hx
  exact ⟨connectedComponentIn_subset _ _ hx, h1.trans (connectedComponentIn_eq hx)⟩

lemma Cylinder.nonempty {α : TranslationStructure S₀ p₀ κ} (c : Cylinder α) : c.band.Nonempty := by
  obtain ⟨y, hy, h⟩ := c.2.2
  exact ⟨y, by rw [show c.band = _ from h]; exact mem_connectedComponentIn hy⟩

/-- the cylinder through a point of a closed geodesic -/
noncomputable def mkCyl {α : TranslationStructure S₀ p₀ κ} {v : ℂ} (hv : v ≠ 0) {x : S₀}
    (hx : x ∈ core α v) : Cylinder α := by
  classical
  exact if h : Pos v then ⟨(v, connectedComponentIn (core α v) x), h, x, hx, rfl⟩
    else ⟨(-v, connectedComponentIn (core α (-v)) x), (pos_or hv).resolve_left h, x,
      by rw [core_neg]; exact hx, rfl⟩

lemma mkCyl_vec {α : TranslationStructure S₀ p₀ κ} {v : ℂ} (hv : v ≠ 0) {x : S₀}
    (hx : x ∈ core α v) : (mkCyl hv hx).vec = v ∨ (mkCyl hv hx).vec = -v := by
  unfold mkCyl
  by_cases h : Pos v
  · simp only [h, ↓reduceDIte]; exact Or.inl rfl
  · simp only [h, ↓reduceDIte]; exact Or.inr rfl

lemma mkCyl_band {α : TranslationStructure S₀ p₀ κ} {v : ℂ} (hv : v ≠ 0) {x : S₀}
    (hx : x ∈ core α v) : (mkCyl hv hx).band = connectedComponentIn (core α v) x := by
  unfold mkCyl
  by_cases h : Pos v
  · simp only [h, ↓reduceDIte]; rfl
  · simp only [h, ↓reduceDIte]
    show connectedComponentIn (core α (-v)) x = _
    rw [core_neg]

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
/-- a homeomorphism carries components to components -/
lemma image_component (f : S₀ ≃ₜ S₀) {F : Set S₀} {x : S₀} (hx : x ∈ F) :
    f '' connectedComponentIn F x = connectedComponentIn (f '' F) (f x) := by
  have key : ∀ (f : S₀ ≃ₜ S₀) (F : Set S₀) (x : S₀), x ∈ F →
      f '' connectedComponentIn F x ⊆ connectedComponentIn (f '' F) (f x) := fun f F x hx =>
    (isPreconnected_connectedComponentIn.image f f.continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hx))
        (image_mono (connectedComponentIn_subset _ _))
  refine Subset.antisymm (key f F x hx) fun y hy => ?_
  have h1 := key f.symm (f '' F) (f x) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rw [f.symm_apply_apply, ← image_comp] at h1
  simp only [Homeomorph.symm_comp_self, image_id] at h1
  exact ⟨_, h1, f.apply_symm_apply y⟩

/-- **the cylinders of `gX` are the images of those of `X`, with core vectors `± g v`** -/
theorem Cylinder.exists_equiv {α β : TranslationStructure S₀ p₀ κ} {g : SL(2, ℝ)} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo α β g.val f) :
    ∃ e : Cylinder β ≃ Cylinder α, ∀ c, c.band = f '' (e c).band ∧
      (c.vec = matAct g (e c).vec ∨ c.vec = -matAct g (e c).vec) := by
  classical
  -- one direction, for every affine homeomorphism
  have key : ∀ (α β : TranslationStructure S₀ p₀ κ) (g : SL(2, ℝ)) (f : S₀ ≃ₜ S₀),
      IsAffineHomeo α β g.val f → ∀ c : Cylinder α, ∃ c' : Cylinder β, c'.band = f '' c.band ∧
        (c'.vec = matAct g c.vec ∨ c'.vec = -matAct g c.vec) := by
    intro α β g f h c
    obtain ⟨x, hx1⟩ := c.nonempty
    obtain ⟨hx, hc⟩ := c.band_eq hx1
    have hx' : f x ∈ core β (matAct g c.vec) := by
      rw [← core_affine h]; exact mem_image_of_mem _ hx
    refine ⟨mkCyl (matAct_ne_zero g c.vec_ne) hx', ?_, mkCyl_vec _ _⟩
    rw [mkCyl_band, ← core_affine h, ← image_component f hx, ← hc]
  choose F hF1 hF2 using key α β g f h
  choose G hG1 hG2 using key β α g⁻¹ f.symm (affine_symm h)
  have sgn : ∀ {u w : ℂ}, Pos u → Pos w → (u = w ∨ u = -w) → u = w := by
    rintro u w hu hw (h | h)
    · exact h
    · rw [h] at hu; exact absurd hu (not_pos_neg hw)
  have inv1 : ∀ (g : SL(2, ℝ)) u, matAct g⁻¹ (matAct g u) = u := fun g u => by
    rw [← matAct_mul, inv_mul_cancel, matAct_one]
  have inv2 : ∀ (g : SL(2, ℝ)) u, matAct g (matAct g⁻¹ u) = u := fun g u => by
    rw [← matAct_mul, mul_inv_cancel, matAct_one]
  refine ⟨⟨G, F, fun c => Cylinder.ext (sgn (F (G c)).pos c.pos ?_) ?_,
    fun c => Cylinder.ext (sgn (G (F c)).pos c.pos ?_) ?_⟩, fun c => ⟨?_, ?_⟩⟩
  · rcases hF2 (G c) with h1 | h1 <;> rcases hG2 c with h2 | h2 <;> rw [h1, h2] <;>
      simp [matAct_neg, inv2]
  · rw [hF1, hG1, ← image_comp]; simp
  · rcases hG2 (F c) with h1 | h1 <;> rcases hF2 c with h2 | h2 <;> rw [h1, h2] <;>
      simp [matAct_neg, inv1]
  · rw [hG1, hF1, ← image_comp]; simp
  · show c.band = f '' (G c).band
    rw [hG1, ← image_comp]; simp
  · show c.vec = matAct g (G c).vec ∨ c.vec = -matAct g (G c).vec
    rcases hG2 c with h2 | h2 <;> rw [h2] <;> simp [matAct_neg, inv2]

/-- the count depends only on the marked translation surface -/
theorem cylCount_congr {α β : TranslationStructure S₀ p₀ κ} (h : α.IsMarkedDiffeoEquiv β) (L : ℝ) :
    cylCount α L = cylCount β L := by
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo h
  obtain ⟨e, he⟩ := Cylinder.exists_equiv (g := 1) (f := f) (by simpa using hf)
  have : e '' {c : Cylinder β | ‖c.vec‖ ≤ L} = {c : Cylinder α | ‖c.vec‖ ≤ L} := by
    have hn : ∀ c, ‖(e c).vec‖ = ‖c.vec‖ := fun c => by
      rcases (he c).2 with h | h <;> rw [h, matAct_one]
      rw [norm_neg]
    ext c
    constructor
    · rintro ⟨c, hc, rfl⟩
      exact (hn c).trans_le hc
    · intro hc
      refine ⟨e.symm c, ?_, e.apply_symm_apply c⟩
      show ‖(e.symm c).vec‖ ≤ L
      rw [← hn, e.apply_symm_apply]; exact hc
  rw [cylCount, cylCount, ← this, e.injective.encard_image]

end Surface

end Sat18Cnt
end RationalBilliards
