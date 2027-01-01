/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Strata.FormNearPoint
import RationalBilliards.Strata.FlatArea
import TauCeti.Geometry.Manifold.Complex.Analytic
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# The class of strata, corrected

PaperLib's class `Dynamics.IsAbelianStratum g κ A` has no instance for `g ≥ 2` (proof in
`Strata/PaperLibClassEmpty.lean`): its clause on `SL(2, ℝ)` asks that the deformed translation
structure
live on the same smooth surface, `C¹` at the zeros too.  This file has

* `IsAffineHomeo α β B f`: `f` is a homeomorphism fixing the marked points, a `C¹` diffeomorphism
  off them, with derivative `B` in the flat structures; closed under inverses and composition;
* `IsAffineHomeo.isMarkedDiffeoEquiv`: for `B = 1` it is a `C¹` marked diffeomorphism (off the zeros
  `f` is holomorphic, and the zeros are removable singularities);
* `RationalBilliards.IsAbelianStratum`: PaperLib's class with the clause on `SL(2, ℝ)` replaced, and
  with one more clause: `A` is the flat area (`Sat13.flatArea`, file `Strata/FlatArea.lean`).
  Inside
  the namespace `RationalBilliards` the name `IsAbelianStratum` means this class;
* `IsAbelianStratum.of_paperLib`: PaperLib's class implies it, given that `A` is the flat area.  For
  PaperLib's instance of the torus stratum (`Dynamics.isAbelianStratum_torusStratum`, genus one, one
  marked point) see `notes/TorusInstance.lean`, a file that is not in the build.

The clause on the area agrees with the clauses on the two actions (`Strata/FlatAreaAffine.lean`): an
affine homeomorphism with linear part `B` multiplies the area by `|det B|`.

The class has instances with `g ≥ 2`.  They are constructed in `Strata/*.lean`: a component of the
space of the translation structures on a
surface with marked points, with a level structure of level three.  For every L-shaped table the
component of its surface is an instance with `g = 2`, `κ = (2)`
(`PolySystem.Dims.isAbelianStratum`, `Strata/C35_Instances.lean`), and every compact connected
translation
surface of area one with a nonempty finite set of marked points, all zeros among them, is a point of
an instance (`Sat19.strataFacts`, `Sec01_Theorems/SurfacesInStrata.lean`).  These theorems have no
hypothesis and use
no axiom of the project.

No `sorry`, no axiom.
-/

open Set Filter Topology MeasureTheory Dynamics
open scoped Dynamics ENNReal Manifold MatrixGroups

namespace RationalBilliards

/-! ### Affine homeomorphisms -/

section Affine

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- **`f` is an affine homeomorphism from `(S₀, α)` to `(S₀, β)` with linear part `B`**: it fixes
every marked point, it is a `C¹` diffeomorphism off the marked points, and there it carries the
`ℝ²`-valued form of `β` to `B` times that of `α`.  Nothing is asked on the derivative at the marked
points: at a zero of order `k ≥ 1` the map `z ↦ (B z^{k+1})^{1/(k+1)}` is bi-Lipschitz and in
general not differentiable. -/
structure IsAffineHomeo (α β : TranslationStructure S₀ p₀ κ) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (f : S₀ ≃ₜ S₀) : Prop where
  map_marked : ∀ i, f (p₀ i) = p₀ i
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f (range p₀)ᶜ
  smooth_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f.symm (range p₀)ᶜ
  form : ∀ x, x ∉ range p₀ → ∀ v : TangentSpace 𝓘(ℝ, ℂ) x,
    β.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = B.mulVec (α.realCovector x v)

omit [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀] [ChartedSpace ℂ S₀]
  [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] in
lemma isOpen_unmarked [T1Space S₀] (p₀ : Fin m → S₀) : IsOpen (range p₀)ᶜ :=
  (finite_range p₀).isClosed.isOpen_compl

namespace IsAffineHomeo

variable {α β δ : TranslationStructure S₀ p₀ κ} {B C : Matrix (Fin 2) (Fin 2) ℝ} {f g : S₀ ≃ₜ S₀}

lemma symm_marked (h : IsAffineHomeo α β B f) (i : Fin m) : f.symm (p₀ i) = p₀ i := by
  rw [Homeomorph.symm_apply_eq, h.map_marked]

lemma notMem (h : IsAffineHomeo α β B f) {x : S₀} (hx : x ∉ range p₀) : f x ∉ range p₀ := by
  rintro ⟨i, hi⟩
  exact hx ⟨i, f.injective ((h.map_marked i).trans hi)⟩

lemma symm_notMem (h : IsAffineHomeo α β B f) {x : S₀} (hx : x ∉ range p₀) :
    f.symm x ∉ range p₀ := by
  rintro ⟨i, hi⟩
  exact hx ⟨i, f.symm.injective ((h.symm_marked i).trans hi)⟩

lemma contMDiffAt (h : IsAffineHomeo α β B f) {x : S₀} (hx : x ∉ range p₀) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x :=
  h.smooth.contMDiffAt ((isOpen_unmarked p₀).mem_nhds hx)

lemma mdifferentiableAt (h : IsAffineHomeo α β B f) {x : S₀} (hx : x ∉ range p₀) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x :=
  (h.contMDiffAt hx).mdifferentiableAt one_ne_zero

lemma symm_mdifferentiableAt (h : IsAffineHomeo α β B f) {x : S₀} (hx : x ∉ range p₀) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x :=
  (h.smooth_symm.contMDiffAt ((isOpen_unmarked p₀).mem_nhds hx)).mdifferentiableAt one_ne_zero

theorem refl (α : TranslationStructure S₀ p₀ κ) : IsAffineHomeo α α 1 (Homeomorph.refl S₀) where
  map_marked _ := rfl
  smooth := contMDiffOn_id
  smooth_symm := contMDiffOn_id
  form x _ v := by
    rw [Matrix.one_mulVec]
    have : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Homeomorph.refl S₀) x = ContinuousLinearMap.id ℝ _ :=
      mfderiv_id
    rw [this]; rfl

theorem trans (h : IsAffineHomeo α β B f) (h' : IsAffineHomeo β δ C g) :
    IsAffineHomeo α δ (C * B) (f.trans g) where
  map_marked i := by rw [Homeomorph.trans_apply, h.map_marked, h'.map_marked]
  smooth := h'.smooth.comp h.smooth fun _ hx => h.notMem hx
  smooth_symm := h.smooth_symm.comp h'.smooth_symm fun _ hx => h'.symm_notMem hx
  form x hx v := by
    have e : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (f.trans g) x =
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g (f x)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) :=
      mfderiv_comp x (h'.mdifferentiableAt (h.notMem hx)) (h.mdifferentiableAt hx)
    rw [e, ← Matrix.mulVec_mulVec, ← h.form x hx v]
    exact h'.form (f x) (h.notMem hx) _

theorem symm (h : IsAffineHomeo α β B f) (hB : IsUnit B.det) :
    IsAffineHomeo β α B⁻¹ f.symm where
  map_marked := h.symm_marked
  smooth := h.smooth_symm
  smooth_symm := h.smooth
  form x hx v := by
    have hy := h.symm_notMem hx
    have e : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm x)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : S₀ → S₀) x := by
      rw [← mfderiv_comp x (h.mdifferentiableAt hy) (h.symm_mdifferentiableAt hx)]
      congr 1
      exact funext f.apply_symm_apply
    have e1 := h.form _ hy (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x v)
    have e2 : ∀ y, y = x → ∀ w : ℂ, β.realCovector y w = β.realCovector x w := by
      rintro y rfl w; rfl
    have e3 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (f.symm x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x v) : ℂ) =
        v := by
      have := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) e
      rw [mfderiv_id] at this
      exact this
    have e4 : β.realCovector x v = B.mulVec (α.realCovector (f.symm x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f.symm x v)) := by
      rw [← e1]
      refine Eq.trans ?_ (e2 _ (f.apply_symm_apply x) _).symm
      exact congrArg (fun w : ℂ => β.realCovector x w) e3.symm
    rw [e4, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB, Matrix.one_mulVec]

/-- a marked diffeomorphism is an affine homeomorphism with linear part `1` -/
theorem of_markedDiffeo (h : α.IsMarkedDiffeoEquiv β) : ∃ f, IsAffineHomeo α β 1 f := by
  obtain ⟨f, hf, hfω⟩ := h
  exact ⟨f.toHomeomorph, hf, f.contMDiff.contMDiffOn, f.symm.contMDiff.contMDiffOn,
    fun x _ v => (hfω x v).trans (Matrix.one_mulVec _).symm⟩

/-- a linear deformation on the same smooth surface (PaperLib's relation) is an affine
homeomorphism, the identity -/
theorem of_isLinearlyDeformedBy (h : α.IsLinearlyDeformedBy B β) :
    IsAffineHomeo α β B (Homeomorph.refl S₀) where
  map_marked _ := rfl
  smooth := contMDiffOn_id
  smooth_symm := contMDiffOn_id
  form x _ v := by
    have : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Homeomorph.refl S₀) x = ContinuousLinearMap.id ℝ _ :=
      mfderiv_id
    rw [this]; exact h x v

end IsAffineHomeo

end Affine

/-! ### Uniqueness: linear part `1` -/

section Unique

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- the surface `S₀` with the complex atlas of `α` -/
def Cx (_α : TranslationStructure S₀ p₀ κ) : Type := S₀

namespace Cx

variable (α β : TranslationStructure S₀ p₀ κ)

instance : TopologicalSpace (Cx α) := inferInstanceAs (TopologicalSpace S₀)
instance : CompactSpace (Cx α) := inferInstanceAs (CompactSpace S₀)
instance : ChartedSpace ℂ (Cx α) := α.complexCharts
instance : IsManifold 𝓘(ℂ) 1 (Cx α) := α.isRiemannSurface
instance : IsManifold 𝓘(ℝ, ℂ) 1 (Cx α) :=
  IsManifold.restrictScalars_of_ne_zero 1 one_ne_zero inferInstance

/-- the identity from the base structure to the complex one -/
def toC : S₀ → Cx α := id
/-- the identity from the complex structure to the base one -/
def ofC : Cx α → S₀ := id

lemma contMDiff_toC : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (toC α) := α.contMDiff_id_toComplex
lemma contMDiff_ofC : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (ofC α) := α.contMDiff_id_fromComplex

/-- the form -/
noncomputable def om : TauCeti.RiemannSurface.OneForm (Cx α) := α.ω

lemma cov_def (x : S₀) (v : ℂ) : α.complexCovector x v =
    (show ℂ →L[ℂ] ℂ from om α (toC α x))
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC α) x) v) := rfl

/-- a complex coordinate as a function on the base surface -/
noncomputable def Z (z : OpenPartialHomeomorph (Cx α) ℂ) (y : S₀) : ℂ := z (toC α y)
/-- its inverse -/
noncomputable def Zs (z : OpenPartialHomeomorph (Cx α) ℂ) (u : ℂ) : S₀ := ofC α (z.symm u)

variable {α β}

lemma contMDiffAt_Z {z : OpenPartialHomeomorph (Cx α) ℂ} (hz : z ∈ atlas ℂ (Cx α)) {y : S₀}
    (hy : toC α y ∈ z.source) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Z α z) y :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := z) (f := toC α) y
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hz) hy) (contMDiff_toC α y)

lemma contMDiffAt_Zs {z : OpenPartialHomeomorph (Cx α) ℂ} (hz : z ∈ atlas ℂ (Cx α)) {u : ℂ}
    (hu : u ∈ z.target) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Zs α z) u :=
  ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := ofC α) (f := z.symm) u (contMDiff_ofC α _)
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hz) hu)

/-- the form in the coordinate `z`: `ω = c dz` -/
lemma cov_coeff {z : OpenPartialHomeomorph (Cx α) ℂ} (hz : z ∈ atlas ℂ (Cx α)) {y : S₀}
    (hy : toC α y ∈ z.source) (v : ℂ) : α.complexCovector y v = (om α).coeff z (Z α z y) *
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z α z) y) v := by
  obtain ⟨L, hL, hLv⟩ := Sat10Top.hasMFDerivAt_real (S := Cx α)
    (mdifferentiableAt_atlas (I := 𝓘(ℂ)) hz hy)
  have h1 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC α) y :=
    (contMDiff_toC α y).mdifferentiableAt one_ne_zero
  have h2 := (HasMFDerivAt.comp y hL h1.hasMFDerivAt).mfderiv
  have h3 := ((om α).coeff_eq_iff (IsManifold.subset_maximalAtlas hz) hy).1 rfl
  rw [cov_def, ← h3]
  have h4 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z α z) y) v =
      (show ℂ →L[ℝ] ℂ from L) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (toC α) y) v) :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h2
  rw [h4]
  exact congrArg (fun t : ℂ => (om α).coeff z (Z α z y) * t) (hLv _).symm

lemma Z_Zs {z : OpenPartialHomeomorph (Cx α) ℂ} {u : ℂ} (hu : u ∈ z.target) :
    Z α z (Zs α z u) = u := z.right_inv hu
lemma Zs_Z {z : OpenPartialHomeomorph (Cx α) ℂ} {y : S₀} (hy : toC α y ∈ z.source) :
    Zs α z (Z α z y) = y := z.left_inv hy
lemma Zs_mem {z : OpenPartialHomeomorph (Cx α) ℂ} {u : ℂ} (hu : u ∈ z.target) :
    toC α (Zs α z u) ∈ z.source := z.map_target hu

/-- the derivative of the coordinate along the inverse coordinate is the identity -/
lemma mfderiv_Z_Zs {z : OpenPartialHomeomorph (Cx α) ℂ} (hz : z ∈ atlas ℂ (Cx α)) {u : ℂ}
    (hu : u ∈ z.target) (v : ℂ) :
    (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z α z) (Zs α z u))
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u) v) = v := by
  have h1 := ((contMDiffAt_Z hz (Zs_mem hu)).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  let A' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z α z) (Zs α z u)
  let B' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u
  have h3 : HasFDerivAt (Z α z ∘ Zs α z) (A'.comp B') u :=
    (HasMFDerivAt.comp u h1 h2).hasFDerivAt
  have h4 : HasFDerivAt (Z α z ∘ Zs α z) (ContinuousLinearMap.id ℝ ℂ) u :=
    (hasFDerivAt_id u).congr_of_eventuallyEq (by
      filter_upwards [z.open_target.mem_nhds hu] with w hw using Z_Zs hw)
  exact congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h3.unique h4)

/-- **in complex coordinates**, a map which carries the form of `α` to that of `β` at a point has a
derivative `D` there with `c_β D = c_α` -/
lemma chart_rel {f : S₀ → S₀} {z : OpenPartialHomeomorph (Cx α) ℂ} (hz : z ∈ atlas ℂ (Cx α))
    {w : OpenPartialHomeomorph (Cx β) ℂ} (hw : w ∈ atlas ℂ (Cx β)) {u : ℂ} (hu : u ∈ z.target)
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Zs α z u)) (hfu : toC β (f (Zs α z u)) ∈ w.source)
    (hrel : ∀ v : ℂ, β.complexCovector (f (Zs α z u))
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (Zs α z u)) v) =
        α.complexCovector (Zs α z u) v) :
    ∃ D : ℂ →L[ℝ] ℂ, HasFDerivAt (fun u => Z β w (f (Zs α z u))) D u ∧
      ∀ v, (om β).coeff w (Z β w (f (Zs α z u))) * D v = (om α).coeff z u * v := by
  have h1 := ((contMDiffAt_Zs hz hu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h2 := ((contMDiffAt_Z hw hfu).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have h3 := HasMFDerivAt.comp u (HasMFDerivAt.comp (Zs α z u) h2 hf.hasMFDerivAt) h1
  refine ⟨_, h3.hasFDerivAt, fun v => ?_⟩
  have e1 := hrel ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Zs α z) u) v)
  rw [cov_coeff hw hfu, cov_coeff hz (Zs_mem hu), mfderiv_Z_Zs hz hu, Z_Zs hu] at e1
  exact e1

lemma coeff_ne_zero {z : OpenPartialHomeomorph (Cx α) ℂ} (hz : z ∈ atlas ℂ (Cx α)) {y : S₀}
    (hy : toC α y ∈ z.source) (hp : y ∉ range p₀) : (om α).coeff z (Z α z y) ≠ 0 := fun h0 => by
  have h3 := ((om α).coeff_eq_iff (IsManifold.subset_maximalAtlas hz) hy).1 h0
  rw [zero_smul] at h3
  exact Sat10Top.ω_ne_zero α hp h3.symm

end Cx

open Cx

/-- **removable singularities**: a homeomorphism which is `C¹` off the marked points and carries the
form of `α` to that of `β` there is `C¹` everywhere and carries the form at every point -/
theorem IsAffineHomeo.contMDiff_of_one {α β : TranslationStructure S₀ p₀ κ} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo α β 1 f) : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f ∧
      ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
        β.realCovector (f x) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x v) = α.realCovector x v := by
  have hrel : ∀ y, y ∉ range p₀ → ∀ v : ℂ, β.complexCovector (f y)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y) v) = α.complexCovector y v := by
    intro y hy v
    have h1 := h.form y hy v
    rw [Matrix.one_mulVec] at h1
    exact Complex.ext (congrFun h1 0) (congrFun h1 1)
  suffices H : ∀ x : S₀, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x ∧ ∀ v : ℂ, β.complexCovector (f x)
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) v) = α.complexCovector x v by
    refine ⟨fun x => (H x).1, fun x v => ?_⟩
    have := (H x).2 v
    rw [TranslationStructure.realCovector_def, TranslationStructure.realCovector_def]
    exact congrArg (fun c : ℂ => ![c.re, c.im]) this
  intro x
  let z : OpenPartialHomeomorph (Cx α) ℂ := chartAt ℂ (toC α x)
  let w : OpenPartialHomeomorph (Cx β) ℂ := chartAt ℂ (toC β (f x))
  have hz : z ∈ atlas ℂ (Cx α) := chart_mem_atlas ℂ _
  have hw : w ∈ atlas ℂ (Cx β) := chart_mem_atlas ℂ _
  have hzx : toC α x ∈ z.source := mem_chart_source ℂ (toC α x)
  have hwx : toC β (f x) ∈ w.source := mem_chart_source ℂ (toC β (f x))
  set u₀ : ℂ := Z α z x with hu₀
  have hu₀t : u₀ ∈ z.target := z.map_source hzx
  have hx₀ : Zs α z u₀ = x := Zs_Z hzx
  let F : ℂ → ℂ := fun u => Z β w (f (Zs α z u))
  have hZsc : ContinuousAt (Zs α z) u₀ := (contMDiffAt_Zs hz hu₀t).continuousAt
  have hZst : Tendsto (Zs α z) (𝓝 u₀) (𝓝 x) := by
    have := hZsc.tendsto; rwa [hx₀] at this
  have hfst : Tendsto (fun u => f (Zs α z u)) (𝓝 u₀) (𝓝 (f x)) :=
    (f.continuous.tendsto x).comp hZst
  -- the good neighbourhood
  have hN : ∀ᶠ u in 𝓝 u₀, u ∈ z.target ∧ toC β (f (Zs α z u)) ∈ w.source ∧
      Zs α z u ∉ range p₀ \ {x} := by
    have a1 : ∀ᶠ u in 𝓝 u₀, toC β (f (Zs α z u)) ∈ w.source :=
      hfst.eventually (IsOpen.mem_nhds (X := S₀) (s := toC β ⁻¹' w.source)
        (w.open_source) hwx)
    have a2 : ∀ᶠ u in 𝓝 u₀, Zs α z u ∉ range p₀ \ {x} :=
      hZst.eventually (((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun hh => hh.2 rfl)
    filter_upwards [z.open_target.mem_nhds hu₀t, a1, a2] with u b1 b2 b3 using ⟨b1, b2, b3⟩
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hN
  -- holomorphic off the centre
  have hpt : ∀ u ∈ Metric.ball u₀ r \ {u₀}, Zs α z u ∉ range p₀ := by
    rintro u ⟨hu, hne⟩ hmem
    refine (hball u hu).2.2 ⟨hmem, fun h1 => hne ?_⟩
    have h2 : Zs α z u = x := h1
    rw [mem_singleton_iff, hu₀, ← h2, Z_Zs (hball u hu).1]
  have hder : ∀ u ∈ Metric.ball u₀ r \ {u₀}, DifferentiableAt ℂ F u ∧
      (om β).coeff w (F u) * deriv F u = (om α).coeff z u := by
    intro u hu
    have hp := hpt u hu
    obtain ⟨hut, hws, -⟩ := hball u hu.1
    obtain ⟨D, hD, hDv⟩ := chart_rel hz hw hut (h.mdifferentiableAt hp) hws (hrel _ hp)
    have hc : (om β).coeff w (F u) ≠ 0 := coeff_ne_zero hw hws (h.notMem hp)
    have hD' : HasDerivAt F ((om α).coeff z u / (om β).coeff w (F u)) u := by
      rw [hasDerivAt_iff_hasFDerivAt]
      refine hasFDerivAt_of_restrictScalars ℝ hD (ContinuousLinearMap.ext fun v => ?_)
      have e := hDv v
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [mul_div_assoc', eq_comm, eq_div_iff hc, mul_comm, e, mul_comm]
    exact ⟨hD'.differentiableAt, by rw [hD'.deriv, mul_div_cancel₀ _ hc]⟩
  have hFc : ContinuousAt F u₀ := by
    have a1 : ContinuousAt (Z β w) (f (Zs α z u₀)) := by
      rw [hx₀]; exact (contMDiffAt_Z hw hwx).continuousAt
    exact a1.comp (f := fun u => f (Zs α z u)) (f.continuous.continuousAt.comp hZsc)
  have hFd : DifferentiableOn ℂ F (Metric.ball u₀ r) :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (Metric.ball_mem_nhds _ hr)).1
      ⟨fun u hu => (hder u hu).1.differentiableWithinAt, hFc⟩
  have hFa : AnalyticAt ℂ F u₀ := hFd.analyticAt (Metric.ball_mem_nhds _ hr)
  have hev : f =ᶠ[𝓝 x] fun y => Zs β w (F (Z α z y)) := by
    have a1 : ∀ᶠ y in 𝓝 x, toC α y ∈ z.source :=
      IsOpen.mem_nhds (X := S₀) (s := toC α ⁻¹' z.source) z.open_source hzx
    have a2 : ∀ᶠ y in 𝓝 x, toC β (f y) ∈ w.source :=
      (f.continuous.tendsto x).eventually
        (IsOpen.mem_nhds (X := S₀) (s := toC β ⁻¹' w.source) w.open_source hwx)
    filter_upwards [a1, a2] with y b1 b2
    simp only [F]
    rw [Zs_Z b1, Zs_Z b2]
  have hFu₀ : F u₀ = Z β w (f x) := by simp only [F]; rw [hx₀]
  have hF1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 F u₀ :=
    ((hFa.contDiffAt (n := 1)).restrict_scalars ℝ).contMDiffAt
  have hC1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 f x := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    have b1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (Zs β w) (F u₀) := by
      rw [hFu₀]; exact contMDiffAt_Zs hw (w.map_source hwx)
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := Zs β w) (f := fun y => F (Z α z y)) x b1
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := F) (f := Z α z) x hF1 (contMDiffAt_Z hz hzx))
  refine ⟨hC1, fun v => ?_⟩
  -- the relation of the coefficients at the centre, by continuity
  have hα : AnalyticAt ℂ ((om α).coeff z) u₀ := α.holomorphic x
  have hβ : AnalyticAt ℂ ((om β).coeff w) (F u₀) := by rw [hFu₀]; exact β.holomorphic (f x)
  have hcoef : (om β).coeff w (F u₀) * deriv F u₀ = (om α).coeff z u₀ := by
    have c1 : ContinuousAt (fun u => (om β).coeff w (F u) * deriv F u) u₀ :=
      (hβ.continuousAt.comp hFa.continuousAt).mul hFa.deriv.continuousAt
    have c2 : (fun u => (om β).coeff w (F u) * deriv F u) =ᶠ[𝓝[≠] u₀] (om α).coeff z := by
      filter_upwards [inter_mem_nhdsWithin {u₀}ᶜ (Metric.ball_mem_nhds u₀ hr)] with u hu
      exact (hder u ⟨hu.2, hu.1⟩).2
    exact tendsto_nhds_unique ((c1.tendsto.mono_left nhdsWithin_le_nhds).congr' c2)
      (hα.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hd1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F u₀
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F u₀)).restrictScalars ℝ : ℂ →L[ℝ] ℂ) :=
    ((hFa.differentiableAt.hasDerivAt.hasFDerivAt).restrictScalars ℝ).hasMFDerivAt
  have hdZ := ((contMDiffAt_Z hz hzx).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hdW := ((contMDiffAt_Z hw hwx).mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hL := HasMFDerivAt.comp x hdW (hC1.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hR := HasMFDerivAt.comp x hd1 hdZ
  have hWF : (Z β w ∘ f) =ᶠ[𝓝 x] F ∘ Z α z := by
    have a1 : ∀ᶠ y in 𝓝 x, toC α y ∈ z.source :=
      IsOpen.mem_nhds (X := S₀) (s := toC α ⁻¹' z.source) z.open_source hzx
    filter_upwards [a1] with y b1
    simp only [F, Function.comp_apply]
    rw [Zs_Z b1]
  have hLR := hasMFDerivAt_unique hL (hR.congr_of_eventuallyEq hWF)
  have e1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hLR
  have e2 : (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z β w) (f x))
      ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x) v) =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z α z) x) v * deriv F u₀ := e1
  rw [cov_coeff hw hwx, cov_coeff hz hzx, e2, ← hFu₀, ← hu₀, ← hcoef]
  ring

/-- **Uniqueness**: an affine homeomorphism with linear part `1` is a marked diffeomorphism -/
theorem IsAffineHomeo.isMarkedDiffeoEquiv {α β : TranslationStructure S₀ p₀ κ} {f : S₀ ≃ₜ S₀}
    (h : IsAffineHomeo α β 1 f) : α.IsMarkedDiffeoEquiv β := by
  have h' : IsAffineHomeo β α 1 f.symm := by
    have := h.symm (by simp)
    rwa [inv_one] at this
  exact ⟨⟨f.toEquiv, h.contMDiff_of_one.1, h'.contMDiff_of_one.1⟩, h.map_marked,
    h.contMDiff_of_one.2⟩

theorem isMarkedDiffeoEquiv_iff {α β : TranslationStructure S₀ p₀ κ} :
    α.IsMarkedDiffeoEquiv β ↔ ∃ f, IsAffineHomeo α β 1 f :=
  ⟨IsAffineHomeo.of_markedDiffeo, fun ⟨_, h⟩ => h.isMarkedDiffeoEquiv⟩

/-- **The clause on scaling has no defect**: for `c ≠ 0` the form `c ω` is a translation structure
on the same smooth surface, for the same complex atlas. -/
theorem exists_const_smul (α : TranslationStructure S₀ p₀ κ) {c : ℂ} (hc : c ≠ 0) :
    ∃ β : TranslationStructure S₀ p₀ κ, ∀ (x : S₀) (v : TangentSpace 𝓘(ℝ, ℂ) x),
      β.complexCovector x v = c * α.complexCovector x v := by
  have hα : ∀ x, (om α).HolomorphicAt x := α.holomorphic
  have hol : ∀ x, (c • om α).HolomorphicAt x := fun x => (hα x).const_smul c
  have hdiv : (c • om α).divisor = (om α).divisor := by
    ext x
    rw [TauCeti.RiemannSurface.OneForm.coeff_divisor (fun y => (hol y).meromorphicAt),
      TauCeti.RiemannSurface.OneForm.coeff_divisor (fun y => (hα y).meromorphicAt),
      TauCeti.RiemannSurface.OneForm.order_const_smul hc]
  obtain ⟨y, hy⟩ := α.ne_zero
  exact ⟨⟨α.complexCharts, α.isRiemannSurface, α.contMDiff_id_toComplex,
    α.contMDiff_id_fromComplex, c • om α, hol,
    ⟨y, fun h => hy ((smul_eq_zero.1 h).resolve_left hc)⟩, hdiv.trans α.divisor_eq⟩,
    fun x v => rfl⟩

/-- the relation that PaperLib's clause on scaling asks, for every `r > 0` -/
theorem exists_isLinearlyDeformedBy_scale (α : TranslationStructure S₀ p₀ κ) {r : ℝ} (hr : 0 < r) :
    ∃ β : TranslationStructure S₀ p₀ κ,
      α.IsLinearlyDeformedBy (r • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β := by
  obtain ⟨β, hβ⟩ := exists_const_smul α (c := r) (by exact_mod_cast hr.ne')
  refine ⟨β, fun x v => ?_⟩
  rw [TranslationStructure.realCovector_def, hβ, TranslationStructure.realCovector_def]
  ext i
  fin_cases i <;> simp

end Unique

/-! ### The class of strata -/

/-- **Strata.**  Predicate that `X` is a connected, finite-sheeted manifold cover of a
component of the stratum `H(κ)` of genus `g` with labelled zeros `κ : Fin m → ℕ` (tex 753–772; "a
finite manifold cover given by a level structure", Section 1.7; the class does not say which level,
the instances constructed in `Strata` have level three), described by a map to marked
translation structures on one surface with finite fibres, whose local path periods and Riemann
bilinear area give the period charts and the area functional `A`, together with path lifting and a
Masur–Veech probability measure of full support.

This is PaperLib's class `Dynamics.IsAbelianStratum` word for word, except for two clauses of
`surfaceModel`: the one on `SL(2, ℝ)`, and the last one, which is added.

**The action.**  There PaperLib asks for a structure `β` on the *same smooth surface*
whose form is `B` times that of `α x` at every point, zeros included
(`TranslationStructure.IsLinearlyDeformedBy`).  At a zero of order `k ≥ 1` no such `β` exists for
`B = diag (2, 1/2)`, because both complex atlases are `C¹`-compatible with the smooth structure of
the surface; so PaperLib's class is empty for `g ≥ 2` (`not_paperLib_isAbelianStratum`, in
`Strata/PaperLibClassEmpty.lean`).  Here the clause asks for an affine homeomorphism, `C¹` off the
zeros
(`IsAffineHomeo`), as in the definition of the action (tex 753–757).

**The area.**  The last clause says that `A x` is the total flat area of the surface `α x` (tex 776:
"Unit area means `Ω(x,y) = 1`"; `Sat13.flatArea`, the total mass of the measure `(i/2) ω ∧ ω̄`).
PaperLib's class only asks that `A` be a Riemann bilinear expression in the periods of the arcs `γ`,
without saying that these are part of a symplectic basis: with one zero, the charts `N • e` (each
arc run `N` times) and the functional `N² A` satisfy every other clause for the same `α`.  For the
stratum the two clauses agree by Riemann's bilinear relation, when `P` carries the classes of the
arcs to a basis whose first `2g` members are symplectic (reading).  That the clause agrees with the
two actions is proved in `Strata/FlatAreaAffine.lean`. -/
class IsAbelianStratum (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) {X : Type*} [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
    [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
    [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] (A : X → ℝ) : Prop where
  /-- Admissibility of the stratum profile `(g, κ)`. -/
  admissible : IsAdmissibleAbelianStratum g κ
  /-- Integral period manifold structure on `X` of complex period dimension `2g + m - 1`. -/
  periodManifold : IsIntegralPeriodManifold (abelianPeriodDim g m) X A
  /-- Connectedness of the unit-area hypersurface `unitAreaLocus A`. -/
  connected_unitArea : ConnectedSpace (unitAreaLocus A)
  /-- Existence of a full-support Masur–Veech affine invariant probability measure. -/
  exists_masurVeechMeasure : let _ := periodManifold
    ∃ νMV : Measure (unitAreaLocus A),
      IsAffineInvariantMeasure (abelianPeriodDim g m) A νMV ∧ νMV.support = Set.univ
  /-- Finite-fiber, $\mathrm{SL}_2(\mathbb{R})$- and $\mathbb{R}_{>0}$-equivariant marked
  translation-surface moduli model realizing the local period charts, symplectic Riemann bilinear
  area, and connected-component path lifting. -/
  surfaceModel :
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : T2Space S₀) (_ : CompactSpace S₀)
      (_ : ConnectedSpace S₀) (_ : ChartedSpace ℂ S₀)
      (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀) (p₀ : Fin m → S₀)
      (α : X → TranslationStructure S₀ p₀ κ), Function.Injective p₀ ∧
      (∀ q : TranslationStructure S₀ p₀ κ, {x : X | (α x).IsMarkedDiffeoEquiv q}.Finite) ∧
      (∀ (B : SL(2, ℝ)) (x : X), ∃ f : S₀ ≃ₜ S₀, IsAffineHomeo (α x) (α (B • x)) B.val f) ∧
      (∀ (r : {r : ℝ // 0 < r}) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
        (α x).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
        (α (r • x)).IsMarkedDiffeoEquiv β) ∧
      (∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ∀ x₀ ∈ e.source,
        ∃ (U : Set X) (β : U → TranslationStructure S₀ p₀ κ)
          (γ : Fin (abelianPeriodDim g m) → (ℝ → S₀))
          (P : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim g m)) ℤ),
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
          (∀ y : U, (β y).IsMarkedDiffeoEquiv (α y)) ∧
          (∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧ γ j 0 ∈ Set.range p₀ ∧ γ j 1 ∈ Set.range p₀) ∧
          ∀ y : U, (∀ j, periodSpaceToComplex (abelianPeriodDim g m) (e y) j =
              (β y).pathPeriod (γ j)) ∧
            let q := periodSpaceToComplex (abelianPeriodDim g m)
              ((P.map (Int.castRingHom ℝ)).val.mulVec (e y).1,
                (P.map (Int.castRingHom ℝ)).val.mulVec (e y).2)
            A y = riemannBilinearArea
              (fun k : Fin g ↦
                q ⟨k.val, by have := admissible.2.1; dsimp [abelianPeriodDim]; omega⟩)
              (fun k : Fin g ↦
                q ⟨g + k.val, by have := admissible.2.1; dsimp [abelianPeriodDim]; omega⟩)) ∧
      (∀ (x₀ : X) (β : unitInterval → TranslationStructure S₀ p₀ κ),
        TranslationStructure.IsContinuousFamily β → (β 0).IsMarkedDiffeoEquiv (α x₀) →
        ∃ c : unitInterval → X, Continuous c ∧ c 0 = x₀ ∧
          ∀ t : unitInterval, (α (c t)).IsMarkedDiffeoEquiv (β t)) ∧
      ∀ x : X, Sat13.flatArea (α x) = ENNReal.ofReal (A x)

section PaperLib

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}

/-- **PaperLib's class implies the corrected one, for a model whose flat area is `A`.**  PaperLib's
class does not say that `A` is the flat area, so this is a hypothesis: `hA` is the clause
`surfaceModel` of PaperLib's class, word for word, with the area added.  (It cannot be asked of
every model: if `(α, γ)` realizes the charts for one zero, so does `(α / N, N γ)`, each arc run `N`
times, and its area is `A / N²`.) -/
theorem IsAbelianStratum.of_paperLib (h : Dynamics.IsAbelianStratum g κ A)
    (hA :
    ∃ (S₀ : Type) (_ : TopologicalSpace S₀) (_ : T2Space S₀) (_ : CompactSpace S₀)
      (_ : ConnectedSpace S₀) (_ : ChartedSpace ℂ S₀)
      (_ : IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀) (p₀ : Fin m → S₀)
      (α : X → TranslationStructure S₀ p₀ κ), Function.Injective p₀ ∧
      (∀ q : TranslationStructure S₀ p₀ κ, {x : X | (α x).IsMarkedDiffeoEquiv q}.Finite) ∧
      (∀ (B : SL(2, ℝ)) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
        (α x).IsLinearlyDeformedBy B.val β ∧ (α (B • x)).IsMarkedDiffeoEquiv β) ∧
      (∀ (r : {r : ℝ // 0 < r}) (x : X), ∃ β : TranslationStructure S₀ p₀ κ,
        (α x).IsLinearlyDeformedBy ((r : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) β ∧
        (α (r • x)).IsMarkedDiffeoEquiv β) ∧
      (∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X, ∀ x₀ ∈ e.source,
        ∃ (U : Set X) (β : U → TranslationStructure S₀ p₀ κ)
          (γ : Fin (abelianPeriodDim g m) → (ℝ → S₀))
          (P : Matrix.GeneralLinearGroup (Fin (abelianPeriodDim g m)) ℤ),
          IsOpen U ∧ x₀ ∈ U ∧ U ⊆ e.source ∧ TranslationStructure.IsContinuousFamily β ∧
          (∀ y : U, (β y).IsMarkedDiffeoEquiv (α y)) ∧
          (∀ j, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ j) ∧ γ j 0 ∈ Set.range p₀ ∧ γ j 1 ∈ Set.range p₀) ∧
          ∀ y : U, (∀ j, periodSpaceToComplex (abelianPeriodDim g m) (e y) j =
              (β y).pathPeriod (γ j)) ∧
            let q := periodSpaceToComplex (abelianPeriodDim g m)
              ((P.map (Int.castRingHom ℝ)).val.mulVec (e y).1,
                (P.map (Int.castRingHom ℝ)).val.mulVec (e y).2)
            A y = riemannBilinearArea
              (fun k : Fin g ↦
                q ⟨k.val, by have := h.admissible.2.1; dsimp [abelianPeriodDim]; omega⟩)
              (fun k : Fin g ↦
                q ⟨g + k.val, by have := h.admissible.2.1; dsimp [abelianPeriodDim]; omega⟩)) ∧
      (∀ (x₀ : X) (β : unitInterval → TranslationStructure S₀ p₀ κ),
        TranslationStructure.IsContinuousFamily β → (β 0).IsMarkedDiffeoEquiv (α x₀) →
        ∃ c : unitInterval → X, Continuous c ∧ c 0 = x₀ ∧
          ∀ t : unitInterval, (α (c t)).IsMarkedDiffeoEquiv (β t)) ∧
      ∀ x : X, Sat13.flatArea (α x) = ENNReal.ofReal (A x)) :
    IsAbelianStratum g κ A := by
  refine ⟨h.admissible, h.periodManifold, h.connected_unitArea, h.exists_masurVeechMeasure, ?_⟩
  obtain ⟨S₀, i1, i2, i3, i4, i5, i6, p₀, α, h1, h2, h3, h4⟩ := hA
  refine ⟨S₀, i1, i2, i3, i4, i5, i6, p₀, α, h1, h2, fun B x => ?_, h4⟩
  obtain ⟨β, hβ, hx⟩ := h3 B x
  obtain ⟨f, hf⟩ := IsAffineHomeo.of_markedDiffeo hx.symm
  have := (IsAffineHomeo.of_isLinearlyDeformedBy hβ).trans hf
  rw [Matrix.one_mul] at this
  exact ⟨_, this⟩

end PaperLib

end RationalBilliards
