/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.Moduli

/-!
# The stratum of the paper

Paper v14, tex 219–228: "We regard `X_0` as a point of the unit-area locus `H₁(κ)` of its stratum";
the zeros of a surface have orders but no names.

* (D) `UStr 𝔐`: the part of `H₁(κ)` that belongs to the surfaces of the level cover, the quotient of
  its unit area locus by "the two surfaces are isomorphic, by an isomorphism that may permute the
  zeros" (`Sat20U.UEquiv`; an isomorphism is a `C¹` diffeomorphism that respects the forms,
  `Sat20U.pIso_iff`), with the quotient topology, the Borel sets and the action of `SL(2, ℝ)`;
* (D) `uproj 𝔐`: a surface of the level cover as a point of the stratum.

The axioms of [EMM15] on heights and on countability and the first half of [EMM15, Theorem 1.3] are
stated on `UStr 𝔐` (`Axioms/External.lean`).
-/

open MeasureTheory Set Filter Topology Dynamics
open scoped ENNReal MatrixGroups Manifold Dynamics

namespace RationalBilliards

open Moduli

variable {g m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X] [MulAction SL(2, ℝ) X]
  [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  (𝔐 : SurfaceModel g κ A)

namespace Sat20U

/-- (D) the stratum with unlabelled zeros (its part of area one that the cover reaches) -/
def uSetoid : Setoid (unitAreaLocus A) where
  r x y := UEquiv 𝔐 (x : X) (y : X)
  iseqv := ⟨fun _ => .of_equiv (.refl 𝔐 _), fun h => h.symm, fun h h' => h.trans h'⟩

end Sat20U

namespace Sat21

open Sat20U

/-- (D) **the stratum `H₁(κ)` of the paper** (tex 221–224): surfaces of area one whose zeros have
the orders `κ`, up to isomorphisms that may permute the zeros; the component to which the level
cover belongs -/
def UStr : Type _ := Quotient (uSetoid 𝔐)

instance : TopologicalSpace (UStr 𝔐) := instTopologicalSpaceQuotient

instance : MeasurableSpace (UStr 𝔐) := borel _

instance : BorelSpace (UStr 𝔐) := ⟨rfl⟩

/-- the surface `x` as a point of the stratum -/
def uproj : unitAreaLocus A → UStr 𝔐 := Quotient.mk _

lemma uproj_eq_iff {x y : unitAreaLocus A} : uproj 𝔐 x = uproj 𝔐 y ↔ UEquiv 𝔐 (x : X) (y : X) :=
  Quotient.eq

lemma isQuotientMap_uproj : Topology.IsQuotientMap (uproj 𝔐) := isQuotientMap_quotient_mk'

lemma continuous_uproj : Continuous (uproj 𝔐) := (isQuotientMap_uproj 𝔐).continuous

/-- the action of `SL(2, ℝ)` on the stratum -/
instance : MulAction SL(2, ℝ) (UStr 𝔐) where
  smul h := Quotient.map (fun x : unitAreaLocus A => h • x) fun _ _ hxy => by
    obtain ⟨σ, k⟩ := hxy; exact ⟨σ, k.smul h⟩
  one_smul q := Quotient.inductionOn q fun x => congrArg (Quotient.mk _) (one_smul _ x)
  mul_smul a b q := Quotient.inductionOn q fun x => congrArg (Quotient.mk _) (mul_smul a b x)

lemma uproj_smul (h : SL(2, ℝ)) (x : unitAreaLocus A) : uproj 𝔐 (h • x) = h • uproj 𝔐 x := rfl

instance : ContinuousConstSMul SL(2, ℝ) (UStr 𝔐) := ⟨fun h => by
  rw [(isQuotientMap_uproj 𝔐).continuous_iff]
  exact (continuous_uproj 𝔐).comp (continuous_const_smul h)⟩

end Sat21
end RationalBilliards
