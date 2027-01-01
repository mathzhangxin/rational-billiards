/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Strata.ConeAtlas
import RationalBilliards.Strata.CornerChart

/-!
# A polygonal surface is a translation surface in the sense of the strata

`GeoSys S`: the polygonal system `S` is a translation surface (`IsTranslationSurface`) with finitely
many pieces, simple corners, connected pieces, and linked.  Then the glued space `H.Space` is a
compact connected Hausdorff space with

* `H.order x`: the angle at `x` divided by `2 π` (`totAng_eq`), equal to `1` off the corners;
* a smooth and a holomorphic atlas: positions in the pieces, and `(position - corner) ^ (1 / n)` at
  a corner of angle `2 π n`;
* `H.translationStructure`: the form `dz` of the pieces is a `Dynamics.TranslationStructure` with a
  zero of order `n - 1` at each marked point of angle `2 π n`.
-/

open Set Filter Topology Metric Function Dynamics
open scoped Manifold Dynamics

namespace RationalBilliards
namespace Sat18

open PolySystem

variable {ι : Type}

/-- (D) the systems whose glued space is a closed surface: finitely many connected polygons with
simple corners, glued along their sides by translations to a connected surface -/
structure GeoSys (S : PolySystem ι) : Prop where
  finite : Finite ι
  nonempty : Nonempty ι
  surf : S.IsTranslationSurface
  simple : S.SimpleCorners
  conn : ∀ i, IsConnected (S.piece i)
  linked : S.IsLinked

variable {S : PolySystem ι}

/-- (D) the total angle at a point of the boundary of the pieces -/
noncomputable def totAng (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) (x : Surf S) : ℝ :=
  ∑ᶠ b ∈ {b : Fr S | prj (ofFr b) = x}, ang hS hU b

lemma sum_ang_eq (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) [Finite ι] (a : Fr S) :
    ∑ m ∈ Finset.range (minimalPeriod (rot hS hU) a), ang hS hU ((rot hS hU)^[m] a) =
      totAng hS hU (prj (ofFr a)) := by
  classical
  have h1 : {b : Fr S | prj (ofFr b) = prj (ofFr a)} =
      (fun l => (rot hS hU)^[l] a) '' (Finset.range (minimalPeriod (rot hS hU) a) : Set ℕ) := by
    ext b
    constructor
    · intro h
      obtain ⟨c, ⟨l, rfl⟩, h2⟩ := (mem_orb_iff hS hU).1 h
      have h3 := (Subtype.ext (congrArg pv h2) : (rot hS hU)^[l] a = b)
      have hp := minimalPeriod_pos_of_mem_periodicPts (mem_periodicPts hS hU a)
      exact ⟨l % minimalPeriod (rot hS hU) a, by simpa using Nat.mod_lt _ hp,
        iterate_mod_minimalPeriod_eq.trans h3⟩
    · rintro ⟨l, -, rfl⟩; exact mk_iterate hS hU a l
  rw [totAng, h1, finsum_mem_image, finsum_mem_coe_finset]
  intro l hl m hm h
  exact iterate_injOn_Iio_minimalPeriod (f := rot hS hU) (x := a) (by simpa using hl)
    (by simpa using hm) h

/-- every point has a chart; the order is the angle divided by `2 π` -/
theorem exists_chart (hS : S.IsTranslationSurface) (hU : S.SimpleCorners) [Finite ι] (x : Surf S) :
    ∃ n ρ e, IsConeChart x n ρ e ∧
      ((∃ a : Fr S, prj (ofFr a) = x) → totAng hS hU x = 2 * Real.pi * n) ∧
      ((∀ a ∈ Vert S, prj (ofFr a) ≠ x) → n = 1) := by
  obtain ⟨p, rfl⟩ := mk_surjective x
  by_cases hp : p.2.1 ∈ S.piece p.1
  · obtain ⟨ρ, e, h⟩ := exists_chart_interior hS hU p hp
    refine ⟨1, ρ, e, h, ?_, fun _ => rfl⟩
    rintro ⟨a, ha⟩
    obtain rfl := eq_of_mk_eq hS hU hp ha.symm
    have h1 := a.2
    rw [(hS.wellFormed.isOpen _).frontier_eq] at h1
    exact absurd hp h1.2
  · let a : Fr S := ⟨pv p, by
      rw [(hS.wellFormed.isOpen _).frontier_eq]; exact ⟨p.2.2, hp⟩⟩
    obtain ⟨θ₀, hθ₀⟩ := exists_ang hS hU a
    obtain ⟨n, hn, hper⟩ := exists_bet_period hS hU hθ₀
    obtain ⟨ρ, e, h⟩ := exists_chart_frontier hS hU a hθ₀ hn hper
    refine ⟨n, ρ, e, h, fun _ => ?_, fun h1 => ?_⟩
    · have h2 := sum_ang_eq hS hU a
      unfold bet at hper
      change totAng hS hU (prj (ofFr a)) = _
      rw [← h2]; linarith
    · exact bet_period_of_not_vert hS hU (fun ha => h1 a ha rfl) θ₀ hper

namespace GeoSys

variable (H : GeoSys S)

/-- (D) the glued surface -/
def Space (_ : GeoSys S) : Type := Surf S

instance : TopologicalSpace H.Space := inferInstanceAs (TopologicalSpace (Surf S))
instance : T2Space H.Space := have := H.finite; t2Space_surf H.surf H.simple
instance : CompactSpace H.Space := have := H.finite; compactSpace_surf H.surf
instance : ConnectedSpace H.Space := have := H.nonempty; connectedSpace_surf H.surf H.conn H.linked

/-- (D) the angle at a point divided by `2 π` -/
noncomputable def order (x : H.Space) : ℕ :=
  have := H.finite; (exists_chart H.surf H.simple x).choose

/-- (D) the radius of the chart -/
noncomputable def rad (x : H.Space) : ℝ :=
  have := H.finite; (exists_chart H.surf H.simple x).choose_spec.choose

/-- (D) the chart at a point -/
noncomputable def cht (x : H.Space) : OpenPartialHomeomorph H.Space ℂ :=
  have := H.finite; (exists_chart H.surf H.simple x).choose_spec.choose_spec.choose

lemma isConeChart (x : H.Space) : IsConeChart x (H.order x) (H.rad x) (H.cht x) :=
  have := H.finite; (exists_chart H.surf H.simple x).choose_spec.choose_spec.choose_spec.1

/-- **the angles of the pieces at a point add up to `2 π` times the order** -/
lemma totAng_eq (a : Fr S) : totAng H.surf H.simple (prj (ofFr a)) =
    2 * Real.pi * H.order (prj (ofFr a)) :=
  have := H.finite
  (exists_chart H.surf H.simple (prj (ofFr a))).choose_spec.choose_spec.choose_spec.2.1 ⟨a, rfl⟩

/-- off the corners the order is `1` -/
lemma order_eq_one {x : H.Space} (h : ∀ a ∈ Vert S, prj (ofFr a) ≠ x) : H.order x = 1 :=
  have := H.finite; (exists_chart H.surf H.simple x).choose_spec.choose_spec.choose_spec.2.2 h

/-- (D) the cone atlas -/
noncomputable def atl : ConeAtlas H.Space where
  chart := H.cht
  deg := H.order
  deg_ne x := (H.isConeChart x).ne
  mem x := (H.isConeChart x).mem
  centre x := (H.isConeChart x).centre
  compat x y _ hw hw' :=
    have := H.finite
    (H.isConeChart x).compat H.surf H.simple (H.isConeChart y) hw hw'

noncomputable instance : ChartedSpace ℂ H.Space := H.atl.charted
instance (n : WithTop ℕ∞) : IsManifold 𝓘(ℂ) n H.Space := H.atl.isManifold n
instance (n : WithTop ℕ∞) : IsManifold 𝓘(ℝ, ℂ) n H.Space := H.atl.isManifold_real n

/-- **a polygonal surface as a translation surface of a stratum** -/
noncomputable def translationStructure {m : ℕ} {p₀ : Fin m → H.Space} {κ : Fin m → ℕ}
    (hinj : Injective p₀) (hκ : ∀ i, H.order (p₀ i) = κ i + 1)
    (hreg : ∀ x, x ∉ range p₀ → H.order x = 1) : TranslationStructure H.Space p₀ κ :=
  H.atl.translationStructure hinj hκ hreg

end GeoSys

end Sat18
end RationalBilliards
