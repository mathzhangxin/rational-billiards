/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec07_Leaves.F77_Coordinates
import RationalBilliards.Sec08_Matching.ChartInterface

/-!
# The transport rule (Lemma 7.9) for bump-extracted rays, measure-theoretic part

Paper, Lemma `lem:transportrule` (tex 2543–2558): "A transport from time `-j` to time zero
changes the scalar and the kernel coordinates of (7.3) respectively by
`(t, z) ↦ (± e^j b_j⁻¹ t, e^j z)`, and the centered measures are transported accordingly, up to
a scalar. … Dividing out free volume contributes only a scalar."

The rays of the Lean development are bump extractions `Meas77.theta77 φ Ψ l` of a leaf measure
`l` of the cover read in coordinates `Ψ : (ℝ × ℝ × Q) × ℝ^w → M` ((7.7), tex 2680–2690).  This
file proves the part of Lemma 7.9 that is measure theory:

* `extract_prod`, `theta77_smul_prod_map`: the bump extraction of `c • (Θ ⊗ du).map Ψ` is `c • Θ`
  (`Ψ` a measurable embedding, `Θ` finite on compact sets, `c ≠ ∞`).
* `theta77_transport`: if the earlier leaf is a product in its coordinates (formula (7.7)), the
  terminal leaf is a multiple of the image of the earlier leaf under a map `g` of the cover, and
  `g` reads in the two coordinate systems as `(x, u) ↦ (L x, N u + S x)` with `N` scaling Lebesgue
  measure by a constant, then the terminal ray is a multiple of the image of the earlier ray
  under `L`.  The shear `S x` of the free coordinate (the scalar direction is only defined modulo
  the free directions) and the factor of `N` "contribute only a scalar".
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace MixedTransport

open StageChartsV2 Meas77

section Abstract

variable {E : Type*} [MeasurableSpace E] {w : ℕ} {M : Type*} [MeasurableSpace M]

/-- **The bump extraction of a product is its first factor** ("Extract `Θ` by a bump function of
unit integral in `u`", tex 2690). -/
lemma extract_prod {φ : (Fin w → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    (Θ : Measure E) [SFinite Θ] :
    extract φ (Θ.prod (volume : Measure (Fin w → ℝ))) = Θ := by
  ext s hs
  have hsl : slab (Θ.prod (volume : Measure (Fin w → ℝ))) s =
      Θ s • (volume : Measure (Fin w → ℝ)) := by
    ext t ht
    rw [slab_apply _ _ ht, Measure.prod_prod, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [extract_apply φ hφ _ hs, hsl, lintegral_smul_measure, hφ1, smul_eq_mul, mul_one]

variable [TopologicalSpace E]

/-- a finite multiple of a measure finite on compact sets is finite on compact sets -/
lemma isFiniteMeasureOnCompacts_smul (Θ : Measure E) [IsFiniteMeasureOnCompacts Θ] {c : ℝ≥0∞}
    (hc : c ≠ ∞) : IsFiniteMeasureOnCompacts (c • Θ) :=
  ⟨fun K hK => by
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top hK.measure_lt_top⟩

/-- **The ray of a leaf that is a multiple of a product in its coordinates** (formula (7.7), tex
2686–2690): `theta77 φ Ψ (c • (Θ ⊗ du).map Ψ) = c • Θ`. -/
theorem theta77_smul_prod_map {φ : (Fin w → ℝ) → ℝ≥0∞} (hφ : Measurable φ)
    (hφ1 : ∫⁻ u, φ u = 1) {Ψ : E × (Fin w → ℝ) → M} (hΨ : MeasurableEmbedding Ψ)
    (Θ : Measure E) [SFinite Θ] [IsFiniteMeasureOnCompacts Θ] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    theta77 φ Ψ (c • (Θ.prod (volume : Measure (Fin w → ℝ))).map Ψ) = c • Θ := by
  have hco : (c • (Θ.prod (volume : Measure (Fin w → ℝ))).map Ψ).comap Ψ =
      (c • Θ).prod (volume : Measure (Fin w → ℝ)) := by
    rw [Measure.prod_smul_left, ← Measure.map_smul _ hΨ.measurable.aemeasurable, hΨ.comap_map]
  have hex : extract φ ((c • (Θ.prod (volume : Measure (Fin w → ℝ))).map Ψ).comap Ψ) = c • Θ := by
    rw [hco]
    exact extract_prod hφ hφ1 (c • Θ)
  have hfin : IsFiniteMeasureOnCompacts
      (extract φ ((c • (Θ.prod (volume : Measure (Fin w → ℝ))).map Ψ).comap Ψ)) := by
    rw [hex]
    exact isFiniteMeasureOnCompacts_smul Θ hc
  unfold theta77
  split_ifs
  exact hex

/-- **Lemma 7.9, measure-theoretic part** ("the centered measures are transported accordingly, up
to a scalar … Dividing out free volume contributes only a scalar", tex 2549, 2557).

* `h77`: the earlier leaf `le` is a multiple of `Θ ⊗ du` in its coordinates `Ψe` (formula (7.7));
* `hleaf`: the terminal leaf is a multiple of the image of the earlier leaf under `g`
  (equivariance of the disintegration);
* `hco`: in the coordinates of the two ends, `g` is `(x, u) ↦ (L x, N u + S x)`;
* `hNv`: `N` multiplies Lebesgue measure of the free coordinate by `k`;
* `hLc`: `L` is proper (preimages of compact sets are compact).

Conclusion: the terminal ray is `(c₁ k) •` the image of the earlier ray under `L`. -/
theorem theta77_transport [T2Space E] [OpensMeasurableSpace E]
    {φ : (Fin w → ℝ) → ℝ≥0∞} (hφ : Measurable φ) (hφ1 : ∫⁻ u, φ u = 1)
    {Ψe ΨY : E × (Fin w → ℝ) → M} (hΨe : MeasurableEmbedding Ψe)
    (hΨY : MeasurableEmbedding ΨY) {le lY : Measure M} {g : M → M} (hg : Measurable g)
    {L : E → E} (hL : Measurable L) (hLc : ∀ K : Set E, IsCompact K → IsCompact (L ⁻¹' K))
    {N : (Fin w → ℝ) → (Fin w → ℝ)} (hN : Measurable N) {S : E → Fin w → ℝ} (hS : Measurable S)
    {k : ℝ≥0∞} (hk : k ≠ ∞) (hNv : (volume : Measure (Fin w → ℝ)).map N = k • volume)
    (Θ : Measure E) [SFinite Θ] [IsFiniteMeasureOnCompacts Θ] {c₀ c₁ : ℝ≥0∞} (hc₀ : c₀ ≠ ∞)
    (hc₁ : c₁ ≠ ∞)
    (h77 : le = c₀ • (Θ.prod (volume : Measure (Fin w → ℝ))).map Ψe)
    (hleaf : lY = c₁ • le.map g)
    (hco : ∀ x u, ΨY (L x, N u + S x) = g (Ψe (x, u))) :
    theta77 φ ΨY lY = (c₁ * k) • (theta77 φ Ψe le).map L := by
  have he : theta77 φ Ψe le = c₀ • Θ := by
    rw [h77]
    exact theta77_smul_prod_map hφ hφ1 hΨe Θ hc₀
  -- the coordinate change preserves the product structure
  have hF : Measurable fun p : E × (Fin w → ℝ) => (L p.1, N p.2 + S p.1) :=
    (hL.comp measurable_fst).prodMk ((hN.comp measurable_snd).add (hS.comp measurable_fst))
  have hsk : (Θ.prod (volume : Measure (Fin w → ℝ))).map
      (fun p : E × (Fin w → ℝ) => (L p.1, N p.2 + S p.1)) =
      (Θ.map L).prod (k • (volume : Measure (Fin w → ℝ))) := by
    have hmp : MeasurePreserving L Θ (Θ.map L) := ⟨hL, rfl⟩
    have hgm : Measurable (Function.uncurry fun (x : E) (u : Fin w → ℝ) => N u + S x) :=
      (hN.comp measurable_snd).add (hS.comp measurable_fst)
    refine (hmp.skew_product hgm (Filter.Eventually.of_forall fun x => ?_)).map_eq
    have h1 : (fun u : Fin w → ℝ => N u + S x) = (fun v => v + S x) ∘ N := rfl
    rw [h1, ← Measure.map_map (measurable_add_const _) hN, hNv,
      Measure.map_smul _ (measurable_add_const _).aemeasurable, map_add_right_eq_self]
  have hfinL : IsFiniteMeasureOnCompacts (Θ.map L) :=
    ⟨fun K hK => by
      rw [Measure.map_apply hL hK.measurableSet]
      exact (hLc K hK).measure_lt_top⟩
  have hlY : lY = (c₁ * c₀ * k) • ((Θ.map L).prod (volume : Measure (Fin w → ℝ))).map ΨY := by
    have hcomp : g ∘ Ψe = ΨY ∘ fun p : E × (Fin w → ℝ) => (L p.1, N p.2 + S p.1) := by
      funext p
      exact (hco p.1 p.2).symm
    rw [hleaf, h77, Measure.map_smul _ hg.aemeasurable, Measure.map_map hg hΨe.measurable,
      hcomp, ← Measure.map_map hΨY.measurable hF, hsk, Measure.prod_smul_right,
      Measure.map_smul _ hΨY.measurable.aemeasurable, smul_smul, smul_smul]
  have hck : c₁ * c₀ * k ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top hc₁ hc₀) hk
  rw [hlY, theta77_smul_prod_map hφ hφ1 hΨY (Θ.map L) hck, he,
    Measure.map_smul _ hL.aemeasurable, smul_smul]
  congr 1
  ring

end Abstract

section Stage

variable {d w : ℕ} {M : Type*} [MeasurableSpace M]

/-- the diagonal scaling with nonzero factors is proper -/
lemma isCompact_preimage_dScale {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {s c : ℝ} (hs : s ≠ 0) (hc : c ≠ 0) {K : Set (ℝ × ℝ × Q)} (hK : IsCompact K) :
    IsCompact (dScale (Q := Q) s c ⁻¹' K) := by
  have himg : dScale (Q := Q) s c ⁻¹' K = dScale (Q := Q) s⁻¹ c⁻¹ '' K := by
    ext x
    constructor
    · intro hx
      refine ⟨dScale s c x, hx, ?_⟩
      rw [dScale_dScale, inv_mul_cancel₀ hs, inv_mul_cancel₀ hc, dScale_one]
    · rintro ⟨y, hy, rfl⟩
      show dScale s c (dScale s⁻¹ c⁻¹ y) ∈ K
      rw [dScale_dScale, mul_inv_cancel₀ hs, mul_inv_cancel₀ hc, dScale_one]
      exact hy
  rw [himg]
  exact hK.image (continuous_dScale _ _)

end Stage

section Cover

open Thm18 Thm18.StratumInputs Thm18.GeomCoords Dynamics Moduli

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {dw dq : ℕ}

/-- **the enlarged coset index is invariant under the diagonal flow** ("We keep time as a
coordinate of the conditional measure", tex 2666–2667; "In the original marked frame the measure at
index `j` just shifts `h` by `-j`", tex 2705): the flow maps every leaf of the disintegration over
`qcP Pf` into itself.  First step of the equivariance of the leaves. -/
lemma qcP_aSL (Pf : I.G.Mt → Matrix (Fin I.G.V.dV) (Fin I.G.V.dV) ℝ) (s : ℝ) (q : I.G.Mt) :
    qcP Pf (SL2.aSL s • q) = qcP Pf q := by
  simp only [qcP, Z0_aSL]

end Cover

end MixedTransport
end RationalBilliards
