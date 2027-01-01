/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.Assembly
import RationalBilliards.Sec08_Matching.ChartInterface
import RationalBilliards.Sec07_Leaves.L717_FromDiscreteness

/-!
# The coordinates of the sections enlarged by the mixed line

`CDQ.CoordDataQ`: the coordinates (7.3) of the sections of Section 7 enlarged by a line that
depends on the larger coset ("The line can vary with `b`", tex 2610–2611); `CDQ.SliceLinkZ`: the
link (7.7) between leaves of a component and leaves of a larger coset, for such data.
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace CDQ

open Thm18 Thm18.StratumInputs Dynamics Moduli Centered LabelMeas Units2

/-! ## 1. Enlarged coordinate data with the frame fixed on larger cosets -/

section Core

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ}

/-- **Coordinate data of the sections enlarged by a line depending on the larger coset** (D;
Lemma 7.14, tex 2592–2611: "Keep as base `b` the label, component, second row and larger coset
… This line depends only on `b` … The line can vary with `b`"; §10.1, tex 4111–4131: the new
direction `v̂ + z₀`, `D̃ = span(D, v̂ + z₀)`, `Q' = Q ⊖ ℝz₀`, tex 4155).  Over the coordinate data
`Dl` of the stage (frame of `W⁺` fixed on components), `lq c ∈ Q` is the `Q`-part of the line of
the larger coset `c` (in the unit of the scalar coordinate) and the columns of `B` span `Q'`.
At the center `p` the frame of `W̃` is the frame of `W` together with `e + ι_Q lq(Dl.qc p)`. -/
structure CoordDataQ {dw dq : ℕ} (Dl : I.CoordData dw dq) (dq' : ℕ) where
  /-- (D) the `Q`-part of the line of a larger coset -/
  lq : I.G.Cmp × (Fin I.G.V.dV → ℝ) → Fin dq → ℝ
  /-- (D) measurable choice -/
  measurable_lq : Measurable lq
  /-- (D) the frame of `Q' = Q ⊖ ℝz₀` -/
  B : Matrix (Fin dq) (Fin dq') ℝ

/-! ## 2. The mixed line is absorbed: the discrete case for the coset line (no constancy) -/

/-- `exists_map_snd_of_rayStabU` with the goodness of the center as hypothesis (only the center
itself is used, not its deck translates) -/
lemma exists_map_snd_of_good {dw dq : ℕ} (D : I.CoordData dw dq) (η : Measure (unitAreaLocus A))
    {p : I.G.Mt} (hG : D.Good η p) {u : Tq dq} (hu : u ∈ rayStab (Tq dq) (D.ζ₀ η p)) :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧
      (D.θc η p).map (fun z : Ew dw × Tq dq => (z.1, z.2 + u)) = c • D.θc η p := by
  rw [mem_rayStab] at hu
  obtain ⟨a, ha0, hatop, hnorm⟩ := normalize_eq (quotMeas (volume : Measure (Ew dw)) (D.θc η p))
  have hu' : PreservesRay (quotMeas (volume : Measure (Ew dw)) (D.θc η p)) (· + u) := by
    have h1 := hu
    rw [CoordData.ζ₀, hnorm, preservesRay_smul_iff ha0 hatop (by fun_prop)] at h1
    simpa only [vadd_eq_add, add_comm] using h1
  obtain ⟨c, hc0, hctop, hc⟩ := hu'
  refine ⟨c, hc0, hctop, map_snd_add_eq_smul (volume : Measure (Ew dw)) (D.θc η p)
    (fun a' => ?_) (fun n => ?_) hc⟩
  · have e : (fun z : Ew dw × Tq dq => (z.1 + a', z.2)) = (· + (a', 0)) :=
      funext fun z => Prod.ext rfl (add_zero _).symm
    rw [e]; exact D.flat_all η hG a'
  · rw [closedBall_prod_same, Prod.mk_zero_zero]; exact (hG.2.1 n).ne

/-! ## 3. Lemma 7.17 at the terminal points for a family of centered measures -/

open RaysV3 Meas77

/-- **The slice link of (7.7) for a family `ζ` of centered measures** (G; `StageRaysV3.SliceLink`
with `D.zetaU η` replaced by `ζ`): at almost every center `p`, for `Θ_p`-almost every `x` and
almost every free coordinate `u`, the slice of `Θ_p` at time `h` is, up to an invertible affine
change of coordinates and a positive finite scalar, `ζ (Ψ p (x, u))`. Paper: "Slicing first at `h`
and then at `(t, z)` gives precisely the previous cosets" (tex 2686); "At another center of the
same larger coset the measure is its translate, when expressed in the same units" (tex 2532–2533).
-/
def SliceLinkZ {dq : ℕ} (ζ : I.G.Mt → Measure (Tq dq)) (η : Measure (unitAreaLocus A))
    {B : Type*} (qc : I.G.Mt → B) (lc : B → Measure I.G.Mt) {w : ℕ}
    (φ : (Fin w → ℝ) → ℝ≥0∞) (Ψ : I.G.Mt → (ℝ × ℝ × (Fin dq → ℝ)) × (Fin w → ℝ) → I.G.Mt) :
    Prop :=
  ∀ᵐ p ∂(I.G.lift η), ∀ᵐ x ∂(theta77 φ (Ψ p) (lc (qc p))),
    ∀ᵐ u ∂(volume : Measure (Fin w → ℝ)), ∃ (L : (ℝ × (Fin dq → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin dq → ℝ)))
      (v : ℝ × (Fin dq → ℝ)) (a : ℝ≥0∞), a ≠ 0 ∧ a ≠ ∞ ∧
      sliceK (theta77 φ (Ψ p) (lc (qc p))) x.1 =
        a • ((ζ (Ψ p (x, u))).map fun z => L z + v)

end Core

end CDQ
end RationalBilliards
