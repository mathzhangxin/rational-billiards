/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Basic.ExtNorm
import RationalBilliards.Sec04_Walks.GrowthWalk

/-!
# Section 5: the bundle of `k`-planes over the base (setup)

Section 5 of the paper studies the transport of flags along backward orbit segments.  Its
arguments use, for each dimension `k`, the bundle `Z` of `k`-planes of the absolute part `B` of
the cohomology over the base `Ω` (an affine invariant manifold, or a finite cover of it), with:

* the action of `SL(2, ℝ)` on `Ω` and on `Z`, and the projection `π : Z → Ω`;
* the cocycle `A` on `Ω` (Kontsevich–Zorich, in a measurable trivialisation by frames which are
  orthonormal for the Hodge norm), symplectic for a compatible form `J`, with bounded
  distortion along bounded unipotent parameters;
* a measurable choice of frame `frame z` of each plane `z`, so that the plane `g • z` is spanned
  by `A g (π z) * frame z`, and so that the cocycle `c` of the growth lemma is the logarithmic
  Jacobian of `A` on the plane;
* the coordinate planes as measurable sections `sec S` of `π`;
* height functions pulled back from the base.

`PlaneBundle Ω Z ι d k` collects these data, extending `GrowthSetup Z ι`.  In the paper all of
them come from the flat geometry and Hodge theory of translation surfaces; here they are the
inputs of the abstract arguments.  Two planes over the same base point which have proportional
frames are equal (`frame_ext`): the points of `Z` *are* the planes.
-/

open MeasureTheory
open scoped ENNReal MatrixGroups

namespace RationalBilliards

/-- The bundle of `k`-planes in a `d`-dimensional symplectic bundle over a base `Ω` with an
action of `SL(2, ℝ)`: the data for the flag arguments of Section 5. -/
structure PlaneBundle (Ω Z ι : Type*) [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
    [BorelSpace Z] [MulAction SL(2, ℝ) Z] (d k : ℕ) extends GrowthSetup Z ι where
  /-- every group element acts measurably on the base -/
  actΩ_meas : ∀ g : SL(2, ℝ), Measurable fun x : Ω => g • x
  /-- the unipotent flow on the base is jointly measurable -/
  actΩ_meas_u : Measurable fun p : ℝ × Ω => SL2.uSL p.1 • p.2
  /-- the projection to the base -/
  π : Z → Ω
  π_cont : Continuous π
  π_eq : ∀ (g : SL(2, ℝ)) (z : Z), π (g • z) = g • π z
  /-- the heights are pulled back from the base -/
  fΩ : ι → Ω → ℝ≥0∞
  fΩ_meas : ∀ a, Measurable (fΩ a)
  f_eq : ∀ a z, f a z = fΩ a (π z)
  /-- the matrix cocycle on the base -/
  A : SL(2, ℝ) → Ω → Matrix (Fin d) (Fin d) ℝ
  A_mul : ∀ g h x, A (g * h) x = A g (h • x) * A h x
  A_one : ∀ x, A 1 x = 1
  A_meas : ∀ g, Measurable (A g)
  /-- the cocycle along the unipotent flow is jointly measurable -/
  A_meas_u : Measurable fun p : ℝ × Ω => A (SL2.uSL p.1) p.2
  /-- the symplectic form, compatible with the Euclidean structure of the frames -/
  J : Matrix (Fin d) (Fin d) ℝ
  J_orth : J.transpose * J = 1
  A_symp : ∀ g x, (A g x).transpose * J * A g x = J
  /-- bounded distortion along bounded unipotent parameters, in every exterior degree -/
  Cu : ℝ
  A_bdd_u : ∀ l : ℕ, ∀ s : ℝ, |s| ≤ 4 → ∀ x, extNormSq l (A (SL2.uSL s) x) ≤ Cu
  /-- bounded distortion along the unit diagonal step, in every exterior degree -/
  A_bdd_a : ∀ l : ℕ, ∀ x, extNormSq l (A (SL2.aSL (-1)) x) ≤ Cu
  /-- a measurable choice of frame of each plane -/
  frame : Z → Matrix (Fin d) (Fin k) ℝ
  frame_meas : Measurable frame
  frame_pos : ∀ z, 0 < gramDet (frame z)
  /-- the plane `g • z` is the image of the plane `z` under the cocycle -/
  frame_smul : ∀ (g : SL(2, ℝ)) (z : Z), ∃ c : Matrix (Fin k) (Fin k) ℝ,
    IsUnit c.det ∧ frame (g • z) = A g (π z) * frame z * c
  /-- the cocycle of the growth lemma is the logarithmic Jacobian on the plane -/
  c_eq : ∀ (g : SL(2, ℝ)) (z : Z), c g z = logJac (A g (π z)) (frame z)
  /-- the points of `Z` are the planes -/
  frame_ext : ∀ z z' : Z, π z = π z' →
    (∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ frame z' = frame z * c) → z = z'
  /-- the plane over `x` spanned by a given frame (the inverse of the measurable trivialisation
  of the bundle of planes) -/
  ofFrame : Ω → Matrix (Fin d) (Fin k) ℝ → Z
  ofFrame_meas : Measurable fun p : Ω × Matrix (Fin d) (Fin k) ℝ => ofFrame p.1 p.2
  π_ofFrame : ∀ x Q, π (ofFrame x Q) = x
  frame_ofFrame : ∀ (x : Ω) (Q : Matrix (Fin d) (Fin k) ℝ), 0 < gramDet Q →
    ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧ frame (ofFrame x Q) = Q * c
  /-- the coordinate planes -/
  sec : {S : Finset (Fin d) // S.card = k} → Ω → Z
  sec_meas : ∀ S, Measurable (sec S)
  π_sec : ∀ S x, π (sec S x) = x
  frame_sec : ∀ S x, ∃ c : Matrix (Fin k) (Fin k) ℝ, IsUnit c.det ∧
    frame (sec S x) = (1 : Matrix (Fin d) (Fin d) ℝ).submatrix id (subsetEmb S) * c

namespace PlaneBundle

variable {Ω Z ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z]
  [BorelSpace Z] [MulAction SL(2, ℝ) Z] {d k : ℕ}

/-- The hypothesis of the growth lemma for the bundle: along every `U`- and `a_1`-invariant
probability measure avoiding the loci, the logarithmic volume grows at rate `Λ`. (It is proved from
the Oseledets theorem, simplicity and the classification of invariant measures; see
`Sec04_Walks/RateConull.lean`.) -/
def HasRate (B : PlaneBundle Ω Z ι d k) (Λ : ℝ) : Prop :=
  ∀ ν : Measure Z, IsProbabilityMeasure ν →
    (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
    (∀ a, ν {z | B.f a z = ∞} = 0) →
    ∀ᵐ z ∂ν, Filter.Tendsto (fun n : ℕ => B.c (SL2.aSL n) z / n) Filter.atTop (nhds Λ)

/-- The uniform bound on the mean heights of the earlier measures `ρ_s = (a_{-s})_* ρ`
(equation (4.4) of the paper). -/
def HeightBound (B : PlaneBundle Ω Z ι d k) (Cb : ι → ℝ≥0∞) (ρ : Measure Ω) : Prop :=
  ∀ (s : ℕ) (a : ι), ∫⁻ x, B.fΩ a x ∂(ρ.map fun x => SL2.aSL (-(s : ℝ)) • x) ≤ Cb a

end PlaneBundle

end RationalBilliards
