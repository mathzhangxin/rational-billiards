/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec01_Theorems.MarkedSurfaces
import RationalBilliards.Sec12_Closing.PropositionsFromStages
import RationalBilliards.Statements.SmallStatements

/-!
# Section 4 for the points of a stratum: Lemmas 4.1 and 4.2

The lemmas of Sections 2 to 12 of the paper are about one situation, "the setting": an orbit
closure `M` in a stratum, its affine measure `μ`, and the marked cover `M̃ → M` of Section 2 with
the Hodge norm and the Kontsevich–Zorich cocycle.  Here this situation is an object of Lean,
`Setting`, which **exists for every orbit closure** of every stratum (`Setting.of`,
without a hypothesis); the lemmas are stated for it with no further premise.

* `Setting`, `Setting.of`, and the names `I`, `FI`, `Base`, `Planes`, `dimB`, `Λ`, `lam`,
  `growth`, `Law` for the objects of the paper;
* `Setting.lemma_4_1` (tex 1334–1337): no nonzero simple wedge in the lower space, **for all
  degrees `1 ≤ l ≤ 2n`**;
* `Setting.lemma_4_2` (tex 1385–1412): the uniform growth estimates (4.2), (4.3) and the forward
  estimate.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards

/-- **The laws of the initial planes of Lemma 4.2, forward estimate, are admissible** (tex
1400–1405): "Given `X ∼ ρ_{i+N}`, choose any `l`-plane in `B_X`".  Any law `ν` on the bundle whose
base law is `(a_{-M})_* ρ`, `M ≥ N`, with `ρ` invariant under `U` and with the height bounds, has
bounded mean heights along the first `N` steps of the walk.  No invariance of `ν` is asked. -/
theorem PlaneBundle.admissible_of_base {Ω Z ι : Type*} [MetricSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [MulAction SL(2, ℝ) Ω] [MetricSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [MulAction SL(2, ℝ) Z] {d k : ℕ} (B : PlaneBundle Ω Z ι d k)
    (Cb : ι → ℝ≥0∞) (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (hU : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ) (hH : B.HeightBound Cb ρ)
    (ν : Measure Z) [IsProbabilityMeasure ν] {N M : ℕ} (hNM : N ≤ M)
    (hb : ν.map B.π = ρ.map fun x => SL2.aSL (-(M : ℝ)) • x) :
    B.toGrowthSetup.toWalkSetup.Admissible Cb N ν := by
  intro j hj a
  have hπ := B.π_cont.measurable
  set ρ₀ := ρ.map fun x => SL2.aSL (-(M : ℝ)) • x with hρ₀
  have hprob : IsProbabilityMeasure ρ₀ :=
    (Measure.isProbabilityMeasure_map_iff (B.actΩ_meas _).aemeasurable).2 inferInstance
  have hU₀ : ∀ t : ℝ, ρ₀.map (fun x => SL2.uSL t • x) = ρ₀ := fun t =>
    PlaneBundle.map_aSL_invariant B.actΩ_meas ρ hU (-(M : ℝ)) t
  have hstep : Measurable fun p : (ℕ → ℝ) × Ω =>
      B.fΩ a (stepProd j (fun i => clamp2 (p.1 i)) • p.2) := by
    have hR : Measurable fun s : ℕ → ℝ => shearSum j fun i => clamp2 (s i) :=
      (measurable_shearSum j).comp
        (Measurable.of_eval fun i => continuous_clamp2.measurable.comp (measurable_pi_apply i))
    have h := (B.fΩ_meas a).comp ((B.actΩ_meas (SL2.aSL j)).comp (B.actΩ_meas_u.comp
      ((hR.comp measurable_fst).prodMk (measurable_snd (α := ℕ → ℝ) (β := Ω)))))
    simp only [Function.comp_def] at h
    simpa only [stepProd_eq, mul_smul] using h
  calc ∫⁻ p, B.toGrowthSetup.toWalkSetup.f a (walk B.toGrowthSetup.toWalkSetup.T j p.1 p.2)
        ∂(B.toGrowthSetup.toWalkSetup.law ν)
      = ∫⁻ p : (ℕ → ℝ) × Z, B.fΩ a (stepProd j (fun i => clamp2 (p.1 i)) • B.π p.2)
          ∂((Measure.infinitePi fun _ : ℕ => unifStep).prod ν) := by
        refine lintegral_congr fun p => ?_
        rw [B.toGrowthSetup.walk_toWalkSetup]
        exact (B.f_eq a _).trans (by rw [B.π_eq])
    _ = ∫⁻ p : (ℕ → ℝ) × Ω, B.fΩ a (stepProd j (fun i => clamp2 (p.1 i)) • p.2)
          ∂((Measure.infinitePi fun _ : ℕ => unifStep).prod ρ₀) := by
        have e : (Measure.infinitePi fun _ : ℕ => unifStep).prod ρ₀ =
            ((Measure.infinitePi fun _ : ℕ => unifStep).prod ν).map (Prod.map id B.π) := by
          rw [← hb, ← Measure.map_prod_map _ _ measurable_id hπ, Measure.map_id]
        rw [e, lintegral_map hstep (measurable_id.prodMap hπ)]
        rfl
    _ = ∫⁻ x, B.fΩ a x ∂(ρ₀.map fun x => SL2.aSL j • x) := B.lintegral_base_walk ρ₀ hU₀ j a
    _ = ∫⁻ x, B.fΩ a x ∂(ρ.map fun x => SL2.aSL (-((M - j : ℕ) : ℝ)) • x) := by
        congr 1
        rw [hρ₀, Measure.map_map (B.actΩ_meas _) (B.actΩ_meas _)]
        congr 1
        funext x
        simp only [Function.comp_apply, ← mul_smul, SL2.aSL_mul]
        congr 2
        rw [Nat.cast_sub (hj.trans hNM)]; ring
    _ ≤ Cb a := hH (M - j) a

namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle

/-- (D) **The setting of Sections 2 to 12** (tex 754–1012, 1306–1312).

* `P`: the area-one stratum `H₁(κ)` of genus `g` through a finite normal level cover `P.X`, with
  a surface model;
* `hg`, `hκ`: genus at least two, all marked points are zeros;
* `x₀`, `μ`, `hμ`: the orbit closure `M` = closure of `SL(2, ℝ) x₀`, and its affine probability
  measure `μ`;
* `T`: the marked cover `M̃ → M` with deck group `Γ`, its developing map, the Hodge norm and the
  harmonic splitting.

`T` is a construction and not a hypothesis: it exists for every `P`, `x₀`, `μ` (`Setting.of`).

**The loci.**  The surface model in `P` decides which loci are used (`SurfaceModel.IsLocus`).  If it
has no family of its own, they are the affine invariant submanifolds of the stratum of the paper,
whose zeros have no names, and the heights are the regularized functions of [EMM15, Proposition
2.13].  Every statement over a `Setting` holds in particular for `S.unlabelled hf`, a setting for
the same orbit closure and measure whose loci are those of the paper and whose heights are any
given functions with the properties of Lemma 2.1
(`Setting.exists_unlabelled`, `Statements/Sec02_LociUnlabelledZeros.lean`). -/
structure Setting (g : ℕ) {m : ℕ} (κ : Fin m → ℕ) where
  P : StratumPt g κ
  hg : 2 ≤ g
  hκ : ∀ i, 1 ≤ κ i
  x₀ : unitAreaLocus P.A
  μ : Measure (unitAreaLocus P.A)
  hμ : IsOrbitMeasure g κ x₀ μ
  T : Inputs38XBase P.𝔐 hμ.affine

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- **The setting exists for every orbit closure**, with no hypothesis: the marked cover is
constructed (`Sat19.StratumPt.base`). -/
noncomputable def of (P : StratumPt g κ) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    {x₀ : unitAreaLocus P.A} {μ : Measure (unitAreaLocus P.A)} (hμ : IsOrbitMeasure g κ x₀ μ) :
    Setting g κ := ⟨P, hg, hκ, x₀, μ, hμ, (P.base hg hκ hμ).some⟩

variable (S : Setting g κ)

theorem coverFacts : S.P.𝔐.CoverFacts := SurfaceModel.CoverFacts.ofGeom S.T.cover

theorem isProb : IsProbabilityMeasure S.μ := S.hμ.affine.isProbabilityMeasure

/-- the marked cover `M̃ → M` (`S.I.G`) with the exponents and the cocycle -/
noncomputable abbrev I : StratumInputs S.P.𝔐 S.μ := S.T.I S.hg S.hκ S.hμ.affine S.hμ.ergodic

theorem FI : FlatInputs S.I.G := S.T.FI S.hg S.hκ S.hμ.affine S.hμ.ergodic

/-- (D) `2n = dim B`, the dimension of the balanced space `B ⊂ 𝒱_a` (tex 772–776, 1321) -/
noncomputable abbrev dimB : ℕ := S.I.G.V.N - 2

/-- (D) `Λ_l = λ₁ + … + λ_l` (tex 1321–1322) -/
noncomputable abbrev Λ (l : ℕ) : ℝ := S.I.Λ l

/-- (D) the exponent `λ_l = Λ_l - Λ_{l-1}`, `1 ≤ l ≤ 2n` -/
noncomputable def lam (l : ℕ) : ℝ := S.Λ l - S.Λ (l - 1)

/-- (D) the finite cover `M̃ / Γ` of `M` on which `𝒱_a` and `B` are bundles -/
abbrev Base := Cover.FlatBundle S.FI 0

/-- (D) the bundle over `S.Base` of the `l`-planes of `B` -/
noncomputable abbrev Planes (l : ℕ) := bSub S.FI l

/-- (D) the map `M̃ / Γ → M ⊂` (unit area locus of the level cover) -/
noncomputable abbrev pr : S.Base → unitAreaLocus S.P.A := proj S.FI 0

/-- (D) the base point of a plane -/
noncomputable abbrev base {l : ℕ} (z : S.Planes l) : S.Base := piB S.FI l z.1

/-- (D) `log Jac(A_a(h, Y)|_F)`: the logarithm of the factor by which the transport along `h`
changes the Hodge volume of the plane `z = (Y, F)` -/
noncomputable abbrev logJacB {l : ℕ} (h : SL(2, ℝ)) (z : S.Planes l) : ℝ := c S.FI l h z.1

/-- (D) `log ‖⋀^l A_a(h, Y)|_{⋀^l B}‖`, in the Hodge norm; `cocB` is the matrix of the
Kontsevich–Zorich cocycle on `B` in Hodge-orthonormal frames, and `extNormSq l` the square of the
norm of the `l`-th exterior power -/
noncomputable def logNormB (l : ℕ) (h : SL(2, ℝ)) (Y : S.Base) : ℝ :=
  Real.log (extNormSq l (cocB S.FI h Y)) / 2

/-- (D) the loci `N ∈ 𝒜_M`: the empty set and the affine invariant loci that do not contain `M`
(tex 465–468, 876–878), for the family of loci of the surface model: those of the paper if the model
has no family of its own, and for `S.unlabelled hf` (`Setting.mem_loci_unlabelled`) -/
abbrev Loci := S.P.𝔐.excludedLoci S.x₀

/-- (D) the regularized height `f_N` of Lemma 2.1 -/
noncomputable abbrev ht (a : S.Loci) : unitAreaLocus S.P.A → ℝ≥0∞ :=
  S.P.𝔐.height S.hg S.hκ a.1

theorem ht_reg (a : S.Loci) : IsRegularHeight a.1 (S.ht a) :=
  haveI := S.coverFacts
  S.P.𝔐.isRegularHeight_height S.hg S.hκ (a.2.imp id And.left)

/-- the empty locus -/
def loc₀ : S.Loci := ⟨∅, Or.inl rfl⟩

/-- (D) **the measures `ρ` of Section 4** (tex 1306–1312): a `U`-invariant probability measure on
the finite cover `M̃ / Γ` with (4.1), `sup_i ∫ f_N dρ_i < ∞` for every `N ∈ 𝒜_M`, where
`ρ_i = (a_{-i})_* ρ`.  `Cb N` is a bound for `N`; the constants of the lemmas depend on `Cb` and not
on `ρ`.  For the loci of the paper: `Setting.law_unlabelled_iff`. -/
structure Law (Cb : S.Loci → ℝ≥0∞) (ρ : Measure S.Base) : Prop where
  prob : IsProbabilityMeasure ρ
  uInv : ∀ t : ℝ, ρ.map (fun x => SL2.uSL t • x) = ρ
  height : ∀ (i : ℕ) (a : S.Loci),
    ∫⁻ x, S.ht a (S.pr x) ∂(ρ.map fun x => SL2.aSL (-(i : ℝ)) • x) ≤ Cb a

/-- the earlier measures `ρ_i = (a_{-i})_* ρ` satisfy the same bounds -/
theorem Law.earlier {S : Setting g κ} {Cb : S.Loci → ℝ≥0∞} {ρ : Measure S.Base} (h : S.Law Cb ρ)
    (i : ℕ) : S.Law Cb (ρ.map fun x => SL2.aSL (-(i : ℝ)) • x) where
  prob := (Measure.isProbabilityMeasure_map_iff
    (continuous_const_smul _).measurable.aemeasurable).2 h.prob
  uInv := map_bwd_uInv ρ h.uInv i
  height := map_bwd_heights ρ S.ht Cb h.height i

theorem hdec : BackwardMoments.HasErgodicDecomposition g κ S.P.A SL2.upperTriangular :=
  haveI := S.coverFacts
  ErgodicDecompositionP.hasErgodicDecomposition_upperTriangular (A := S.P.A) S.hg S.hκ S.P.𝔐

theorem hdich : BackwardMoments.SupportDichotomy g κ S.P.A S.P.𝔐 S.x₀ :=
  Sat6.supportDichotomy_of_cover S.T.cover S.x₀ S.μ S.hμ.affine S.hμ.ergodic S.hμ.support

theorem huniq : BackwardMoments.AffineUnique g κ S.P.A S.x₀ S.μ :=
  Sat15.affineUnique S.x₀ S.μ S.hμ.affine S.hμ.ergodic S.hμ.support

/-- the bottom Oseledets spaces, from the multiplicative ergodic theorem -/
noncomputable def osel (b : ℕ) (hb : 2 * b ≤ S.dimB) : OseledetsInput S.I b :=
  Sat6.oseledetsInput_of_met S.T.hMET S.I S.hμ.affine
    (Sat6.bSpectrum_of_rates S.I S.hμ.affine) b hb

/-- the growth cocycle of the bundle of `l`-planes, with the heights -/
noncomputable abbrev gs (l : ℕ) : GrowthSetup (S.Planes l) S.Loci :=
  bGrowthSetup S.FI l (fun a => a.1) S.ht S.ht_reg S.loc₀

/-- the rate `Λ_b` in every degree (proof of Lemma 4.2, last part, tex 1500–1516) -/
theorem hrate : ∀ b ≤ S.dimB, ∀ ν : Measure (S.Planes b), IsProbabilityMeasure ν →
    (∀ t : ℝ, ν.map (fun z => SL2.uSL t • z) = ν) → ν.map (fun z => SL2.aSL 1 • z) = ν →
    (∀ a, ν {z | (S.gs b).f a z = ∞} = 0) →
    ∀ᵐ z ∂ν, Tendsto (fun n : ℕ => (S.gs b).c (SL2.aSL n) z / n) atTop (𝓝 (S.Λ b)) := by
  have := S.coverFacts
  exact hrate_all_of_oseledets S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support S.hdec
    S.hdich S.huniq S.ht S.ht_reg S.loc₀ S.osel

/-! ### Lemma 4.1 -/

/-- the case `l ≤ n` of Lemma 4.1 -/
private theorem nowedge_low {l : ℕ} (hl : 2 * l ≤ S.dimB) :
    ∀ᵐ x ∂S.μ, ∀ z : S.Planes l, proj S.FI l z.1 = x →
      ¬ ∀ᵐ s ∂(volume : Measure ℝ),
        ¬ Tendsto (fun j : ℕ => S.logJacB (SL2.aSL j) (SL2.uSL s • z) / j) atTop (𝓝 (S.Λ l)) := by
  have hd : S.dimB = S.I.G.V.N - 2 := rfl
  set O := S.osel l hl with hO
  set H := S.I.hullSetup S.hμ.affine with hH
  have h1 := H.ae_ae_uSL_mem (E := {x | ∀ z : S.Planes l, proj S.FI l z.1 = x →
      ((frame S.FI l z).transpose * S.I.G.V.Jb * O.Q x).det ≠ 0 →
      Tendsto (fun j : ℕ => c S.FI l (SL2.aSL j) z.1 / j) atTop (𝓝 (S.I.Λ l))})
      (hosel_of_oseledets S.I S.FI l (by omega) O)
  have h2 := H.no_bad_plane_ae hl O.Q O.measurable_Q O.iso O.inj O.ae_E O.equiv
  filter_upwards [h1, h2] with x hx1 hx2 z hz hbad
  refine hx2 (frame S.FI l z) (frame_injective S.FI l (by omega) z) ?_
  filter_upwards [hx1, hbad] with s hs hb
  by_contra hdet
  refine hb (hs (SL2.uSL s • z) ?_ ?_)
  · change proj S.FI l (SL2.uSL s • z.1) = _
    rw [proj_smul, hz]
  · obtain ⟨c', hc', hF⟩ := frame_smul S.FI l (SL2.uSL s) z
    rw [hz] at hF
    have hsymp : (S.I.G.balCocycle (SL2.uSL s) x).transpose * S.I.G.V.Jb *
        S.I.G.balCocycle (SL2.uSL s) x = S.I.G.V.Jb := S.I.G.balCocycle_symp _ _
    have hdA : IsUnit (S.I.G.balCocycle (SL2.uSL s) x).det := H.A_det (SL2.uSL s) x
    have e : (frame S.FI l (SL2.uSL s • z)).transpose * S.I.G.V.Jb * O.Q (SL2.uSL s • x) =
        c'.transpose * ((frame S.FI l z).transpose * S.I.G.V.Jb * H.orb O.Q s x) := by
      have e1 : S.I.G.balCocycle (SL2.uSL s) x * H.orb O.Q s x = O.Q (SL2.uSL s • x) := by
        change S.I.G.balCocycle (SL2.uSL s) x * ((S.I.G.balCocycle (SL2.uSL s) x)⁻¹ *
          O.Q (SL2.uSL s • x)) = _
        rw [Matrix.mul_nonsing_inv_cancel_left _ _ hdA]
      rw [hF, ← e1, Matrix.transpose_mul, Matrix.transpose_mul]
      conv_rhs => rw [← hsymp]
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero hc'.ne_zero hdet

/-- **Lemma 4.1** (tex 1325–1337), in every degree `1 ≤ l ≤ 2n = dim B`.

"Write `A_l = ⋀^l A_a` on `⋀^l B`, and let `L_l(X)` be the sum of the forward Oseledets spaces of
this bundle strictly below the top exponent `Λ_l`.  Define
`I_l(X) = {v : A_l(u_s, X) v ∈ L_l(u_s X) for a.e. s ∈ ℝ}`.  For `μ`-almost every `X` and every
`1 ≤ l ≤ 2n`, the space `I_l(X)` contains no nonzero simple wedge."

A nonzero simple wedge is given by an `l`-plane `z = (X, F)` of `B` and a factor.  By the
multiplicative ergodic theorem it lies in `L_l(X)` exactly when its forward growth rate is less than
`Λ_l`; `logJacB (a_j) z` is `log ‖A_l(a_j, X) v‖ - log ‖v‖`, `v` the wedge of `F`.  So "the wedge of
`F` is in `I_l(X)`" reads: for almost every `s` there is `Λ' < Λ_l` with
`log Jac(A(a_j, u_s X)|_{u_s F}) ≤ j Λ'` for all large `j`.  The lemma says that this is false for
almost every `X` and all planes `F` over `X` (over all points of `M̃ / Γ` above `X`) at once. -/
theorem lemma_4_1 : ∀ᵐ X ∂S.μ, ∀ l : ℕ, 1 ≤ l → l ≤ S.dimB → ∀ z : S.Planes l,
    proj S.FI l z.1 = X →
      ¬ ∀ᵐ s ∂(volume : Measure ℝ), ∃ Λ' < S.Λ l, ∀ᶠ j : ℕ in atTop,
        S.logJacB (SL2.aSL j) (SL2.uSL s • z) ≤ j * Λ' := by
  have hprob := S.isProb
  -- `growth < Λ` excludes `growth → Λ`
  have hex : ∀ (l : ℕ) (w : S.Planes l), (∃ Λ' < S.Λ l, ∀ᶠ j : ℕ in atTop,
      S.logJacB (SL2.aSL j) w ≤ j * Λ') →
      ¬ Tendsto (fun j : ℕ => S.logJacB (SL2.aSL j) w / j) atTop (𝓝 (S.Λ l)) := by
    rintro l w ⟨Λ', hΛ', h⟩ ht
    refine absurd (le_of_tendsto ht ?_) (not_le.2 hΛ')
    filter_upwards [h, eventually_gt_atTop 0] with j hj hj0
    rw [div_le_iff₀ (by exact_mod_cast hj0), mul_comm]
    exact hj
  have hall : ∀ᵐ X ∂S.μ, ∀ l : ℕ, 2 * l ≤ S.dimB → ∀ z : S.Planes l, proj S.FI l z.1 = X →
      ¬ ∀ᵐ s ∂(volume : Measure ℝ),
        ¬ Tendsto (fun j : ℕ => S.logJacB (SL2.aSL j) (SL2.uSL s • z) / j) atTop
          (𝓝 (S.Λ l)) := by
    refine ae_all_iff.2 fun l => ?_
    by_cases hl : 2 * l ≤ S.dimB
    · exact (S.nowedge_low hl).mono fun x hx _ => hx
    · exact ae_of_all _ fun x h => absurd h hl
  filter_upwards [hall] with X hX l _ hl z hz hbad
  by_cases h2 : 2 * l ≤ S.dimB
  · exact hX l h2 z hz (hbad.mono fun s hs => hex l _ hs)
  · -- the symplectic complement
    have hd : S.dimB = S.I.G.V.N - 2 := rfl
    have hl' : 2 * (S.dimB - l) ≤ S.dimB := by omega
    have hproj : proj S.FI (S.dimB - l) (perpB S.FI l z).1 = X := by
      have : piB S.FI _ (perpB S.FI l z).1 = piB S.FI l z.1 := piB_ofFrame S.FI _ _ _ _
      calc proj S.FI (S.dimB - l) (perpB S.FI l z).1
          = proj S.FI 0 (piB S.FI _ (perpB S.FI l z).1) := rfl
        _ = proj S.FI l z.1 := by rw [this, proj_piB]
        _ = X := hz
    have hc : ∀ (h : SL(2, ℝ)), S.logJacB h (perpB S.FI l z) = S.logJacB h z := fun h =>
      PlaneBundle.c_perp (by have := hl; omega)
        (stratumPlaneBundle S.FI l (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀ hl)
        (stratumPlaneBundle S.FI (S.I.G.V.N - 2 - l) (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀
          (Nat.sub_le _ _)) rfl (perpB S.FI l) (fun z => piB_ofFrame S.FI _ _ _ _)
        (perpB_orth S.FI l hl) h z
    have hc' : ∀ (s : ℝ) (j : ℕ), S.logJacB (SL2.aSL j) (SL2.uSL s • perpB S.FI l z) =
        S.logJacB (SL2.aSL j) (SL2.uSL s • z) := fun s j => by
      have e1 := c_mul S.FI (S.dimB - l) (SL2.aSL j) (SL2.uSL s) (perpB S.FI l z).1
      have e2 := c_mul S.FI l (SL2.aSL j) (SL2.uSL s) z.1
      have h1 := hc (SL2.aSL j * SL2.uSL s)
      have h3 := hc (SL2.uSL s)
      change c S.FI _ _ _ = c S.FI _ _ _ at h1 h3
      change c S.FI _ (SL2.aSL j) (SL2.uSL s • (perpB S.FI l z).1) =
        c S.FI _ (SL2.aSL j) (SL2.uSL s • z.1)
      linarith
    refine hX (S.dimB - l) hl' (perpB S.FI l z) hproj (hbad.mono fun s hs => ?_)
    have h3 := hex l _ hs
    simp only [hc']
    rwa [show S.Λ (S.dimB - l) = S.Λ l from S.I.Λ_symm hl]

/-! ### Lemma 4.2 -/

/-- **Lemma 4.2 (Uniform growth)** (tex 1385–1412).  Let `1 ≤ l ≤ 2n`, `ε > 0`, and let `Cb` be
bounds as in (4.1).  There are `C` and `c > 0` such that for **all** measures `ρ` with the bounds
`Cb` (`Law`), all `i ≥ 0` and all integers `N ≥ 1`, with `ρ_i = (a_{-i})_* ρ`:

1. (4.2), `Y ∼ ρ_i`: `|log ‖⋀^l A(a_{-N}, Y)|_{⋀^l B}‖ - N Λ_l| ≤ ε N` outside a set of probability
   at most `C e^{-cN}`;
2. (4.3): for every `U`-invariant lift `σ` of `ρ_i` to `l`-planes `F ⊂ B`,
   `|log Jac(A(a_{-N}, Y)|_F) + N Λ_l| ≤ ε N` outside a set of `σ`-probability at most `C e^{-cN}`;
3. the forward estimate: for **every** probability measure `σ` on the `l`-planes over `ρ_{i+N}` (the
   plane is chosen in any way, no invariance), and an independent uniform `s ∈ [-1, 1]`, the
   logarithmic Jacobian of `a_N u_s` on the plane is within `ε N` of `N Λ_l` outside probability at
   most `C e^{-cN}`.

The constants do not depend on `i`, `N`, the lift, or `ρ` ("for fixed `ρ` and its height bounds").
The remark on nested flags ("subtraction gives the corresponding quotient estimates") is
`Setting.lemma_4_2_quotient` (`Statements/Sec04_Lemma42_Quotients.lean`). -/
theorem lemma_4_2 {l : ℕ} (hl : l ≤ S.dimB) {ε : ℝ} (hε : 0 < ε) (Cb : S.Loci → ℝ≥0∞)
    (hCb : ∀ a, Cb a ≠ ∞) :
    ∃ C c : ℝ, 0 < c ∧ ∀ ρ : Measure S.Base, S.Law Cb ρ → ∀ i N : ℕ, 1 ≤ N →
      (ρ.map fun x => SL2.aSL (-(i : ℝ)) • x).real
          {Y | ε * N < |S.logNormB l (SL2.aSL (-(N : ℝ))) Y - N * S.Λ l|} ≤
        C * Real.exp (-c * N) ∧
      (∀ σ : Measure (S.Planes l), IsProbabilityMeasure σ →
        (∀ t : ℝ, σ.map (fun z => SL2.uSL t • z) = σ) →
        σ.map S.base = ρ.map (fun x => SL2.aSL (-(i : ℝ)) • x) →
        σ.real {z | ε * N < |S.logJacB (SL2.aSL (-(N : ℝ))) z + N * S.Λ l|} ≤
          C * Real.exp (-c * N)) ∧
      ∀ σ : Measure (S.Planes l), IsProbabilityMeasure σ →
        σ.map S.base = ρ.map (fun x => SL2.aSL (-((i + N : ℕ) : ℝ)) • x) →
        (unifShear.prod σ).real {p : ℝ × S.Planes l |
            ε * N < |S.logJacB (SL2.aSL N * SL2.uSL p.1) p.2 - N * S.Λ l|} ≤
          C * Real.exp (-c * N) := by
  obtain ⟨C₁, c₁, hc₁, h₁⟩ := growth_norm_stratum S.FI l (fun a : S.Loci => a.1) S.ht S.ht_reg
    S.loc₀ hl (S.Λ l) (S.hrate l hl) hε Cb hCb
  obtain ⟨C₂, c₂, hc₂, h₂⟩ := growth_jac_stratum S.FI l (fun a : S.Loci => a.1) S.ht S.ht_reg
    S.loc₀ hl (S.Λ l) (S.hrate l hl) hε Cb hCb
  obtain ⟨C₃, c₃, hc₃, h₃⟩ := (S.gs l).growth_single_shear (S.Λ l) (S.hrate l hl) hε Cb hCb
  have hmono : ∀ {C' c' : ℝ} (N : ℕ), C' ≤ max (max C₁ C₂) (max C₃ 0) →
      min c₁ (min c₂ c₃) ≤ c' → C' * Real.exp (-c' * N) ≤
        max (max C₁ C₂) (max C₃ 0) * Real.exp (-(min c₁ (min c₂ c₃)) * N) := by
    intro C' c' N h1 h2
    have h3 : (0 : ℝ) ≤ max (max C₁ C₂) (max C₃ 0) :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le h3
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  refine ⟨max (max C₁ C₂) (max C₃ 0), min c₁ (min c₂ c₃), lt_min hc₁ (lt_min hc₂ hc₃),
    fun ρ hρ i N _ => ⟨?_, fun σ hσ hσU hσρ => ?_, fun σ hσ hσρ => ?_⟩⟩
  · have hi := hρ.earlier i
    exact (h₁ N _ hi.prob hi.uInv hi.height).trans
      (hmono N ((le_max_left _ _).trans (le_max_left _ _)) (min_le_left _ _))
  · have hi := hρ.earlier i
    exact (h₂ N _ hi.prob hi.height σ hσ hσU hσρ).trans
      (hmono N ((le_max_right _ _).trans (le_max_left _ _))
        ((min_le_right _ _).trans (min_le_left _ _)))
  · have hp := hρ.prob
    refine (h₃ N σ hσ ?_).trans (hmono N ((le_max_left _ _).trans (le_max_right _ _))
      ((min_le_right _ _).trans (min_le_right _ _)))
    exact (stratumPlaneBundle S.FI l (fun a : S.Loci => a.1) S.ht S.ht_reg S.loc₀
      hl).admissible_of_base Cb ρ hρ.uInv hρ.height σ (Nat.le_add_left N i) hσρ

end Setting

end Sat21
end RationalBilliards
