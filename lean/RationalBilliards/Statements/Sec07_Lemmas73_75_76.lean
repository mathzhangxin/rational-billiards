/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec09_Lemma92
import RationalBilliards.Sec07_Leaves.GenericCompactGraph

/-!
# Lemma 7.3 (no diagonal stabilizer), Lemma 7.5 (generic pairs), Lemma 7.6 (finite list)

For every orbit closure of every stratum (`Setting`) and every measure `ν` with the hypotheses of
Theorem 1.10 (`Setting.Initial`), with no further premise:

* `Setting.trR`: the relative translation `R_z`, `z ∈ K`, on `M` (tex 2255–2270);
* `Setting.lemma_7_3` (tex 2275–2278); `Setting.lemma_7_5` (tex 2307–2311);
* `Setting.Qη`: the plane `Q = K ⊖ S(η)` of Definition 7.4; `Setting.lemma_7_6` (tex 2320–2328).

The labels are the values of any labelling `lab` of `ν` (`IsLabelling`, Definition 2.4; one exists,
`Setting.exists_stageData`).  Lemma 7.3 and the last assertions of Lemmas 7.5 and 7.6 are about
exceptional labels, which do not exist by Theorem 1.10: the paper argues by contradiction.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal MatrixGroups BoundedContinuousFunction

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10 BackwardMoments

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} (S : Setting g κ)

/-- the relative translations on `M` with their joint continuity -/
noncomputable def relJ : S.I.G.RelTransJoint := S.T.J S.hg S.hκ S.hμ.affine S.hμ.ergodic

/-- (D) **the relative translation `R_z` on `M`** (tex 2255–2270): on complete leaves over the
single-branch points it is induced by the translation of the first row by `z ∈ K` on the marked
cover (`trR_pr`); elsewhere it is extended as a Borel map ("extending the action measurably outside
its open domain", tex 2340). -/
noncomputable def trR (z : S.I.G.V.K) (x : unitAreaLocus S.P.A) : unitAreaLocus S.P.A :=
  S.relJ.map (z, x)

theorem trR_pr (z : S.I.G.V.K) {p : S.I.G.Mt} (hp : S.I.G.comp p ∈ S.I.G.completeC)
    (hΩ : S.I.G.pr p ∈ S.I.G.Ωs) : S.trR z (S.I.G.pr p) = S.I.G.pr (S.I.G.Rw z p) :=
  S.relJ.descend z p hp hΩ

/-- the data of the list model of Lemma 7.6 on `M`: isometric Euclidean coordinates of `K` -/
noncomputable def listIn : S.I.RelModelIn :=
  S.I.relModelInOf S.i7 S.deckPerm S.hμ.affine S.hμ.ergodic S.relJ

variable {S} {ν : Measure (unitAreaLocus S.P.A)}

/-- almost every exceptional label has the properties used in Section 7: it is `U`-invariant, almost
every point of it is good and on complete leaves, and its backward averages tend to `μ`
(Corollary 4.5) -/
theorem ae_labelFacts (h : S.Initial ν) {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    (hlab : IsLabelling ν lab) :
    ∀ᵐ x ∂ν, IsExceptional id S.μ (lab x) → S.I.LabelFacts (lab x) := by
  have := S.coverFacts
  have := h.prob
  exact Sat10Rel.ae_labelFacts ν h.uInv h.ae_good h.ae_complete hlab
    (S.I.ae_label_backward_generic_Cb S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic S.hμ.support
      S.hdich S.huniq S.hmb ν h.carried h.uInv h.height lab hlab)

/-- **Lemma 7.3 (No diagonal stabilizer)** (tex 2275–2278): "For almost every remaining label `η`,
the stabilizer of `η` among the maps `a_q R_w` contains no element with `q ≠ 0`."

"Remaining": "From now on we discard the labels that project to the affine measure" (tex 2273), so
`η` is exceptional.

**Vacuity.**  By Theorem 1.10 (`Setting.theorem_1_10`) `ν = μ`, and almost no label of `ν` is
exceptional (`Setting.Initial.ae_not_exceptional`, `Statements/Sec02_NoExceptionalLabel.lean`): so
in the end the lemma speaks of no label.  This is how the paper argues: the exceptional labels are
studied in order to refute them.  The proof here does not use Theorem 1.10. -/
theorem lemma_7_3 (h : S.Initial ν) {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    (hlab : IsLabelling ν lab) : ∀ᵐ x ∂ν, IsExceptional id S.μ (lab x) →
      ∀ (q : ℝ) (w : S.I.G.V.K),
        (lab x).map (fun y => SL2.aSL q • S.trR w y) = lab x → q = 0 := by
  filter_upwards [ae_labelFacts h hlab, hlab.2] with x h1 h2 hexc q w hq
  have := h2.1
  have hq' := S.I.q_eq_zero_of_map_eq S.deckPerm S.hμ.affine S.hμ.ergodic S.relJ S.listIn.eK
    (lab x) (h1 hexc) q (S.listIn.eK.symm w)
  rw [S.listIn.eK.apply_symm_apply] at hq'
  exact hq' hq

/-- Lemma 7.5 at a label whose points are good and on complete leaves -/
theorem genericPair {η : Measure (unitAreaLocus S.P.A)} [IsProbabilityMeasure η]
    (hgood : ∀ᵐ x ∂η, x ∈ S.I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : S.I.G.Mt, S.I.G.pr p = x → S.I.G.comp p ∈ S.I.G.completeC)
    {p : S.I.G.Mt} (hp : S.I.G.comp p ∈ S.I.G.completeC) (hΩ : S.I.G.pr p ∈ S.I.G.Ωs) (q : ℝ)
    (z : S.I.G.V.K) (h1 : IsPositiveGeneric η (S.I.G.pr p))
    (h2 : IsPositiveGeneric η (S.I.G.pr (SL2.aSL q • S.I.G.Rw z p))) :
    η.map (fun x => SL2.aSL q • S.trR z x) = η :=
  S.I.map_eq_of_genericPair_diag (S.relJ.toDomain z) z.2 q η
    (S.I.ae_mem_D (S.relJ.toDomain z) η hgood hC) hp hΩ h1 h2

/-- a translation that stabilizes the label on `M` lies in the closed stabilizer of Definition 7.4
-/
theorem mem_relStabGroup_of_map {η : Measure (unitAreaLocus S.P.A)} [IsProbabilityMeasure η]
    (hgood : ∀ᵐ x ∂η, x ∈ S.I.G.good)
    (hC : ∀ᵐ x ∂η, ∀ p : S.I.G.Mt, S.I.G.pr p = x → S.I.G.comp p ∈ S.I.G.completeC)
    {z : S.I.G.V.K} (h : η.map (fun x => SL2.aSL 0 • S.trR z x) = η) :
    (z : Fin S.I.G.V.dV → ℝ) ∈ S.I.relStabGroup η := by
  simp only [SL2.aSL_zero, one_smul] at h
  exact S.I.mem_relStabGroup_of_map_eq S.deckPerm S.relJ η hgood hC z h

/-- **Lemma 7.5 (Generic pairs)** (tex 2307–2311): "If two positive-time generic points of the same
label are related by `a_q R_z`, then this element stabilizes the label. In particular `q = 0`, by
Lemma 7.3. This holds also for parameters chosen after the pair."

For almost every label `η`: for all points `p` of complete leaves over single-branch points (almost
every point is of this kind) and all `q ∈ ℝ`, `z ∈ K`, if `p` and `a_q R_z p` project to
positive-time generic points of `η`, then `(a_q R_z)_* η = η`; and if `η` is exceptional, then
`q = 0`, and `z` is in the closed stabilizer of Definition 7.4.  The null set of labels does not
depend on `p`, `q`, `z`.

**Vacuity.**  By Theorem 1.10 (`Setting.theorem_1_10`) `ν = μ`, and almost no label of `ν` is
exceptional (`Setting.Initial.ae_not_exceptional`, `Statements/Sec02_NoExceptionalLabel.lean`): so
in the end the second assertion, on exceptional labels, speaks of no label; the first one has
content.  This is how the paper argues: the exceptional labels are studied in order to refute them.
The proof here does not use Theorem 1.10. -/
theorem lemma_7_5 (h : S.Initial ν) {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    (hlab : IsLabelling ν lab) : ∀ᵐ x ∂ν, ∀ p : S.I.G.Mt, S.I.G.comp p ∈ S.I.G.completeC →
      S.I.G.pr p ∈ S.I.G.Ωs → ∀ (q : ℝ) (z : S.I.G.V.K),
      IsPositiveGeneric (lab x) (S.I.G.pr p) →
      IsPositiveGeneric (lab x) (S.I.G.pr (SL2.aSL q • S.I.G.Rw z p)) →
      (lab x).map (fun y => SL2.aSL q • S.trR z y) = lab x ∧
      (IsExceptional id S.μ (lab x) →
        q = 0 ∧ (z : Fin S.I.G.V.dV → ℝ) ∈ S.I.relStabGroup (lab x)) := by
  have := h.prob
  have hbind := eq_bind_of_isLabel ν h.uInv lab hlab.2
  filter_upwards [lemma_7_3 h hlab, hlab.2, ae_ae_of_bind ν lab hlab.1 hbind h.ae_good,
    ae_ae_of_bind ν lab hlab.1 hbind h.ae_complete] with x h1 h2 h3 h4 p hp hΩ q z g1 g2
  have := h2.1
  have key := genericPair h3 h4 hp hΩ q z g1 g2
  refine ⟨key, fun hexc => ?_⟩
  obtain rfl := h1 hexc q z key
  exact ⟨rfl, mem_relStabGroup_of_map h3 h4 key⟩

variable (S) in
/-- (D) **`Q = K ⊖ S(η)`**, "the orthogonal complement in fixed Euclidean coordinates"
(Definition 7.4, tex 2295–2299) -/
def Qη (η : Measure (unitAreaLocus S.P.A)) : Set S.I.G.V.K :=
  {z | ∀ v ∈ S.I.relStab η, v ⬝ᵥ (z : Fin S.I.G.V.dV → ℝ) = 0}

theorem mem_Qη_iff {η : Measure (unitAreaLocus S.P.A)} {w} :
    S.listIn.eK w ∈ S.Qη η ↔ w ∈ (S.I.SK S.listIn.eK η)ᗮ := by
  rw [S.listIn.mem_orth_iff η w]
  constructor
  · intro h v _ hv
    rw [real_inner_comm, EuclideanSpace.inner_toLp_toLp]
    simpa using h v hv
  · intro h v hv
    have h1 := h v (S.I.relStab_le_K η hv) hv
    rw [real_inner_comm, EuclideanSpace.inner_toLp_toLp] at h1
    simpa using h1

/-- **Lemma 7.6 (A finite list of relative displacements)** (tex 2320–2328): "Take a compact set of
generic points with their exceptional labels `η` and planes `S(η)`. Suppose that paired points have
the same label, and that a parameter `(q, z)` lies in a fixed compact set with `z ∈ Q`. Assume that,
as the comparison errors tend to zero, every limiting pair satisfies `Y' = a_q R_z Y` in limiting
coordinates. Then for every `ζ > 0`, at sufficiently small errors and for each fixed label, all
possible parameters are within `ζ` of a list of at most `M₀` pairs `(0, z_i)` with `z_i ∈ Q`. The
bound `M₀` is independent of `ζ`."

* `F` is the set of the generic points: it has full measure for `ν`.
* `P ⊂ F` is the compact set of points, with exceptional labels; "with their labels and planes": the
  label depends continuously on the point of `P` (weak convergence), and `s = dim S(η)` is constant
  on `P` ("We may always restrict to one positive set of labels of fixed `s`", tex 2304).  That the
  planes then vary continuously is proved.  Such sets exist by Lusin's theorem.
* `𝓔` is the set of experiments and `l` a filter on it: the comparison errors tend to zero along
  `l`.
* `W e` is the set of the possible `(Y, Y', q, z)` in the experiment `e`: `Y, Y' ∈ P` have the same
  label, `(q, z)` lies in the compact set `B`, and `z ∈ Q(η)`.
* `hlim` is the assumption on the limiting pairs, on `M`.

Difference: none in the assertion; it is stated on `M`, not in charts.

**Vacuity.**  By Theorem 1.10 (`Setting.theorem_1_10`) `ν = μ`, and almost no label of `ν` is
exceptional (`Setting.Initial.ae_not_exceptional`, `Statements/Sec02_NoExceptionalLabel.lean`): so
in the end the only sets `P` of the lemma are null sets.  This is how the paper argues: the
exceptional labels are studied in order to refute them.  The proof here does not use
Theorem 1.10. -/
theorem lemma_7_6 (h : S.Initial ν) {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    (hlab : IsLabelling ν lab) : ∃ F : Set (unitAreaLocus S.P.A), (∀ᵐ x ∂ν, x ∈ F) ∧
      ∀ P ⊆ F, IsCompact P → (∀ x ∈ P, IsExceptional id S.μ (lab x)) →
      (∀ f : unitAreaLocus S.P.A →ᵇ ℝ, ContinuousOn (fun x => ∫ y, f y ∂(lab x)) P) →
      ∀ s : ℕ, (∀ x ∈ P, Module.finrank ℝ (S.I.relStab (lab x)) = s) →
      ∀ B : Set (ℝ × S.I.G.V.K), IsCompact B →
      ∀ {𝓔 : Type} (l : Filter 𝓔) [l.IsCountablyGenerated]
        (W : 𝓔 → Set (unitAreaLocus S.P.A × unitAreaLocus S.P.A × ℝ × S.I.G.V.K)),
      (∀ e, ∀ w ∈ W e, w.1 ∈ P ∧ w.2.1 ∈ P ∧ lab w.2.1 = lab w.1 ∧ w.2.2 ∈ B ∧
        w.2.2.2 ∈ S.Qη (lab w.1)) →
      (∀ (e : ℕ → 𝓔) (w : ℕ → unitAreaLocus S.P.A × unitAreaLocus S.P.A × ℝ × S.I.G.V.K)
        (Y Y' : unitAreaLocus S.P.A) (q : ℝ) (z : S.I.G.V.K), Tendsto e atTop l →
        (∀ i, w i ∈ W (e i)) → Tendsto w atTop (𝓝 (Y, Y', q, z)) →
        Y' = SL2.aSL q • S.trR z Y) →
      ∃ M₀ : ℕ, ∀ ζ : ℝ, 0 < ζ → ∀ᶠ e in l, ∀ η : Measure (unitAreaLocus S.P.A),
        ∃ L : Finset S.I.G.V.K, L.card ≤ M₀ ∧ (∀ z ∈ L, z ∈ S.Qη η) ∧
          ∀ w ∈ W e, lab w.1 = η → ∃ z ∈ L, dist w.2.2 ((0 : ℝ), z) < ζ := by
  classical
  have := h.prob
  have hPol := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ) (A := S.P.A)
  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (unitAreaLocus S.P.A)
  refine ⟨{x | IsLabel (lab x) x ∧ x ∈ S.I.G.good ∧
    (∀ p : S.I.G.Mt, S.I.G.pr p = x → S.I.G.comp p ∈ S.I.G.completeC) ∧
    (IsExceptional id S.μ (lab x) → S.I.LabelFacts (lab x))}, ?_, ?_⟩
  · filter_upwards [hlab.2, h.ae_good, h.ae_complete, ae_labelFacts h hlab] with x a b c d
    exact ⟨a, b, c, d⟩
  intro P hPF hP hexc hcont s hs B hB 𝓔 l _ W hW hlim
  let F := S.listIn
  let lb := Sat10Rel.labPM lab
  have hlb : ∀ x ∈ P, (lb x : Measure (unitAreaLocus S.P.A)) = lab x := fun x hx =>
    Sat10Rel.labPM_coe (hPF hx).1.1
  have hlbc : ContinuousOn lb P := fun x hx => by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    rw [hlb x hx]
    refine (hcont f x hx).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [hlb y hy]
  have hC : IsCompact (lb '' P) := hP.image_of_continuousOn hlbc
  have hfacts : ∀ η ∈ lb '' P, S.I.LabelFacts (η : Measure (unitAreaLocus S.P.A)) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hlb x hx]; exact (hPF hx).2.2.2 (hexc x hx)
  have hdim : ∀ η ∈ lb '' P,
      Module.finrank ℝ (S.I.SK F.eK (η : Measure (unitAreaLocus S.P.A))) = s := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hlb x hx, Sat10Rel.finrank_SK F]; exact hs x hx
  let φ : ℝ × EuclideanSpace ℝ (Fin F.dk) ≃ₜ ℝ × S.I.G.V.K :=
    (Homeomorph.refl ℝ).prodCongr F.eK.toHomeomorph
  let W' : 𝓔 → ProbabilityMeasure (unitAreaLocus S.P.A) →
      Set (ℝ × EuclideanSpace ℝ (Fin F.dk)) := fun e η =>
    {p | ∃ w ∈ W e, lab w.1 = η ∧ w.2.2 = φ p}
  have hWB : ∀ e, ∀ η ∈ lb '' P, W' e η ⊆ φ ⁻¹' B := by
    rintro e _ ⟨x, hx, rfl⟩ p ⟨w, hw, -, hp⟩
    change φ p ∈ B
    rw [← hp]; exact (hW e w hw).2.2.2.1
  have hWQ : ∀ e, ∀ η ∈ lb '' P, ∀ p ∈ W' e η,
      p.2 ∈ (S.I.SK F.eK (η : Measure (unitAreaLocus S.P.A)))ᗮ := by
    rintro e _ ⟨x, hx, rfl⟩ p ⟨w, hw, hl, hp⟩
    have h1 := (hW e w hw).2.2.2.2
    rw [hl, hp] at h1
    exact mem_Qη_iff.1 h1
  -- the limiting pairs
  have hlimL : ∀ (e : ℕ → 𝓔) (η : ℕ → ProbabilityMeasure (unitAreaLocus S.P.A))
      (p : ℕ → ℝ × EuclideanSpace ℝ (Fin F.dk)) (η₀ : ProbabilityMeasure (unitAreaLocus S.P.A))
      (p₀ : ℝ × EuclideanSpace ℝ (Fin F.dk)), Tendsto e atTop l → (∀ n, η n ∈ lb '' P) →
      (∀ n, p n ∈ W' (e n) (η n)) → Tendsto η atTop (𝓝 η₀) → Tendsto p atTop (𝓝 p₀) →
      p₀.1 = 0 ∧ p₀.2 ∈ S.I.StK F.eK (η₀ : Measure (unitAreaLocus S.P.A)) := by
    intro e η p η₀ p₀ he hη hp hηl hpl
    choose w hw hwl hwp using hp
    obtain ⟨⟨Y, Y'⟩, ⟨hY, hY'⟩, ψ, hψ, hψl⟩ := (hP.prod hP).tendsto_subseq
      (x := fun n => ((w n).1, (w n).2.1)) fun n => ⟨(hW _ _ (hw n)).1, (hW _ _ (hw n)).2.1⟩
    have t1 : Tendsto (fun n => (w (ψ n)).1) atTop (𝓝 Y) := (continuous_fst.tendsto _).comp hψl
    have t2 : Tendsto (fun n => (w (ψ n)).2.1) atTop (𝓝 Y') :=
      (continuous_snd.tendsto _).comp hψl
    have l1 : Tendsto (fun n => lb (w (ψ n)).1) atTop (𝓝 (lb Y)) := (hlbc Y hY).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨t1, Eventually.of_forall fun n => (hW _ _ (hw _)).1⟩)
    have l2 : Tendsto (fun n => lb (w (ψ n)).2.1) atTop (𝓝 (lb Y')) := (hlbc Y' hY').tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨t2, Eventually.of_forall fun n => (hW _ _ (hw _)).2.1⟩)
    have e1 : ∀ n, lb (w n).1 = η n := fun n => Subtype.ext
      ((hlb _ (hW _ _ (hw n)).1).trans (hwl n))
    have e2 : ∀ n, lb (w n).2.1 = η n := fun n => Subtype.ext
      ((hlb _ (hW _ _ (hw n)).2.1).trans ((hW _ _ (hw n)).2.2.1.trans (hwl n)))
    simp only [e1] at l1
    simp only [e2] at l2
    have g1 : lb Y = η₀ := tendsto_nhds_unique l1 (hηl.comp hψ.tendsto_atTop)
    have g2 : lb Y' = η₀ := tendsto_nhds_unique l2 (hηl.comp hψ.tendsto_atTop)
    have hrel := hlim (e ∘ ψ) (w ∘ ψ) Y Y' (φ p₀).1 (φ p₀).2 (he.comp hψ.tendsto_atTop)
      (fun n => hw _) (by
        refine t1.prodMk_nhds (t2.prodMk_nhds ?_)
        have h1 : Tendsto (fun n => φ (p (ψ n))) atTop (𝓝 (φ p₀)) :=
          (φ.continuous.tendsto _).comp (hpl.comp hψ.tendsto_atTop)
        exact h1.congr fun n => (hwp _).symm)
    obtain ⟨q₀, hq₀⟩ := S.I.G.pr_surj Y (hPF hY).2.1.2
    have hc := (hPF hY).2.2.1 q₀ hq₀
    have hΩ : S.I.G.pr q₀ ∈ S.I.G.Ωs := by rw [hq₀]; exact (hPF hY).2.1.1
    have hf := hfacts _ (⟨Y, hY, rfl⟩ : lb Y ∈ lb '' P)
    rw [g1] at hf
    have a1 : IsPositiveGeneric (η₀ : Measure (unitAreaLocus S.P.A)) (S.I.G.pr q₀) := by
      rw [← g1, hlb _ hY, hq₀]; exact (hPF hY).1.2.2
    have a2 : IsPositiveGeneric (η₀ : Measure (unitAreaLocus S.P.A))
        (S.I.G.pr (SL2.aSL (φ p₀).1 • S.I.G.Rw (φ p₀).2 q₀)) := by
      rw [S.I.G.pr_smul, ← S.trR_pr _ hc hΩ, hq₀, ← hrel, ← g2, hlb _ hY']
      exact (hPF hY').1.2.2
    have key := genericPair hf.hgood hf.hC hc hΩ (φ p₀).1 (φ p₀).2 a1 a2
    have h0 : (φ p₀).1 = 0 := S.I.q_eq_zero_of_map_eq S.deckPerm S.hμ.affine S.hμ.ergodic S.relJ
      F.eK _ hf (φ p₀).1 p₀.2 key
    refine ⟨h0, ?_⟩
    rw [h0] at key
    exact mem_relStabGroup_of_map hf.hgood hf.hC key
  obtain ⟨M₀, hM⟩ := finite_list_of_displacements (R := fun w x => F.J.map (F.eK w, x))
    (S.I.measurable_relMap F.J F.eK) hC (fun η => S.I.StK F.eK η)
    (fun η hη w => S.I.mem_StK_iff_map_eq F.hdeck F.J F.eK _ (hfacts η hη).hgood (hfacts η hη).hC w)
    (fun η hη w => S.I.ae_continuousAt_relMap F.J F.eK _ (hfacts η hη).hgood (hfacts η hη).hC w)
    (fun η => S.I.SK F.eK η) (fun η _ => S.I.SK_eq_connectedComponentIn F.I7 F.eK _)
    (fun η η₀ v v₀ h1 h2 h3 h4 h5 => Sat10Rel.mem_orth_of_tendsto F (s := s)
      (fun n => hfacts _ (h1 n)) (hfacts _ h2) h3 (fun n => hdim _ (h1 n)) (hdim _ h2) h4 h5)
    l W' (φ.isCompact_preimage.2 hB) hWB hWQ hlimL
  -- the lists
  refine ⟨M₀, fun ζ hζ => ?_⟩
  set c : ℝ := ‖(F.eK : EuclideanSpace ℝ (Fin F.dk) →L[ℝ] S.I.G.V.K)‖ + 1 with hc
  have hc1 : 1 ≤ c := le_add_of_nonneg_left (ContinuousLinearMap.opNorm_nonneg _)
  have hc0 : 0 < c := one_pos.trans_le hc1
  filter_upwards [hM (ζ / c) (div_pos hζ hc0)] with e he η
  by_cases hη : ∃ w ∈ W e, lab w.1 = η
  · obtain ⟨w₀, hw₀, rfl⟩ := hη
    have hx₀ := (hW e w₀ hw₀).1
    obtain ⟨L, hL, hLQ, hcov⟩ := he (lb w₀.1) ⟨_, hx₀, rfl⟩
    refine ⟨L.image F.eK, Finset.card_image_le.trans hL, fun z hz => ?_, fun w hw hwl => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hz
      have h1 := (hLQ v hv).1
      rw [hlb _ hx₀] at h1
      exact mem_Qη_iff.2 h1
    · obtain ⟨v, hv, hd⟩ := hcov (φ.symm w.2.2)
        ⟨w, hw, by rw [hlb _ hx₀, hwl], (φ.apply_symm_apply _).symm⟩
      refine ⟨F.eK v, Finset.mem_image_of_mem _ hv, ?_⟩
      have e1 : w.2.2 = φ (φ.symm w.2.2) := (φ.apply_symm_apply _).symm
      set u := φ.symm w.2.2 with hu
      rw [Prod.dist_eq, max_lt_iff] at hd
      rw [e1, Prod.dist_eq, max_lt_iff]
      refine ⟨hd.1.trans_le (div_le_self hζ.le hc1), ?_⟩
      change dist (F.eK u.2) (F.eK v) < ζ
      rw [dist_eq_norm, ← map_sub]
      have h2 : ‖F.eK (u.2 - v)‖ ≤ c * dist u.2 v := by
        rw [dist_eq_norm]
        refine ((F.eK : EuclideanSpace ℝ (Fin F.dk) →L[ℝ] S.I.G.V.K).le_opNorm _).trans ?_
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
      refine h2.trans_lt ?_
      have h3 := mul_lt_mul_of_pos_left hd.2 hc0
      rwa [mul_div_cancel₀ _ hc0.ne'] at h3
  · exact ⟨∅, by simp, by simp, fun w hw hwl => absurd ⟨w, hw, hwl⟩ hη⟩

end Setting
end Sat21
end RationalBilliards

