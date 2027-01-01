/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.FirstRowRate

/-!
# Lemma 8.2 for the points of a stratum

`Setting.lemma_8_2` (tex 2937–3058): the finite first-row estimate, with the rate `log(N+2)/√N`, at
every positive and negative stage, for every orbit closure of every stratum and every measure with
the hypotheses of Theorem 1.10.  No record of a stage or a patch occurs in the statement.

* `StageData.hodgeDepth`: `-log D_j`, `D_j = d b_j` (5.8), in Hodge norms;
* `Setting.IsPatch`: the patches of plaque labels of Section 8.2;
* `Setting.FirstRow`: the assertion of the lemma for one plaque atlas, one patch and one depth.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10 Sat22
  Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

/-- (D) **`W_j = -log D_j`** (tex 2862), `D_j = d b_j`, `d = e^{-j}`, `b_j` the norm of the
transport `F_j/G_j → F_Y/G_Y`, `F = F_{r+1}`, `G = F_r` ((5.8), tex 1946–1957), in the Hodge norms
-/
noncomputable def StageData.hodgeDepth (D : S.StageData ν) {r : ℕ} (hr : r + 1 ≤ S.dimB) (j : ℕ)
    (Y : unitAreaLocus S.P.A) : ℝ :=
  Disc38Mesh.stageDepthP S.I S.FI (D.Fl r (Nat.le_of_succ_le hr))
    (S.I.wCan S.FI (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr)) j Y

section Patch

variable {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
  {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (D) **a patch of plaque labels** (tex 2937–2955): a Borel set `Ap` of plaque labels `a` whose
closed cubes `{x_*(a) + L U(a) z : z ∈ [0,1]^p}` lie over one compact set of `M`, in complete
leaves, inside the chart (the Borel section of the marked cover) -/
def IsPatch (At : AtlasData S.I.G lab Wst p) (Ap : Set (Code S.I.G)) : Prop :=
  MeasurableSet Ap ∧ Ap ⊆ (cubeReadD At).full ∧ ∃ Cb : Set (unitAreaLocus S.P.A), IsCompact Cb ∧
    ∀ y : (atlT At).𝒜 × (Fin p → ℝ), y.1 ∈ Ap → y.2 ∈ Icc (0 : Fin p → ℝ) 1 →
      S.I.G.pr ((atlT At).plaqueEv y) ∈ Cb

/-- (D) **the assertion of Lemma 8.2** (tex 2975–2986) for the plaque atlas `At`, the patch `Ap`,
the depths `W`, the number `B_*` and the terminal law `ρ`: with

* `H_j = patchHit At Ap j` the hits, `C_j = rowCell At N j` the cell of a hit among the `(N + 1)^p`
  equal cubes of `[0, 1)^p`;
* `rowData = (m_j, j, a_j)`, `m_j = ⌊W_J⌋ + ⌊W_j - W_J⌋` (8.4), `J` the first hit of the residue
  class of `j` modulo `⌈B_* log(N + 2)⌉`, and `R_j` drawn by **any** probability kernel `K` from
  `(m_j, j, a_j)`, so that `V_j = (m_j, j, a_j, R_j)`;

there are a constant `C` and numbers `e N j` that do not depend on the kernels, with
`N⁻¹ ∑_{j ≤ N} e N j ≤ C log(N + 2)/√N` and
`‖ℒ_{H_j}(C_j, V_j) - Unif ⊗ ℒ_{H_j}(V_j)‖_TV ≤ e N j` (`TVLe`: the supremum over events). -/
def FirstRow (ρ : Measure (unitAreaLocus S.P.A)) (At : AtlasData S.I.G lab Wst p)
    (Ap : Set (Code S.I.G)) (W : ℕ → unitAreaLocus S.P.A → ℝ) (Bst : ℝ) : Prop :=
  ∃ (e : ℕ → ℕ → ℝ≥0∞) (C : ℝ), 0 ≤ C ∧
    (∀ N : ℕ, 1 ≤ N → (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.Icc 1 N, e N j ≤
      ENNReal.ofReal (C * (Real.log (N + 2) / Real.sqrt N))) ∧
    ∀ (N j : ℕ) (𝒲 : Type) [MeasurableSpace 𝒲] (K : Kernel (ℤ × ℕ × Code S.I.G) 𝒲)
      [IsMarkovKernel K],
      TVLe (((ρ.restrict (patchHit At Ap j)).map
          fun Y => (rowCell At N j Y, rowData At W Bst Ap N j Y)) ⊗ₘ
            (K.comap Prod.snd measurable_snd))
        (((unifFin (Fin p → Fin (N + 1))).prod
          (((ρ.restrict (patchHit At Ap j)).map (rowData At W Bst Ap N j)) ⊗ₘ K)).map
            MeasurableEquiv.prodAssoc.symm) (e N j)

end Patch

/-- (D) **the conclusion of Lemma 8.2 at a stage**: the depths `W_j` of Section 8.1 exist, with
bounded error from `-log D_j` in Hodge norms at the visits to every compact set ("choose a flat
Euclidean norm on `F/G`", tex 1948–1952), and the first-row estimate holds for every patch and every
sufficiently large `B_*` -/
def FirstRowStage (D : S.StageData ν) (ρ : Measure (unitAreaLocus S.P.A)) {r : ℕ}
    (hr : r + 1 ≤ S.dimB)
    {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
    {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp →
      Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (At : AtlasData S.I.G lab Wst p) : Prop :=
  ∃ (W : ℕ → unitAreaLocus S.P.A → ℝ) (B₀ : ℝ), (∀ j, Measurable (W j)) ∧
    (∀ C₀ : Set (unitAreaLocus S.P.A), IsCompact C₀ → ∃ c : ℝ, ∀ᵐ Y ∂ρ, ∀ j : ℕ, 1 ≤ j →
      SL2.aSL (-(j : ℝ)) • Y ∈ C₀ → |W j Y - D.hodgeDepth hr j Y| ≤ c) ∧
    ∀ Bst > B₀, ∀ Ap, IsPatch At Ap → FirstRow ρ At Ap W Bst

/-- the estimate from the facts at a stage -/
theorem firstRowStage_of (h : S.Initial ν) (D : S.StageData ν) {lab} (V : VisitLab D lab)
    {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp →
      Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}
    (At : AtlasData S.I.G lab Wst p) {T : Set (Measure (unitAreaLocus S.P.A))}
    (hTm : MeasurableSet T) (h0 : ν (lab ⁻¹' T) ≠ 0)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ T → ∀ j : ℕ, LabFacts S.I lab Wst p (bwd j (lab ζ)))
    {r : ℕ} (hr : r + 1 ≤ S.dimB)
    (hX : have := h.prob; have : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩;
      ∃ Tf : FlagLabelIn S.I S.FI (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) (atlT At) ∅,
        (∀ᵐ ω ∂ν, lab ω ∈ T → ∀ j, ω ∈ Tf.H j) ∧
          ∀ δ : ℝ, δ ≤ 1 → HsecAll At (fun _ => ⊤) ν T (Tf.depth D.flag.1).L δ) :
    FirstRowStage D (stageMeas ν lab T) hr At := by
  have := S.coverFacts
  have := h.prob
  have : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  obtain ⟨Tf, hTH, hHs⟩ := hX
  have hLD := labelData_of_isLabelling ν h.uInv lab V.isLab
  obtain ⟨Cst, hCst⟩ := Sat14Disc.exists_normFun S.gd D.flag.1.2.1 Tf
  obtain ⟨W, hW⟩ := (Tf.depth D.flag.1).exists_isDepth (D.flag.1.1 _ _) (D.flag.1.1 _ _)
  obtain ⟨δ, cy, Cy, hY⟩ := Sat14Disc.exists_yperp_tail S.I S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.hmb S.FI S.osel ν h.carried h.uInv h.sys
    h.height
  obtain ⟨δ', hδ', hY'⟩ := (hY.stage lab h0).exists_le_one
  refine ⟨W, max (2 / cy.1) (3 / δ'.1), hW.flat.hW, fun C₀ hC₀ => ?_, fun Bst hB Ap hAp => ?_⟩
  · refine ⟨(Tf.depth D.flag.1).Ct + Cst C₀, ?_⟩
    filter_upwards [ae_stageMeas_of_ae ν hTH, ae_stageMeas_lab_mem ν hLD.meas hTm] with Y h1 h2 j hj
      hY
    have h3 := hW.term j hj Y (h1 h2 j)
    have h4 := (hCst C₀ hC₀ j Y (h1 h2 j) hY).1
    have h5 := (Tf.depth D.flag.1).hCt Y
    obtain ⟨p1, p2⟩ := Tf.hpos j Y (h1 h2 j)
    have h6 : D.hodgeDepth hr j Y = j - Real.log (eucl (S.I.wCan S.FI
        (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) (τB S.FI Y))) +
          hodLog S.I S.FI (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) j Y := by
      unfold StageData.hodgeDepth Disc38Mesh.stageDepthP Disc38Mesh.paperDepth hodLog
      rw [Real.log_div p1.ne' p2.ne']
      ring
    rw [h3, h6]
    have h7 : (Tf.depth D.flag.1).L.flatLog j Y = Real.log |Tf.ln
      (StageChartsV2.PlaqueAtlasT.earlyPt (atlT At) j Y).1 ⬝ᵥ flatRep S.I S.FI
        (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) j Y| := rfl
    rw [← h7] at h4
    rw [abs_le] at h4 h5 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  · obtain ⟨hAm, hfull, Cb, hCb, hbox⟩ := hAp
    obtain ⟨e, C, hC, hs, hTV⟩ := first_row_atlas S.i7 At hLD hTm hfacts Tf D.flag.1 hTH hCst
      (hHs δ'.1 hδ') hY' hW hB hAm hfull hCb hbox
    refine ⟨e, C, hC, fun N hN => ?_, fun N j 𝒲 _ K _ => (hTV N j).prod_compProd K⟩
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    refine (mul_le_mul_right (hs N hN) _).trans (le_of_eq ?_)
    have e1 : (N : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
      rw [ENNReal.ofReal_inv_of_pos hN0, ENNReal.ofReal_natCast]
    rw [e1, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h1 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.2 hN0).ne'
    have h2 : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt hN0.le).symm
    calc (N : ℝ)⁻¹ * (C * (Real.sqrt N * Real.log (N + 2)))
        = (Real.sqrt N * Real.sqrt N)⁻¹ * (C * (Real.sqrt N * Real.log (N + 2))) := by rw [← h2]
      _ = C * (Real.log (N + 2) / Real.sqrt N) := by field_simp

/-- the empty restriction -/
theorem retReg_empty {Wf : S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}
    {P : PlaqueAtlas S.I.G Wf p} : Sat11Com.RetReg P ∅ :=
  ⟨∅, ∅, isCompact_empty, isCompact_empty, empty_subset _, by simp⟩

/-- **Lemma 8.2 (Finite first-row estimate)** (tex 2937–2986): "Start with the original terminal
probability measure `ρ`.  At a hit draw any data `R_j` by a probability kernel depending only on
`(a, j, N, m_j)`.  The kernel may vary arbitrarily with `N`.  Let `ℒ_{H_j}` denote the distribution
restricted to `H_j`, with the original mass, and write `V_j = (a, j, m_j, R_j)`.  With total
variation defined by a supremum over events,
`N⁻¹ ∑_{j ≤ N} ‖ℒ_{H_j}(C_j, V_j) - Unif_N ⊗ ℒ_{H_j}(V_j)‖_TV ≪ log(N+2)/√N`."

`ν` satisfies the hypotheses of Theorem 1.10, `lab` labels `ν` and the earlier laws (it exists,
`exists_visitLab`), and `T` is a set of labels of positive mass at which the section hypothesis of
the stage holds and `dim S(η) = s`; `ρ = stageMeas ν lab T` is the law `ν` conditioned on these
labels.  The two parts are the positive stages `0 ≤ ℓ < n`, where `k = 2n - ℓ`, and the negative
stages `1 ≤ k ≤ n` of Section 7.4 (`F = F_k`, `G = F_{k-1}`).  `At` is **any** plaque atlas
(Definition 8.1) over the canonical planes of the stage, with cubes of any side; such atlases exist
for `T` (`Sat8Rel.stageAtlas`, `Sat17Disc.stageAtlasN`; see `exists_atlas`).  The assertion is
`FirstRowStage`, `FirstRow`.

Differences: the cubes are cut into `(N + 1)^p` cells and not `N^p`; the constant and the errors do
not depend on the kernels.  Neither the terminal point nor `q_j` is supplied to the kernel, as in
the paper.  The labels are not assumed exceptional and no case of Corollary 7.15 is assumed. -/
theorem lemma_8_2 [IsProbabilityMeasure ν] (h : S.Initial ν) (D : S.StageData ν) {lab} (V : VisitLab
    D lab) (s : ℕ)
    {T : Set (Measure (unitAreaLocus S.P.A))} (hTm : MeasurableSet T)
    (hTs : ∀ η ∈ T, D.dimStab η = s) (h0 : ν (lab ⁻¹' T) ≠ 0) :
    (∀ (ℓ : ℕ) (hℓ : ℓ < D.n), (∀ η ∈ T, D.SecPos ℓ η) →
      ∀ At : AtlasData S.I.G lab (Sat8Rel.stgPlane S.i7 S.gd S.FI D.Fl ν lab s ℓ)
        (1 + s + ℓ), FirstRowStage D (stageMeas ν lab T) (S.I.rkP_succ_le hℓ) At) ∧
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ D.n), (∀ η ∈ T, D.SecNeg k η) →
      ∀ At : AtlasData S.I.G lab (Sat17Disc.stgPlaneN S.i7 S.gd S.FI D.Fl ν k
        (S.I.G.V.dV - (k + 1))) (S.I.G.V.dV - (k + 1)),
        FirstRowStage D (stageMeas ν lab T) (S.I.rknP_succ_le hk1 hk) At := by
  have := S.coverFacts
  have := S.isProb
  have : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  have hrow : ∀ q : S.I.G.Mt, S.I.G.harmQ q (S.I.G.dev q).2 ≤ 1 := fun q => (S.T.hRS.harm_y q).le
  refine ⟨fun ℓ hℓ hsec At => ?_, fun k hk1 hk hsec At => ?_⟩
  · have hp : 1 + s + ℓ ≤ S.I.G.V.dV - 1 := Sat8Rel.stage_dim_le S.I h0 hTs hℓ.le
    have hPl := Sat17Disc.stagePl_pos S.i7 S.gd hp At (fun _ => ⊤) D.flag.1.1 h.uInv V.isLab
      V.earlier h.supp0 h.ae_complete D.diag (gap_Γ S.I) D.flag.2.2 hℓ.le hTm hTs hsec
    refine firstRowStage_of h D V At hTm h0 hPl.facts _ ?_
    obtain ⟨Tf, hTf⟩ := Sat17Disc.exists_flagLabel_pos_pl S.i7 S.gd S.FI D.Fl Kc (Γm S.I) (Γp S.I)
      S.hg S.hκ S.x₀ At (fun _ => ⊤) h.uInv h.height V.isLab V.earlier h.supp0 h.ae_complete D.diag
      (gap_Γ S.I) D.flag hℓ hTs hPl hTm (Kr := ∅) retReg_empty
    exact ⟨Tf, hTf, fun δ hδ => Sat17Disc.hsecAll_pos_pl S.i7 S.gd S.hg S.hκ S.x₀ S.hμ.support S.hmb
      hrow S.deckPerm S.secIso h.carried h.supp0 h.uInv h.height V.isLab V.earlier h.ae_complete
      D.diag (gap_Γ S.I) D.flag hℓ hδ At (fun _ => ⊤) hTm hTs hsec Tf hTf At hPl⟩
  · have hPl := Sat17Disc.stagePl_neg S.i7 S.gd D.flag.1.1 h.uInv V.earlier D.diag (gap_Γ S.I)
      D.flag.2.2 h.ae_complete rfl At (fun _ => ⊤) V.isLab h.supp0 hk hTm hTs hsec
    refine firstRowStage_of h D V At hTm h0 hPl.facts _ ?_
    obtain ⟨Tf, hTf⟩ := Sat17Disc.exists_flagLabel_neg_pl S.i7 S.gd S.FI D.Fl Kc (Γm S.I) (Γp S.I)
      S.hg S.hκ S.x₀ rfl At (fun _ => ⊤) h.uInv h.height V.isLab V.earlier h.supp0 h.ae_complete
      D.diag (gap_Γ S.I) D.flag hk1 hk hTs hPl hTm (Kr := ∅) retReg_empty
    exact ⟨Tf, hTf, fun δ hδ => Sat17Disc.hsecAll_neg_pl S.i7 S.gd S.hg S.hκ S.x₀ S.hμ.support S.hmb
      hrow S.deckPerm S.secIso h.carried h.supp0 h.uInv h.height V.isLab V.earlier h.ae_complete
      D.diag (gap_Γ S.I) D.flag hk1 hk rfl hδ At (fun _ => ⊤) hTm hTs hsec Tf hTf At hPl⟩

/-- **the plaque atlases of Lemma 8.2 exist** at every stage of positive mass, for every side
`L > 0` of the cubes (tex 2885–2890, 2936–2956) -/
theorem exists_atlas [IsProbabilityMeasure ν] (D : S.StageData ν) {lab} (V : VisitLab D lab)
    (s : ℕ) {T : Set (Measure (unitAreaLocus S.P.A))} (hTs : ∀ η ∈ T, D.dimStab η = s)
    (h0 : ν (lab ⁻¹' T) ≠ 0) {L : ℝ} (hL : 0 < L) :
    (∀ ℓ < D.n, ∃ At : AtlasData S.I.G lab (Sat8Rel.stgPlane S.i7 S.gd S.FI D.Fl ν lab s ℓ)
      (1 + s + ℓ), At.L = L) ∧
    ∀ k ≤ D.n, ∃ At : AtlasData S.I.G lab (Sat17Disc.stgPlaneN S.i7 S.gd S.FI D.Fl ν k
        (S.I.G.V.dV - (k + 1))) (S.I.G.V.dV - (k + 1)), At.L = L := by
  obtain ⟨b₀, hb₀⟩ := S.spare
  refine ⟨fun ℓ hℓ => ?_, fun k hk => ?_⟩
  · have hp : 1 + s + ℓ ≤ S.I.G.V.dV - 1 := Sat8Rel.stage_dim_le S.I h0 hTs hℓ.le
    exact ⟨Sat8Rel.stageAtlas S.i7 S.gd S.FI ν s ℓ D.flag.1.1 V.isLab.1 hp b₀ hb₀ L hL, rfl⟩
  · exact ⟨Sat17Disc.stageAtlasN S.i7 S.gd S.FI D.Fl ν D.flag.1.1 V.isLab.1 (k := k)
      (by omega) b₀ hb₀ L hL, rfl⟩

end Setting

end Sat21
end RationalBilliards
