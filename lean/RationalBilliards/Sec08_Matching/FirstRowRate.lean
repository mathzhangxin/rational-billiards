/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec09_Lemma92
import RationalBilliards.Sec08_Matching.PlaqueAtlasFacts
import RationalBilliards.Sec08_Matching.DiscretePatches

/-!
# Lemma 8.2 on the plaques of a stage, with its rate

* `tv_rate`: the last display of the proof (tex 3043–3058) with the rate `log(N+2)/√N`;
* `patchHit`, `rowCell`, `rowData`: the hits of a patch, the fine cell of the cube coordinate and
  the revealed data `(m_j, j, a_j)`;
* `first_row_atlas`: the estimate for the plaque atlas of a stage.

No `sorry`, no axiom.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat22

open DiscreteLoss StratumSkel

/-- **The rate of the first-row estimate** (tex 3043–3058): the sums over the residue classes
modulo `b = ⌈B_* log(N+2)⌉` add up to `O(√N log(N+2))` -/
theorem tv_rate {Bst Crec Chist : ℝ} (hB : 0 < Bst) (hCrec : 1 ≤ Crec)
    (hChist : 0 ≤ Chist) (nrec : ℕ → ℕ) (hrec1 : ∀ N, 1 ≤ nrec N)
    (hrec : ∀ N, (nrec N : ℝ) ≤ Crec * (N + 2)) (e εh : ℕ → ℕ → ℝ≥0∞)
    (hεh : ∀ N j, 1 ≤ N → εh N j ≤ ENNReal.ofReal (Chist / N ^ 2))
    (hclass : ∀ N, 1 ≤ N → ∀ c < nb Bst N, ∑ j ∈ cls (nb Bst N) N c, e N j ≤
      ENNReal.ofReal (Real.sqrt ((cls (nb Bst N) N c).card * (Real.log (nrec N) / 2))) +
        ∑ j ∈ cls (nb Bst N) N c, εh N j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ j ∈ Finset.Icc 1 N, e N j ≤ ENNReal.ofReal (C * (Real.sqrt N * Real.log (N + 2))) := by
  set c₀ : ℝ := Real.log Crec with hc₀
  have hc₀0 : 0 ≤ c₀ := Real.log_nonneg hCrec
  set Kc : ℝ := (Bst + 2) * (2 * c₀ + 1) with hKc
  have hKc0 : 0 < Kc := by positivity
  refine ⟨Real.sqrt Kc + 2 * Chist, by positivity, fun N hN1 => ?_⟩
  have hN : (0 : ℝ) < N := by exact_mod_cast hN1
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set b := nb Bst N with hbdef
  have hb := nb_pos hB N
  set L : ℝ := Real.log ((N : ℝ) + 2) with hL
  have hL2 := half_le_log_N2 N
  set X : ℝ := Real.log (nrec N) / 2 with hXdef
  have hX0 : 0 ≤ X := by
    have : (1 : ℝ) ≤ nrec N := by exact_mod_cast hrec1 N
    rw [hXdef]; exact div_nonneg (Real.log_nonneg this) (by norm_num)
  have hsum : ∑ j ∈ Finset.Icc 1 N, e N j ≤
      ENNReal.ofReal (Real.sqrt (b * N * X)) + ∑ j ∈ Finset.Icc 1 N, εh N j := by
    rw [← sum_cls hb N, ← sum_cls hb N]
    calc ∑ c ∈ Finset.range b, ∑ j ∈ cls b N c, e N j
        ≤ ∑ c ∈ Finset.range b, (ENNReal.ofReal (Real.sqrt ((cls b N c).card * X)) +
            ∑ j ∈ cls b N c, εh N j) :=
          Finset.sum_le_sum fun c hc => hclass N hN1 c (Finset.mem_range.1 hc)
      _ = ENNReal.ofReal (∑ c ∈ Finset.range b, Real.sqrt ((cls b N c).card * X)) +
            ∑ c ∈ Finset.range b, ∑ j ∈ cls b N c, εh N j := by
          rw [Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg fun c _ => Real.sqrt_nonneg _]
      _ ≤ _ := by gcongr; exact sum_sqrt_cls_le hb N hX0
  have hεsum : ∑ j ∈ Finset.Icc 1 N, εh N j ≤ ENNReal.ofReal (Chist / N) := by
    calc ∑ j ∈ Finset.Icc 1 N, εh N j ≤ ∑ _j ∈ Finset.Icc 1 N, ENNReal.ofReal (Chist / N ^ 2) :=
          Finset.sum_le_sum fun j _ => hεh N j hN1
      _ = ENNReal.ofReal (N * (Chist / N ^ 2)) := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
          simp
      _ = ENNReal.ofReal (Chist / N) := by
          congr 1
          field_simp
  have hbL : (b : ℝ) ≤ (Bst + 2) * L := by
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ Bst * L)).le
    rw [hbdef, nb]
    calc (⌈Bst * L⌉₊ : ℝ) ≤ Bst * L + 1 := this
      _ ≤ (Bst + 2) * L := by nlinarith
  have hXL : X ≤ (2 * c₀ + 1) * L := by
    have hpos : (0 : ℝ) < nrec N := by exact_mod_cast hrec1 N
    have h3 : Real.log (nrec N) ≤ c₀ + L := by
      rw [hc₀, hL, ← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log hpos (hrec N)
    rw [hXdef]
    nlinarith
  have hbX : (b : ℝ) * X ≤ Kc * L ^ 2 := by
    calc (b : ℝ) * X ≤ ((Bst + 2) * L) * ((2 * c₀ + 1) * L) :=
          mul_le_mul hbL hXL hX0 (by positivity)
      _ = Kc * L ^ 2 := by rw [hKc]; ring
  have hsN : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 hN1'
  have hsq : Real.sqrt (b * N * X) ≤ Real.sqrt Kc * (Real.sqrt N * L) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    calc (b : ℝ) * N * X = (b * X) * N := by ring
      _ ≤ Kc * L ^ 2 * N := mul_le_mul_of_nonneg_right hbX hN.le
      _ = (Real.sqrt Kc * (Real.sqrt N * L)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hKc0.le, Real.sq_sqrt hN.le]; ring
  have hCN : Chist / N ≤ 2 * Chist * (Real.sqrt N * L) := by
    have h1 : Chist / N ≤ Chist := div_le_self hChist hN1'
    have h2 : 1 / 2 ≤ Real.sqrt N * L := by nlinarith
    nlinarith
  calc ∑ j ∈ Finset.Icc 1 N, e N j
      ≤ ENNReal.ofReal (Real.sqrt (b * N * X)) + ENNReal.ofReal (Chist / N) :=
        hsum.trans (by gcongr)
    _ = ENNReal.ofReal (Real.sqrt (b * N * X) + Chist / N) :=
        (ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith)

open Dynamics Moduli Thm18 Thm18.StratumInputs StratumCharts StageChartsV2 StageCodingV3
  Sat10Inc StratumDisc StratumDisc2 GeomAtlas GeomPatches PatchCharts Sat11Com Sat14Com Sat14Disc
  Sat8Depth Thm18.Cover Thm18.Cover.FlatBundle

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (D) the plaque atlas (Definition 8.1) without restriction of the planes -/
noncomputable abbrev atlT (D : AtlasData I.G lab Wst p) : PlaqueAtlas I.G (fun _ => ⊤) p :=
  atl D fun _ => ⊤

/-- (D) **the hits** `H_j` (tex 2943–2945): the earlier point `a_{-j} Y` lies on a complete leaf and
its plaque label `a_j` belongs to the patch `Ap` -/
def patchHit (D : AtlasData I.G lab Wst p) (Ap : Set (Code I.G)) (j : ℕ) :
    Set (unitAreaLocus A) :=
  {Y | Y ∈ goodAt I.G j ∧ ((atlT D).earlyPt j Y).1 ∈ Ap}

/-- (D) **the cell** `C_j` (tex 2957): the cube coordinate `z ∈ I = [0,1)^p` of the hit in the
partition of `I` into `(N + 1)^p` equal cubes -/
noncomputable def rowCell (D : AtlasData I.G lab Wst p) (N j : ℕ) (Y : unitAreaLocus A) :
    Fin p → Fin (N + 1) :=
  cubeCells N ((atlT D).earlyPt j Y).2

/-- (D) **the data revealed at the visit** `j` (tex 2975–2979): the integer `m_j` of (8.4), computed
from the depths `W` and the hits of the patch, the time and the plaque label -/
noncomputable def rowData (D : AtlasData I.G lab Wst p) (W : ℕ → unitAreaLocus A → ℝ) (Bst : ℝ)
    (Ap : Set (Code I.G)) (N j : ℕ) (Y : unitAreaLocus A) : ℤ × ℕ × Code I.G :=
  (mjOf W Bst (patchHit D Ap) N j Y, j, ((atlT D).earlyPt j Y).1)

variable {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {S : Set (Measure (unitAreaLocus A))} [hF : Fact (ν (lab ⁻¹' S) ≠ 0)]
  {FI : FlatInputs I.G} {Fl : ∀ k, k ≤ I.G.V.N - 2 → FlatBundle FI 0 → bSub FI k} {r : ℕ}
  {hr : r + 1 ≤ I.G.V.N - 2}

omit [IsProbabilityMeasure ν] hF in
lemma goodAt_of_hitD {D : AtlasData I.G lab Wst p} {Ap : Set (Code I.G)}
    (hfull : Ap ⊆ (cubeReadD D).full) {Gd : ℕ → Set (unitAreaLocus A)} {j : ℕ}
    {Y : unitAreaLocus A} :
    PlaqueAtlasT.earlyPt (atlT D) j Y ∈ hitD D (fun _ => ⊤) Ap Gd j ↔
      Y ∈ patchHit D Ap j ∧ Y ∈ Gd j := by
  rw [earlyPt_mem_hitD D (fun _ => ⊤) hfull]
  refine and_congr_left fun _ => ?_
  have key : Y ∈ goodAt I.G j → (atlT D).earlyPt j Y = D.rd (I.G.sec (SL2.aSL (-(j : ℝ)) • Y)) := by
    intro h
    classical
    simp only [PlaqueAtlas.earlyPt, h, ↓reduceIte]; rfl
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hg : Y ∈ goodAt I.G j := ⟨(I.G.smul_mem_support_iff _ _).1 h1, h2⟩
    refine ⟨hg, ?_⟩
    rw [key hg]; exact h3
  · rintro ⟨hg, h3⟩
    refine ⟨(I.G.smul_mem_support_iff _ _).2 hg.1, hg.2, ?_⟩
    rw [key hg] at h3
    exact h3

/-- **Lemma 8.2 for the plaque atlas of a stage** (tex 2975–3058) -/
theorem first_row_atlas (I7 : Sec7Inputs I.G) (D : AtlasData I.G lab Wst p)
    (hL : LabelData ν lab) (hSm : MeasurableSet S)
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, LabFacts I lab Wst p (bwd j (lab ζ)))
    {Kr : Set ((ℕ × (atlT D).𝒜) × (Fin p → ℝ))}
    (T : FlagLabelIn I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr) (atlT D) Kr)
    (hFl : I.IsCanonFlag FI ν Fl) (hTH : ∀ᵐ ω ∂ν, lab ω ∈ S → ∀ j, ω ∈ T.H j)
    {Cst : Set (unitAreaLocus A) → ℝ≥0} (hNB : ∀ C₀, IsCompact C₀ → NormBd T C₀ (Cst C₀))
    {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0}
    (hHs : HsecAll D (fun _ => ⊤) ν S (T.depth hFl).L δ.1)
    (hY : YTail I (stageMeas ν lab S) δ cy Cy)
    {W : ℕ → unitAreaLocus A → ℝ} (hW : (T.depth hFl).IsDepth W) {Bst : ℝ}
    (hBs : max (2 / cy.1) (3 / δ.1) < Bst) {Ap : Set (Code I.G)} (hAp : MeasurableSet Ap)
    (hfull : Ap ⊆ (cubeReadD D).full) {Cb : Set (unitAreaLocus A)} (hCb : IsCompact Cb)
    (hbox : ∀ y : (atlT D).𝒜 × (Fin p → ℝ), y.1 ∈ Ap → y.2 ∈ Icc (0 : Fin p → ℝ) 1 →
      I.G.pr ((atlT D).plaqueEv y) ∈ Cb) :
    ∃ (e : ℕ → ℕ → ℝ≥0∞) (C : ℝ), 0 ≤ C ∧ (∀ N : ℕ, 1 ≤ N → ∑ j ∈ Finset.Icc 1 N, e N j ≤
        ENNReal.ofReal (C * (Real.sqrt N * Real.log (N + 2)))) ∧
      ∀ N j, TVLe (((stageMeas ν lab S).restrict (patchHit D Ap j)).map
          fun Y => (rowCell D N j Y, rowData D W Bst Ap N j Y))
        ((unifFin (Fin p → Fin (N + 1))).prod
          (((stageMeas ν lab S).restrict (patchHit D Ap j)).map (rowData D W Bst Ap N j)))
        (e N j) := by
  classical
  have : PolishSpace (unitAreaLocus A) := Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
  set Gd : ℕ → Set (unitAreaLocus A) := T.H with hGd
  have hGd1 : ∀ j, ∀ᵐ ω ∂(stageMeas ν lab S), ω ∈ Gd j := fun j => by
    filter_upwards [ae_stageMeas_of_ae ν hTH, ae_stageMeas_lab_mem ν hL.meas hSm] with ω h1 h2
    exact h1 h2 j
  obtain ⟨Cs, hs⟩ := hHs Ap hAp hfull hCb hbox T.hH hGd1 (fun _ => subset_rfl) rfl
  have hbase : ∀ j, ∀ x ∈ patchHs (fun j => PlaqueAtlasT.earlyPt (atlT D) j)
      (hitD D (fun _ => ⊤) Ap Gd) j, SL2.aSL (-(j : ℝ)) • x ∈ Cb := fun j ω h => by
    have hg : ω ∈ goodAt I.G j := ((goodAt_of_hitD hfull).1 h).1.1
    have h1 : I.G.pr ((atlT D).plaqueEv ((atlT D).earlyPt j ω)) ∈ Cb :=
      hbox _ h.2.1 ⟨fun k => (h.2.2.1 k trivial).1, fun k => (h.2.2.1 k trivial).2.le⟩
    rwa [(atlT D).plaqueEv_earlyPt hg,
      I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 hg.1)] at h1
  set R := patchRow (ν := ν) (S := S) (Bst := Bst) (Ln := (T.depth hFl).L)
    (hod := hodLog I FI (Fl r (Nat.le_of_succ_le hr)) (Fl (r + 1) hr)) (d := p) D (fun _ => ⊤) hfull
    (Gd := Gd) (fun _ => subset_rfl) (Cst Cb : ℝ)
    (fun j x h => (hNB Cb hCb j x ((goodAt_of_hitD hfull).1 h).2 (hbase j x h)).1)
    (secContrD D (fun _ => ⊤) I7 hAp hfull hGd1 hL hSm hfacts rfl (T.depth hFl).L.Tm
      (max Cy Cs).2 cy.2 δ.2 ((le_max_left _ _).trans_lt hBs) ((le_max_right _ _).trans_lt hBs)
      (yBad I δ.1)
      (fun j l _ => (hY j l).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.2 (le_max_left _ _)) (Real.exp_pos _).le)))
      fun j l hl => (hs j l hl).mono fun _ h h1 h2 =>
        let ⟨z', h3, h4⟩ := h h1 h2
        ⟨z', fun k => (h3 k).trans (mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.2 (le_max_right _ _)) (Real.exp_pos _).le), h4⟩) with hR
  have hHm : ∀ j, MeasurableSet (hitD D (fun _ => ⊤) Ap Gd j) := fun j =>
    measurableSet_hitD D (fun _ => ⊤) hAp T.hH j
  set Q := R.toRow hHm hW.flat id measurable_id (fun _ _ _ _ => rfl) with hQ
  obtain ⟨e, he1, he2⟩ := Q.exists_eTV R.huni
  obtain ⟨C, hC0, hC⟩ := tv_rate (div_pos two_pos cy.2 |>.trans ((le_max_left _ _).trans_lt hBs))
    Q.hCrec Q.hChist Q.nrec Q.hrec1 Q.hrec e Q.εh Q.hεh he2
  refine ⟨e, C, hC0, hC, fun N j => ?_⟩
  -- the hits of the statement and those of the record differ by a null set
  have hall : ∀ᵐ Y ∂(stageMeas ν lab S), ∀ j, (Y ∈ patchHs
      (fun j => PlaqueAtlasT.earlyPt (atlT D) j) (hitD D (fun _ => ⊤) Ap Gd) j ↔
        Y ∈ patchHit D Ap j) := by
    filter_upwards [ae_all_iff.2 hGd1] with Y hY j
    exact (goodAt_of_hitD hfull).trans (and_iff_left (hY j))
  have hres : (stageMeas ν lab S).restrict (patchHs (fun j => PlaqueAtlasT.earlyPt (atlT D) j)
      (hitD D (fun _ => ⊤) Ap Gd) j) = (stageMeas ν lab S).restrict (patchHit D Ap j) :=
    Measure.restrict_congr_set (eventuallyEqSet_iff.2 (hall.mono fun Y hY => hY j))
  have hm : ∀ᵐ Y ∂((stageMeas ν lab S).restrict (patchHit D Ap j)),
      patchV W Bst (fun j => PlaqueAtlasT.earlyPt (atlT D) j) (hitD D (fun _ => ⊤) Ap Gd) N j Y =
        rowData D W Bst Ap N j Y := by
    filter_upwards [ae_restrict_of_ae hall] with Y hY
    have h1 : firstHit (cls (nb Bst N) N (j % nb Bst N)) (patchHs
        (fun j => PlaqueAtlasT.earlyPt (atlT D) j) (hitD D (fun _ => ⊤) Ap Gd)) Y =
          firstHit (cls (nb Bst N) N (j % nb Bst N)) (patchHit D Ap) Y := by
      unfold firstHit
      refine congrArg (fun s : Finset ℕ => s.sup id) (Finset.ext fun i => ?_)
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ => hY i
    show (mjOf _ _ _ _ _ _, _) = _
    rw [mjOf, h1]
    rfl
  have hc : ∀ᵐ Y ∂((stageMeas ν lab S).restrict (patchHit D Ap j)),
      Q.cell N j Y = rowCell D N j Y := by
    have hmem : MeasurableSet (patchHs (fun j => PlaqueAtlasT.earlyPt (atlT D) j)
      (hitD D (fun _ => ⊤) Ap Gd) j) := PlaqueAtlasT.measurable_earlyPt _ j (hHm j)
    rw [← hres]
    filter_upwards [ae_restrict_mem hmem] with Y hY
    exact Q.hcellcc N j Y hY
  have h1 := he1 N j
  rw [hres, Measure.map_congr hm] at h1
  have h2 : ((stageMeas ν lab S).restrict (patchHit D Ap j)).map (fun Y => (Q.cell N j Y,
      patchV W Bst (fun j => PlaqueAtlasT.earlyPt (atlT D) j) (hitD D (fun _ => ⊤) Ap Gd) N j Y)) =
        ((stageMeas ν lab S).restrict (patchHit D Ap j)).map
          fun Y => (rowCell D N j Y, rowData D W Bst Ap N j Y) := by
    refine Measure.map_congr ?_
    filter_upwards [hm, hc] with Y a b
    exact Prod.ext b a
  exact h2 ▸ h1

end Sat22
end RationalBilliards
