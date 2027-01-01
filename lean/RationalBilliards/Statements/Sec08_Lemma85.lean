/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec08_Lemma82
import RationalBilliards.Sec09_Counting.DiscreteStages

/-!
# Lemma 8.5 for the points of a stratum

`Setting.lemma_8_5` (tex 3213–3295): the domination of the corrected partner, at every positive and
negative stage, for every orbit closure of every stratum and every measure with the hypotheses of
Theorem 1.10.

* `Setting.PartnerExp`: the experiment (8.2) on one patch with the corrected partner of Section 8.3:
  a finite patch of cubes, its hit region (all sources read in the patch, up to a null set), widths
  and finitely many patch indices; the reading, the matching bins, the kernel `PartnerExp.K`, the
  experiment `PartnerExp.exper` and the partner `PartnerExp.Φ` are defined from them;
* `Setting.Domination`: the assertion of the lemma for a plaque atlas.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix ProbabilityTheory
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10 Sat22
  Sat10Inc StageCodingV3 StratumCharts GeomAtlas StratumDisc2 Sat14Com Sat8Depth StageChartsV2
  StratumSkel StratumDisc PatchCharts DiscreteBuilder21 DiscreteBuilder24 Sat15Disc Sat15Com
      ChartRestStage
  Sat14Disc DiscreteBuilder22

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ} {S : Setting g κ} {ν : Measure (unitAreaLocus S.P.A)}

/-- the constant record that carries the dimension of `V` (the coordinates `prA`, `prD` of planes
are written for such a record; nothing else of it is used) -/
noncomputable def dimK (S : Setting g κ) : DiscreteAssembly.DiscreteConstants :=
  { d := S.I.G.V.dV, m := 0, B := 0, q := 0, ρb := 1, a₀ := 1 / 4, C := 0, C₀ := 0, KJ := 1,
    Crest := 0, Cinc := 1, Cgap := 0, hB := le_rfl, hρb := one_pos, ha₀ := by norm_num,
    ha₀' := by norm_num, hC := le_rfl, hC₀ := le_rfl, hKJ := one_pos, hCrest := le_rfl,
    hCinc := one_pos }

section Exp

variable {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
  {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- (D) the ergodic label carried by a plaque label -/
noncomputable abbrev lblOf (At : AtlasData S.I.G lab Wst p) :
    ℕ × (atlT At).𝒜 → Measure (unitAreaLocus S.P.A) := lblR_of_atlas At.toLabelAtlasL

/-- (D) the code of the plaque labels at the widths `c, c_r` (`Sat15Disc.stdCode`): the ergodic
label, a patch index, the absolute plane `P = πD` in cells of side `c e^{-m}` and, if `Q ≠ 0`
(`q = true`), the plane `D` in cells of side `c_r e^{-j}` (if `Q = 0`, of side `c e^{-m}`), in the
coordinates given by the entries of the orthogonal projectors -/
noncomputable def pCode (At : AtlasData S.I.G lab Wst p) (q : Bool)
    (LC : LabelCode (unitAreaLocus S.P.A)) {pix : ℕ × (atlT At).𝒜 → ℕ} (hpix : Measurable pix)
    {c cr : ℝ} (hc : 0 < c) (hcr : 0 < cr) : CodeIn (atlT At) :=
  stdCode S.I.G (atlT At) (K := S.dimK) rfl q LC (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc
    hcr one_pos

/-- (D) **the experiment (8.2) on one patch** (tex 2885–2935, 2943–2957) for the plaque atlas `At`,
the terminal law `ρ` and the depths `W_j = -log D_j`; `q`: "`Q ≠ 0`".

* the cubes have side `L/(n+1)`, `L` that of the cubes of `At`, and `Ap` is the set of their labels
  in the patch; the entire closed cubes are inside the chart (`hfull`);
* `Hc j ⊆ Outer j`: the hit region and the outer sections of the patch at time `-j`: up to a null
  set of sources they consist of the earlier points whose cube label is in `Ap` (`hit_iff`,
  `out_iff`: "Neither a good-growth test, nor a condition on the terminal point, nor a matching cell
  enters the hit rule", tex 2956–2957; the null sets are those of tex 3687–3689);
* `c, cr`: the widths; `pt`, `pix`: the common patch indices (tex 2898), with finitely many values.

The reading, the matching bins, the kernel, the experiment and the partner are defined from these
data below. -/
structure PartnerExp (At : AtlasData S.I.G lab Wst p) (q : Bool)
    (ρ : Measure (unitAreaLocus S.P.A)) where
  n : ℕ
  Ap : Set (Code S.I.G)
  hAp : MeasurableSet Ap
  hfull : Ap ⊆ (cubeReadD (sub At n)).full
  pt : Code S.I.G → ℕ
  hpt : Measurable pt
  Npt : ℕ
  hNpt : ∀ a, pt a < Npt
  pix : ℕ × (atlT At).𝒜 → ℕ
  hpix : Measurable pix
  Npix : ℕ
  hNpix : ∀ a, pix a < Npix
  LC : LabelCode (unitAreaLocus S.P.A)
  c : ℝ
  hc : 0 < c
  cr : ℝ
  hcr : 0 < cr
  Outer : ℕ → Set ((ℕ × (atlT (sub At n)).𝒜) × (Fin p → ℝ))
  hO : ∀ j, MeasurableSet (Outer j)
  Hc : ℕ → Set ((ℕ × (atlT (sub At n)).𝒜) × (Fin p → ℝ))
  hHc : ∀ j, MeasurableSet (Hc j)
  hHO : ∀ j, Hc j ⊆ Outer j
  out_iff : ∀ j, ∀ᵐ Y ∂ρ, PlaqueAtlasT.earlyPt (atlT (sub At n)) j Y ∈ Outer j ↔
    (PlaqueAtlasT.earlyPt (atlT (sub At n)) j Y).1.2 ∈ Ap
  hit_iff : ∀ j, ∀ᵐ Y ∂ρ, PlaqueAtlasT.earlyPt (atlT (sub At n)) j Y ∈ Hc j ↔
    (PlaqueAtlasT.earlyPt (atlT (sub At n)) j Y).1.2 ∈ Ap

namespace PartnerExp

variable {At : AtlasData S.I.G lab Wst p} {q : Bool} {ρ : Measure (unitAreaLocus S.P.A)}
  (E : PartnerExp At q ρ) (W : ℕ → unitAreaLocus S.P.A → ℝ) (Bst : ℝ)

/-- (D) the labels of the cubes of the patch, timed -/
abbrev 𝒜p : Type := ℕ × (atlT (sub At E.n)).𝒜

instance : StandardBorelSpace E.𝒜p :=
  inferInstanceAs (StandardBorelSpace (ℕ × Code S.I.G))

/-- (D) `rd j Y = (a, z)`: the label and the cube coordinate of `a_{-j} Y` -/
noncomputable abbrev rd (j : ℕ) : unitAreaLocus S.P.A → E.𝒜p × (Fin p → ℝ) :=
  PlaqueAtlasT.earlyPt (atlT (sub At E.n)) j

theorem hrd (j : ℕ) : Measurable (E.rd j) := PlaqueAtlasT.measurable_earlyPt _ j

/-- (D) the label in the atlas `At` of a cube of the patch -/
noncomputable abbrev gl : E.𝒜p → ℕ × (atlT At).𝒜 := glT At (fun _ => ⊤) E.n

/-- the label read in the patch is the label of the source in the atlas -/
theorem rd_gl (j : ℕ) (Y : unitAreaLocus S.P.A) (h : (E.rd j Y).1.2 ∈ E.Ap) :
    E.gl (E.rd j Y).1 = (PlaqueAtlasT.earlyPt (atlT At) j Y).1 :=
  glT_earlyPt At _ E.n j (((atlT (sub At E.n)).earlyPt_mem_iff j Y).1 (E.hfull h).1)

/-- (D) **the matching bins** (tex 2866–2877, 2897–2904): two labels of the patch are in one bin at
the integer `m` and the visit `j` iff they have the same ergodic label (its code), the same patch
indices, and their planes are in one cell of `pCode` (at the integers `m - 1, m, m + 1`) -/
noncomputable def ψ (j : ℕ) (m : ℤ) : E.𝒜p → ℝ × ℤ × ℕ :=
  binQ At (fun _ => ⊤) (pCode At q E.LC E.hpix E.hc E.hcr) E.n E.pt j m

theorem hψ (j : ℕ) (m : ℤ) : Measurable (E.ψ j m) := measurable_binQ At _ _ E.n E.hpt j m

/-- labels in one bin have the same ergodic label, absolute planes within `c e^{-m}` and, if
`Q ≠ 0`, planes within `c_r e^{-j}` (if `Q = 0`, within `c e^{-m}`), entry by entry -/
theorem close_of_bin {j : ℕ} {m : ℤ} {a a' : E.𝒜p} (h : E.ψ j m a' = E.ψ j m a) :
    E.LC.code (lblOf At (E.gl a')) = E.LC.code (lblOf At (E.gl a)) ∧
    (∀ i, |prA S.I.G (atlT At) (K := S.dimK) rfl (E.gl a') i -
      prA S.I.G (atlT At) (K := S.dimK) rfl (E.gl a) i| ≤ E.c * Real.exp (-(m : ℝ))) ∧
    ∀ i, (q = true → |prD S.I.G (atlT At) (K := S.dimK) rfl (E.gl a') i -
        prD S.I.G (atlT At) (K := S.dimK) rfl (E.gl a) i| ≤ E.cr * Real.exp (-(j : ℝ))) ∧
      (q = false → |prD S.I.G (atlT At) (K := S.dimK) rfl (E.gl a') i -
        prD S.I.G (atlT At) (K := S.dimK) rfl (E.gl a) i| ≤ E.c * Real.exp (-(m : ℝ))) := by
  have h1 := ψS_of_binQ At (fun _ => ⊤) (pCode At q E.LC E.hpix E.hc E.hcr) E.n E.pt 0 j
    (m₁ := m) (m₂ := m) (by simp) h
  obtain ⟨-, h2, h3⟩ := close_of_ψS h1
  refine ⟨congrArg Prod.fst h, fun i => ?_, fun i => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · have h4 := h2 (Fin.castAdd _ i)
    simpa [stdCode] using h4
  · have h4 := h3 i
    simpa [stdCode, hq] using h4
  · have h4 := h2 (Fin.natAdd _ i)
    simp only [stdCode, Fin.append_right, hq, Bool.false_eq_true, ite_false] at h4
    exact h4

/-- (D) the hits `H_j` of the patch -/
noncomputable def hit (j : ℕ) : Set (unitAreaLocus S.P.A) := patchHs E.rd E.Hc j

/-- (D) `(m_j, a)`: the matching integer (8.4), `m_j = ⌊W_J⌋ + ⌊W_j - W_J⌋`, `J` the first hit of
the class of `j` modulo `⌈B_* log(N+2)⌉`, and the label at a hit -/
noncomputable def v (N j : ℕ) : unitAreaLocus S.P.A → ℤ × E.𝒜p := patchV W Bst E.rd E.Hc N j

/-- (D) **the kernel of the experiment**: the partner label is drawn from the outer label measure
`L_j` of the patch, conditioned on the bin: `K_m(a, ·) = κ_{m, ψ_m(a)}` (tex 2894–2904); the partner
label is read in the atlas -/
noncomputable def K [IsFiniteMeasure ρ] (j : ℕ) : Kernel (ℤ × E.𝒜p) (ℕ × (atlT At).𝒜) :=
  (expKernel (outerLaw ρ (E.rd j) (E.Outer j)).fst (E.ψ j) (E.hψ j)).map E.gl

/-- (D) **the corrected partner** (8.v0) of the source `Y` for the partner label `a'` (tex
3101–3146): `x' = (x + v₀)/Ω(x + v₀, y')` with `v₀ = R_T h₀ π_D(x + v₀)`, `T` the matrix of the
source, as one Borel function; the result is the pair (label, cube coordinate) `(a', x')` -/
noncomputable def Φ (_E : PartnerExp At q ρ) (j : ℕ)
    (w : unitAreaLocus S.P.A × (ℕ × (atlT At).𝒜)) : (ℕ × (atlT At).𝒜) × (Fin p → ℝ) :=
  (w.2, PhiB (atlT At) j (PlaqueAtlasT.earlyPt (atlT At) j w.1).1 w.2
    (PlaqueAtlasT.earlyPt (atlT At) j w.1).2)

variable {W} in
theorem measurable_v (hW : ∀ j, Measurable (W j)) (N j : ℕ) : Measurable (E.v W Bst N j) :=
  (measurable_mjOf hW Bst (fun i => E.hrd i (E.hHc i)) N j).prodMk
    (measurable_fst.comp (E.hrd j))

variable {W} in
/-- (D) **the experiment (8.2)** as a measure on pairs (source, partner label): the source has the
law `u ρ`, `u` the retained density -/
noncomputable def exper [IsFiniteMeasure ρ] (hW : ∀ j, Measurable (W j)) (N j : ℕ)
    (u : unitAreaLocus S.P.A → ℝ) : Measure (unitAreaLocus S.P.A × (ℕ × (atlT At).𝒜)) :=
  DiscreteLoss.experiment ρ u (E.v W Bst N j) (E.measurable_v Bst hW N j) (E.K j)

variable {W} in
/-- (D) the experiment on the sources of a set `R` of hits, without density -/
noncomputable def pairs [IsFiniteMeasure ρ] (hW : ∀ j, Measurable (W j))
    (N j : ℕ) (R : ℕ → Set (unitAreaLocus S.P.A)) :
    Measure (unitAreaLocus S.P.A × (ℕ × (atlT At).𝒜)) :=
  hitE ρ (fun _ j => E.hit j ∩ R j) (E.v W Bst) (E.measurable_v Bst hW) (fun _ => E.K) N j

/-- (D) `E` is an experiment on the coarse patch `(n, Ap, pix, pt)` at the widths `c, c_r`: the size
of the cubes, their set `Ap`, the two patch indices and the widths are the given ones, and the
ergodic label is read by the fixed Borel code of the labels.

These data determine the matching bins (`ψ_of_isOn`), the reading and, through the bins and `Ap`,
the kernel: what an experiment on a given patch can still choose are the regions `Outer j`, `Hc j`,
which are fixed up to null sets by `out_iff`, `hit_iff`. -/
structure IsOn (n : ℕ) (Ap : Set (Code S.I.G)) (pix : ℕ × (atlT At).𝒜 → ℕ) (pt : Code S.I.G → ℕ)
    (c cr : ℝ) : Prop where
  n_eq : E.n = n
  Ap_eq : E.Ap = Ap
  pix_eq : E.pix = pix
  pt_eq : E.pt = pt
  LC_eq : E.LC = labelCode_unitAreaLocus (g := g) (κ := κ) (A := S.P.A)
  c_eq : E.c = c
  cr_eq : E.cr = cr

/-- the matching bins of an experiment on a given patch depend on the patch and the widths only -/
theorem ψ_of_isOn {E' : PartnerExp At q ρ} {n : ℕ} {Ap : Set (Code S.I.G)}
    {pix : ℕ × (atlT At).𝒜 → ℕ} {pt : Code S.I.G → ℕ} {c cr : ℝ} (h : E.IsOn n Ap pix pt c cr)
    (h' : E'.IsOn n Ap pix pt c cr) (j : ℕ) (m : ℤ) (a : ℕ × Code S.I.G) :
    E.ψ j m a = E'.ψ j m a := by
  obtain ⟨h1, -, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨k1, -, k3, k4, k5, k6, k7⟩ := h'
  cases E
  cases E'
  dsimp only at h1 h3 h4 h5 h6 h7 k1 k3 k4 k5 k6 k7
  subst h1 h3 h4 h5 h6 h7 k1 k3 k4 k5 k6 k7
  rfl

end PartnerExp

/-- (D) **the assertion of Lemma 8.5** at a stage for the plaque atlas `At` and the terminal law
`ρ`: for every loss `ε > 0` there are depths `W_j`, with bounded error from `-log D_j` in Hodge
norms at the visits to every compact set ("choose a flat Euclidean norm on `F/G`", tex 1948–1952),
finitely many coarse patches `(n, Ap i, pix, pt)`, a bound `cw` of the admissible widths and, for
all widths `0 < c, c_r ≤ cw`, the experiments on these patches at these widths, retained sources
`Rt j` ("impose the compact, margin and operator bounds used for the correction"), a first visit
`j₀` and a constant `C₁` such that

* the sources that are not retained hits of some patch have averaged mass at most `ε`, for all large
  `N`;
* for `j ≥ j₀`, almost every pair (retained hit `Y`, partner label `a'`) has a genuine partner: the
  corrected partner is the reading of the point `a_{-j} Y'` of an orbit, and the depths satisfy
  `|W_j(Y) - W_j(Y')| ≤ log 2`, `|m + log D_j(Y')| ≤ 2 + log 2 = C₂` (Lemma 8.4);
* for `j ≥ j₀`, every `N` and every retained density `0 ≤ u ≤ 1` supported on the retained hits, the
  law `λ'_j` of the corrected partner satisfies `λ'_j ≤ C₁ (2⌈C₂⌉ + 1) 𝔪_j`, `𝔪_j` the law of the
  earlier point `a_{-j} Y`, `Y ∼ ρ`, in the plaque coordinates. -/
def Domination (D : S.StageData ν) (ρ : Measure (unitAreaLocus S.P.A)) [IsFiniteMeasure ρ]
    {r : ℕ} (hr : r + 1 ≤ S.dimB) (At : AtlasData S.I.G lab Wst p) (q : Bool) : Prop :=
  ∀ ε : ℝ≥0∞, ε ≠ 0 →
  ∃ (W : ℕ → unitAreaLocus S.P.A → ℝ) (hW : ∀ j, Measurable (W j)),
    (∀ C₀ : Set (unitAreaLocus S.P.A), IsCompact C₀ → ∃ c : ℝ, ∀ᵐ Y ∂ρ, ∀ j : ℕ, 1 ≤ j →
      SL2.aSL (-(j : ℝ)) • Y ∈ C₀ → |W j Y - D.hodgeDepth hr j Y| ≤ c) ∧
  ∃ (Bst : ℝ) (Kp n : ℕ) (Ap : Fin Kp → Set (Code S.I.G)) (pix : ℕ × (atlT At).𝒜 → ℕ)
    (pt : Code S.I.G → ℕ) (cw : ℝ), 0 < Bst ∧ 0 < cw ∧
  ∀ c cr : ℝ, 0 < c → 0 < cr → c ≤ cw → cr ≤ cw →
  ∃ (E : Fin Kp → PartnerExp At q ρ) (Rt : ℕ → Set (unitAreaLocus S.P.A)) (j₀ : ℕ) (C₁ : ℝ≥0),
    (∀ i, (E i).IsOn n (Ap i) pix pt c cr) ∧ (∀ j, MeasurableSet (Rt j)) ∧
    (∀ᶠ N : ℕ in atTop, ∑ j ∈ Finset.Icc 1 N, ρ (⋃ i, (E i).hit j ∩ Rt j)ᶜ ≤ N * ε) ∧
    ∀ (i : Fin Kp) (N j : ℕ), j₀ ≤ j →
      (∀ᵐ w ∂((E i).pairs Bst hW N j Rt), w.1 ∈ (E i).hit j ∩ Rt j ∧
        ∃ Y', PlaqueAtlasT.earlyPt (atlT At) j Y' = (E i).Φ j w ∧
          |W j w.1 - W j Y'| ≤ Real.log 2 ∧
          |(((E i).v W Bst N j w.1).1 : ℝ) - W j Y'| ≤ 2 + Real.log 2) ∧
      ∀ u : unitAreaLocus S.P.A → ℝ, Measurable u → (∀ Y, u Y ∈ Icc (0 : ℝ) 1) →
        (∀ Y, u Y ≤ ((E i).hit j ∩ Rt j).indicator 1 Y) →
          ((E i).exper Bst hW N j u).map ((E i).Φ j) ≤
            ((C₁ : ℝ≥0∞) * ((2 * ⌈(2 + Real.log 2 : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0∞)) •
              ρ.map (PlaqueAtlasT.earlyPt (atlT At) j)

end Exp

section Proof

variable {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)}
  {Wst : Measure (unitAreaLocus S.P.A) → S.I.G.Cmp → Submodule ℝ (Fin (S.I.G.V.dV - 1) → ℝ)} {p : ℕ}

private lemma exists_eighth {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ e : ℝ≥0∞, 0 < e ∧ e ≠ ⊤ ∧
    e + (e + 2 * (e + e + e)) ≤ ε := by
  obtain ⟨y, hy0, hy⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 hε)
  have h0 : (0 : ℝ≥0) < y := by exact_mod_cast hy0
  refine ⟨(y / 8 : ℝ≥0), by exact_mod_cast (by positivity : 0 < y / 8), ENNReal.coe_ne_top,
    le_trans ?_ hy.le⟩
  exact_mod_cast (by rw [← NNReal.coe_le_coe]; push_cast; linarith :
    y / 8 + (y / 8 + 2 * (y / 8 + y / 8 + y / 8)) ≤ y)

section FromPatch

variable {At : AtlasData S.I.G lab Wst p} [IsFiniteMeasure ν]
  {T : Set (Measure (unitAreaLocus S.P.A))} [Fact (ν (lab ⁻¹' T) ≠ 0)]
  {W : ℕ → unitAreaLocus S.P.A → ℝ} {Bst : ℝ} {pix : ℕ × (atlT At).𝒜 → ℕ} {q : Bool}
  {K : DiscreteAssembly.DiscreteConstants} {hd : K.d = S.I.G.V.dV}
  {LC : LabelCode (unitAreaLocus S.P.A)} {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c}
  {hcr : 0 < cr} {hδ : 0 < δ} {nN : ℕ}
  {Ln : FlatLineIn (unitAreaLocus S.P.A) (ℕ × (atlT At).𝒜) nN}
  {Rs : ℕ → Set (unitAreaLocus S.P.A)} {j₀ : ℕ} {Kr : Set ((ℕ × (atlT At).𝒜) × (Fin p → ℝ))}
  {Gs : {s : Set (unitAreaLocus S.P.A) // MeasurableSet s}} {δy cy : {c : ℝ // 0 < c}}
  (Q : DiscPatchIn At (fun _ => ⊤) ν T
      (stdCode S.I.G (atlT At) hd q LC (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ)
      Ln W Bst Rs j₀ Kr δy cy Gs)

/-- almost every point read in a set of labels of cubes is in the hit region -/
theorem ae_mem_hitD {D : AtlasData S.I.G lab Wst p} {Ap : Set (Code S.I.G)}
    (hfull : Ap ⊆ (cubeReadD D).full) {Gd : ℕ → Set (unitAreaLocus S.P.A)}
    {ρ : Measure (unitAreaLocus S.P.A)} (hGd : ∀ j, ∀ᵐ Y ∂ρ, Y ∈ Gd j) (j : ℕ) :
    ∀ᵐ Y ∂ρ, PlaqueAtlasT.earlyPt (atlT D) j Y ∈ Sat11Com.hitD D (fun _ => ⊤) Ap Gd j ↔
      (PlaqueAtlasT.earlyPt (atlT D) j Y).1.2 ∈ Ap := by
  filter_upwards [hGd j] with Y hY
  refine ⟨fun h => h.2.1, fun h => ?_⟩
  have hg : Y ∈ goodAt S.I.G j := ((atlT D).earlyPt_mem_iff j Y).1 (hfull h).1
  refine (Sat11Com.earlyPt_mem_hitD D (fun _ => ⊤) hfull j Y).2
    ⟨⟨(S.I.G.smul_mem_support_iff _ _).2 hg.1, hg.2, ?_⟩, hY⟩
  have h2 : (atlT D).earlyPt j Y = D.rd (S.I.G.sec (SL2.aSL (-(j : ℝ)) • Y)) := by
    simp only [PlaqueAtlas.earlyPt, hg, ↓reduceIte]; rfl
  have h3 : (PlaqueAtlasT.earlyPt (atlT D) j Y).1.2 =
      (D.rd (S.I.G.sec (SL2.aSL (-(j : ℝ)) • Y))).1 := congrArg Prod.fst h2
  rw [h3] at h
  exact h

/-- (D) the experiment of a constructed patch -/
noncomputable def partnerExp
    (hG1 : ∀ᵐ Y ∂(stageMeas ν lab T), Y ∈ lblG0 ν (atlT At)
      (stdCode S.I.G (atlT At) hd q LC (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ)
      lab)
    (hH1 : ∀ᵐ Y ∂(stageMeas ν lab T), ∀ j, Y ∈ HLn Gs Ln j) {Np : ℕ} (hNp : ∀ a, pix a < Np)
    (i : Fin Q.Kp) : PartnerExp At q (stageMeas ν lab T) where
  n := Q.n
  Ap := Q.Ap i
  hAp := Q.hAp i
  hfull := Q.hfull i
  pt := Q.pt
  hpt := Q.hpt
  Npt := Q.Npt
  hNpt := Q.hNpt
  pix := pix
  hpix := hpix
  Npix := Np
  hNpix := hNp
  LC := LC
  c := c
  hc := hc
  cr := cr
  hcr := hcr
  Outer := outQ At (fun _ => ⊤) ν _ (HLn Gs Ln) Q.n (Q.Ap i)
  hO := measurableSet_outQ At _ ν _ Q.n (measurableSet_HLn Gs Ln) (Q.hAp i)
  Hc := hitQ At (fun _ => ⊤) ν T _ (HLn Gs Ln) Q.n Q.hpt Q.Ap i
  hHc := fun j => Sat11Com.measurableSet_hitD (sub At Q.n) _ (Q.hAp i)
    (measurableSet_GdQ At _ ν T _ Q.n Q.hpt (measurableSet_HLn Gs Ln) Q.hAp) j
  hHO := hitQ_sub At _ ν T _ (HLn Gs Ln) Q.n Q.hpt Q.Ap i
  out_iff := ae_mem_hitD (Q.hfull i) fun j => by
    filter_upwards [hG1, hH1] with Y a b
    exact ⟨a, b j⟩
  hit_iff := ae_mem_hitD (Q.hfull i)
    (ae_GdQ At _ ν T _ Q.n Q.hpt (measurableSet_HLn Gs Ln) Q.hAp hG1 hH1)

/-- the bins depend on the constants of the stage through the dimension only -/
theorem binQ_dimK {n : ℕ} {pt : Code S.I.G → ℕ} (j : ℕ) (m : ℤ) :
    binQ At (fun _ => ⊤) (pCode At q LC hpix hc hcr) n pt j m =
      binQ At (fun _ => ⊤) (stdCode S.I.G (atlT At) hd q LC
        (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ) n pt j m := by
  cases K
  dsimp only at hd
  subst hd
  rfl

/-- the kernel of the experiment of a constructed patch is that of its record -/
theorem partnerExp_K (hG1) (hH1) {Np : ℕ} (hNp : ∀ a, pix a < Np) (i : Fin Q.Kp) (N j : ℕ) :
    (partnerExp Q hG1 hH1 hNp i).K j =
      (Q.layer.κc i N j).comap (Q.layer.ψp (stdCode S.I.G (atlT At) hd q LC
        (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ) i N j) (Q.layer.measurable_ψp _
            i N j) := by
  have h1 := Sat12Rel.comap_cellKernel (lawQ At (fun _ => ⊤) ν T (stdCode S.I.G (atlT At) hd q LC
        (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ) (HLn Gs Ln) Q.n (Q.Ap i) j)
    (measurable_binQ At (fun _ => ⊤) (stdCode S.I.G (atlT At) hd q LC
      (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ) Q.n Q.hpt j) (fun _ _ => rfl)
    (Q.layer.measurable_ψp (stdCode S.I.G (atlT At) hd q LC
        (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ) i N j) fun _ _ => rfl
  · refine Eq.trans ?_ ((congrArg (fun K => Kernel.map K (glT At (fun _ => ⊤) Q.n)) h1).symm.trans
      (Kernel.comap_map_comm _ (Q.layer.measurable_ψp (stdCode S.I.G (atlT At) hd q LC
        (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ) i N j)
        (measurable_glT At (fun _ => ⊤) Q.n)).symm)
    have h3 : (partnerExp Q hG1 hH1 hNp i).ψ j = binQ At (fun _ => ⊤) (stdCode S.I.G (atlT At) hd q
        LC (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ) Q.n Q.pt j :=
      funext fun m => binQ_dimK j m
    have key : ∀ (f g : ℤ → (ℕ × (atlT (sub At Q.n)).𝒜) → ℝ × ℤ × ℕ) (hf : ∀ m, Measurable (f m))
        (hg : ∀ m, Measurable (g m)) (L : Measure (ℕ × (atlT (sub At Q.n)).𝒜)) [IsFiniteMeasure L],
        f = g → expKernel L f hf = expKernel L g hg := by
      rintro f _ _ _ _ _ rfl; rfl
    exact congrArg (fun K => Kernel.map K (glT At (fun _ => ⊤) Q.n))
      (key _ _ ((partnerExp Q hG1 hH1 hNp i).hψ j) (measurable_binQ At (fun _ => ⊤) (stdCode S.I.G
          (atlT At) hd q LC
        (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ) Q.n Q.hpt j)
        (lawQ At (fun _ => ⊤) ν T (stdCode S.I.G (atlT At) hd q LC
        (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ) (HLn Gs Ln) Q.n (Q.Ap i) j) h3)

/-- the experiment of a constructed patch is that of its record -/
theorem partnerExp_exper (hG1) (hH1) {Np : ℕ} (hNp : ∀ a, pix a < Np) (i : Fin Q.Kp)
    (hW : ∀ j, Measurable (W j)) (N j : ℕ) (u : unitAreaLocus S.P.A → ℝ)
    (hv : Measurable (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i) N j)) :
    (partnerExp Q hG1 hH1 hNp i).exper Bst hW N j u =
      DiscreteLoss.experiment (stageMeas ν lab T) u (patchV W Bst (Q.layer.ιp i) (Q.layer.Hcp i) N
          j)
        hv ((Q.layer.κc i N j).comap (Q.layer.ψp (stdCode S.I.G (atlT At) hd q LC
        (measurable_lblR_of_atlas At.toLabelAtlasL) hpix hc hcr hδ) i N j) (Q.layer.measurable_ψp _
            i N j)) := by
  unfold PartnerExp.exper
  rw [partnerExp_K Q hG1 hH1 hNp i N j]
  rfl

end FromPatch

/-- the partner of the constructed patches is the explicit corrected partner -/
theorem made_partner {At : AtlasData S.I.G lab Wst p} [IsFiniteMeasure ν]
    {T : Set (Measure (unitAreaLocus S.P.A))} [Fact (ν (lab ⁻¹' T) ≠ 0)]
    {Fl : ∀ k, k ≤ S.I.G.V.N - 2 → FlatBundle S.FI 0 → bSub S.FI k} {r : ℕ}
    {hr1 : r + 1 ≤ S.I.G.V.N - 2} {Kr : Set ((ℕ × (atlT At).𝒜) × (Fin p → ℝ))}
    {K : DiscreteAssembly.DiscreteConstants} {hd : K.d = S.I.G.V.dV} {pG : (atlT At).𝒜 → ℕ}
    {𝒢 : Set (ℕ × (atlT At).𝒜)} {lbl : ℕ × (atlT At).𝒜 → Measure (unitAreaLocus S.P.A)}
    {pix : ℕ × (atlT At).𝒜 → ℕ} {q : Bool} {LC : LabelCode (unitAreaLocus S.P.A)}
    {hlbl : Measurable lbl} {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr}
    {hδ : 0 < δ} {nN : ℕ} {Ln : FlatLineIn (unitAreaLocus S.P.A) (ℕ × (atlT At).𝒜) nN}
    {W : ℕ → unitAreaLocus S.P.A → ℝ} {Bst : ℝ} {Rs : ℕ → Set (unitAreaLocus S.P.A)} {j₀ : ℕ}
    {Gs : {s : Set (unitAreaLocus S.P.A) // MeasurableSet s}} {δy cy : {c : ℝ // 0 < c}}
    {Q : DiscPatchIn At (fun _ => ⊤) ν T
      (stdCode S.I.G (atlT At) hd q LC hlbl hpix hc hcr hδ) Ln W Bst Rs j₀ Kr δy cy Gs}
    (h : Sat16Disc.Made S.FI Fl hr1 pG 𝒢 Q) (i : Fin Q.Kp) (N j : ℕ)
    (z : ((ℕ × (atlT At).𝒜) × (Fin p → ℝ)) × (ℕ × (atlT At).𝒜)) :
    Q.Φg i N j z = PhiB (atlT At) j z.1.1 z.2 z.1.2 := by
  obtain ⟨Rl, Pln, L, Vt, Cq, CW, δyr, ρ, Rb, Z, hP, hG, hρ, hρ₁, hs, hW, hRs, hH, hw, hBs, -, -,
    hQ, -⟩ := h
  subst hQ
  rfl

set_option maxHeartbeats 3200000 in
/-- **Lemma 8.5 from the facts at a stage**: the patches, the partner and the depth comparison are
those constructed in the proof of Proposition 9.8 (`Sat16Disc.exists_discPartG`,
`Sat17Disc.depthsOK_of`), before the discreteness of `J_x` is used -/
theorem domination_of [IsProbabilityMeasure ν] (h : S.Initial ν) (D : S.StageData ν)
    (V : VisitLab D lab) (hsecR : SecRegAt S.I.G ν) (At : AtlasData S.I.G lab Wst p) (hp : 1 ≤ p)
    (dq : ℕ) {T : Set (Measure (unitAreaLocus S.P.A))} (hTm : MeasurableSet T)
    [hF : Fact (ν (lab ⁻¹' T) ≠ 0)]
    (hfacts : ∀ᵐ ζ ∂ν, lab ζ ∈ T → ∀ j : ℕ, LabFacts S.I lab Wst p (bwd j (lab ζ)))
    {r : ℕ} (hr : r + 1 ≤ S.dimB)
    {Rl : Prop} {Pln : Submodule ℝ (Fin S.I.G.V.dV → ℝ) → S.I.G.Mt → Prop}
    (hkind : ∀ {δ cy : {c : ℝ // 0 < c}} {Cy : ℝ≥0}, YTail S.I ν δ cy Cy → δ.1 ≤ 1 → ∀ Cq,
      Sat16Com.StageKind S.FI D.Fl hr At (fun _ => ⊤) ν T Rl Pln (max Cq 0) δ.1)
    {𝒢 : Set (ℕ × (atlT At).𝒜)} (hused : IsUsed S.I (atlT At) (lblOf At) 𝒢)
    (hvis : ∀ᵐ ω ∂(stageMeas ν lab T), ω ∈ VisOK S.I (atlT At) (lblOf At) lab 𝒢)
    (hX : ∀ Kr, Sat11Com.RetReg (atlT At) Kr →
      ∃ Tf : FlagLabelIn S.I S.FI (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) (atlT At) Kr,
        (∀ᵐ ω ∂ν, lab ω ∈ T → ∀ j, ω ∈ Tf.H j))
    (hHsec : ∀ Kr (Tf : FlagLabelIn S.I S.FI (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr)
        (atlT At) Kr), (∀ᵐ ω ∂ν, lab ω ∈ T → ∀ j, ω ∈ Tf.H j) →
          ∀ δ : ℝ, δ ≤ 1 → ∀ n, HsecAll (sub At n) (fun _ => ⊤) ν T (Tf.depth D.flag.1).L δ) :
    Domination D (stageMeas ν lab T) hr At (Sat13Disc.qB dq) := by
  have := S.coverFacts
  have := S.isProb
  intro ε hε
  obtain ⟨e, he0, het, heε⟩ := exists_eighth hε
  have hLD := labelData_of_isLabelling ν h.uInv lab V.isLab
  have hΦb : PhiLocBdd S.I.G := S.T.C₀.G.phiLocBdd
  have hpp := At.plaqueProper hΦb S.gd.sec_bdd fun _ => ⊤
  -- the compact restriction of the earlier points
  obtain ⟨Kr, hKrR, hKrm, hKrl⟩ := Sat12Com.exists_retReg_stage S.hg S.hκ S.P.𝔐 S.x₀ S.hμ.affine
    S.hμ.ergodic S.hμ.support S.hdich S.huniq ν h.carried h.uInv h.height h.ae_complete
    hsecR.secReg (atlT At) hpp lab T he0.ne'
  obtain ⟨Cq, hCq⟩ := S.I.tightSeq_qnPin_any S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdich S.huniq S.osel S.hmb ν h.carried h.uInv h.height D.Fl D.flag.1 hr lab T
    hF.out e he0
  obtain ⟨δ₀, cy, Cy₀, hY₀⟩ := Sat14Disc.exists_yperp_tail S.I S.hg S.hκ S.x₀ S.hμ.affine
    S.hμ.ergodic S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.hmb S.FI S.osel ν h.carried
    h.uInv h.sys h.height
  obtain ⟨δy, hδ1, hY⟩ := hY₀.exists_le_one
  obtain ⟨Ct, hCt, hCtg, tF, htN, hP⟩ := Sat16Disc.exists_discPartG (δy := δy) (cy := cy) S.gd S.i7
    S.iotaBdd S.secIso hΦb (Sat11Com.sysLB S.hg S.hκ S.P.𝔐 S.hμ.affine S.hμ.ergodic) S.I.shear
    hsecR h.ae_good h.supp0 h.ae_complete D.flag.1 hLD hTm hfacts δy.2 (hkind hY hδ1 Cq)
    (pG := fun _ => 0) measurable_const ((finite_singleton 0).subset (by rintro _ ⟨_, rfl⟩; rfl))
    (measurable_lblR_of_atlas At.toLabelAtlasL) hused he0.ne'
  obtain ⟨DL₀, hDH₀⟩ := hX Kr hKrR
  obtain ⟨DL, hDt, hDH⟩ := DL₀.exists_withTerm htN
    (Q := fun H => ∀ᵐ ω ∂ν, lab ω ∈ T → ∀ j, ω ∈ H j) hDH₀
  obtain ⟨Cst, hCst⟩ := Sat14Disc.exists_normFun S.gd D.flag.1.2.1 DL
  obtain ⟨Cen, hCen⟩ := Sat14Disc.exists_endFun S.gd
    (Sat10Top.rsys_lb S.hg S.hκ S.P.𝔐 S.hμ.affine S.hμ.ergodic) D.flag.1.2.1 DL
  obtain ⟨W, hWD⟩ := (DL.depth D.flag.1).exists_isDepth (D.flag.1.1 _ _) (D.flag.1.1 _ _)
  obtain ⟨Kb, n₀, -, -, hP⟩ := hP hKrR DL hDt Cst Cen hCst W hWD
  obtain ⟨Np, Kp, Ap, ρ, cw, hρ, hρl, hcw, -, -, j₁, RmP, pix, r1, r2, r3, x1, x2, x3, hP⟩ :=
    hP n₀ le_rfl 1 (fun _ => 0) measurable_const (fun _ => one_pos) 0 1 one_pos
  have hWm := hWD.flat.hW
  refine ⟨W, hWm, fun C₀ hC₀ => ?_, max (2 / cy.1) (3 / δy.1) + 1, Kp, n₀, Ap, pix, fun _ => 0, cw,
    add_pos_of_pos_of_nonneg ((div_pos two_pos cy.2).trans_le (le_max_left _ _)) zero_le_one, hcw,
    fun c₀ cr₀ hc₀ hcr₀ hcc hcrc => ?_⟩
  · refine ⟨(DL.depth D.flag.1).Ct + Cst C₀, ?_⟩
    filter_upwards [ae_stageMeas_of_ae ν hDH, ae_stageMeas_lab_mem ν hLD.meas hTm] with Y h1 h2 j hj
      hY
    have h3 := hWD.term j hj Y (h1 h2 j)
    have h4 := (hCst C₀ hC₀ j Y (h1 h2 j) hY).1
    have h5 := (DL.depth D.flag.1).hCt Y
    obtain ⟨p1, p2⟩ := DL.hpos j Y (h1 h2 j)
    have h6 : D.hodgeDepth hr j Y = j - Real.log (eucl (S.I.wCan S.FI
        (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) (τB S.FI Y))) +
          hodLog S.I S.FI (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) j Y := by
      unfold StageData.hodgeDepth Disc38Mesh.stageDepthP Disc38Mesh.paperDepth hodLog
      rw [Real.log_div p1.ne' p2.ne']
      ring
    rw [h3, h6]
    have h7 : (DL.depth D.flag.1).L.flatLog j Y = Real.log |DL.ln
      (PlaqueAtlasT.earlyPt (atlT At) j Y).1 ⬝ᵥ flatRep S.I S.FI
        (D.Fl r (Nat.le_of_succ_le hr)) (D.Fl (r + 1) hr) j Y| := rfl
    rw [← h7] at h4
    rw [abs_le] at h4 h5 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]
  obtain ⟨jL, RmL, hLt, hGy⟩ := Sat14Disc.exists_lateSet_gy S.hg S.hκ S.x₀ S.hμ.affine S.hμ.ergodic
    S.hμ.support S.hdich S.huniq S.osel S.hmb ν h.carried h.uInv h.height D.flag.1 lab T hF.out hKrm
    DL hWD.flat.hW hWD.cmp (q := Sat13Disc.qB 0) (fun h0 => absurd rfl (Sat13Disc.qB_true.1 h0))
    0 1 one_pos 0 hcw he0
  let Sc : StdChoice (P := atlT At) (K := S.dimK) rfl (Sat13Disc.qB dq)
      (measurable_lblR_of_atlas At.toLabelAtlasL) (stageMeas ν lab T) (fun _ => 0) 𝒢 0 hc₀ hcr₀
      one_pos :=
    { Bst := max (2 / cy.1) (3 / δy.1) + 1, j₀ := max j₁ jL, Rm := RmP ∩ RmL
      hRm := r1.inter hLt.meas, ε := e + e + e, hRm_lt := fun j => ?_
      pix := pix, hpix := x1, Np := Np, hNp := x2, ρ := ρ, hpixOK := x3 _ _ }
  swap
  · rw [compl_inter, preimage_union]
    refine (measure_union_le _ _).trans_lt ((add_le_add (r2 j) (hLt.loss j).le).trans_lt ?_)
    exact ENNReal.lt_add_right (ENNReal.add_ne_top.2 ⟨het, het⟩) he0.ne'
  obtain ⟨CI, hCI⟩ := Sat7DiscChart.exists_isRec S.I S.FI S.hg S.hκ S.x₀ S.hμ.affine S.hμ.support
    S.hmb ν h.carried h.ae_complete h.uInv h.height D.Fl D.flag.1 hr lab T (atlT At) hpp hWD.flat.hW
    Cq hCq Sc.toChoice
  have hlblS := Sat6Labels.hlblS_of_earlier (Wf := fun _ => ⊤) V.isLab V.earlier At.toLabelAtlasL
  obtain ⟨Gs, hGs1, hGs⟩ := Sat15Disc.exists_srcSet hvis
  have hHs : ∀ n, HsecAll (sub At n) (fun _ => ⊤) ν T (DL.depth D.flag.1).L δy.1 :=
    hHsec Kr DL hDH δy.1 hδ1
  obtain ⟨Q, eQ, hMd, e2, -, ⟨eK, hAp⟩, e5⟩ := hP hc₀ hcr₀ one_pos hcc hcrc hcw.le le_rfl Sc rfl
    inter_subset_left (le_max_left _ _) (lt_add_one _) hCI hp hlblS hGs1 hGs hY hHs hDH
  have hN := fun j x h1 h2 => (hCst Q.Cb Q.hCb j x h1 h2).1
  set Fm := Sat14Disc.fam Q S.i7 hLD hTm hlblS hfacts hY hN hHs hDH hGs (DL.depth D.flag.1).hlbl
    with hFm
  set CR := stageCR (atlT At) ν h.supp0 h.ae_complete lab T CI.toV2 with hCR
  have hDp := Sat17Disc.depthsOK_of (DL := DL) (Fm := Fm) e5 (fun _ => subset_rfl)
    (fun j hj ω h => hWD.term j hj ω h) (fun _ _ => rfl) (fun j _ h => DL.finrank_Gp j h) hcw.le
    (fun j ω hj hH hh hR _ hu => Sat14Disc.GYSmall.with_term (hGy j ω ((le_max_right j₁ jL).trans
      ((Sat14Disc.j₀_of_isRec hCI).ge.trans hj)) hh (Sat13Disc.Rg_subset_Rm hCI hR).2) hH hu)
    (fun i j ω h => by
      rw [Sat14Disc.qn_of_isRec hCI]
      exact hCst Q.Cb Q.hCb j ω (Q.hit_H i j h) (Q.base_mem i j h))
    (fun ω h1 h2 => (hCen _ (Q.hCb.union hCt)).1 ω h1 (Or.inr h2))
    (fun i j ω h h2 => (hCen _ (Q.hCb.union hCt)).2 j ω (Q.hit_H i j h) (Or.inr h2)
      (Or.inl (Q.base_mem i j h)))
    (Sat14Disc.mem_of_termSet fun y hy => r3 (Sat13Disc.Rg_subset_Rm hCI hy).1)
  have hG1 : ∀ᵐ Y ∂(stageMeas ν lab T), Y ∈ lblG0 ν (atlT At) Sc.code lab :=
    ae_stageMeas_of_ae ν ((measure_eq_zero_iff_ae_notMem.1 (lblG0_compl_null hlblS)).mono
      fun _ h => not_not.1 h)
  have hH1 : ∀ᵐ Y ∂(stageMeas ν lab T), ∀ j, Y ∈ HLn Gs (DL.depth D.flag.1).L j := by
    filter_upwards [ae_stageMeas_of_ae ν hDH, ae_stageMeas_lab_mem ν hLD.meas hTm, hGs] with Y a b c
    exact fun j => ⟨⟨a b j, a b 0⟩, c⟩
  let E : Fin Q.Kp → PartnerExp At (Sat13Disc.qB dq) (stageMeas ν lab T) :=
    partnerExp Q hG1 hH1 x2
  have hΦ : ∀ i N j q, (stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).Φp i N j q =
      (E i).Φ j q := fun i N j q =>
    Prod.ext rfl (made_partner hMd i N j (PlaqueAtlasT.earlyPt (atlT At) j q.1, q.2))
  have hpt : Q.pt = fun _ => 0 := funext fun a =>
    Nat.lt_one_iff.1 ((Q.hNpt a).trans_eq e2)
  subst eK
  refine ⟨E, fun j => CR.ι j ⁻¹' CR.Rt, CR.j₀, Q.CT ^ p,
    fun i => ⟨eQ, hAp i, rfl, hpt, rfl, rfl, rfl⟩, fun j => CR.hι j CR.measurableSet_Rt, ?_,
    fun i N j hj => ⟨?_, ?_⟩⟩
  · filter_upwards [hKrl] with N hN
    have h1 : ∀ j, stageMeas ν lab T (⋃ i, (E i).hit j ∩ CR.ι j ⁻¹' CR.Rt)ᶜ ≤
        (stageMeas ν lab T).map (PlaqueAtlasT.earlyPt (atlT At) j) Krᶜ + (CR.ηq + CR.εG) := by
      intro j
      rw [Measure.map_apply (PlaqueAtlasT.measurable_earlyPt _ j) hKrm.compl]
      refine le_trans ?_ ((measure_union_le _ _).trans (add_le_add le_rfl
        (CR.measure_not_Rt_le j)))
      refine measure_mono_ae ?_
      filter_upwards [Fm.hcovP j] with Y h2 h3
      by_contra h4
      rw [mem_union, not_or] at h4
      have h5 : Y ∈ CR.ι j ⁻¹' CR.Rt := not_not.1 h4.2
      obtain ⟨i, hi⟩ := mem_iUnion.1 (h2 (not_not.1 h4.1) ((CR.mem_Rt_iff (CR.htmι j Y)).1 h5).2)
      exact h3 (mem_iUnion.2 ⟨i, hi, h5⟩)
    have h2 : CR.ηq + CR.εG = e + 2 * (e + e + e) := by
      obtain ⟨K₁, -, -, -, -, q1, q2, -⟩ := hCI
      exact congrArg₂ (· + ·) q1 q2
    calc _ ≤ _ := Finset.sum_le_sum fun j _ => h1 j
      _ ≤ N * e + N * (CR.ηq + CR.εG) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            Nat.add_sub_cancel]
          exact add_le_add hN le_rfl
      _ ≤ N * ε := by rw [← mul_add, h2]; exact mul_le_mul_right heε _
  · have h1 := Sat17Disc.ae_partner hDp i (Ret := fun _ j => CR.ι j ⁻¹' CR.Rt)
      (fun _ j => CR.hι j CR.measurableSet_Rt) (N := N) hj subset_rfl
    have h2 : (E i).pairs Sc.Bst hWm N j (fun j => CR.ι j ⁻¹' CR.Rt)
        = hitE (stageMeas ν lab T) (fun N j => patchHs ((stageMsg ν h.supp0 h.ae_complete lab T CI
          Fm.L).ιp i) ((stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).Hcp i) j ∩ CR.ι j ⁻¹' CR.Rt)
          (patchV W Sc.Bst ((stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).ιp i)
            ((stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).Hcp i))
          (stageRow h.supp0 h.ae_complete CI Fm.L hWD.flat (DL.depth D.flag.1).hlbl i
            (Fm.PR i)).measurable_patchV
          ((stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).κp i) N j := by
      have h3 : (fun _ => (E i).K : ℕ → ℕ → _) =
          (stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).κp i := by
        funext N j; exact partnerExp_K Q hG1 hH1 x2 i N j
      unfold PartnerExp.pairs
      rw [h3]
      rfl
    rw [h2]
    filter_upwards [h1] with q ⟨a1, a2, a3, a4, a5⟩
    refine ⟨a1, _, a3.trans (hΦ i N j q), a5, ?_⟩
    have h4 := mjOf_spec W Sc.Bst (E i).hit N j q.1
    change 0 ≤ W j q.1 - ((((E i).v W Sc.Bst N j q.1).1 : ℤ) : ℝ) ∧
      W j q.1 - ((((E i).v W Sc.Bst N j q.1).1 : ℤ) : ℝ) < 2 at h4
    rw [abs_le] at a5 ⊢
    constructor <;> linarith [h4.1, h4.2, a5.1, a5.2]
  · intro u hu hu01 huH
    obtain ⟨B, hB⟩ := hDp i
    have := Fm.sb𝒜p
    have hFR := stageRow h.supp0 h.ae_complete CI Fm.L hWD.flat (DL.depth D.flag.1).hlbl i (Fm.PR i)
    have h1 := B.hdom hFR.hι hFR.hHc
      (stageRow h.supp0 h.ae_complete CI Fm.L hWD.flat (DL.depth D.flag.1).hlbl i (Fm.PR i)).hθm
      (stageRow h.supp0 h.ae_complete CI Fm.L hWD.flat (DL.depth D.flag.1).hlbl i (Fm.PR i)).hθ
      hWm (fun j => CR.hι j CR.measurableSet_Rt)
      (fun j ω hω => ((CR.mem_Rt_iff (CR.htmι j ω)).1 hω).1) CR.hι
      ((stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).hΦp i) (N := N) hj hu hu01 huH
      (hFR.measurable_patchV N j)
    have h2 : B.Cdom = ((Q.CT ^ p : ℝ≥0) : ℝ≥0∞) *
        ((2 * ⌈(2 + Real.log 2 : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0∞) := by
      rw [show B.Cdom = (Fm.PBI i).Cdom from congrArg PatchBranchPre.Cdom hB]
      show (((1 : ℕ) : ℝ≥0∞) * (Q.CT : ℝ≥0∞) ^ p) * _ = _
      rw [Nat.cast_one, one_mul, ENNReal.coe_pow]
    rw [h2] at h1
    have h3 : (E i).Φ j = (stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).Φp i N j :=
      funext fun q => (hΦ i N j q).symm
    have h4 : (E i).exper Sc.Bst hWm N j u =
        DiscreteLoss.experiment (stageMeas ν lab T) u (patchV W Sc.Bst
          ((stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).ιp i)
            ((stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).Hcp i) N j)
          (hFR.measurable_patchV N j)
          ((stageMsg ν h.supp0 h.ae_complete lab T CI Fm.L).κp i N j) :=
      partnerExp_exper Q hG1 hH1 x2 i hWm N j u (hFR.measurable_patchV N j)
    rw [h3, h4]
    exact h1

end Proof

/-- the section is regular at almost every point of `ν` and of the earlier laws, for the fundamental
domain chosen for `ν` -/
theorem Initial.secRegAt (h : S.Initial ν) : SecRegAt (S.atLaw ν).I.G ν := by
  have := h.prob
  exact S.T.secRegAt S.hg S.hκ S.hμ.affine S.hμ.ergodic S.hμ.support h.carried h.height

/-- (D) **the assertion of Lemma 8.5 at all stages** for a set `T` of labels with `dim S(η) = s`:
`Domination` at the positive stages `0 ≤ ℓ < n` and at the negative stages `1 ≤ k ≤ n` (where
`S(η) = K`) for which the labels in `T` satisfy the section hypothesis, for every plaque atlas over
the canonical planes of the stage; `ρ = stageMeas ν lab T` is `ν` conditioned on the labels in
`T` -/
def DominationAt (D : S.StageData ν) (hprob : IsProbabilityMeasure ν)
    (lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A))
    (T : Set (Measure (unitAreaLocus S.P.A))) (h0 : ν (lab ⁻¹' T) ≠ 0) (s : ℕ) : Prop :=
  have : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  (∀ (ℓ : ℕ) (hℓ : ℓ < D.n), (∀ η ∈ T, D.SecPos ℓ η) →
    ∀ At : AtlasData S.I.G lab (Sat8Rel.stgPlane S.i7 S.gd S.FI D.Fl ν lab s ℓ) (1 + s + ℓ),
      Domination D (stageMeas ν lab T) (S.I.rkP_succ_le hℓ) At (Sat13Disc.qB (S.I.G.V.r - s))) ∧
  ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ D.n), (∀ η ∈ T, D.SecNeg k η) → s = S.I.G.V.r →
    ∀ At : AtlasData S.I.G lab (Sat17Disc.stgPlaneN S.i7 S.gd S.FI D.Fl ν k
      (S.I.G.V.dV - (k + 1))) (S.I.G.V.dV - (k + 1)),
      Domination D (stageMeas ν lab T) (S.I.rknP_succ_le hk1 hk) At false

/-- Lemma 8.5 for a section that is regular for `ν` and the earlier laws -/
theorem lemma_8_5_of_secReg [hprob : IsProbabilityMeasure ν] (h : S.Initial ν)
    (D : S.StageData ν) (hsecR : SecRegAt S.I.G ν)
    {lab : unitAreaLocus S.P.A → Measure (unitAreaLocus S.P.A)} (V : VisitLab D lab) (s : ℕ)
    {T : Set (Measure (unitAreaLocus S.P.A))} (hTm : MeasurableSet T)
    (hTs : ∀ η ∈ T, D.dimStab η = s) (h0 : ν (lab ⁻¹' T) ≠ 0) :
    DominationAt D hprob lab T h0 s := by
  have hF : Fact (ν (lab ⁻¹' T) ≠ 0) := ⟨h0⟩
  have := S.coverFacts
  have := S.isProb
  have hrow : ∀ q : S.I.G.Mt, S.I.G.harmQ q (S.I.G.dev q).2 ≤ 1 := fun q => (S.T.hRS.harm_y q).le
  refine ⟨fun ℓ hℓ hsec At => ?_, fun k hk1 hk hsec hsr At => ?_⟩
  · have hp : 1 + s + ℓ ≤ S.I.G.V.dV - 1 := Sat8Rel.stage_dim_le S.I hF.out hTs hℓ.le
    have hPlA := fun At' => Sat17Disc.stagePl_pos S.i7 S.gd hp At' (fun _ => ⊤) D.flag.1.1 h.uInv
      V.isLab V.earlier h.supp0 h.ae_complete D.diag (gap_Γ S.I) D.flag.2.2 hℓ.le hTm hTs hsec
    have hPl := hPlA At
    have hlblS := Sat6Labels.hlblS_of_earlier (Wf := fun _ => ⊤) V.isLab V.earlier
      At.toLabelAtlasL
    have : PolishSpace (unitAreaLocus S.P.A) :=
      Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
    obtain ⟨𝒢, hUs, hVs⟩ := Sat15Disc.exists_used (P := atlT At) (lbl := lblOf At) (lab := lab)
      (Sat17Disc.ae_lab_pos_pl S.i7 At _ V.isLab V.earlier h.supp0 h.ae_complete D.diag (gap_Γ S.I)
        D.flag hℓ hTm hTs hPl (hlblS := hlblS)) (ae_stageMeas_of_ae ν hlblS)
    have key := domination_of h D V hsecR At (by omega) (S.I.G.V.r - s) hTm hPl.facts
      (S.I.rkP_succ_le hℓ) (fun hY hδ Cq => Sat17Disc.stageKind_pos_pl S.hg S.hκ S.x₀ S.hμ.affine
        S.hμ.ergodic S.hμ.support S.hdich S.huniq (Sat6.hlen S.P.𝔐) S.I S.FI S.osel hrow S.i7
        S.secIso ν h.uInv h.sys h.height h.ae_good h.supp0 h.ae_complete hY hδ V.isLab V.earlier
        D.diag (gap_Γ S.I) D.flag hℓ hTm hTs At (fun _ => ⊤) Cq hPl) hUs hVs
      (fun Kr hKr => Sat17Disc.exists_flagLabel_pos_pl S.i7 S.gd S.FI D.Fl Kc (Γm S.I) (Γp S.I)
        S.hg S.hκ S.x₀ At (fun _ => ⊤) h.uInv h.height V.isLab V.earlier h.supp0 h.ae_complete
        D.diag (gap_Γ S.I) D.flag hℓ hTs hPl hTm hKr)
      (fun Kr Tf hTf δ hδ n => Sat17Disc.hsecAll_pos_pl S.i7 S.gd S.hg S.hκ S.x₀ S.hμ.support S.hmb
        hrow S.deckPerm S.secIso h.carried h.supp0 h.uInv h.height V.isLab V.earlier h.ae_complete
        D.diag (gap_Γ S.I) D.flag hℓ hδ At (fun _ => ⊤) hTm hTs hsec Tf hTf (sub At n) (hPlA _))
    exact key
  · subst hsr
    have h2N := S.I.two_le_N (S.I.G.sec S.x₀)
    have hdV := S.I.dV_eq
    have hkN : k ≤ (S.I.G.V.N - 2) / 2 := hk
    have hPlA := fun At' => Sat17Disc.stagePl_neg S.i7 S.gd D.flag.1.1 h.uInv V.earlier D.diag
      (gap_Γ S.I) D.flag.2.2 h.ae_complete rfl At' (fun _ => ⊤) V.isLab h.supp0 hk hTm hTs hsec
    have hPl := hPlA At
    have hlblS := Sat6Labels.hlblS_of_earlier (Wf := fun _ => ⊤) V.isLab V.earlier
      At.toLabelAtlasL
    have : PolishSpace (unitAreaLocus S.P.A) :=
      Labels.polishSpace_unitAreaLocus (g := g) (κ := κ)
    obtain ⟨𝒢, hUs, hVs⟩ := Sat15Disc.exists_used (P := atlT At) (lbl := lblOf At) (lab := lab)
      (Sat17Disc.ae_lab_neg_pl S.i7 rfl At _ V.isLab V.earlier h.supp0 h.ae_complete D.diag
        (gap_Γ S.I) D.flag hk hTm hTs hPl (hlblS := hlblS)) (ae_stageMeas_of_ae ν hlblS)
    have key := domination_of h D V hsecR At (by omega) 0 hTm hPl.facts
      (S.I.rknP_succ_le hk1 hk) (fun hY hδ Cq => Sat17Disc.stageKind_neg_pl S.hg S.hκ S.x₀
        S.hμ.affine S.hμ.ergodic S.hμ.support S.hdich S.huniq S.I S.FI S.osel hrow S.i7
        S.secIso ν h.uInv h.height h.ae_good h.supp0 h.ae_complete hY hδ V.isLab V.earlier
        D.diag (gap_Γ S.I) D.flag hk1 hk rfl hTm hTs At (fun _ => ⊤) Cq hPl) hUs hVs
      (fun Kr hKr => Sat17Disc.exists_flagLabel_neg_pl S.i7 S.gd S.FI D.Fl Kc (Γm S.I) (Γp S.I)
        S.hg S.hκ S.x₀ rfl At (fun _ => ⊤) h.uInv h.height V.isLab V.earlier h.supp0 h.ae_complete
        D.diag (gap_Γ S.I) D.flag hk1 hk hTs hPl hTm hKr)
      (fun Kr Tf hTf δ hδ n => Sat17Disc.hsecAll_neg_pl S.i7 S.gd S.hg S.hκ S.x₀ S.hμ.support S.hmb
        hrow S.deckPerm S.secIso h.carried h.supp0 h.uInv h.height V.isLab V.earlier h.ae_complete
        D.diag (gap_Γ S.I) D.flag hk1 hk rfl hδ At (fun _ => ⊤) hTm hTs hsec Tf hTf (sub At n)
        (hPlA _))
    exact key

/-- **Lemma 8.5 (Domination of the corrected partner)** (tex 3213–3295): "In the experiment (8.2)
impose the compact, margin and operator bounds used for the correction above.  Let `λ'_j` be the
image under `(a, x, a') ↦ (a', x')`.  Then `λ'_j ≤ C₁ (2⌈C₂⌉ + 1) 𝔪_j`.  Here `C₁` bounds the
inverse section Jacobian times the ratio of the two normalizing volumes, and `C₂` bounds
`|m + log(d b'_j)|` on the good pairs.  Both are uniform in `N`."

`ν` satisfies the hypotheses of Theorem 1.10, `lab` labels `ν` and the earlier laws (it exists,
`exists_visitLab`), and `T` is a set of labels of positive mass at which the section hypothesis of
the stage holds and `dim S(η) = s`; `ρ = stageMeas ν lab T` is `ν` conditioned on these labels.  The
two parts are the positive stages `0 ≤ ℓ < n` and the negative stages `1 ≤ k ≤ n` (where `S(η) = K`,
as in Section 7.4) and `At` is any plaque atlas over the canonical planes of the stage
(`exists_atlas`).  The assertion is `DominationAt`, `Domination`; the
experiment, its kernel and the corrected
partner `x' = (x + v₀)/Ω(x + v₀, y')` are defined in `PartnerExp`.

Differences: the retained sources, whose loss is as small as one likes, the bound of the widths and
the finitely many patches are asserted to exist ("impose the … bounds used for the correction"),
the patches (sets of cubes and patch indices) before the widths; `C₂ = 2 + log 2`; the
constant depends on the loss and not on `N`, `j`, the patch or the density.  The fundamental
domain of the section `M → M̃` is the one chosen for `ν` (`S.atLaw ν`).  The labels are not assumed
exceptional and no case of Corollary 7.15 is assumed, so the statement is not vacuous. -/
theorem lemma_8_5 (h : S.Initial ν) (D : (S.atLaw ν).StageData ν)
    {lab : unitAreaLocus (S.atLaw ν).P.A → Measure (unitAreaLocus (S.atLaw ν).P.A)}
    (V : VisitLab (S := S.atLaw ν) D lab) (s : ℕ) {T : Set (Measure (unitAreaLocus (S.atLaw
        ν).P.A))}
    (hTm : MeasurableSet T) (hTs : ∀ η ∈ T, D.dimStab η = s) (h0 : ν (lab ⁻¹' T) ≠ 0) :
    DominationAt (S := S.atLaw ν) D h.atLaw.prob lab T h0 s :=
  lemma_8_5_of_secReg (S := S.atLaw ν) (hprob := h.atLaw.prob) h.atLaw D h.secRegAt V s hTm hTs h0

end Setting

end Sat21
end RationalBilliards
