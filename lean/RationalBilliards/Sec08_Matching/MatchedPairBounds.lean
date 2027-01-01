/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.LengthTestStage
import RationalBilliards.Sec09_Counting.DiscreteGridNumbers
import RationalBilliards.Sec09_Counting.PatchOfMessage

/-!
# The bounds of the matched pairs of a discrete stage

For the message code of the stage: a drawn partner lies in the matching cell of its source almost
surely (`HitFibre.null`), and a matched pair satisfies the bounds of tex 3063–3067, 3399 and
3471–3473 (`std_pairOK`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageDiscV7 Disc38AbsTest
  StageTestsV4 Sat10Len Sat13Disc Sat12Disc
open Dynamics Moduli Thm18 StageCodingV3 StageGoodBlocks StageGraphObjs StageChartsV2 StratumCharts
  ChartRestStage MixedCase

/-! ## The frame of a plaque -/

section Frame

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {p : ℕ}

/-- the frame applied to `(1, z)`, on complete components -/
lemma labFrame_cons_sec {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {P : PlaqueAtlas G Wf p} {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (z : Fin p → ℝ) :
    labFrame G P a *ᵥ (Fin.cons 1 z : Fin (p + 1) → ℝ) =
      G.secX (P.cmp a.2) + G.secι (P.cmp a.2) (P.w₀ a.2 + P.Lsec a.2 z) := by
  rw [labFrame_cons G P ha]
  show (G.dev (G.Φ (P.cmp a.2) (P.w₀ a.2 + P.Lsec a.2 z))).1 = _
  rw [(G.sec_spec ha).2.2.2]

/-- the frame split at a point `(1, z₀)` of the plaque -/
lemma labFrame_split {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {P : PlaqueAtlas G Wf p} {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (z₀ : Fin p → ℝ)
    (c : Fin (p + 1) → ℝ) :
    labFrame G P a *ᵥ c = c 0 • (labFrame G P a *ᵥ (Fin.cons 1 z₀ : Fin (p + 1) → ℝ)) +
      G.secι (P.cmp a.2) (P.Lsec a.2 (Fin.tail c - c 0 • z₀)) := by
  have e : c = c 0 • (Fin.cons 1 z₀ : Fin (p + 1) → ℝ) +
      ((Fin.cons 1 (Fin.tail c - c 0 • z₀) : Fin (p + 1) → ℝ) - Fin.cons 1 0) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.tail]
  conv_lhs => rw [e, mulVec_add, mulVec_smul, mulVec_sub, labFrame_cons_sec ha (Fin.tail c - _),
    labFrame_cons_sec ha 0]
  congr 1
  rw [map_zero, add_zero, map_add]
  abel

/-- the first coordinate is the pairing with the second row -/
lemma pair_labFrame {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)}
    {P : PlaqueAtlas G Wf p} {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (c : Fin (p + 1) → ℝ) :
    G.V.Ωf (labFrame G P a *ᵥ c) (labRow G P a) = c 0 := by
  have h1 : ∀ z : Fin p → ℝ, G.V.Ωf (labFrame G P a *ᵥ (Fin.cons 1 z : Fin (p + 1) → ℝ))
      (labRow G P a) = 1 := fun z => by
    rw [labFrame_cons G P ha, ← labRow_eq G P ha z]; exact G.dev_area _
  have h2 : ∀ z : Fin p → ℝ, G.V.Ωf (G.secι (P.cmp a.2) (P.Lsec a.2 z)) (labRow G P a) = 0 :=
    fun z => by
      have h3 := labFrame_split ha 0 (Fin.cons 1 z)
      simp only [Fin.cons_zero, one_smul, smul_zero, sub_zero, Fin.tail_cons] at h3
      have h4 := h1 z
      rw [h3, map_add, LinearMap.add_apply, h1 0] at h4
      linarith
  rw [labFrame_split ha 0 c, map_add, LinearMap.add_apply, h2, add_zero, map_smul,
    LinearMap.smul_apply, h1 0, smul_eq_mul, mul_one]

lemma eucl_sub_le' {n : ℕ} (u v : Fin n → ℝ) : eucl (u - v) ≤ eucl u + eucl v := by
  rw [eucl_eq_norm, eucl_eq_norm, eucl_eq_norm, WithLp.toLp_sub]; exact norm_sub_le _ _

lemma eucl_smul_low {n : ℕ} (t : ℝ) (v : Fin n → ℝ) : eucl (t • v) = |t| * eucl v :=
  MixedCase.eucl_smul t v

end Frame

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  {I : StratumInputs 𝔐 μ} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {K : DiscreteConstants} {hd : K.d = I.G.V.dV}
  {𝒢 : Set (ℕ × P.𝒜)} {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)}
  {T : Measure (unitAreaLocus A) → Submodule ℝ (Fin I.G.V.dV → ℝ)} {Rb κ₂ ρ : ℝ} {pG : P.𝒜 → ℕ}
  {pix : ℕ × P.𝒜 → ℕ} {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)}
  {hlbl : Measurable lbl} {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr}
  {hδ : 0 < δ}

/-- the norm bound of the relative part `1 - π` -/
noncomputable def cRel (V : VModel) : ℝ := 1 + cIn V * cAP V

lemma cRel_nonneg (V : VModel) : 0 ≤ cRel V := by
  have := cIn_nonneg V; have := cAP_nonneg V
  unfold cRel; positivity

lemma eucl_rel_le (w : Fin I.G.V.dV → ℝ) :
    eucl ((1 - absProj I.G) *ᵥ w) ≤ cRel I.G.V * eucl w := by
  rw [sub_mulVec, one_mulVec, Sat13Disc.absProj_eq]
  refine (eucl_sub_le' _ _).trans ?_
  have h1 := (eucl_incl_le I.G.V _).trans
    (mul_le_mul_of_nonneg_left (eucl_absP_le I.G.V w) (cIn_nonneg I.G.V))
  unfold cRel; linarith

/-- the constant of the bounds along the cube -/
noncomputable def cΔ (K : DiscreteConstants) (V : VModel) (κ₂ c cr Bm : ℝ) (q : Bool) (M : ℝ) : ℝ :=
  cRel V * (CLs K V κ₂ * (c * Bm + κQ q * cr) * M)

/-- the constant of the absolute part -/
noncomputable def cHH (K : DiscreteConstants) (V : VModel) (κ₂ c M : ℝ) : ℝ :=
  cAP V * (CLs K V κ₂ * c * (cIn V * (cAP V * M)))

/-- **the bounds of a matched pair, proved** (tex 3063–3067, 3399, 3471–3473) -/
theorem std_pairOK {𝒜p : Type} {v : ℕ → ℕ → unitAreaLocus A → ℤ × 𝒜p} {gl : 𝒜p → ℕ × P.𝒜} {dP : ℕ}
    {c₀ : 𝒜p → Fin (p + 1) → ℝ} {cw : 𝒜p → Fin (dP + 1) → Fin (p + 1) → ℝ}
    {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}
    (hP : PixOK I.G P hd pG 𝒢 Rb ρ pix) (hG : ∀ a ∈ 𝒢, LabOK I.G P lbl T a) (hκ : 0 ≤ κ₂)
    (hs : PatchSmall K I.G.V κ₂ ρ) {N j : ℕ} {ω : unitAreaLocus A} {a' : ℕ × P.𝒜}
    (hgl : gl (v N j ω).2 = (PlaqueAtlasT.earlyPt P j ω).1)
    (hSr : SrcOK I.G P 𝒢 lbl T Rb κ₂ (PlaqueAtlasT.earlyPt P j ω).1)
    (hx : eucl (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ srcCone I.G P j ω) ≤ Rb)
    (hp : pix (PlaqueAtlasT.earlyPt P j ω).1 = pix a')
    (h : ∀ k, |(stdCode I.G P hd q LC hlbl hpix hc hcr hδ).pc a' k -
      (stdCode I.G P hd q LC hlbl hpix hc hcr hδ).pc (PlaqueAtlasT.earlyPt P j ω).1 k| ≤
        c * Real.exp (-((v N j ω).1 : ℝ)))
    (h' : ∀ k, |(stdCode I.G P hd q LC hlbl hpix hc hcr hδ).gc a' k -
      (stdCode I.G P hd q LC hlbl hpix hc hcr hδ).gc (PlaqueAtlasT.earlyPt P j ω).1 k| ≤
        cr * Real.exp (-(j : ℝ)))
    {Bm : ℝ} (hBm0 : 0 ≤ Bm) (hBm : q = true → Real.exp ((j : ℝ) - (v N j ω).1) ≤ Bm)
    (hKz : q = false → ∀ k ∈ I.G.V.K,
      ∃ e, k = labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ e)
    (hρ : Sat11Row.CxR I.G hd Rb * (I.G.V.dV * ρ) ≤ 1 / 2)
    {Mc : ℝ} (h0 : eucl (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c₀ (v N j ω).2) ≤ Mc)
    (hw : ∀ i, eucl (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ cw (v N j ω).2 i) ≤ Mc)
    {Cb : ℝ} (hbas : ∀ e, eucl (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ e) ≤ 1 →
      ∃ (a₀ : ℝ) (al : Fin (dP + 1) → ℝ),
        e = a₀ • c₀ (v N j ω).2 + ∑ i, al i • cw (v N j ω).2 i ∧ |a₀| + ∑ i, |al i| ≤ Cb) :
    PairOK P Kr v gl c₀ cw Cb (cΔ K I.G.V κ₂ c cr Bm q Rb) (cΔ K I.G.V κ₂ c cr Bm q Mc)
      (cHH K I.G.V κ₂ c Mc) N j (ω, a') := by
  set a := (PlaqueAtlasT.earlyPt P j ω).1 with ha
  set mz := (v N j ω).1 with hmz
  have hca := (hG a hSr.mem).1
  have hRb : 0 ≤ Rb := (eucl_nonneg _).trans hx
  have hL := CLs_nonneg K I.G.V hκ
  have hq := κQ_nonneg q
  have es : 0 ≤ c * Real.exp (-(mz : ℝ)) := by positivity
  have es' : 0 ≤ cr * Real.exp (-(j : ℝ)) := by positivity
  have hBm0 : 0 ≤ c * Bm + κQ q * cr := add_nonneg (mul_nonneg hc.le hBm0) (mul_nonneg hq hcr.le)
  -- at `Q = 0` the increment has no relative part
  have rel0 : q = false → ∀ x : Fin (p + 1) → ℝ,
      (1 - absProj I.G) *ᵥ (gIncL I.G P a a' *ᵥ x) = 0 := fun hq0 x => by
    set w := gIncL I.G P a a' *ᵥ x with hw'
    have h2 : (1 - absProj I.G) *ᵥ w = relIn I.G.V (relP I.G.V w) := by
      rw [sub_mulVec, one_mulVec, Sat13Disc.absProj_eq]
      conv_lhs => rw [split_eq I.G.V w]
      rw [map_add, I.G.V.absP_incl]
      have h3 : I.G.V.absP (relIn I.G.V (relP I.G.V w)) = 0 := by
        have h4 := congrArg I.G.V.absP (split_eq I.G.V w)
        rw [map_add, I.G.V.absP_incl] at h4
        exact left_eq_add.1 h4
      rw [h3, add_zero]; abel
    obtain ⟨e, he⟩ := hKz hq0 (relIn I.G.V (relP I.G.V w)) (LinearMap.mem_ker.2 (by
      have h4 := congrArg I.G.V.absP (split_eq I.G.V w)
      rw [map_add, I.G.V.absP_incl] at h4
      exact left_eq_add.1 h4))
    have h5 := (gIncN_mem I.G.V (std_htr hP hG hκ hs hSr hp) x).2 e (by
      rw [← he]
      have h4 := congrArg I.G.V.absP (split_eq I.G.V w)
      rw [map_add, I.G.V.absP_incl] at h4
      exact left_eq_add.1 h4)
    rw [← he] at h5
    have h6 : relP I.G.V (relIn I.G.V (relP I.G.V w)) = relP I.G.V w := by
      have h4 := congrArg (relP I.G.V) (split_eq I.G.V w)
      have h7 : relP I.G.V (I.G.V.incl (I.G.V.absP w)) = 0 := by
        simp [relP, VModel.incl]
      rw [map_add, h7, zero_add] at h4
      exact h4.symm
    rw [h6] at h5
    rw [h2, dotProduct_self_eq_zero.1 h5, map_zero]
  -- the full increment, scaled
  have full : ∀ x : Fin (p + 1) → ℝ, eucl (Real.exp (j : ℝ) • ((1 - absProj I.G) *
      gIncL I.G P a a') *ᵥ x) ≤
        cΔ K I.G.V κ₂ c cr Bm q (eucl (labFrame I.G P a *ᵥ x)) := fun x => by
    rcases Bool.eq_false_or_eq_true q with hq1 | hq0
    swap
    · rw [← mulVec_mulVec, rel0 hq0 x, smul_zero, show eucl (0 : Fin I.G.V.dV → ℝ) = 0 by
        rw [eucl_eq_norm]; simp]
      exact mul_nonneg (cRel_nonneg _) (mul_nonneg (mul_nonneg hL hBm0) (eucl_nonneg _))
    replace hBm := hBm hq1
    have h1 := std_full hP hG hκ hs hSr hp es es' h h' x
    rw [gIncLK_mulVec, coneMatK_eq_labFrame I.G P hd hca, eucl_rowCast7, eucl_rowCast7] at h1
    rw [eucl_smul_low, abs_of_pos (Real.exp_pos _), ← mulVec_mulVec]
    have h2 := (eucl_rel_le (I := I) (gIncL I.G P a a' *ᵥ x)).trans
      (mul_le_mul_of_nonneg_left h1 (cRel_nonneg I.G.V))
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
    have h3 : Real.exp (j : ℝ) * (c * Real.exp (-(mz : ℝ)) + κQ q * (cr * Real.exp (-(j : ℝ)))) ≤
        c * Bm + κQ q * cr := by
      have e1 : Real.exp (j : ℝ) * Real.exp (-(mz : ℝ)) = Real.exp ((j : ℝ) - mz) := by
        rw [← Real.exp_add]; rfl
      have e2 : Real.exp (j : ℝ) * Real.exp (-(j : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc _ = c * (Real.exp (j : ℝ) * Real.exp (-(mz : ℝ))) +
            κQ q * cr * (Real.exp (j : ℝ) * Real.exp (-(j : ℝ))) := by ring
        _ ≤ _ := by
            rw [e1, e2, mul_one]
            exact add_le_add (mul_le_mul_of_nonneg_left hBm hc.le) le_rfl
    have hn := eucl_nonneg (labFrame I.G P a *ᵥ x)
    have h4 : 0 ≤ cRel I.G.V * CLs K I.G.V κ₂ * eucl (labFrame I.G P a *ᵥ x) :=
      mul_nonneg (mul_nonneg (cRel_nonneg _) hL) hn
    calc _ = cRel I.G.V * CLs K I.G.V κ₂ * eucl (labFrame I.G P a *ᵥ x) * (Real.exp (j : ℝ) *
          (c * Real.exp (-(mz : ℝ)) + κQ q * (cr * Real.exp (-(j : ℝ))))) := by ring
      _ ≤ cRel I.G.V * CLs K I.G.V κ₂ * eucl (labFrame I.G P a *ᵥ x) * (c * Bm + κQ q * cr) :=
          mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by unfold cΔ; ring
  have mono : ∀ {M M' : ℝ}, M ≤ M' → cΔ K I.G.V κ₂ c cr Bm q M ≤ cΔ K I.G.V κ₂ c cr Bm q M' :=
    fun hM => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM (mul_nonneg hL hBm0))
      (cRel_nonneg _)
  -- the absolute part, scaled
  have abst : ∀ x : Fin (p + 1) → ℝ, eucl (labFrame I.G P a *ᵥ x) ≤ Mc →
      eucl (Real.exp (mz : ℝ) • I.G.V.absP ((absProj I.G * gIncL I.G P a a') *ᵥ x)) ≤
        cHH K I.G.V κ₂ c Mc := fun x hxM => by
    have h1 := std_abs hP hG hκ hs hSr hp es h x
    rw [gIncLK_mulVec, coneMatK_eq_labFrame I.G P hd hca, absK_mulVec_rowCast,
      absK_mulVec_rowCast, eucl_rowCast7, eucl_rowCast7, Sat13Disc.absProj_eq,
      Sat13Disc.absProj_eq] at h1
    rw [eucl_smul_low, abs_of_pos (Real.exp_pos _), ← mulVec_mulVec, Sat13Disc.absProj_eq,
      I.G.V.absP_incl]
    set w := gIncL I.G P a a' *ᵥ x with hw'
    have n1 := cIn_nonneg I.G.V
    have n2 := cAP_nonneg I.G.V
    have h2 : eucl (I.G.V.absP w) ≤ cAP I.G.V * eucl (I.G.V.incl (I.G.V.absP w)) := by
      have := eucl_absP_le I.G.V (I.G.V.incl (I.G.V.absP w))
      rwa [I.G.V.absP_incl] at this
    have h3 : eucl (I.G.V.incl (I.G.V.absP (labFrame I.G P a *ᵥ x))) ≤
        cIn I.G.V * (cAP I.G.V * Mc) :=
      (eucl_incl_le I.G.V _).trans (mul_le_mul_of_nonneg_left ((eucl_absP_le I.G.V _).trans
        (mul_le_mul_of_nonneg_left hxM n2)) n1)
    have h4 := h2.trans (mul_le_mul_of_nonneg_left (h1.trans
      (mul_le_mul_of_nonneg_left h3 (mul_nonneg hL es))) n2)
    refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans (le_of_eq ?_)
    have e1 : Real.exp (mz : ℝ) * Real.exp (-(mz : ℝ)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc _ = cAP I.G.V * (CLs K I.G.V κ₂ * c * (cIn I.G.V * (cAP I.G.V * Mc))) *
          (Real.exp (mz : ℝ) * Real.exp (-(mz : ℝ))) := by ring
      _ = _ := by rw [e1, mul_one]; rfl
  refine
    { hbasis := hbas
      htr := std_htr hP hG hκ hs hSr hp
      hCΔ := (StageTestsV4.norm_le_eucl _).trans ((full _).trans (mono hx))
      hDw := fun i => (full _).trans (mono (hw i))
      hκ := ?_
      hHc := ?_
      hHw := fun i => ?_ }
  · -- `Ω(x, y') ≥ 1/2`
    show 0 < I.G.V.Ωf (labFrame I.G P a *ᵥ srcCone I.G P j ω) (labRow I.G P a')
    have h1 : I.G.V.Ωf (labFrame I.G P a *ᵥ srcCone I.G P j ω) (labRow I.G P a) = 1 := by
      rw [pair_labFrame hca]; rfl
    obtain ⟨-, -, -, h4⟩ := hP.hcl a a' hp hSr.mem hSr.row
    have h5 : eucl (labRow I.G P a - labRow I.G P a') ≤ I.G.V.dV * ρ := eucl_le_card h4
    have h6 := Sat11Row.abs_phiR_le I.G hd hx (rowCast I.G hd (labRow I.G P a - labRow I.G P a'))
    rw [Sat11Row.phiR_rowCast, eucl_rowCast7] at h6
    have h7 : Sat11Row.CxR I.G hd Rb * eucl (labRow I.G P a - labRow I.G P a') ≤
        Sat11Row.CxR I.G hd Rb * (I.G.V.dV * ρ) := mul_le_mul_of_nonneg_left h5
      (mul_nonneg (le_max_right _ _) (Sat11Row.entrySum_nonneg' _))
    rw [map_sub, h1] at h6
    have := (abs_le.1 (h6.trans (h7.trans hρ))).2
    linarith
  · show eucl (Real.exp (mz : ℝ) • I.G.V.absP ((absProj I.G * gIncL I.G P (gl (v N j ω).2) a') *ᵥ
      c₀ (v N j ω).2)) ≤ _
    rw [hgl]; exact abst _ h0
  · show eucl (Real.exp (mz : ℝ) • I.G.V.absP ((absProj I.G * gIncL I.G P (gl (v N j ω).2) a') *ᵥ
      cw (v N j ω).2 i)) ≤ _
    rw [hgl]; exact abst _ (hw i)

/-- labels with the same bin of the constructed code at the integer `m` lie in one patch and their
coordinates differ by at most the sides of the cells (tex 2868–2880) -/
theorem close_of_ψS {N j : ℕ} {mz : ℤ} {a a' : ℕ × P.𝒜}
    (h : (stdCode I.G P hd q LC hlbl hpix hc hcr hδ).ψS N j mz a' =
      (stdCode I.G P hd q LC hlbl hpix hc hcr hδ).ψS N j mz a) :
    pix a = pix a' ∧
    (∀ k, |(stdCode I.G P hd q LC hlbl hpix hc hcr hδ).pc a' k -
      (stdCode I.G P hd q LC hlbl hpix hc hcr hδ).pc a k| ≤ c * Real.exp (-(mz : ℝ))) ∧
    ∀ k, |(stdCode I.G P hd q LC hlbl hpix hc hcr hδ).gc a' k -
      (stdCode I.G P hd q LC hlbl hpix hc hcr hδ).gc a k| ≤ cr * Real.exp (-(j : ℝ)) :=
  ⟨(congrArg (fun w => w.2.1) h).symm,
    fun k => abs_sub_le_of_cellZ (mul_pos hc (Real.exp_pos _)) (congrArg (fun w => w.2.2.1) h) k,
    fun k => abs_sub_le_of_cellZ (mul_pos hcr (Real.exp_pos _)) (congrArg (fun w => w.2.2.2) h) k⟩

end Sat15Disc

namespace DiscreteBuilder24

open StratumDisc StratumSkel StratumDisc2 PatchCharts DiscreteBuilder22 DiscreteBuilder21
  ProbabilityTheory

section Null

variable {X 𝒜 Xs Pt Y Bin : Type} [MeasurableSpace X] [MeasurableSpace 𝒜] [StandardBorelSpace 𝒜]
  [Nonempty 𝒜] [MeasurableSpace Xs] [StandardBorelSpace Xs] [Nonempty Xs] [MeasurableSpace Pt]
  [MeasurableSpace Y] {ρ : Measure X} [IsFiniteMeasure ρ] {W : ℕ → X → ℝ} {Bst : ℝ}
  {ι : ℕ → X → 𝒜 × Xs} {Hc : ℕ → Set (𝒜 × Xs)} {θ : ℕ → 𝒜 × Xs → X}
  {κ : ℕ → ℕ → Kernel (ℤ × 𝒜) Pt} {Φ : ℕ → ℕ → X × Pt → Y} {τ : ℕ → X → Y}
  {Rs : ℕ → Set X} {qd : ℕ → X → ℝ} {Cq : ℝ} {j₀ : ℕ}

/-- **The pairs off the matching cell of the source are null in the hit experiment of the patch**
(tex 2903–2904, 3687–3689): they are put into the exceptional sets
(`Sat10Geom.TermPairs.toWitness`), and the bounds of the pairs (`PairOK`) are needed in the
matching cells only -/
theorem PatchBranchPre.HitFibre.null {B : PatchBranchPre ρ W Bst ι Hc θ κ Φ τ Rs qd Cq j₀}
    (h : B.HitFibre) [∀ N j, IsMarkovKernel (κ N j)] [MeasurableSpace Bin] [MeasurableEq Bin]
    (N j : ℕ) (ψg : ℤ → Pt → Bin) (hψg : ∀ m, Measurable (ψg m))
    (href : ∀ m m' a a', |m' - m| ≤ 1 → B.ψ N j m a' = B.ψ N j m a →
      ψg m' (B.gl a') = ψg m' (B.gl a)) (Ret : ℕ → ℕ → Set X)
    (hH : ∀ N j, MeasurableSet (patchHs ι Hc j ∩ Ret N j))
    (hv : ∀ N j, Measurable (patchV W Bst ι Hc N j)) :
    hitE ρ (fun N j => patchHs ι Hc j ∩ Ret N j) (patchV W Bst ι Hc) hv κ N j
      {q | ψg (patchV W Bst ι Hc N j q.1).1 q.2 ≠
        ψg (patchV W Bst ι Hc N j q.1).1 (B.gl (patchV W Bst ι Hc N j q.1).2)} = 0 := by
  have hj : Measurable fun w : ℤ × Pt => ψg w.1 w.2 :=
    measurable_from_prod_countable_right fun m => hψg m
  have h1 : Measurable fun q : X × Pt => ψg (patchV W Bst ι Hc N j q.1).1 q.2 :=
    hj.comp ((measurable_fst.comp ((hv N j).comp measurable_fst)).prodMk measurable_snd)
  have h2 : Measurable fun q : X × Pt => ψg (patchV W Bst ι Hc N j q.1).1
      (B.gl (patchV W Bst ι Hc N j q.1).2) :=
    hj.comp ((measurable_fst.comp ((hv N j).comp measurable_fst)).prodMk
      (B.hgl.comp (measurable_snd.comp ((hv N j).comp measurable_fst))))
  have hE : ∀ᵐ q ∂(hitE ρ (fun N j => patchHs ι Hc j ∩ Ret N j) (patchV W Bst ι Hc) hv κ N j),
      ψg (patchV W Bst ι Hc N j q.1).1 q.2 =
        ψg (patchV W Bst ι Hc N j q.1).1 (B.gl (patchV W Bst ι Hc N j q.1).2) := by
    refine Measure.ae_compProd_of_ae_ae ((h1.prodMk h2) measurableSet_diagonal) ?_
    filter_upwards [ae_restrict_mem (hH N j)] with ω hω
    rw [Kernel.comap_apply]
    exact (h.stage N j ψg hψg href hω.1).mono fun b hb => hb _ (by simp)
  exact ae_iff.1 hE

end Null

end DiscreteBuilder24
end RationalBilliards
