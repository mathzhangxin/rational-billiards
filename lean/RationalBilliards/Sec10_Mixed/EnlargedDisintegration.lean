/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.EnlargedPlaques
import RationalBilliards.Sec09_Counting.EarlierLawsDisintegration
import RationalBilliards.Sec10_Mixed.EnlargedIncidence

/-!
# The disintegration of the earlier laws along the enlarged sections

"The same reasoning applies to the modified planes of Sections 10 and 11" (tex 3658–3673); also tex
4117–4132 and 4408–4416. The density of the earlier points in the enlarged plaques is bounded, at
every visit, by a constant that depends only on a compact set of the base (`OuterConstE`); the law
of the label and the coordinate follows (`EnlIn.law_al`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat10Inc

open GeomCharts GeomAtlas Dynamics Moduli Thm18 StratumCharts StratumDisc2 StageChartsV2 PlaqueLabel
open StageIncV3 Sat9Mix

/-! ## Affine change of the coordinate -/

section Affine

variable {Ω 𝒱 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒱] [MeasurableSpace 𝒜] {q : ℕ}

/-- **Affine change of the coordinate of a plaque**, depending on the label -/
theorem map_affine_le {m : Measure Ω} {f : Ω → 𝒱 × (Fin q → ℝ)} (hf : Measurable f)
    {L : Measure 𝒱} (hL : L univ ≤ 1) {c : ℝ≥0∞} (hle : m.map f ≤ c • L.prod volume)
    {a : 𝒱 → 𝒜} (ha : Measurable a) {t : 𝒱 → Fin q → ℝ} {M : 𝒱 → Matrix (Fin q) (Fin q) ℝ}
    (hT : Measurable fun y : 𝒱 × (Fin q → ℝ) => t y.1 + M y.1 *ᵥ y.2) {R : Set 𝒱}
    (hR : MeasurableSet R) {δ : ℝ} (hδ : 0 < δ) (hdet : ∀ v ∈ R, δ ≤ |(M v).det|)
    (hfR : ∀ᵐ ω ∂m, (f ω).1 ∈ R) :
    (L.map a) univ ≤ 1 ∧
      m.map (fun ω => (a (f ω).1, t (f ω).1 + M (f ω).1 *ᵥ (f ω).2)) ≤
        (c * ENNReal.ofReal δ⁻¹) • (L.map a).prod volume := by
  have hLf : IsFiniteMeasure L := ⟨hL.trans_lt ENNReal.one_lt_top⟩
  refine ⟨by rw [Measure.map_apply ha MeasurableSet.univ, preimage_univ]; exact hL, ?_⟩
  have hTm : Measurable fun y : 𝒱 × (Fin q → ℝ) => (a y.1, t y.1 + M y.1 *ᵥ y.2) :=
    (ha.comp measurable_fst).prodMk hT
  refine Measure.le_iff.2 fun E hE => ?_
  have hE' : MeasurableSet ((fun y : 𝒱 × (Fin q → ℝ) => (a y.1, t y.1 + M y.1 *ᵥ y.2)) ⁻¹' E ∩
      R ×ˢ univ) := (hTm hE).inter (hR.prod MeasurableSet.univ)
  have h1 : m.map (fun ω => (a (f ω).1, t (f ω).1 + M (f ω).1 *ᵥ (f ω).2)) E ≤ m.map f
      ((fun y : 𝒱 × (Fin q → ℝ) => (a y.1, t y.1 + M y.1 *ᵥ y.2)) ⁻¹' E ∩ R ×ˢ univ) := by
    have hTf : Measurable fun ω => (a (f ω).1, t (f ω).1 + M (f ω).1 *ᵥ (f ω).2) := hTm.comp hf
    rw [Measure.map_apply hTf hE, Measure.map_apply hf hE']
    refine measure_mono_ae ?_
    filter_upwards [hfR] with ω hω hωE
    exact ⟨hωE, hω, mem_univ _⟩
  refine h1.trans ((hle _).trans ?_)
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc, Measure.prod_apply hE',
    Measure.prod_apply hE, lintegral_map (measurable_measure_prodMk_left hE) ha]
  have hvm : Measurable fun v => (volume : Measure (Fin q → ℝ)) (Prod.mk (a v) ⁻¹' E) :=
    (measurable_measure_prodMk_left hE).comp ha
  rw [← lintegral_const_mul _ hvm]
  refine mul_le_mul_right (lintegral_mono fun v => ?_) _
  by_cases hv : v ∈ R
  · have hd : (M v).det ≠ 0 := fun h0 => by
      have := hdet v hv; rw [h0, abs_zero] at this; linarith
    have hd' : LinearMap.det (M v).mulVecLin ≠ 0 := by rwa [Matrix.det_mulVecLin]
    have e : Prod.mk v ⁻¹' ((fun y : 𝒱 × (Fin q → ℝ) => (a y.1, t y.1 + M y.1 *ᵥ y.2)) ⁻¹' E ∩
        R ×ˢ univ) = (M v).mulVecLin ⁻¹' ((t v + ·) ⁻¹' (Prod.mk (a v) ⁻¹' E)) := by
      ext z; simp [hv]
    rw [e, Measure.addHaar_preimage_linearMap _ hd', measure_preimage_add, Matrix.det_mulVecLin]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [abs_inv]
    exact inv_anti₀ hδ (hdet v hv)
  · have e : Prod.mk v ⁻¹' ((fun y : 𝒱 × (Fin q → ℝ) => (a y.1, t y.1 + M y.1 *ᵥ y.2)) ⁻¹' E ∩
        R ×ˢ univ) = ∅ := by
      ext z; simp [hv]
    rw [e, measure_empty]; exact zero_le

/-- the matrix of the change of coordinates: `α` on the first `p` coordinates, the last column `(b,
γ)` -/
noncomputable def colM {p : ℕ} (α : ℝ) (b : Fin p → ℝ) (γ : ℝ) :
    Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => ℝ)
    (Fin.lastCases (motive := fun _ => ℝ) γ (fun _ => 0) j)
    (fun k => Fin.lastCases (motive := fun _ => ℝ) (b k) (fun l => if k = l then α else 0) j) i

lemma colM_mulVec_castSucc {p : ℕ} (α : ℝ) (b : Fin p → ℝ) (γ : ℝ) (z : Fin (p + 1) → ℝ)
    (k : Fin p) : (colM α b γ *ᵥ z) k.castSucc = α * z k.castSucc + b k * z (Fin.last p) := by
  simp [colM, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

lemma colM_mulVec_last {p : ℕ} (α : ℝ) (b : Fin p → ℝ) (γ : ℝ) (z : Fin (p + 1) → ℝ) :
    (colM α b γ *ᵥ z) (Fin.last p) = γ * z (Fin.last p) := by
  simp [colM, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

lemma det_colM {p : ℕ} (α : ℝ) (b : Fin p → ℝ) (γ : ℝ) : (colM α b γ).det = α ^ p * γ := by
  rw [Matrix.det_of_isUpperTriangular, Fin.prod_univ_castSucc]
  · simp [colM]
  · intro i j hij
    have hij' : j < i := hij
    refine Fin.lastCases ?_ (fun k => ?_) i (motive := fun i => j < i → colM α b γ i j = 0) hij'
    · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun l _ => ?_) j
      simp [colM]
    · refine Fin.lastCases (fun h => absurd h (not_lt.2 (Fin.castSucc_lt_last k).le))
        (fun l h => ?_) j
      have : k ≠ l := fun h' => by subst h'; exact absurd h (lt_irrefl _)
      simp [colM, this]

end Affine

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

variable {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-! ## The density in the enlarged plaques -/

section Dens

variable {D : AtlasData I.G lab Wst p}

/-- **`c₀` is a density constant of the enlarged plaques over `C`** (as `OuterConst`): for every
law, stage set, family of conditional laws and retained sets over `C` at which the added direction
is not in the stage plane -/
def OuterConstE (E : EnlIn D) (C : Set (unitAreaLocus A)) (c₀ : ℝ≥0∞) : Prop :=
  ∀ (ν : Measure (unitAreaLocus A)) (S : Set (Measure (unitAreaLocus A))), MeasurableSet S →
    (∀ᵐ ζ ∂ν, lab ζ ∈ S → ∀ j : ℕ, EnlFacts E (bwd j (lab ζ))) →
    ∀ F : unitAreaLocus A → Measure (unitAreaLocus A), (∀ ζ, F ζ ≤ lab ζ) →
    ∀ Rt : ℕ → Set (unitAreaLocus A), (∀ j, MeasurableSet (Rt j)) →
      (∀ j, Rt j ⊆ goodAt I.G j) → (∀ j, ∀ ω ∈ Rt j, SL2.aSL (-(j : ℝ)) • ω ∈ C) →
      (∀ j, ∀ ω ∈ Rt j, resid (D.frq (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)) ≠ 0) →
    ∃ L : ℕ → unitAreaLocus A → Measure (ELab I p),
      (∀ j ζ, L j ζ univ ≤ 1) ∧ ∀ j, ∀ᵐ ζ ∂(stageMeas ν lab S),
        ((F ζ).restrict (Rt j)).map (fun ω => E.rd (secAtJ I.G j ω)) ≤ c₀ • (L j ζ).prod volume

/-- **A density constant of the enlarged plaques exists for every compact set of the base** -/
theorem exists_outerConstE (I7 : Sec7Inputs I.G) (GD : GeomData I) (hι : SecIotaBdd I.G)
    (E : EnlIn D) {C : Set (unitAreaLocus A)} (hC : IsCompact C) :
    ∃ c₀ : ℝ≥0∞, c₀ ≠ ∞ ∧ OuterConstE E C c₀ := by
  classical
  obtain ⟨K, hK, hCK⟩ := GD.sec_bdd C hC
  obtain ⟨B, N, c, hB, hc0, hct, hN, hport⟩ :=
    exists_portion I.G I7.continuous_Φ hι hK (p + 1) E.hL
  refine ⟨(N + 1 : ℕ) / c, (ENNReal.div_lt_top (ENNReal.natCast_ne_top _) hc0).ne,
    fun ν S hSm hfacts F hF Rt hRt hgood hcpt hres => ?_⟩
  have hbig : ∀ j, ∀ ω ∈ Rt j, (E.rd (secAtJ I.G j ω)).1 ∈ bigLab E.ev B c := by
    intro j ω hω
    set q := secAtJ I.G j ω with hq
    have hqC : I.G.comp q ∈ I.G.completeC := (hgood j hω).2
    have hqK : q ∈ K := hCK _ (hcpt j ω hω) ((I.G.smul_mem_support_iff _ _).2 (hgood j hω).1)
    have hev : ∀ z, E.ev ((E.rd q).1, z) =
        I.G.Φ (I.G.comp q) (w0f (E.frE q) E.L (D.wq q) + sh (E.frE q) E.L z) := by
      intro z
      show I.G.Φ (cmpDec I.G D.hstd D.b₀ (cmpCode I.G D.hstd (I.G.comp q))) _ = _
      rw [cmpDec_cmpCode]; rfl
    show c ≤ secVol (E.ev ⁻¹' B) _
    rw [secVol_eq E.measurable_ev hB]
    simp only [hev]
    refine hport _ hqC _ (frPlus_orth (D.F.orth _ _) (hres j ω hω)) _
      (zf (E.frE q) E.L (D.wq q)) (zf_mem _) ?_
    show I.G.Φ _ (w0f (E.frE q) E.L (D.wq q) + sh (E.frE q) E.L (zf (E.frE q) E.L (D.wq q))) ∈ K
    rw [w0f_add_sh, EnlIn.Φ_wq D hqC]
    exact hqK
  have h : ∀ j ζ, ∃ L : Measure (ELab I p), L univ ≤ 1 ∧ (EnlFacts E (bwd j (lab ζ)) →
      ((F ζ).restrict (Rt j)).map (fun ω => E.rd (secAtJ I.G j ω)) ≤
        ((N + 1 : ℕ) / c) • L.prod volume) := by
    intro j ζ
    by_cases hf : EnlFacts E (bwd j (lab ζ))
    · have := hf.1
      obtain ⟨L, h1, h2⟩ := density_visit I.G E.measurable_rd E.measurable_ev
        (fun q hq => E.ev_rd hq) (lab ζ) j (hf.rectS I7) hB (by simpa using hN (bwd j (lab ζ)))
        hc0 hct (hRt j) (hgood j) (hbig j)
      exact ⟨L, h1, fun _ => (Measure.map_mono (Measure.restrict_mono le_rfl (hF ζ))
        (E.measurable_rd.comp (measurable_secAtJ I.G j))).trans h2⟩
    · exact ⟨0, by simp, fun h => absurd h hf⟩
  choose L h1 h2 using h
  refine ⟨L, h1, fun j => ?_⟩
  filter_upwards [ae_stageMeas_of_ae ν hfacts, ae_stageMeas_lab_mem ν D.hlab hSm] with ζ h3 h4
  exact h2 j ζ (h3 h4 j)

end Dens

/-! ## The label and the coordinate of `EnlIncP` -/

section Chart

variable {D : AtlasData I.G lab Wst p} (E : EnlIn D)

namespace EnlIn

/-- the frame of the stage plane in an enlarged label -/
def frL (v : ELab I p) : Fin p → Fin (I.G.V.dV - 1) → ℝ := fun k => v.2.2.1 k.castSucc

/-- **the label of the plaque of `D` through the corner of the enlarged cube**, with the ergodic
label of the point -/
noncomputable def alC (v : ELab I p) : Code I.G :=
  (v.1, w0f (frL v) D.L v.2.1, v.2.2.2.1, 0, 0)

/-- the scale of the last coordinate -/
noncomputable def gam (v : ELab I p) : ℝ := E.L * rinv (frL v) v.2.2.2.2

/-- the matrix of the change of coordinates -/
noncomputable def zcM (v : ELab I p) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  colM (E.L / D.L) (fun k => -(E.gam v / D.L) * (frL v k ⬝ᵥ v.2.2.2.2)) (E.gam v)

/-- the translation of the change of coordinates -/
noncomputable def zcT (v : ELab I p) : Fin (p + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) (zf (frL v) D.L v.2.1) 0

/-- **the coordinate of the point of the enlarged plaque in the chart `(t, z, s)`** -/
noncomputable def zcC (y : ELab I p × (Fin (p + 1) → ℝ)) : Fin (p + 1) → ℝ :=
  zcT (D := D) y.1 + E.zcM y.1 *ᵥ y.2

lemma measurable_frL : Measurable (frL (I := I) (p := p)) := by
  have h : Measurable fun v : ELab I p => v.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  exact measurable_pi_iff.2 fun k => (measurable_pi_apply k.castSucc).comp h

lemma measurable_eL : Measurable fun v : ELab I p => v.2.2.2.2 :=
  measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))

lemma measurable_w0L : Measurable fun v : ELab I p => v.2.1 :=
  measurable_fst.comp measurable_snd

lemma measurable_alC : Measurable (alC (D := D)) :=
  measurable_fst.prodMk ((measurable_w0f_joint measurable_frL measurable_w0L D.L).prodMk
    ((measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).prodMk
      measurable_const))

lemma measurable_gam : Measurable E.gam :=
  (measurable_rinv measurable_frL measurable_eL).const_mul _

lemma measurable_zcC : Measurable E.zcC := by
  have hz : ∀ k : Fin (p + 1), Measurable fun y : ELab I p × (Fin (p + 1) → ℝ) => y.2 k :=
    fun k => (measurable_pi_apply k).comp measurable_snd
  have hg : Measurable fun y : ELab I p × (Fin (p + 1) → ℝ) => E.gam y.1 :=
    E.measurable_gam.comp measurable_fst
  refine measurable_pi_iff.2 fun i => ?_
  refine Fin.lastCases ?_ (fun k => ?_) i
  · have e : (fun y : ELab I p × (Fin (p + 1) → ℝ) => E.zcC y (Fin.last p)) =
        fun y => E.gam y.1 * y.2 (Fin.last p) := by
      funext y; simp [zcC, zcT, zcM, colM_mulVec_last]
    rw [e]; exact hg.mul (hz _)
  · have e : (fun y : ELab I p × (Fin (p + 1) → ℝ) => E.zcC y k.castSucc) =
        fun y => zf (frL y.1) D.L y.1.2.1 k + (E.L / D.L * y.2 k.castSucc +
          -(E.gam y.1 / D.L) * (frL y.1 k ⬝ᵥ y.1.2.2.2.2) * y.2 (Fin.last p)) := by
      funext y; simp [zcC, zcT, zcM, colM_mulVec_castSucc]
    rw [e]
    have h1 : Measurable fun y : ELab I p × (Fin (p + 1) → ℝ) => zf (frL y.1) D.L y.1.2.1 k :=
      (measurable_pi_apply k).comp ((measurable_zf_joint measurable_frL measurable_w0L D.L).comp
        measurable_fst)
    have h2 : Measurable fun y : ELab I p × (Fin (p + 1) → ℝ) => frL y.1 k ⬝ᵥ y.1.2.2.2.2 :=
      Sat8Rel.measurable_dotP ((measurable_pi_apply k).comp (measurable_frL.comp measurable_fst))
        (measurable_eL.comp measurable_fst)
    exact h1.add (((hz _).const_mul _).add (((hg.div_const _).neg.mul h2).mul (hz _)))

/-- **the point of the enlarged plaque in the section coordinates of the plaque `al` and the
direction** -/
theorem section_eq (v : ELab I p) (hv : v.2.2.1 = frPlus (frL v) v.2.2.2.2)
    (z : Fin (p + 1) → ℝ) :
    v.2.1 + sh v.2.2.1 E.L z = w0f (frL v) D.L v.2.1 +
      sh (frL v) D.L (fun k => E.zcC (v, z) k.castSucc) +
        E.zcC (v, z) (Fin.last p) • v.2.2.2.2 := by
  have hL : D.L ≠ 0 := D.hL.ne'
  have e1 : ∀ k : Fin p, E.zcC (v, z) k.castSucc = zf (frL v) D.L v.2.1 k +
      (E.L / D.L * z k.castSucc +
        -(E.gam v / D.L) * (frL v k ⬝ᵥ v.2.2.2.2) * z (Fin.last p)) := by
    intro k; simp [zcC, zcT, zcM, colM_mulVec_castSucc]
  have e2 : E.zcC (v, z) (Fin.last p) = E.gam v * z (Fin.last p) := by
    simp [zcC, zcT, zcM, colM_mulVec_last]
  have e3 : v.2.1 = w0f (frL v) D.L v.2.1 + sh (frL v) D.L (zf (frL v) D.L v.2.1) :=
    (w0f_add_sh _ _ _).symm
  conv_lhs => rw [e3, hv]
  rw [add_assoc, add_assoc]
  congr 1
  simp only [e1, e2, sh, Fin.sum_univ_castSucc, frPlus_castSucc, frPlus_last, resid, gam]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.sub_apply, mul_add,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_sub]
  have e4 : ∀ k : Fin p, D.L * (E.L / D.L * z k.castSucc * frL v k i) =
      E.L * (z k.castSucc * frL v k i) := fun k => by field_simp
  have e5 : ∀ k : Fin p, D.L * (-(E.L * rinv (frL v) v.2.2.2.2 / D.L) *
      (frL v k ⬝ᵥ v.2.2.2.2) * z (Fin.last p) * frL v k i) =
      -(E.L * (z (Fin.last p) * (rinv (frL v) v.2.2.2.2 *
        ((frL v k ⬝ᵥ v.2.2.2.2) * frL v k i)))) := fun k => by field_simp
  simp only [e4, e5, Finset.sum_neg_distrib]
  ring

end EnlIn

end Chart

/-! ## The rows, the planes and the law in the charts of `EnlIncP` -/

section Rows

variable {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

/-- the data `(x_b, y_b, ι_b)` of the charts of the planes are those of the section coordinates -/
lemma cmpData_eq {G : Cover (g := g) (κ := κ) μ} {b : G.Cmp} (hb : b ∈ G.completeC) :
    (cmpData G b).1 = G.secX b ∧ (cmpData G b).2.2 = G.secι b := by
  obtain ⟨-, -, -, h4⟩ := cmpData_spec G hb
  obtain ⟨-, -, -, h5⟩ := G.sec_spec hb
  have h : ∀ w, (cmpData G b).1 + (cmpData G b).2.2 w = G.secX b + G.secι b w := fun w => by
    have := (h4 w).symm.trans (h5 w)
    exact congrArg Prod.fst this
  have h0 : (cmpData G b).1 = G.secX b := by simpa using h 0
  exact ⟨h0, LinearMap.ext fun w => add_left_cancel ((h0 ▸ h w : _))⟩

/-- **The chart `(t, z, s) ↦ t x + L z + s vec` of the plane of a plaque enlarged by a vector**;
it is `Sat9Mix.enlCone` -/
noncomputable def vecCone (P : PlaqueAtlas I.G Wf p) (vec : ℕ × P.𝒜 → Fin I.G.V.dV → ℝ)
    (a : ℕ × P.𝒜) : Ep (p + 1) →ₗ[ℝ] (Fin I.G.V.dV → ℝ) :=
  coneV I.G P a.2 ∘ₗ headL p +
    ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.last (p + 1)) : Ep (p + 1) →L[ℝ] ℝ) :
      Ep (p + 1) →ₗ[ℝ] ℝ).smulRight (vec a)

lemma vecCone_apply (P : PlaqueAtlas I.G Wf p) (vec : ℕ × P.𝒜 → Fin I.G.V.dV → ℝ) (a : ℕ × P.𝒜)
    (u : Ep (p + 1)) : vecCone P vec a u =
      u 0 • ((cmpData I.G (P.cmp a.2)).1 + (cmpData I.G (P.cmp a.2)).2.2 (P.w₀ a.2)) +
        (cmpData I.G (P.cmp a.2)).2.2 (P.Lsec a.2 fun k => u k.succ.castSucc) +
          u (Fin.last (p + 1)) • vec a := rfl

/-- **`EnlIncP.hrow` at a label**: the chart at `(1, zc)` -/
lemma vecCone_cone1 (P : PlaqueAtlas I.G Wf p) (vec : ℕ × P.𝒜 → Fin I.G.V.dV → ℝ) (a : ℕ × P.𝒜)
    (hb : P.cmp a.2 ∈ I.G.completeC) {e : Fin (I.G.V.dV - 1) → ℝ}
    (hvec : vec a = I.G.secι (P.cmp a.2) e) (z : Fin (p + 1) → ℝ) :
    vecCone P vec a (cone1 z) = (I.G.dev (I.G.Φ (P.cmp a.2) (P.w₀ a.2 +
      P.Lsec a.2 (fun k => z k.castSucc) + z (Fin.last p) • e))).1 := by
  obtain ⟨h1, h2⟩ := cmpData_eq hb
  have e0 : (cone1 z : Ep (p + 1)) 0 = 1 := cone1_zero z
  have e1 : ∀ k : Fin p, (cone1 z : Ep (p + 1)) k.succ.castSucc = z k.castSucc := fun k => by
    rw [← Fin.succ_castSucc]; simp [cone1]
  have e2 : (cone1 z : Ep (p + 1)) (Fin.last (p + 1)) = z (Fin.last p) := by
    rw [← Fin.succ_last]; simp [cone1]
  rw [vecCone_apply, (I.G.sec_spec hb).2.2.2, h1, h2, hvec, e0, e2]
  simp only [e1, one_smul, map_add, map_smul]
  abel

/-- the chart is injective when the vector is not in the plane of the section -/
theorem vecCone_injective (P : PlaqueAtlas I.G Wf p) (vec : ℕ × P.𝒜 → Fin I.G.V.dV → ℝ)
    (a : ℕ × P.𝒜) (hb : P.cmp a.2 ∈ I.G.completeC) {e : Fin (I.G.V.dV - 1) → ℝ}
    (hvec : vec a = I.G.secι (P.cmp a.2) e) (he : e ∉ LinearMap.range (P.Lsec a.2)) :
    Function.Injective (vecCone P vec a) := by
  obtain ⟨h1, h2, h3, -⟩ := I.G.sec_spec hb
  obtain ⟨h4, h5⟩ := cmpData_eq hb
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [vecCone_apply, h4, h5, hvec] at hu
  have hΩ := congrArg (fun v => I.G.V.Ωf v (I.G.secY (P.cmp a.2))) hu
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h2, h3, smul_eq_mul,
    mul_one, add_zero, mul_zero, map_zero, LinearMap.zero_apply] at hΩ
  rw [hΩ, zero_smul, zero_add, ← map_smul, ← map_add] at hu
  have h6 : P.Lsec a.2 (fun k => u k.succ.castSucc) + u (Fin.last (p + 1)) • e = 0 :=
    h1 (by rw [map_zero]; exact hu)
  have h7 : u (Fin.last (p + 1)) = 0 := by
    by_contra h0
    apply he
    refine ⟨-((u (Fin.last (p + 1)))⁻¹ • fun k => u k.succ.castSucc), ?_⟩
    rw [map_neg, map_smul, eq_neg_of_add_eq_zero_left h6, smul_neg, neg_neg, smul_smul,
      inv_mul_cancel₀ h0, one_smul]
  rw [h7, zero_smul, add_zero] at h6
  have h8 : (fun k : Fin p => u k.succ.castSucc) = 0 := P.hLinj a.2 (by rw [map_zero]; exact h6)
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa using h7
  · refine Fin.cases ?_ (fun k => ?_) i
    · simpa using hΩ
    · simpa using congrFun h8 k

/-- the planes of two labels that differ by a translation of the enlarged section -/
theorem range_vecCone_le (P : PlaqueAtlas I.G Wf p) (vec : ℕ × P.𝒜 → Fin I.G.V.dV → ℝ)
    {a a' : ℕ × P.𝒜} (hb : P.cmp a.2 ∈ I.G.completeC) (hc : P.cmp a'.2 = P.cmp a.2)
    (hLs : P.Lsec a'.2 = P.Lsec a.2) {e : Fin (I.G.V.dV - 1) → ℝ}
    (hvec : vec a = I.G.secι (P.cmp a.2) e) (hvec' : vec a' = I.G.secι (P.cmp a.2) e)
    {τ : Fin p → ℝ} {σ : ℝ} (hw : P.w₀ a.2 = P.w₀ a'.2 + P.Lsec a.2 τ + σ • e) :
    LinearMap.range (vecCone P vec a) ≤ LinearMap.range (vecCone P vec a') := by
  obtain ⟨h4, h5⟩ := cmpData_eq hb
  rintro _ ⟨u, rfl⟩
  refine ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (Fin.cons (α := fun _ => ℝ) (u 0)
    fun k : Fin p => u k.succ.castSucc + u 0 * τ k) (u (Fin.last (p + 1)) + u 0 * σ)), ?_⟩
  rw [vecCone_apply, vecCone_apply, hc, hLs, h4, h5, hvec, hvec', hw]
  have e0 : (0 : Fin (p + 1 + 1)) = (0 : Fin (p + 1)).castSucc := rfl
  have e1 : (fun k : Fin p => (Fin.snoc (α := fun _ => ℝ) (Fin.cons (α := fun _ => ℝ) (u 0)
      fun k : Fin p => u k.succ.castSucc + u 0 * τ k) (u (Fin.last (p + 1)) + u 0 * σ) :
        Fin (p + 1 + 1) → ℝ) k.succ.castSucc) =
      (fun k : Fin p => u k.succ.castSucc) + u 0 • τ := by
    funext k
    rw [Fin.snoc_castSucc, Fin.cons_succ]
    rfl
  simp only [e1, Fin.snoc_last]
  rw [e0, Fin.snoc_castSucc, Fin.cons_zero]
  simp only [map_add, map_smul, smul_add, add_smul, mul_smul]
  abel

end Rows

/-! ## The earlier points of a source in the charts of `EnlIncP` -/

section Points

variable {D : AtlasData I.G lab Wst p} (E : EnlIn D)
  (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))

namespace EnlIn

/-- **the label `EnlIncP.al`** of the earlier point of a source: the plaque of `D` through the
corner of the enlarged cube of the point -/
noncomputable def al (j : ℕ) (ω : unitAreaLocus A) : ℕ × (atl D Wf).𝒜 :=
  (j, alC (D := D) (E.rd (secAtJ I.G j ω)).1)

/-- **the coordinate `EnlIncP.zc`** -/
noncomputable def zc (j : ℕ) (ω : unitAreaLocus A) : Fin (p + 1) → ℝ :=
  E.zcC (E.rd (secAtJ I.G j ω))

lemma measurable_al_zc (j : ℕ) : Measurable fun ω => (E.al Wf j ω, E.zc j ω) := by
  have h : Measurable fun ω => E.rd (secAtJ I.G j ω) :=
    E.measurable_rd.comp (measurable_secAtJ I.G j)
  have h1 : Measurable fun ω => alC (D := D) (E.rd (secAtJ I.G j ω)).1 :=
    measurable_alC.comp (measurable_fst.comp h)
  have h2 : Measurable fun a : Code I.G => ((j, a) : ℕ × Code I.G) := measurable_prodMk_left
  exact (h2.comp h1).prodMk (E.measurable_zcC.comp h)

lemma frL_rd (q : I.G.Mt) : frL (E.rd q).1 = D.frq q := by
  funext k; exact frPlus_castSucc _ _ _

variable {q : I.G.Mt}

/-- the plaque of `D` through the corner has the component of the point -/
lemma cmp_alC (q : I.G.Mt) : (atl D Wf).cmp (alC (D := D) (E.rd q).1) = I.G.comp q :=
  cmpDec_cmpCode I.G D.hstd D.b₀ _

/-- it has the frame of the point: the ergodic label is stored in the label of the plaque -/
lemma Lsec_alC (hP : lab (I.G.pr q) univ = 1) (z : Fin p → ℝ) :
    (atl D Wf).Lsec (alC (D := D) (E.rd q).1) z = sh (D.frq q) D.L z := by
  classical
  have : IsProbabilityMeasure (lab (I.G.pr q)) := ⟨hP⟩
  have h1 : D.lbl (alC (D := D) (E.rd q).1) = lab (I.G.pr q) := by
    simp only [AtlasData.lbl, alC, ↓reduceIte]
    exact D.LC.dec_code _ this
  have h2 : D.cmpOf (alC (D := D) (E.rd q).1) = I.G.comp q := cmpDec_cmpCode I.G D.hstd D.b₀ _
  show D.L • ∑ k, z k • D.F.fr (D.lbl _) (D.cmpOf _) k = _
  rw [h1, h2]; rfl

/-- the section coordinate of the point in the chart of its label -/
theorem wq_eq_chart (hP : lab (I.G.pr q) univ = 1) :
    (atl D Wf).w₀ (alC (D := D) (E.rd q).1) + (atl D Wf).Lsec (alC (D := D) (E.rd q).1)
      (fun k => E.zcC (E.rd q) k.castSucc) + E.zcC (E.rd q) (Fin.last p) • E.e q = D.wq q := by
  have h1 := E.section_eq (E.rd q).1 (by rw [E.frL_rd]; rfl) (E.rd q).2
  have h2 : (E.rd q).1.2.1 + sh (E.rd q).1.2.2.1 E.L (E.rd q).2 = D.wq q := w0f_add_sh _ _ _
  rw [h2] at h1
  rw [h1, E.Lsec_alC Wf hP, ← E.frL_rd]
  rfl

variable {vec : ℕ × (atl D Wf).𝒜 → Fin I.G.V.dV → ℝ}

/-- **the field `hrow`**: the first row of the point is the point of the chart of its label with its
coordinate -/
theorem cone_al (j : ℕ) (hq : I.G.comp q ∈ I.G.completeC) (hP : lab (I.G.pr q) univ = 1)
    (hvec : vec (j, alC (D := D) (E.rd q).1) = I.G.secι (I.G.comp q) (E.e q)) :
    vecCone (atl D Wf) vec (j, alC (D := D) (E.rd q).1) (cone1 (E.zcC (E.rd q))) =
      (I.G.dev q).1 := by
  have hc : (atl D Wf).cmp (alC (D := D) (E.rd q).1) = I.G.comp q := E.cmp_alC Wf q
  rw [vecCone_cone1 (atl D Wf) vec (j, alC (D := D) (E.rd q).1) (by rw [hc]; exact hq)
    (e := E.e q) (by rw [hc]; exact hvec), hc]
  have h := E.wq_eq_chart Wf hP
  dsimp only at h ⊢
  rw [h, EnlIn.Φ_wq D hq]

/-- **the field `hsame`**: the label has the enlarged plane of the plaque of the point -/
theorem range_cone_al (j : ℕ) (hq : I.G.comp q ∈ I.G.completeC) (hP : lab (I.G.pr q) univ = 1)
    (hvec : vec (j, alC (D := D) (E.rd q).1) = I.G.secι (I.G.comp q) (E.e q))
    (hvec' : vec (j, D.codeOf q) = I.G.secι (I.G.comp q) (E.e q)) :
    LinearMap.range (vecCone (atl D Wf) vec (j, alC (D := D) (E.rd q).1)) =
      LinearMap.range (vecCone (atl D Wf) vec (j, D.codeOf q)) := by
  have hc : (atl D Wf).cmp (alC (D := D) (E.rd q).1) = I.G.comp q := E.cmp_alC Wf q
  have hc' : (atl D Wf).cmp (D.codeOf q) = I.G.comp q := D.cmpOf_codeOf q
  have hLs : (atl D Wf).Lsec (alC (D := D) (E.rd q).1) = (atl D Wf).Lsec (D.codeOf q) := by
    refine LinearMap.ext fun z => ?_
    rw [E.Lsec_alC Wf hP]
    show _ = D.L • ∑ k, z k • D.frm (D.codeOf q) k
    rw [D.frm_codeOf hq]; rfl
  have h1 := E.wq_eq_chart Wf hP
  have h2 : (atl D Wf).w₀ (D.codeOf q) + (atl D Wf).Lsec (D.codeOf q) (D.zq q) = D.wq q := by
    show D.w0q q + D.L • ∑ k, D.zq q k • D.frm (D.codeOf q) k = _
    rw [D.frm_codeOf hq]; exact D.w0q_add
  rw [← h2, hLs] at h1
  set zz : Fin p → ℝ := fun k => E.zcC (E.rd q) k.castSucc with hzz
  set s := E.zcC (E.rd q) (Fin.last p) with hs
  refine le_antisymm (range_vecCone_le (atl D Wf) vec (e := E.e q) (τ := D.zq q - zz) (σ := -s)
    (by rw [hc]; exact hq) (hc'.trans hc.symm) hLs.symm (by rw [hc]; exact hvec)
    (by rw [hc]; exact hvec') ?_) (range_vecCone_le (atl D Wf) vec (e := E.e q)
    (τ := zz - D.zq q) (σ := s) (by rw [hc']; exact hq) (hc.trans hc'.symm) hLs
    (by rw [hc']; exact hvec') (by rw [hc']; exact hvec) ?_)
  · dsimp only
    rw [hLs, map_sub, neg_smul]
    linear_combination (exp := 1) h1
  · dsimp only
    rw [map_sub]
    linear_combination (exp := 1) -h1

/-- **the law of the label and the coordinate** of `EnlIncP`, from the law of the enlarged plaques:
the added direction has bounded component `E₀` transversal to the stage plane at the retained
points ("At terminal hits truncate `v̂_Y` above", tex 4145; at the earlier hits "all lifted slopes
are bounded", tex 4144) -/
theorem law_al (j : ℕ) {m : Measure (unitAreaLocus A)} {Rt : Set (unitAreaLocus A)}
    (hRt : MeasurableSet Rt) {L : Measure (ELab I p)} (hL : L univ ≤ 1) {c₀ : ℝ≥0∞}
    (hle : (m.restrict Rt).map (fun ω => E.rd (secAtJ I.G j ω)) ≤ c₀ • L.prod volume) {E₀ : ℝ}
    (hres : ∀ ω ∈ Rt, resid (D.frq (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)) ≠ 0)
    (hE₀ : ∀ ω ∈ Rt, (rinv (D.frq (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)))⁻¹ ≤ E₀)
    (hE₀0 : 0 < E₀) :
    ∃ L' : Measure (ℕ × (atl D Wf).𝒜), L' univ ≤ 1 ∧
      (m.restrict Rt).map (fun ω => (E.al Wf j ω, E.zc j ω)) ≤
        (c₀ * ENNReal.ofReal ((E.L / D.L) ^ p * (E.L * E₀⁻¹))⁻¹) • L'.prod volume := by
  have h : Measurable fun ω => E.rd (secAtJ I.G j ω) :=
    E.measurable_rd.comp (measurable_secAtJ I.G j)
  have h2 : Measurable fun a : Code I.G => ((j, a) : ℕ × Code I.G) := measurable_prodMk_left
  have hdetm : Measurable fun v : ELab I p => |(E.zcM v).det| := by
    have : (fun v : ELab I p => |(E.zcM v).det|) = fun v => |(E.L / D.L) ^ p * E.gam v| := by
      funext v; rw [zcM, det_colM]
    rw [this]
    exact (continuous_abs.measurable).comp (E.measurable_gam.const_mul _)
  have hδ : 0 < (E.L / D.L) ^ p * (E.L * E₀⁻¹) :=
    mul_pos (pow_pos (div_pos E.hL D.hL) _) (mul_pos E.hL (inv_pos.2 hE₀0))
  obtain ⟨h3, h4⟩ := map_affine_le h hL hle (h2.comp measurable_alC) (t := zcT (D := D))
    (M := E.zcM) E.measurable_zcC (R := {v | (E.L / D.L) ^ p * (E.L * E₀⁻¹) ≤ |(E.zcM v).det|})
    (measurableSet_le measurable_const hdetm) hδ (fun v hv => hv)
    (ae_restrict_of_forall_mem hRt fun ω hω => by
      show _ ≤ |(E.zcM _).det|
      have h5 : 0 < rinv (D.frq (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)) :=
        inv_pos.2 (sqrt_resid_pos (hres ω hω))
      have h6 : E.gam (E.rd (secAtJ I.G j ω)).1 =
          E.L * rinv (D.frq (secAtJ I.G j ω)) (E.e (secAtJ I.G j ω)) := by
        rw [gam, E.frL_rd]; rfl
      rw [zcM, det_colM, h6, abs_of_pos (mul_pos (pow_pos (div_pos E.hL D.hL) _)
        (mul_pos E.hL h5))]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ E.hL.le)
        (pow_pos (div_pos E.hL D.hL) _).le
      exact (inv_le_comm₀ hE₀0 h5).2 (hE₀ ω hω))
  exact ⟨_, h3, h4⟩

/-- the source is determined by the label and the coordinate of its earlier point -/
theorem injOn_al_zc (j : ℕ) {Rt : Set (unitAreaLocus A)} (hgood : Rt ⊆ goodAt I.G j)
    (hP : ∀ ω ∈ Rt, lab (I.G.pr (secAtJ I.G j ω)) univ = 1)
    (hvec : ∀ ω ∈ Rt, vec (E.al Wf j ω) = I.G.secι (I.G.comp (secAtJ I.G j ω))
      (E.e (secAtJ I.G j ω))) :
    InjOn (fun ω => (E.al Wf j ω, E.zc j ω)) Rt := by
  intro ω hω ω' hω' h
  have h1 : E.al Wf j ω = E.al Wf j ω' := congrArg Prod.fst h
  have h2 : E.zc j ω = E.zc j ω' := congrArg Prod.snd h
  have h3 := E.cone_al (q := secAtJ I.G j ω) Wf j (hgood hω).2 (hP ω hω) (hvec ω hω)
  have h4 := E.cone_al (q := secAtJ I.G j ω') Wf j (hgood hω').2 (hP ω' hω') (hvec ω' hω')
  have hc : I.G.comp (secAtJ I.G j ω) = I.G.comp (secAtJ I.G j ω') := by
    rw [← E.cmp_alC Wf, ← E.cmp_alC Wf (secAtJ I.G j ω')]
    exact congrArg (fun a : ℕ × (atl D Wf).𝒜 => (atl D Wf).cmp a.2) h1
  have h5 : (I.G.dev (secAtJ I.G j ω)).1 = (I.G.dev (secAtJ I.G j ω')).1 := by
    rw [← h3, ← h4]
    change vecCone _ vec (E.al Wf j ω) (cone1 (E.zc j ω)) =
      vecCone _ vec (E.al Wf j ω') (cone1 (E.zc j ω'))
    rw [h1, h2]
  have h6 : secAtJ I.G j ω = secAtJ I.G j ω' := I.G.eq_of_dev_fst_eq (hgood hω').2 hc h5
  have h7 := congrArg I.G.pr h6
  rw [secAtJ, secAtJ, I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 (hgood hω).1),
    I.G.pr_sec _ ((I.G.smul_mem_support_iff _ _).2 (hgood hω').1)] at h7
  exact smul_left_cancel _ h7

/-- a vector with nonzero residual is not in the span of the frame -/
lemma notMem_range_Lsec (hP : lab (I.G.pr q) univ = 1) (h : resid (D.frq q) (E.e q) ≠ 0) :
    E.e q ∉ LinearMap.range ((atl D Wf).Lsec (alC (D := D) (E.rd q).1)) := by
  rintro ⟨z, hz⟩
  apply h
  rw [E.Lsec_alC Wf hP] at hz
  have ho : ∀ k l, D.frq q k ⬝ᵥ D.frq q l = if k = l then 1 else 0 := D.F.orth _ _
  have h1 : ∀ k, D.frq q k ⬝ᵥ E.e q = D.L * z k := fun k => by
    rw [← hz, sh, dotProduct_smul, dot_lc ho, smul_eq_mul]
  rw [resid, sub_eq_zero]
  simp only [h1, mul_smul, ← Finset.smul_sum]
  exact hz.symm

end EnlIn

end Points

end Sat10Inc
end RationalBilliards
