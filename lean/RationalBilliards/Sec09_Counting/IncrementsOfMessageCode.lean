/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DiscreteMessageCode
import RationalBilliards.Sec08_Matching.AbsolutePlaneData

/-!
# The increments of the constructed message code

Paper, tex 3063–3083: `P'` is a graph over `P`, `D'` a graph over `D`, "`‖H‖ ≪ c D_j`,
`‖Δ‖ ≪ c_r d + c D_j` … `H` factors through `π`, and both maps kill `S`".

For the constructed code `stdCode` and a patch index with `PixOK` the records `Sat12Disc.IncLip`,
`Sat7DiscAbs.AbsLow` and the transversality of the partner planes are theorems (`std_incLip`,
`std_absLow`, `std_htr`), from

* `SrcOK` at the retained visits: the label is used, its rows are bounded, `D ∩ K` is the space
  `T(η)` of its ergodic label (on the stage `S(η)`, which is `K` if `Q = 0`), and the lift of `P`
  into `D` is bounded by
  `κ₂` ("compact lifted flag bounds", tex 3082);
* `LabOK` at the used labels: the component is complete and `T(η) ⊆ D`;
* the patches are small against `κ₂` (`PatchSmall`, C: "Use a common small second-row patch").
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageDiscV7 NearTwoMesh Disc38AbsTest
  RelPrefix58 StageTestsV4 Sat7Rel MixedCase ChartRestStage Sat10Len Sat12Disc Sat13Disc
open Dynamics Moduli Thm18 StageCodingV3 StageGoodBlocks StageGraphObjs StageChartsV2 StratumCharts

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {K : DiscreteConstants} (hd : K.d = G.V.dV)

/-- the frame of a complete label is injective -/
lemma labFrame_inj {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) :
    Function.Injective (labFrame G P a).mulVec := fun u v huv => by
  have h1 : labFrame G P a *ᵥ (u - v) = 0 := by rw [mulVec_sub, sub_eq_zero]; exact huv
  exact sub_eq_zero.1 (labFrame_injective G P ha _ h1)

lemma rowCast_subD (u v : Fin G.V.dV → ℝ) :
    rowCast G hd (u - v) = rowCast G hd u - rowCast G hd v := by
  rw [rowCast_eq_comp, rowCast_eq_comp, rowCast_eq_comp]; rfl

/-- the distance to the plane `D` in the coordinates of `V` -/
lemma near_D {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (ha' : P.cmp a'.2 ∈ G.completeC)
    {δ : ℝ} (h : ∀ v ∈ planeOf G P hd a', distTo (planeOf G P hd a) v ≤ δ * eucl v)
    (c : Fin (p + 1) → ℝ) : distTo (LinearMap.range (labFrame G P a).mulVecLin)
      (labFrame G P a' *ᵥ c) ≤ δ * eucl (labFrame G P a' *ᵥ c) := by
  have h1 := h (coneMatK G P hd a' *ᵥ c) ((mem_planeOf_iff G P hd a' _).2 ⟨c, rfl⟩)
  rw [coneMatK_eq_labFrame G P hd ha', eucl_rowCast7] at h1
  refine le_trans (le_distTo fun e he => ?_) h1
  obtain ⟨c₁, rfl⟩ := (mem_planeOf_iff G P hd a _).1 he
  rw [coneMatK_eq_labFrame G P hd ha, ← rowCast_subD, eucl_rowCast7]
  exact distTo_le _ _ ⟨c₁, rfl⟩

/-- the distance to the absolute plane in the coordinates of `V` -/
lemma near_A {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (ha' : P.cmp a'.2 ∈ G.completeC)
    {δ : ℝ} (h : ∀ v ∈ (planeOf G P hd a').map (absK G hd).mulVecLin,
      distTo ((planeOf G P hd a).map (absK G hd).mulVecLin) v ≤ δ * eucl v)
    (c : Fin (p + 1) → ℝ) :
    distTo (LinearMap.range (G.V.incl ∘ₗ G.V.absP ∘ₗ (labFrame G P a).mulVecLin))
      (G.V.incl (G.V.absP (labFrame G P a' *ᵥ c))) ≤
        δ * eucl (G.V.incl (G.V.absP (labFrame G P a' *ᵥ c))) := by
  have h1 := h (absK G hd *ᵥ (coneMatK G P hd a' *ᵥ c))
    ⟨_, (mem_planeOf_iff G P hd a' _).2 ⟨c, rfl⟩, rfl⟩
  rw [coneMatK_eq_labFrame G P hd ha', absK_mulVec_rowCast, eucl_rowCast7, absProj_eq] at h1
  refine le_trans (le_distTo fun e he => ?_) h1
  obtain ⟨e, he, rfl⟩ := he
  obtain ⟨c₁, rfl⟩ := (mem_planeOf_iff G P hd a _).1 he
  rw [mulVecLin_apply, coneMatK_eq_labFrame G P hd ha, absK_mulVec_rowCast, absProj_eq,
    ← rowCast_subD, eucl_rowCast7]
  exact distTo_le _ _ ⟨c₁, rfl⟩

/-- **a retained visit** with label `a`: the label is used, the rows are bounded, `D ∩ K = T(η)`,
the
lift is bounded (tex 3081–3083) -/
structure SrcOK (𝒢 : Set (ℕ × P.𝒜)) (lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A))
    (T : Measure (unitAreaLocus A) → Submodule ℝ (Fin G.V.dV → ℝ)) (Rb κ₂ : ℝ) (a : ℕ × P.𝒜) :
    Prop where
  mem : a ∈ 𝒢
  row : eucl (labRow G P a) ≤ Rb
  rad : ∀ c, G.V.absP (labFrame G P a *ᵥ c) = 0 → labFrame G P a *ᵥ c ∈ T (lbl a)
  low : LowBd G.V (labFrame G P a) κ₂

/-- **the used labels** (a conull condition, "pulling the conull sets back to the sources before
selecting witnesses", tex 3687–3689): the component is complete, the plane contains `T(η)`, `η` is
a probability measure: the plane contains the second row `y` (tex 2465, 2497), which the row test
uses at the partner too (tex 3484: "`y' ∈ D'`") -/
def LabOK (lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A))
    (T : Measure (unitAreaLocus A) → Submodule ℝ (Fin G.V.dV → ℝ)) (a : ℕ × P.𝒜) : Prop :=
  P.cmp a.2 ∈ G.completeC ∧ (∀ v ∈ T (lbl a), ∃ c, labFrame G P a *ᵥ c = v) ∧
    IsProbabilityMeasure (lbl a) ∧ ∃ c, labFrame G P a *ᵥ c = labRow G P a

/-- **the patches are small** against the bound of the lifts (C; tex 2841–2842, 3063) -/
def PatchSmall (K : DiscreteConstants) (V : VModel) (κ₂ ρ : ℝ) : Prop :=
  θV V κ₂ * (Ldd K * ρ) ≤ 1 / 2 ∧ cIn V * cAP V * (Ldd K * ρ) ≤ 1 / 2

/-- small patches exist -/
theorem exists_patchSmall (K : DiscreteConstants) (V : VModel) {κ₂ : ℝ} (h : 0 ≤ κ₂) {t : ℝ}
    (ht : 0 < t) : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ t ∧ PatchSmall K V κ₂ ρ := by
  have h1 := zero_le_one.trans (one_le_θV (V := V) h)
  have h2 := Ldd_nonneg K
  have h3 := mul_nonneg (cIn_nonneg V) (cAP_nonneg V)
  set M := θV V κ₂ * Ldd K + cIn V * cAP V * Ldd K with hM
  have h4 : 0 ≤ θV V κ₂ * Ldd K := mul_nonneg h1 h2
  have h5 : 0 ≤ cIn V * cAP V * Ldd K := mul_nonneg h3 h2
  have hM0 : 0 ≤ M := add_nonneg h4 h5
  refine ⟨min t (1 / (2 * (M + 1))), lt_min ht (by positivity), min_le_left _ _, ?_⟩
  set ρ := min t (1 / (2 * (M + 1)))
  have h6 : ρ ≤ 1 / (2 * (M + 1)) := min_le_right _ _
  have h7 : 0 ≤ ρ := (lt_min ht (by positivity)).le
  have h8 : M * ρ ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at h6
    nlinarith
  constructor <;> nlinarith

variable {G P hd}
variable {𝒢 : Set (ℕ × P.𝒜)} {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)}
  {T : Measure (unitAreaLocus A) → Submodule ℝ (Fin G.V.dV → ℝ)} {Rb κ₂ ρ : ℝ} {pG : P.𝒜 → ℕ}
  {pix : ℕ × P.𝒜 → ℕ}

/-- the first closeness of the planes of one patch -/
lemma near₀ (hP : PixOK G P hd pG 𝒢 Rb ρ pix) (hG : ∀ a ∈ 𝒢, LabOK G P lbl T a) {a a' : ℕ × P.𝒜}
    (ha : SrcOK G P 𝒢 lbl T Rb κ₂ a) (hp : pix a = pix a') : a' ∈ 𝒢 ∧
    (∀ c, distTo (LinearMap.range (labFrame G P a).mulVecLin) (labFrame G P a' *ᵥ c) ≤
      Ldd K * ρ * eucl (labFrame G P a' *ᵥ c)) ∧
    ∀ c, distTo (LinearMap.range (G.V.incl ∘ₗ G.V.absP ∘ₗ (labFrame G P a).mulVecLin))
      (G.V.incl (G.V.absP (labFrame G P a' *ᵥ c))) ≤
        Ldd K * ρ * eucl (G.V.incl (G.V.absP (labFrame G P a' *ᵥ c))) := by
  obtain ⟨h1, h2, h3, -⟩ := hP.hcl a a' hp ha.mem ha.row
  exact ⟨h1, near_D G P hd (hG a ha.mem).1 (hG a' h1).1 (distTo_le_of_projCoord h2),
    near_A G P hd (hG a ha.mem).1 (hG a' h1).1 (distTo_le_of_projCoord h3)⟩

/-- **the partner planes of one patch are transversal** (tex 3063–3067), proved -/
theorem std_htr (hP : PixOK G P hd pG 𝒢 Rb ρ pix) (hG : ∀ a ∈ 𝒢, LabOK G P lbl T a)
    (hκ : 0 ≤ κ₂) (hs : PatchSmall K G.V κ₂ ρ) {a a' : ℕ × P.𝒜} (ha : SrcOK G P 𝒢 lbl T Rb κ₂ a)
    (hp : pix a = pix a') : IsUnit (annL G.V (labFrame G P a) (labFrame G P a')).det := by
  obtain ⟨h1, h2, -⟩ := near₀ hP hG ha hp
  exact isUnit_annL_of_near (labFrame_inj G P (hG a ha.mem).1) (labFrame_inj G P (hG a' h1).1) hκ
    ha.low hs.1 h2

/-- the Lipschitz constant of the increments -/
noncomputable def CLs (K : DiscreteConstants) (V : VModel) (κ₂ : ℝ) : ℝ :=
  2 * θV V κ₂ * Ldd K + cAbsV V * Ldd K

lemma CLs_nonneg (K : DiscreteConstants) (V : VModel) (hκ : 0 ≤ κ₂) : 0 ≤ CLs K V κ₂ := by
  have h1 := zero_le_one.trans (one_le_θV (V := V) hκ)
  have h2 := Ldd_nonneg K
  have h3 := cIn_nonneg V; have h4 := cAP_nonneg V
  unfold CLs cAbsV; positivity

variable {q : Bool} {LC : GeomAtlas.LabelCode (unitAreaLocus A)} {hlbl : Measurable lbl}
  {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr} {hδ : 0 < δ}

/-- the full increment (tex 3065–3068) -/
theorem std_full (hP : PixOK G P hd pG 𝒢 Rb ρ pix) (hG : ∀ a ∈ 𝒢, LabOK G P lbl T a)
    (hκ : 0 ≤ κ₂) (hs : PatchSmall K G.V κ₂ ρ) {a a' : ℕ × P.𝒜} (ha : SrcOK G P 𝒢 lbl T Rb κ₂ a)
    (hp : pix a = pix a') {s s' : ℝ} (hs0 : 0 ≤ s) (hs0' : 0 ≤ s')
    (h : ∀ k, |(stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a' k -
      (stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a k| ≤ s)
    (h' : ∀ k, |(stdCode G P hd q LC hlbl hpix hc hcr hδ).gc a' k -
      (stdCode G P hd q LC hlbl hpix hc hcr hδ).gc a k| ≤ s') (x : Fin (p + 1) → ℝ) :
    eucl (gIncLK G P hd a a' *ᵥ x) ≤
      CLs K G.V κ₂ * (s + κQ q * s') * eucl (coneMatK G P hd a *ᵥ x) := by
  obtain ⟨h1, h2, -⟩ := near₀ hP hG ha hp
  have hca := (hG a ha.mem).1
  have h3 := near_D G P hd hca (hG a' h1).1 (std_F (hd := hd) (LC := LC) (hlbl := hlbl)
    (hpix := hpix)
    (hc := hc) (hcr := hcr) (hδ := hδ) hs0 hs0' (fun k => by rw [abs_sub_comm]; exact h k)
    fun k => by rw [abs_sub_comm]; exact h' k)
  have h4 := gIncN_le_of_near (labFrame_inj G P hca) (labFrame_inj G P (hG a' h1).1) hκ ha.low hs.1
    h2 h3 x
  rw [gIncLK_mulVec, coneMatK_eq_labFrame G P hd hca, eucl_rowCast7, eucl_rowCast7]
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
  have hq : 0 ≤ s + κQ q * s' := add_nonneg hs0 (mul_nonneg (κQ_nonneg q) hs0')
  have h6 : 0 ≤ cAbsV G.V * Ldd K := by
    have h3 := cIn_nonneg G.V; have h4 := cAP_nonneg G.V; have := Ldd_nonneg K
    unfold cAbsV; positivity
  calc 2 * θV G.V κ₂ * (Ldd K * (s + κQ q * s'))
      = 2 * θV G.V κ₂ * Ldd K * (s + κQ q * s') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold CLs; linarith) hq

/-- the absolute increment (tex 3065–3075) -/
theorem std_abs (hP : PixOK G P hd pG 𝒢 Rb ρ pix) (hG : ∀ a ∈ 𝒢, LabOK G P lbl T a)
    (hκ : 0 ≤ κ₂) (hs : PatchSmall K G.V κ₂ ρ) {a a' : ℕ × P.𝒜} (ha : SrcOK G P 𝒢 lbl T Rb κ₂ a)
    (hp : pix a = pix a') {s : ℝ} (hs0 : 0 ≤ s)
    (h : ∀ k, |(stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a' k -
      (stdCode G P hd q LC hlbl hpix hc hcr hδ).pc a k| ≤ s) (x : Fin (p + 1) → ℝ) :
    eucl (absK G hd *ᵥ (gIncLK G P hd a a' *ᵥ x)) ≤
      CLs K G.V κ₂ * s * eucl (absK G hd *ᵥ (coneMatK G P hd a *ᵥ x)) := by
  obtain ⟨h1, -, h2⟩ := near₀ hP hG ha hp
  have hca := (hG a ha.mem).1
  have h3 := near_A G P hd hca (hG a' h1).1 (std_A (hd := hd) (q := q) (LC := LC) (hlbl := hlbl)
    (hpix := hpix) (hc := hc) (hcr := hcr) (hδ := hδ) fun k => by rw [abs_sub_comm]; exact h k)
  have hL := Ldd_nonneg K
  have h4 := absP_gIncN_le_of_near (std_htr hP hG hκ hs ha hp) hs.2 h2 h3 (mul_nonneg hL hs0) x
  rw [gIncLK_mulVec, coneMatK_eq_labFrame G P hd hca, absK_mulVec_rowCast, absK_mulVec_rowCast,
    eucl_rowCast7, eucl_rowCast7, absProj_eq, absProj_eq]
  refine h4.trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
  have h6 := zero_le_one.trans (one_le_θV (V := G.V) hκ)
  calc cAbsV G.V * (Ldd K * s) = cAbsV G.V * Ldd K * s := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by unfold CLs; nlinarith) hs0

variable {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {h : ℕ}
    {Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)}

/-- **`Sat12Disc.IncLip` for the constructed code**, proved -/
noncomputable def std_incLip (hP : PixOK G P hd pG 𝒢 Rb ρ pix) (hG : ∀ a ∈ 𝒢, LabOK G P lbl T a)
    (hκ : 1 ≤ κ₂) (hs : PatchSmall K G.V κ₂ ρ)
    (hR : ∀ N j ω, ω ∈ Ret N j → SrcOK G P 𝒢 lbl T Rb κ₂ (PlaqueAtlasT.earlyPt P j ω).1)
    (hSc : ∀ N j ω, ω ∈ Ret N j → ∀ a ∈ Sc N j ω, pix a = pix (PlaqueAtlasT.earlyPt P j ω).1) :
    IncLip G hd P h (stdCode G P hd q LC hlbl hpix hc hcr hδ) Ret Sc κ₂ (κQ q) where
  CL := CLs K G.V κ₂
  hCL := CLs_nonneg K G.V (zero_le_one.trans hκ)
  hκ₂ := hκ
  hfull := fun N j ω h1 _ a ha _ _ hs0 hs0' h2 h3 x =>
    std_full hP hG (zero_le_one.trans hκ) hs (hR N j ω h1) (hSc N j ω h1 a ha).symm hs0 hs0' h2 h3 x
  habs := fun N j ω h1 _ a ha _ hs0 h2 x =>
    std_abs hP hG (zero_le_one.trans hκ) hs (hR N j ω h1) (hSc N j ω h1 a ha).symm hs0 h2 x

/-- **`Sat7DiscAbs.AbsLow` for the constructed code**, proved -/
noncomputable def std_absLow (hP : PixOK G P hd pG 𝒢 Rb ρ pix) (hG : ∀ a ∈ 𝒢, LabOK G P lbl T a)
    (hκ : 0 ≤ κ₂)
    (hR : ∀ N j ω, ω ∈ Ret N j → SrcOK G P 𝒢 lbl T Rb κ₂ (PlaqueAtlasT.earlyPt P j ω).1)
    (hSc : ∀ N j ω, ω ∈ Ret N j → ∀ a ∈ Sc N j ω, pix a = pix (PlaqueAtlasT.earlyPt P j ω).1 ∧
      lbl a = lbl (PlaqueAtlasT.earlyPt P j ω).1) (k₂ : ℕ) :
    Sat7DiscAbs.AbsLow G P Ret h Sc k₂ where
  κ₂ := κ₂
  hκ₂ := hκ
  hlow := fun N j ω h1 _ x hx => by
    rw [← mulVec_mulVec, absProj_eq]
    refine (hR N j ω h1).low x fun z hz => hx z ?_
    rw [← mulVec_mulVec, absProj_eq, hz, map_zero]
  hSD := fun N j ω h1 _ a ha z hz => by
    obtain ⟨e1, e2⟩ := hSc N j ω h1 a ha
    have h2 := hR N j ω h1
    have h3 : G.V.absP (labFrame G P (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ z) = 0 := by
      rw [← mulVec_mulVec, absProj_eq] at hz
      rw [← VModel.absP_incl G.V (G.V.absP _), hz, map_zero]
    have h4 := h2.rad z h3
    rw [← e2] at h4
    obtain ⟨z', hz'⟩ := (hG a (hP.hcl _ _ e1.symm h2.mem h2.row).1).2.1 _ h4
    exact ⟨z', hz'.symm⟩

end Sat15Disc
end RationalBilliards
