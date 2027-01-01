/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.StageMeasureBridge
import RationalBilliards.Sec05_Flags.SecondRowContraction

/-!
# The segment between the two current points at an older visit

"The segment between the two current points is in one section and has uniformly bounded length"
(tex 3018–3029): the older point is on the older plaque (`exists_oldZ`), its coordinate is an
affine function of the current one (`oldZ_affine`), and it is within `C e^{-δl}` (`abs_oldT_le`).
-/

open MeasureTheory Set Filter Matrix ProbabilityTheory
open scoped ENNReal NNReal Topology MatrixGroups

namespace RationalBilliards
namespace Sat14Com

open Sat10Inc Sat11Com
open GeomCharts GeomAtlas GeomPatches Dynamics Moduli Thm18 StratumCharts StageChartsV2
open StratumDisc StratumDisc2 PatchCharts StageCodingV3 StageTestsV4 MixedCase

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}
  {I : StratumInputs 𝔐 μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

section Point

variable (D : AtlasData I.G lab Wst p) (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))

/-- the older lift of a point `q₁` of the plaque of the visit `j` of `ω`, moved by the deck element
of `ω` (tex 3020-3022) -/
noncomputable def oldPt (j l : ℕ) (ω : unitAreaLocus A) (q₁ : I.G.Mt) : I.G.Mt :=
  γint I.G j (j + l) ω • SL2.aSL (-(l : ℝ)) • q₁

/-- its plaque coordinates in the plaque of the visit `j + l` of `ω` -/
noncomputable def oldZ (j l : ℕ) (ω : unitAreaLocus A) (q₁ : I.G.Mt) : Fin p → ℝ := fun k =>
  D.zq (secAtJ I.G (j + l) ω) k + D.frq (secAtJ I.G (j + l) ω) k ⬝ᵥ
    (D.wq (oldPt j l ω q₁) - D.wq (secAtJ I.G (j + l) ω)) / D.L

variable {D Wf} {ω : unitAreaLocus A} {j l : ℕ}

lemma cq (h : ω ∈ goodAt I.G j) : I.G.comp (secAtJ I.G j ω) ∈ I.G.completeC := h.2

/-- the older lift of the visit itself -/
lemma oldPt_self (hω : ω ∈ I.G.good) :
    oldPt j l ω (secAtJ I.G j ω) = secAtJ I.G (j + l) ω := by
  obtain ⟨h1, h2⟩ := γint_eq_inv I.G hω j l
  have h3 := I.G.deckElt_spec (SL2.aSL (-(l : ℝ)))
    ((I.G.smul_mem_good_iff (SL2.aSL (-(j : ℝ))) ω).2 hω)
  rw [h1, h2] at h3
  rw [oldPt, secAtJ, ← h3, smul_inv_smul]
  rfl

lemma comp_oldPt (hdeck : I.G.DeckPermutesComponents) (hω : ω ∈ I.G.good) {q₁ : I.G.Mt}
    (hq : I.G.comp q₁ = I.G.comp (secAtJ I.G j ω)) :
    I.G.comp (oldPt j l ω q₁) = I.G.comp (secAtJ I.G (j + l) ω) := by
  rw [← oldPt_self (j := j) (l := l) hω]
  exact hdeck _ _ _ (by rw [I.G.comp_a, I.G.comp_a, hq])

lemma dev_oldPt (hω : ω ∈ I.G.good) (q₁ : I.G.Mt) :
    (I.G.dev (oldPt j l ω q₁)).1 - (I.G.dev (secAtJ I.G (j + l) ω)).1 =
      Real.exp (-(l : ℝ)) • I.G.ρ (γint I.G j (j + l) ω)
        ((I.G.dev q₁).1 - (I.G.dev (secAtJ I.G j ω)).1) := by
  rw [← oldPt_self (j := j) (l := l) hω, oldPt, oldPt, I.G.dev_deck, I.G.dev_deck, I.G.dev_aSL,
    I.G.dev_aSL]
  simp only [map_smul, map_sub, smul_sub]

/-- first rows of two points of one complete component -/
lemma dev_sub_eq {q q₁ : I.G.Mt} (hc : I.G.comp q ∈ I.G.completeC)
    (h : I.G.comp q₁ = I.G.comp q) :
    (I.G.dev q₁).1 - (I.G.dev q).1 = I.G.secι (I.G.comp q) (D.wq q₁ - D.wq q) := by
  have e1 := congrArg I.G.dev (winv_spec I.G D.b₀ hc).2
  have e2 := congrArg I.G.dev (winv_spec I.G D.b₀ (q := q₁) (h ▸ hc)).2
  rw [(I.G.sec_spec hc).2.2.2] at e1
  rw [h, (I.G.sec_spec hc).2.2.2] at e2
  rw [← e1, ← e2]
  show _ = I.G.secι _ ((winv I.G D.b₀ q₁).2 - (winv I.G D.b₀ q).2)
  rw [map_sub]
  exact add_sub_add_left_eq_sub _ _ _

/-- the vectors of the plane of a plaque that are orthogonal to `y` are its directions -/
lemma exists_dir {a : ℕ × (atl D Wf).𝒜} (ha : D.cmpOf a.2 ∈ I.G.completeC)
    {w : Fin (I.G.V.dV - 1) → ℝ}
    (hw : I.G.secι (D.cmpOf a.2) w ∈ LinearMap.range (labFrame I.G (atl D Wf) a).mulVecLin) :
    ∃ d : Fin p → ℝ, w = D.Lsec a.2 d := by
  obtain ⟨c, hc⟩ := hw
  have hs := I.G.sec_spec ha
  have hrow : ∀ z : Fin p → ℝ, labFrame I.G (atl D Wf) a *ᵥ Fin.cons 1 z =
      I.G.secX (D.cmpOf a.2) + I.G.secι (D.cmpOf a.2) (a.2.2.1 + D.Lsec a.2 z) := fun z => by
    rw [labFrame_cons I.G (atl D Wf) ha z]
    exact congrArg Prod.fst (hs.2.2.2 _)
  have hc2 : c = c 0 • (Fin.cons 1 0 : Fin (p + 1) → ℝ) +
      ((Fin.cons 1 (Fin.tail c) : Fin (p + 1) → ℝ) - Fin.cons 1 0) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Fin.tail]
  have hc3 : labFrame I.G (atl D Wf) a *ᵥ c =
      c 0 • (I.G.secX (D.cmpOf a.2) + I.G.secι (D.cmpOf a.2) (a.2.2.1 + D.Lsec a.2 0)) +
        I.G.secι (D.cmpOf a.2) (D.Lsec a.2 (Fin.tail c)) := by
    conv_lhs => rw [hc2]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sub, hrow, hrow]
    simp only [map_add, map_zero, add_zero]
    abel
  have hc4 : labFrame I.G (atl D Wf) a *ᵥ c = I.G.secι (D.cmpOf a.2) w := hc
  have h0 : c 0 = 0 := by
    have h1 := congrArg (fun v => I.G.V.Ωf v (I.G.secY (D.cmpOf a.2))) (hc4.symm.trans hc3)
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs.2.2.1, hs.2.1,
      smul_eq_mul, add_zero, mul_one] at h1
    exact h1.symm
  refine ⟨Fin.tail c, hs.1 ?_⟩
  rw [← hc4, hc3, h0, zero_smul, zero_add]

/-- the first-row difference of two points of a plaque is in its plane -/
lemma sub_mem_range {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC) {n : ℕ} (z : Fin p → ℝ) :
    I.G.secι (I.G.comp q) (D.Lsec (D.codeOf q) z) ∈
      LinearMap.range (labFrame I.G (atl D Wf) (n, D.codeOf q)).mulVecLin := by
  have ha : (atl D Wf).cmp (D.codeOf q) ∈ I.G.completeC := by
    show D.cmpOf (D.codeOf q) ∈ _
    rw [D.cmpOf_codeOf]; exact hq
  have hrow : ∀ z : Fin p → ℝ, labFrame I.G (atl D Wf) (n, D.codeOf q) *ᵥ Fin.cons 1 z =
      I.G.secX (I.G.comp q) + I.G.secι (I.G.comp q) ((D.codeOf q).2.1 + D.Lsec (D.codeOf q) z) :=
    fun z => by
      rw [labFrame_cons I.G (atl D Wf) (a := (n, D.codeOf q)) ha z]
      have h1 := congrArg Prod.fst ((I.G.sec_spec ha).2.2.2
        ((D.codeOf q).2.1 + D.Lsec (D.codeOf q) z))
      have e : (atl D Wf).cmp (D.codeOf q) = I.G.comp q := D.cmpOf_codeOf q
      rw [e] at h1
      refine Eq.trans ?_ h1
      show (I.G.dev (I.G.Φ ((atl D Wf).cmp (D.codeOf q)) _)).1 = _
      rw [e]; rfl
  refine ⟨(Fin.cons 1 z : Fin (p + 1) → ℝ) - Fin.cons 1 0, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_sub, hrow, hrow]
  simp only [map_add, map_zero, add_zero]
  abel

/-- **the older point is on the older plaque** (tex 3020-3027): with the difference `d` of the
coordinates -/
theorem exists_oldZ (hdeck : I.G.DeckPermutesComponents) (hω : ω ∈ I.G.good)
    (hj : ω ∈ goodAt I.G j) (hjl : ω ∈ goodAt I.G (j + l))
    (hm : ω ∈ Sat13Disc.PlaneMoves I.G (atl D Wf)) (z : Fin p → ℝ) {q₁ : I.G.Mt}
    (hq : I.G.comp q₁ = I.G.comp (secAtJ I.G j ω))
    (hz : D.wq q₁ - D.wq (secAtJ I.G j ω) = D.Lsec (D.codeOf (secAtJ I.G j ω)) z) :
    ∃ d : Fin p → ℝ, D.wq (oldPt j l ω q₁) - D.wq (secAtJ I.G (j + l) ω) =
      D.Lsec (D.codeOf (secAtJ I.G (j + l) ω)) d ∧
      oldZ D j l ω q₁ = D.zq (secAtJ I.G (j + l) ω) + d := by
  set q := secAtJ I.G j ω
  set Q := secAtJ I.G (j + l) ω
  have hqc : I.G.comp q ∈ I.G.completeC := (cq hj)
  have hQc : I.G.comp Q ∈ I.G.completeC := (cq hjl)
  have h1 := dev_oldPt (j := j) (l := l) hω q₁
  rw [dev_sub_eq (D := D) hQc (comp_oldPt hdeck hω hq), dev_sub_eq (D := D) hqc hq, hz] at h1
  have h2 := sub_mem_range (D := D) (Wf := Wf) hqc (n := j) z
  have h3 := hm j l
  have e1 : (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 = (j, D.codeOf q) :=
    Prod.ext rfl (earlyPt_code (Wf := Wf) D hj)
  have e2 : (PlaqueAtlasT.earlyPt (atl D Wf) (j + l) ω).1 = (j + l, D.codeOf Q) :=
    Prod.ext rfl (earlyPt_code (Wf := Wf) D hjl)
  rw [e1, e2] at h3
  have h4 : I.G.secι (I.G.comp Q) (D.wq (oldPt j l ω q₁) - D.wq Q) ∈
      LinearMap.range (labFrame I.G (atl D Wf) (j + l, D.codeOf Q)).mulVecLin := by
    rw [h1]
    exact Submodule.smul_mem _ _ (h3.ge (Submodule.mem_map_of_mem h2))
  have e3 : D.cmpOf (D.codeOf Q) = I.G.comp Q := D.cmpOf_codeOf Q
  obtain ⟨d, hd⟩ := exists_dir (D := D) (Wf := Wf) (a := (j + l, D.codeOf Q))
    (by show D.cmpOf (D.codeOf Q) ∈ _; rw [e3]; exact hQc)
    (w := D.wq (oldPt j l ω q₁) - D.wq Q) (by
      show I.G.secι (D.cmpOf (D.codeOf Q)) _ ∈ _
      rw [e3]; exact h4)
  refine ⟨d, hd, funext fun k => ?_⟩
  rw [oldZ, Pi.add_apply, hd]
  congr 1
  rw [D.Lsec_apply, D.frm_codeOf hQc, dotProduct_smul,
    dot_lincomb (D.frq Q) (D.F.orth (lab (I.G.pr Q)) (I.G.comp Q)), smul_eq_mul,
    mul_div_cancel_left₀ _ D.hL.ne']

/-- **the older point is the point of the older plaque with the coordinates `oldZ`** -/
theorem oldPt_eq (hdeck : I.G.DeckPermutesComponents) (hω : ω ∈ I.G.good)
    (hj : ω ∈ goodAt I.G j) (hjl : ω ∈ goodAt I.G (j + l))
    (hm : ω ∈ Sat13Disc.PlaneMoves I.G (atl D Wf)) (z : Fin p → ℝ) {q₁ : I.G.Mt}
    (hq : I.G.comp q₁ = I.G.comp (secAtJ I.G j ω))
    (hz : D.wq q₁ - D.wq (secAtJ I.G j ω) = D.Lsec (D.codeOf (secAtJ I.G j ω)) z) :
    oldPt j l ω q₁ = I.G.Φ (I.G.comp (secAtJ I.G (j + l) ω)) (D.w0q (secAtJ I.G (j + l) ω) +
      D.L • ∑ k, oldZ D j l ω q₁ k • D.frq (secAtJ I.G (j + l) ω) k) := by
  obtain ⟨d, h1, h2⟩ := exists_oldZ (D := D) (Wf := Wf) hdeck hω hj hjl hm z hq hz
  set Q := secAtJ I.G (j + l) ω
  have hc := comp_oldPt (l := l) hdeck hω hq
  have hQc : I.G.comp Q ∈ I.G.completeC := (cq hjl)
  have h3 := (winv_spec I.G D.b₀ (q := oldPt j l ω q₁) (hc ▸ hQc)).2
  rw [hc] at h3
  refine h3.symm.trans (congrArg _ ?_)
  show D.wq _ = _
  rw [D.Lsec_apply, D.frm_codeOf hQc, sub_eq_iff_eq_add] at h1
  rw [h1, h2, ← D.w0q_add (q := Q)]
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  abel

variable (D) in
/-- **the linear part of the change of coordinates between the plaques of two visits** -/
noncomputable def oldT (j l : ℕ) (ω : unitAreaLocus A) : (Fin p → ℝ) →ₗ[ℝ] (Fin p → ℝ) where
  toFun z := fun k => D.frq (secAtJ I.G (j + l) ω) k ⬝ᵥ
    (I.G.secCoord (I.G.comp (secAtJ I.G (j + l) ω)) (Real.exp (-(l : ℝ)) •
      I.G.ρ (γint I.G j (j + l) ω) (I.G.secι (I.G.comp (secAtJ I.G j ω))
        (D.Lsec (D.codeOf (secAtJ I.G j ω)) z)))) / D.L
  map_add' z z' := by
    funext k
    simp only [map_add, smul_add, dotProduct_add, add_div, Pi.add_apply]
  map_smul' c z := by
    funext k
    simp only [map_smul, dotProduct_smul, smul_eq_mul, Pi.smul_apply, RingHom.id_apply,
      smul_comm (Real.exp (-(l : ℝ))) c, mul_div_assoc]

/-- the difference of the section coordinates is that of the linear part -/
lemma wq_oldPt (hdeck : I.G.DeckPermutesComponents) (hω : ω ∈ I.G.good)
    (hj : ω ∈ goodAt I.G j) (hjl : ω ∈ goodAt I.G (j + l)) (z : Fin p → ℝ) {q₁ : I.G.Mt}
    (hq : I.G.comp q₁ = I.G.comp (secAtJ I.G j ω))
    (hz : D.wq q₁ - D.wq (secAtJ I.G j ω) = D.Lsec (D.codeOf (secAtJ I.G j ω)) z) :
    I.G.secι (I.G.comp (secAtJ I.G (j + l) ω))
        (D.wq (oldPt j l ω q₁) - D.wq (secAtJ I.G (j + l) ω)) =
      Real.exp (-(l : ℝ)) • I.G.ρ (γint I.G j (j + l) ω)
        (I.G.secι (I.G.comp (secAtJ I.G j ω)) (D.Lsec (D.codeOf (secAtJ I.G j ω)) z)) := by
  have h1 := dev_oldPt (j := j) (l := l) hω q₁
  rwa [dev_sub_eq (D := D) (cq hjl) (comp_oldPt hdeck hω hq), dev_sub_eq (D := D) (cq hj) hq,
    hz] at h1

/-- **the older coordinates are an affine function of the coordinates of the point** -/
theorem oldZ_affine (hdeck : I.G.DeckPermutesComponents) (hω : ω ∈ I.G.good)
    (hj : ω ∈ goodAt I.G j) (hjl : ω ∈ goodAt I.G (j + l)) (z : Fin p → ℝ) {q₁ : I.G.Mt}
    (hq : I.G.comp q₁ = I.G.comp (secAtJ I.G j ω))
    (hz : D.wq q₁ - D.wq (secAtJ I.G j ω) = D.Lsec (D.codeOf (secAtJ I.G j ω)) z) :
    oldZ D j l ω q₁ = D.zq (secAtJ I.G (j + l) ω) + oldT D j l ω z := by
  have h1 := wq_oldPt (D := D) hdeck hω hj hjl z hq hz
  have hs := I.G.sec_spec (cq hjl)
  have h2 : I.G.secCoord (I.G.comp (secAtJ I.G (j + l) ω)) (I.G.secι
      (I.G.comp (secAtJ I.G (j + l) ω)) (D.wq (oldPt j l ω q₁) - D.wq (secAtJ I.G (j + l) ω))) =
      D.wq (oldPt j l ω q₁) - D.wq (secAtJ I.G (j + l) ω) :=
    hs.1 (I.G.secι_secCoord (cq hjl) (hs.2.2.1 _))
  rw [h1] at h2
  funext k
  show _ = D.zq _ k + D.frq _ k ⬝ᵥ _ / D.L
  rw [oldZ, h2]

/-- a point of the plaque at given coordinates -/
lemma exists_pt (hj : ω ∈ goodAt I.G j) (z : Fin p → ℝ) :
    ∃ q₁ : I.G.Mt, I.G.comp q₁ = I.G.comp (secAtJ I.G j ω) ∧
      D.wq q₁ - D.wq (secAtJ I.G j ω) = D.Lsec (D.codeOf (secAtJ I.G j ω)) z := by
  have hc : I.G.comp (I.G.Φ (I.G.comp (secAtJ I.G j ω)) (D.wq (secAtJ I.G j ω) +
      D.Lsec (D.codeOf (secAtJ I.G j ω)) z)) = I.G.comp (secAtJ I.G j ω) := I.G.comp_Φ _ (cq hj) _
  refine ⟨_, hc, ?_⟩
  have hc2 : I.G.comp (I.G.Φ (I.G.comp (secAtJ I.G j ω)) (D.wq (secAtJ I.G j ω) +
      D.Lsec (D.codeOf (secAtJ I.G j ω)) z)) ∈ I.G.completeC := by rw [hc]; exact cq hj
  rw [D.wq_eq hc2 (by rw [hc]), add_sub_cancel_left]

/-- the linear part is injective -/
theorem injective_oldT (hdeck : I.G.DeckPermutesComponents) (hω : ω ∈ I.G.good)
    (hj : ω ∈ goodAt I.G j) (hjl : ω ∈ goodAt I.G (j + l))
    (hm : ω ∈ Sat13Disc.PlaneMoves I.G (atl D Wf)) : Function.Injective (oldT D j l ω) := by
  rw [injective_iff_map_eq_zero]
  intro z h0
  obtain ⟨q₁, hq, hz⟩ := exists_pt (D := D) hj z
  obtain ⟨d, h1, h2⟩ := exists_oldZ (D := D) (Wf := Wf) (l := l) hdeck hω hj hjl hm z hq hz
  rw [oldZ_affine (D := D) hdeck hω hj hjl z hq hz, h0, add_right_inj] at h2
  have h3 := wq_oldPt (D := D) hdeck hω hj hjl z hq hz
  rw [h1, ← h2, map_zero, map_zero] at h3
  have h4 := (smul_eq_zero.1 h3.symm).resolve_left (Real.exp_pos _).ne'
  have h5 := (I.G.sec_spec (cq hj)).1 (((I.G.ρ (γint I.G j (j + l) ω)).map_eq_zero_iff.1 h4).trans
    (map_zero _).symm)
  exact (atl D Wf).hLinj (D.codeOf (secAtJ I.G j ω)) (h5.trans (map_zero _).symm)

/-- squared length of a direction of a plaque -/
lemma dot_secι_Lsec (hι : Sat11Mix.SecIso I.G) {q : I.G.Mt} (hq : I.G.comp q ∈ I.G.completeC)
    (z : Fin p → ℝ) : I.G.secι (I.G.comp q) (D.Lsec (D.codeOf q) z) ⬝ᵥ
      I.G.secι (I.G.comp q) (D.Lsec (D.codeOf q) z) = D.L ^ 2 * (z ⬝ᵥ z) := by
  rw [hι _ hq, D.Lsec_apply, D.frm_codeOf hq, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, sum_dotProduct]
  simp only [smul_dotProduct, dot_lincomb (D.frq q) (D.F.orth (lab (I.G.pr q)) (I.G.comp q)),
    smul_eq_mul]
  rw [dotProduct]
  ring

/-- **the older point is within `C e^{-δl}` of the visit** (tex 3018-3022): `B` bounds the constants
of the compact set `Lc` of marked points -/
theorem abs_oldT_le (hdeck : I.G.DeckPermutesComponents) (hι : Sat11Mix.SecIso I.G)
    (hrow : ∀ q : I.G.Mt, I.G.harmQ q (I.G.dev q).2 ≤ 1) {Lc : Set I.G.Mt} {B : ℝ} (hB0 : 0 ≤ B)
    (hup : ∀ q ∈ Lc, ∀ w, I.G.harmQ q w ≤ B * (w ⬝ᵥ w))
    (hlo : ∀ q ∈ Lc, ∀ w, w ⬝ᵥ w ≤ B * I.G.harmQ q w)
    (hx : ∀ q ∈ Lc, ∀ w, I.G.V.Ωf (I.G.dev q).1 w ^ 2 ≤ B * I.G.harmQ q w)
    (hω : ω ∈ I.G.good) (hj : ω ∈ goodAt I.G j) (hjl : ω ∈ goodAt I.G (j + l))
    (hm : ω ∈ Sat13Disc.PlaneMoves I.G (atl D Wf)) (hLj : secAtJ I.G j ω ∈ Lc)
    (hLl : secAtJ I.G (j + l) ω ∈ Lc) {δ : ℝ} (hδ1 : δ ≤ 1)
    (hY : Real.sqrt (extNormSq 1 (I.G.relCocycle.M (SL2.aSL (-(l : ℝ)))
      (SL2.aSL (-(j : ℝ)) • ω))) ≤ Real.exp ((1 - δ) * l)) {z : Fin p → ℝ}
    (hz : ∀ k, |z k| ≤ 1) (k : Fin p) :
    |oldT D j l ω z k| ≤ Real.sqrt (B ^ 2 * (6 * B + 4) * p) * Real.exp (-(δ * l)) := by
  obtain ⟨q₁, hq, hwz⟩ := exists_pt (D := D) hj z
  obtain ⟨d, h1, h2⟩ := exists_oldZ (D := D) (Wf := Wf) (l := l) hdeck hω hj hjl hm z hq hwz
  rw [oldZ_affine (D := D) hdeck hω hj hjl z hq hwz, add_right_inj] at h2
  have h3 := wq_oldPt (D := D) hdeck hω hj hjl z hq hwz
  rw [h1] at h3
  set q := secAtJ I.G j ω with hqd
  set Q := secAtJ I.G (j + l) ω with hQd
  set w := I.G.secι (I.G.comp q) (D.Lsec (D.codeOf q) z) with hw
  set γ := γint I.G j (j + l) ω
  have hwy : I.G.V.Ωf w (I.G.dev q).2 = 0 := by
    have hs := I.G.sec_spec (cq hj)
    have e : (I.G.dev q).2 = I.G.secY (I.G.comp q) := by
      have := congrArg I.G.dev (winv_spec I.G D.b₀ (cq hj)).2
      rw [hs.2.2.2] at this
      exact (congrArg Prod.snd this).symm
    rw [e]; exact hs.2.2.1 _
  have hY2 := yperp_at I.G hrow ((I.G.smul_mem_good_iff (SL2.aSL (-(j : ℝ))) ω).2 hω) hδ1 hY hB0
    (hx q hLj) (w := w) hwy
  have hQe : γ • SL2.aSL (-(l : ℝ)) • q = Q := oldPt_self (j := j) (l := l) hω
  have h5 : D.L ^ 2 * (d ⬝ᵥ d) = (Real.exp (-(l : ℝ)) • I.G.ρ γ w) ⬝ᵥ
      (Real.exp (-(l : ℝ)) • I.G.ρ γ w) := by
    rw [← h3, dot_secι_Lsec hι (cq hjl)]
  have h6 : I.G.harmQ Q (Real.exp (-(l : ℝ)) • I.G.ρ γ w) =
      Real.exp (-(2 * (l : ℝ))) * I.G.harmQ (SL2.aSL (-(l : ℝ)) • q) w := by
    rw [← hQe, I.G.harmQ_smul, I.G.harmQ_deck, sq, ← Real.exp_add]
    congr 2; ring
  have hzz : z ⬝ᵥ z ≤ p := by
    rw [dotProduct]
    calc ∑ i, z i * z i ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have := hz i
          rw [← abs_mul_abs_self]
          nlinarith [abs_nonneg (z i)]
      _ = p := by simp
  have hww : w ⬝ᵥ w = D.L ^ 2 * (z ⬝ᵥ z) := dot_secι_Lsec hι (cq hj) z
  have hL2 : 0 < D.L ^ 2 := pow_pos D.hL 2
  have h7 : D.L ^ 2 * (d ⬝ᵥ d) ≤
      D.L ^ 2 * (B ^ 2 * (6 * B + 4) * p * Real.exp (-(2 * δ * l))) := by
    have e0 := Real.exp_pos (-(2 * δ * l))
    calc D.L ^ 2 * (d ⬝ᵥ d) ≤ B * (Real.exp (-(2 * (l : ℝ))) *
          I.G.harmQ (SL2.aSL (-(l : ℝ)) • q) w) := by rw [h5, ← h6]; exact hlo Q hLl _
      _ ≤ B * ((6 * B + 4) * Real.exp (-(2 * δ * l)) * I.G.harmQ q w) :=
          mul_le_mul_of_nonneg_left hY2 hB0
      _ ≤ B * ((6 * B + 4) * Real.exp (-(2 * δ * l)) * (B * (D.L ^ 2 * p))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hB0
          refine (hup q hLj w).trans (mul_le_mul_of_nonneg_left ?_ hB0)
          rw [hww]
          exact mul_le_mul_of_nonneg_left hzz hL2.le
      _ = _ := by ring
  have h8 := le_of_mul_le_mul_left h7 hL2
  have h9 : d k ^ 2 ≤ d ⬝ᵥ d := by
    rw [dotProduct, sq]
    exact Finset.single_le_sum (f := fun i => d i * d i) (fun i _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  rw [h2]
  refine abs_le_of_sq_le_sq (h9.trans (h8.trans (le_of_eq ?_))) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  congr 2; push_cast; ring

end Point

end Sat14Com
end RationalBilliards
