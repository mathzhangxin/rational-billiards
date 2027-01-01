/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.TerminalErrors
import RationalBilliards.Sec11_Relative.EarlierCentreBounds
import RationalBilliards.Sec10_Mixed.EnlargedIncidenceRetained
import RationalBilliards.Sec09_Counting.SkeletonOnAtlas
import RationalBilliards.Sec08_Matching.MatchedPairBounds

/-!
# The lifts of the absolute planes are bounded at the retained visits

Paper, tex 1735–1754 (Proposition 5.3 (iii)), 2938–2945, 3081–3083.

"compact lifted flag bounds" (tex 3081–3083): off a set of small mass at **every** visit `j` the
lift of the absolute plane `P = πD` into the plaque plane `D` is bounded by one constant.

* `exists_frame_bds`: the frames of the plaques at the visits over a compact set are bounded with
  their inverses (`𝖴(a)` is isometric);
* `lowBd_of_lift`: a bounded lift of `πD` in `D` gives the bound `LowBd` in the frame;
* `lift_pos`: the lift at a point of a positive stage, from the slope of `Ê_ℓ`.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat15Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageTestsV4 Sat13Disc Sat10Inc
open Dynamics Moduli Thm18 Thm18.StratumInputs StageCodingV3 StageChartsV2 StratumCharts
  Thm18.Cover Thm18.Cover.FlatBundle GeomAtlas StratumDisc2 ChartRestStage MixedCase RelPins

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

/-- the pairing is bounded in the Euclidean norms -/
lemma exists_pair_bd (V : VModel) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : Fin V.dV → ℝ, |V.Ωf u v| ≤ B * eucl u * eucl v := by
  obtain ⟨B, hB, h⟩ := Sat11Com.exists_Ω_bound V
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B, hB0, fun u v => (h u v).trans ?_⟩
  have := StageTestsV4.norm_le_eucl u; have := StageTestsV4.norm_le_eucl v
  have := norm_nonneg v; have := eucl_nonneg u
  gcongr

section Frame

variable {G : Cover (g := g) (κ := κ) μ} {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}

lemma eucl_Lsec (D : AtlasData G lab Wst p) (a : Code G) (z : Fin p → ℝ) :
    eucl (D.Lsec a z) = D.L * eucl z := by
  refine (pow_left_inj₀ (eucl_nonneg _) (mul_nonneg D.hL.le (eucl_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, eucl_sq, eucl_sq, D.Lsec_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← sq]
  congr 1
  have ho : ∀ k l, D.frm a k ⬝ᵥ D.frm a l = if k = l then 1 else 0 := D.F.orth (D.lbl a) (D.cmpOf a)
  rw [sum_dotProduct]
  show _ = ∑ k, z k * z k
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dotProduct_sum, Finset.sum_eq_single k]
  · rw [smul_dotProduct, dotProduct_smul, ho k k]; simp
  · intro l _ hl
    rw [smul_dotProduct, dotProduct_smul, ho k l]; simp [hl.symm]
  · intro h; exact absurd (Finset.mem_univ k) h

lemma eucl_secι (hι : Sat11Mix.SecIso G) {b : G.Cmp} (hb : b ∈ G.completeC)
    (v : Fin (G.V.dV - 1) → ℝ) : eucl (G.secι b v) = eucl v := by
  refine (pow_left_inj₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 ?_
  rw [eucl_sq, eucl_sq, hι b hb v]

lemma eucl_cons_le {n : ℕ} (c : Fin (n + 1) → ℝ) : eucl c ≤ |c 0| + eucl (Fin.tail c) := by
  refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (by have := eucl_nonneg (Fin.tail c); positivity)
    two_ne_zero).1 ?_
  have h : eucl c ^ 2 = |c 0| ^ 2 + eucl (Fin.tail c) ^ 2 := by
    rw [eucl_sq, eucl_sq, sq_abs]
    simp [dotProduct, Fin.sum_univ_succ, Fin.tail, sq]
  rw [h]
  nlinarith [mul_nonneg (abs_nonneg (c 0)) (eucl_nonneg (Fin.tail c))]

lemma le_eucl_cons {n : ℕ} (c : Fin (n + 1) → ℝ) :
    |c 0| ≤ eucl c ∧ eucl (Fin.tail c) ≤ eucl c := by
  have h : eucl c ^ 2 = |c 0| ^ 2 + eucl (Fin.tail c) ^ 2 := by
    rw [eucl_sq, eucl_sq, sq_abs]
    simp [dotProduct, Fin.sum_univ_succ, Fin.tail, sq]
  constructor
  · exact (pow_le_pow_iff_left₀ (abs_nonneg _) (eucl_nonneg _) two_ne_zero).1 (by
      rw [h]; nlinarith [sq_nonneg (eucl (Fin.tail c))])
  · exact (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 (by
      rw [h]; nlinarith [sq_nonneg |c 0|])

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}

/-- **the frames of the plaques through points over a compact set are bounded with their inverses**
(tex 2938–2945, 2964: "`𝖴(a)` an isometric frame of `D ∩ y^⊥`") -/
theorem exists_frame_bds (hι : Sat11Mix.SecIso I.G) (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)) {Rb Zb : ℝ} (hRb : 0 ≤ Rb)
    (hZb : 0 ≤ Zb) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ (a : ℕ × (atl D Wf).𝒜) (z : Fin p → ℝ),
      (atl D Wf).cmp a.2 ∈ I.G.completeC → eucl z ≤ Zb →
      eucl (labFrame I.G (atl D Wf) a *ᵥ (Fin.cons 1 z : Fin (p + 1) → ℝ)) ≤ Rb →
      eucl (labRow I.G (atl D Wf) a) ≤ Rb → ∀ c,
        eucl (labFrame I.G (atl D Wf) a *ᵥ c) ≤ B₁ * eucl c ∧
          eucl c ≤ B₂ * eucl (labFrame I.G (atl D Wf) a *ᵥ c) := by
  obtain ⟨B, hB, hΩ⟩ := exists_pair_bd I.G.V
  have hL := D.hL
  refine ⟨Rb + D.L * (1 + Zb), B * Rb + D.L⁻¹ * (1 + B * Rb * Rb) + B * Rb * Zb,
    by positivity, by positivity, fun a z ha hz h1 h2 c => ?_⟩
  set F := labFrame I.G (atl D Wf) a with hF
  set T := Fin.tail c - c 0 • z with hT
  have e := labFrame_split (P := atl D Wf) ha z c
  have eT : eucl (I.G.secι ((atl D Wf).cmp a.2) ((atl D Wf).Lsec a.2 T)) = D.L * eucl T := by
    rw [eucl_secι hι ha]; exact eucl_Lsec D a.2 T
  have hz0 := eucl_nonneg z
  have hc0 := eucl_nonneg c
  have hFc := eucl_nonneg (F *ᵥ c)
  have hT0 := eucl_nonneg T
  obtain ⟨a1, a2⟩ := le_eucl_cons c
  have a3 : eucl T ≤ eucl (Fin.tail c) + |c 0| * Zb := by
    refine (eucl_sub_le' _ _).trans (add_le_add le_rfl ?_)
    rw [eucl_smul_low]
    exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
  constructor
  · rw [e]
    refine (eucl_add_le _ _).trans ?_
    rw [eT, eucl_smul_low]
    have b1 : |c 0| * eucl (F *ᵥ (Fin.cons 1 z : Fin (p + 1) → ℝ)) ≤ eucl c * Rb :=
      mul_le_mul a1 h1 (eucl_nonneg _) hc0
    have b2 : eucl T ≤ (1 + Zb) * eucl c := by
      have : |c 0| * Zb ≤ eucl c * Zb :=
        mul_le_mul_of_nonneg_right a1 (by positivity)
      linarith
    have b3 := mul_le_mul_of_nonneg_left b2 hL.le
    calc _ ≤ eucl c * Rb + D.L * ((1 + Zb) * eucl c) := add_le_add b1 b3
      _ = _ := by ring
  · have b1 : |c 0| ≤ B * Rb * eucl (F *ᵥ c) := by
      rw [← pair_labFrame (P := atl D Wf) ha c]
      refine (hΩ _ _).trans ?_
      calc B * eucl (F *ᵥ c) * eucl (labRow I.G (atl D Wf) a) ≤ B * eucl (F *ᵥ c) * Rb := by gcongr
        _ = _ := by ring
    have b2 : D.L * eucl T ≤ eucl (F *ᵥ c) + |c 0| * Rb := by
      rw [← eT, show I.G.secι ((atl D Wf).cmp a.2) ((atl D Wf).Lsec a.2 T) =
        F *ᵥ c - c 0 • (F *ᵥ (Fin.cons 1 z : Fin (p + 1) → ℝ)) by rw [hF, e]; abel]
      refine (eucl_sub_le' _ _).trans (add_le_add le_rfl ?_)
      rw [eucl_smul_low]
      exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    have b3 : eucl T ≤ D.L⁻¹ * ((1 + B * Rb * Rb) * eucl (F *ᵥ c)) := by
      rw [← div_eq_inv_mul, le_div_iff₀' hL]
      have := mul_le_mul_of_nonneg_right b1 hRb
      linarith
    have b4 : eucl (Fin.tail c) ≤ eucl T + |c 0| * Zb := by
      have : Fin.tail c = T + c 0 • z := by rw [hT]; abel
      rw [this]
      refine (eucl_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [eucl_smul_low]
      exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)
    have b5 : |c 0| * Zb ≤ B * Rb * eucl (F *ᵥ c) * Zb :=
      mul_le_mul_of_nonneg_right b1 (by positivity)
    calc eucl c ≤ |c 0| + eucl (Fin.tail c) := eucl_cons_le c
      _ ≤ B * Rb * eucl (F *ᵥ c) + (D.L⁻¹ * ((1 + B * Rb * Rb) * eucl (F *ᵥ c)) +
          B * Rb * eucl (F *ᵥ c) * Zb) := by linarith
      _ = _ := by ring

end Frame

/-- **a bounded lift in the plane is a bounded lift in the frame** -/
theorem lowBd_of_lift {V : VModel} {q : ℕ} {F : Matrix (Fin V.dV) (Fin q) ℝ} {B₁ B₂ κ₂ : ℝ}
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hF : ∀ c, eucl (F *ᵥ c) ≤ B₁ * eucl c ∧ eucl c ≤ B₂ * eucl (F *ᵥ c))
    (h : ∀ c, ∃ c', V.absP (F *ᵥ c') = V.absP (F *ᵥ c) ∧
      eucl (F *ᵥ c') ≤ κ₂ * eucl (V.incl (V.absP (F *ᵥ c)))) :
    LowBd V F (B₁ * B₂ * κ₂) := by
  intro c hc
  obtain ⟨c', h1, h2⟩ := h c
  have h3 : eucl c ≤ eucl c' := eucl_le_of_dot (by
    have h4 := hc (c' - c) (by rw [mulVec_sub, map_sub, h1, sub_self])
    rw [dotProduct_sub] at h4; linarith)
  calc eucl (F *ᵥ c) ≤ B₁ * eucl c := (hF c).1
    _ ≤ B₁ * (B₂ * (κ₂ * eucl (V.incl (V.absP (F *ᵥ c))))) := by
        gcongr
        exact h3.trans ((hF c').2.trans (mul_le_mul_of_nonneg_left h2 hB₂))
    _ = _ := by ring

section Lift

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}

/-- the lifted frame in the marked harmonic frame -/
lemma ptLift_eq_frV (k : ℕ) {q : I.G.Mt} (hq : I.G.pr q ∈ I.G.good) (u : Fin k → ℝ) :
    I.ptLift FI Fl k q *ᵥ u = Sat10Rel.frV I.G q (Fin.append (I.canonFrames FI Fl k (I.G.pr q) *ᵥ u)
      (I.G.relCocycle.lift (I.G.pr q) (I.canonFrames FI Fl k (I.G.pr q)) *ᵥ u)) := by
  have hmk : Sat10Rel.mk I.G q = I.G.repElt q := Sat10Rel.mk_unique hq (I.G.repElt_spec hq)
  rw [I.ptLift_mulVec, Sat10Rel.frV_apply, hmk, Sat10Rel.frS_append]
  rfl

lemma eucl_append_sq' {a c : ℕ} (x : Fin a → ℝ) (z : Fin c → ℝ) :
    eucl (Fin.append x z) ^ 2 = eucl x ^ 2 + eucl z ^ 2 := by
  rw [eucl_sq, eucl_sq, eucl_sq]
  simp [dotProduct, Fin.sum_univ_add]

/-- **the lift of `πD` at a point of a positive stage** (tex 1735–1754, 3081–3083), `D = ℝx + S +
ℝy + Ê_ℓ`: from the slope `C` of the lift `Ê_ℓ` and the bounds of the harmonic frame and of the rows
at the marked point -/
theorem lift_pos {q : I.G.Mt} (hq : I.G.pr q ∈ I.G.good) {a b C B M : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hF : ∀ u, b * eucl u ≤ eucl (Sat10Rel.frV I.G q u) ∧ eucl (Sat10Rel.frV I.G q u) ≤ a * eucl u)
    {ℓ : ℕ} (hs : I.G.pr q ∈ Sat11Com.LiftBd I.G (I.canonFrames FI Fl ℓ) C)
    (hx : eucl (I.G.dev q).1 ≤ M) (hy : eucl (I.G.dev q).2 ≤ M)
    (hΩ : ∀ u v, |I.G.V.Ωf u v| ≤ B * eucl u * eucl v) {T : Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hT : T ≤ I.G.V.K) {v : Fin I.G.V.dV → ℝ}
    (hv : v ∈ Submodule.span ℝ {(I.G.dev q).1} ⊔
      (T ⊔ LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin)) :
    ∃ v' ∈ Submodule.span ℝ {(I.G.dev q).1} ⊔
      (T ⊔ LinearMap.range (I.relPl FI Fl ℓ q).mulVecLin), I.G.V.absP v' = I.G.V.absP v ∧
      eucl v' ≤ (2 * (B * M * M) + a * (1 + C) * (b⁻¹ * (1 + 2 * (B * M * M)))) *
        eucl (I.G.V.incl (I.G.V.absP v)) := by
  obtain ⟨x1, hx1, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨s, hs1, r, ⟨c, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hx1
  set x := (I.G.dev q).1 with hxd
  set y := (I.G.dev q).2 with hyd
  set u : Fin ℓ → ℝ := fun j => c j.castSucc with hu
  set β := c (Fin.last _) with hβ
  have hr : (I.relPl FI Fl ℓ q).mulVecLin c = I.ptLift FI Fl ℓ q *ᵥ u + β • y := by
    rw [Matrix.mulVecLin_apply, StratumInputs.relPl, CD2.snocCol_mulVec]
  set e := I.ptLift FI Fl ℓ q *ᵥ u with he
  set v' := α • x + (e + β • y) with hv'
  have hsK : I.G.V.absP s = 0 := LinearMap.mem_ker.1 (hT hs1)
  have hab : I.G.V.absP v' = I.G.V.absP (α • x + (s + (I.relPl FI Fl ℓ q).mulVecLin c)) := by
    rw [hr, hv']; simp only [map_add, hsK, zero_add]
  refine ⟨v', Submodule.add_mem_sup hx1 (Submodule.mem_sup_right (by rw [← hr]; exact ⟨c, rfl⟩)),
    hab, ?_⟩
  rw [← hab]
  set t := I.G.V.incl (I.G.V.absP v') with ht
  have hk : v' - t ∈ I.G.V.K := LinearMap.mem_ker.2 (by
    show I.G.V.absP _ = 0
    rw [map_sub, ht, I.G.V.absP_incl, sub_self])
  have hK1 : ∀ w, I.G.V.Ωf v' w = I.G.V.Ωf t w := fun w => by
    have h := (I.G.V.mem_K_iff _).1 hk w
    rw [map_sub, LinearMap.sub_apply] at h; linarith
  have hanti : ∀ u w, I.G.V.Ωf u w = -I.G.V.Ωf w u := StratumInputs.Ωf_anti I
  have hself : ∀ u, I.G.V.Ωf u u = 0 := fun u => by have := hanti u u; linarith
  have hxy : I.G.V.Ωf x y = 1 := I.G.dev_area q
  have hev := ptLift_eq_frV (FI := FI) (Fl := Fl) ℓ hq u
  have hp := Sat10Rel.frV_perp hq (Fin.append (I.canonFrames FI Fl ℓ (I.G.pr q) *ᵥ u)
      (I.G.relCocycle.lift (I.G.pr q) (I.canonFrames FI Fl ℓ (I.G.pr q)) *ᵥ u))
  rw [← hev] at hp
  have hα : α = I.G.V.Ωf t y := by
    rw [← hK1, hv']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hself,
      hxy]
    rw [hanti e y, show I.G.V.Ωf y e = 0 from hp.2]; ring
  have hβ' : β = -I.G.V.Ωf t x := by
    rw [← hK1, hv']
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hself]
    rw [hanti e x, show I.G.V.Ωf x e = 0 from hp.1, hanti y x, hxy]; ring
  have ht0 := eucl_nonneg t
  have a1 : |α| ≤ B * M * eucl t := by
    rw [hα]
    calc _ ≤ B * eucl t * eucl y := hΩ _ _
      _ ≤ B * eucl t * M := by gcongr
      _ = _ := by ring
  have a2 : |β| ≤ B * M * eucl t := by
    rw [hβ', abs_neg]
    calc _ ≤ B * eucl t * eucl x := hΩ _ _
      _ ≤ B * eucl t * M := by gcongr
      _ = _ := by ring
  have b1 : eucl (α • x) ≤ B * M * M * eucl t := by
    rw [eucl_smul_low]
    calc _ ≤ B * M * eucl t * M := mul_le_mul a1 hx (eucl_nonneg _) (by positivity)
      _ = _ := by ring
  have b2 : eucl (β • y) ≤ B * M * M * eucl t := by
    rw [eucl_smul_low]
    calc _ ≤ B * M * eucl t * M := mul_le_mul a2 hy (eucl_nonneg _) (by positivity)
      _ = _ := by ring
  -- the absolute part of `ê`
  have hk' : -(v' - t) ∈ I.G.V.K := neg_mem hk
  rw [← Sat10Rel.frV_K hq] at hk'
  obtain ⟨w, hw0, hw1⟩ := hk'
  set P := I.canonFrames FI Fl ℓ (I.G.pr q) *ᵥ u with hP
  set Q := I.G.relCocycle.lift (I.G.pr q) (I.canonFrames FI Fl ℓ (I.G.pr q)) *ᵥ u with hQ
  have c1 : Sat10Rel.frV I.G q (Fin.append P Q + w) = t - α • x - β • y := by
    rw [map_add, ← hev, hw1, hv']; abel
  have c2 : eucl P ≤ eucl (Fin.append P Q + w) := by
    refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (eucl_nonneg _) two_ne_zero).1 ?_
    have hw2 : Fin.append P Q + w = Fin.append P (fun i => Q i + w (Fin.natAdd _ i)) := by
      funext i
      refine Fin.addCases (fun a => ?_) (fun a => ?_) i
      · simp [(Pencils115.mem_Kspace_iff w).1 hw0 a]
      · simp
    rw [hw2, eucl_append_sq']
    nlinarith [sq_nonneg (eucl fun i => Q i + w (Fin.natAdd _ i))]
  have c3 : eucl P ≤ b⁻¹ * ((1 + 2 * (B * M * M)) * eucl t) := by
    rw [← div_eq_inv_mul, le_div_iff₀' hb]
    refine (mul_le_mul_of_nonneg_left c2 hb.le).trans ((hF _).1.trans ?_)
    rw [c1]
    refine (eucl_sub_le' _ _).trans ?_
    have := eucl_sub_le' t (α • x)
    linarith
  have c4 : eucl e ≤ a * (1 + C) * eucl P := by
    rw [he, hev]
    refine (hF _).2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ha
    have hPn := eucl_nonneg P
    have hQn := eucl_nonneg Q
    have h1 : eucl Q ≤ C * eucl P := hs u
    refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [eucl_append_sq']
    nlinarith [mul_nonneg hC hPn, mul_le_mul h1 h1 hQn (mul_nonneg hC hPn)]
  have c5 : eucl e ≤ a * (1 + C) * (b⁻¹ * ((1 + 2 * (B * M * M)) * eucl t)) :=
    c4.trans (mul_le_mul_of_nonneg_left c3 (by positivity))
  calc eucl v' ≤ eucl (α • x) + (eucl e + eucl (β • y)) :=
        (eucl_add_le _ _).trans (add_le_add le_rfl (eucl_add_le _ _))
    _ ≤ B * M * M * eucl t + (a * (1 + C) * (b⁻¹ * ((1 + 2 * (B * M * M)) * eucl t)) +
        B * M * M * eucl t) := by linarith
    _ = _ := by ring

/-- **the lift of `πD` at a point of a negative stage**: `D` contains the kernel `K` -/
theorem lift_neg {v x : Fin I.G.V.dV → ℝ} {R : Submodule ℝ (Fin I.G.V.dV → ℝ)}
    (hv : v ∈ Submodule.span ℝ {x} ⊔ I.omegaPerp R) :
    I.G.V.incl (I.G.V.absP v) ∈ Submodule.span ℝ {x} ⊔ I.omegaPerp R := by
  have h1 : I.G.V.incl (I.G.V.absP v) - v ∈ I.G.V.K := LinearMap.mem_ker.2 (by
    show I.G.V.absP _ = 0
    rw [map_sub, I.G.V.absP_incl, sub_self])
  have h2 : I.G.V.incl (I.G.V.absP v) - v ∈ I.omegaPerp R := fun f _ => (I.G.V.mem_K_iff _).1 h1 f
  have h3 := add_mem hv (Submodule.mem_sup_right (S := Submodule.span ℝ {x}) h2)
  rwa [show v + (I.G.V.incl (I.G.V.absP v) - v) = I.G.V.incl (I.G.V.absP v) by abel] at h3

end Lift

section Visits

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas G Wf p}

/-- **a measurable set of visits** at whose hits the sources lie in `Q j`, with the loss of `Q j` at
every visit `j` -/
theorem exists_visitSet {ρ : Measure (unitAreaLocus A)}
    (hhit : ∀ j, ∀ᵐ ω ∂ρ, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j)
    (Q : ℕ → Set (unitAreaLocus A)) {ε : ℝ≥0∞} (hQ : ∀ j, ρ (Q j)ᶜ ≤ ε) :
    ∃ RL : Set ((ℕ × P.𝒜) × (Fin p → ℝ)), MeasurableSet RL ∧
      (∀ j, ρ (PlaqueAtlasT.earlyPt P j ⁻¹' RLᶜ) ≤ ε) ∧
      ∀ j ω, PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j →
        PlaqueAtlasT.earlyPt P j ω ∈ RL → ω ∈ Q j := by
  set t : ℕ → Set (unitAreaLocus A) := fun j => toMeasurable ρ (Q j)ᶜ with ht
  refine ⟨⋂ j, ({y | y.1.1 = j}ᶜ ∪ PlaqueAtlasT.toZero P j ⁻¹' (t j)ᶜ), ?_, fun j => ?_,
    fun j ω h1 h2 => ?_⟩
  · refine MeasurableSet.iInter fun j => MeasurableSet.union ?_ ?_
    · exact ((measurable_fst.comp measurable_fst) (measurableSet_singleton j)).compl
    · exact PlaqueAtlasT.measurable_toZero P j (measurableSet_toMeasurable _ _).compl
  · refine (measure_mono_ae ?_).trans ((measure_toMeasurable _).trans_le (hQ j))
    filter_upwards [hhit j] with ω h1 h2
    by_contra h3
    refine h2 (mem_iInter.2 fun j' => ?_)
    by_cases h4 : (PlaqueAtlasT.earlyPt P j ω).1.1 = j'
    · have h5 : j = j' := h1.1.symm.trans h4
      subst h5
      refine Or.inr ?_
      show PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∉ t j
      rw [PlaqueAtlasT.toZero_earlyPt P j ω h1]; exact h3
    · exact Or.inl h4
  · have h3 := (mem_iInter.1 h2 j).resolve_left (fun h => h h1.1)
    have h4 : PlaqueAtlasT.toZero P j (PlaqueAtlasT.earlyPt P j ω) ∉ t j := h3
    rw [PlaqueAtlasT.toZero_earlyPt P j ω h1] at h4
    by_contra h5
    exact h4 (subset_toMeasurable _ _ h5)

/-- the retained visits have bounded cube points -/
lemma exists_cube_bd {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))} (hKr : Sat11Com.RetReg P Kr) :
    ∃ Zb : ℝ, 0 ≤ Zb ∧ ∀ y ∈ Kr, eucl y.2 ≤ Zb := by
  obtain ⟨K₀, L, hK₀, -, -, rfl⟩ := hKr
  obtain ⟨C, hC⟩ := (hK₀.image continuous_snd).exists_bound_of_continuousOn
    (f := fun z : Fin p → ℝ => eucl z) continuous_eucl.continuousOn
  exact ⟨max C 0, le_max_right _ _, fun y hy =>
    ((le_abs_self _).trans (hC _ ⟨_, hy.1, rfl⟩)).trans (le_max_left _ _)⟩

/-- the constants of the harmonic frames over a compact set of marked points (tex 812, 2954–2955) -/
lemma exists_harm_bd (G : Cover (g := g) (κ := κ) μ) {K : Set G.Mt} (hK : IsCompact K) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ q ∈ K, G.pr q ∈ G.good → ∀ u,
      b * eucl u ≤ eucl (Sat10Rel.frV G q u) ∧ eucl (Sat10Rel.frV G q u) ≤ a * eucl u := by
  obtain ⟨C, hC, h⟩ := G.harmQ_comparable_on_compact K hK
  have hs : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
  have hs2 : Real.sqrt C ^ 2 = C := Real.sq_sqrt hC.le
  refine ⟨(Real.sqrt G.V.dV + 1) * Real.sqrt C, (Real.sqrt C)⁻¹, by positivity, by positivity,
    fun p hp hpg u => ?_⟩
  have h1 := h p hp (Sat10Rel.frV G p u)
  rw [Sat10Rel.harmQ_frV hpg, ← eucl_sq] at h1
  have hn := norm_nonneg (Sat10Rel.frV G p u)
  constructor
  · rw [inv_mul_le_iff₀ hs]
    refine (pow_le_pow_iff_left₀ (eucl_nonneg _) (mul_nonneg hs.le (eucl_nonneg _)) two_ne_zero).1
      ?_
    rw [mul_pow, hs2]
    exact h1.2.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hn (StageTestsV4.norm_le_eucl _) 2) hC.le)
  · have h2 : ‖Sat10Rel.frV G p u‖ ≤ Real.sqrt C * eucl u :=
      (pow_le_pow_iff_left₀ hn (mul_nonneg hs.le (eucl_nonneg _)) two_ne_zero).1
        (by rw [mul_pow, hs2]; exact h1.1)
    refine ((eucl_le_norm' _).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      zero_le_one) (norm_nonneg _))).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)

end Visits

section Main

variable {𝔐 : SurfaceModel g κ A} {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G}
  {Fl : ∀ k, k ≤ I.G.V.N - 2 → Cover.FlatBundle FI 0 → Cover.FlatBundle.bSub FI k}
  {Kc : ℕ → Set (unitAreaLocus A)} {Γm Γp : ℕ → ℝ}
  {ν : Measure (unitAreaLocus A)} [IsProbabilityMeasure ν]
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}

/-- **Uniform bound of the lifts at the retained visits**: the common part of the two kinds of
stages.  `hP`: at a source of `Q₀` the plane of the visit contains bounded lifts of its absolute
vectors, once the marked point lies in a given compact set -/
theorem exists_lowSet (hι : Sat11Mix.SecIso I.G) (D : AtlasData I.G lab Wst p)
    (Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ))
    {ρ : Measure (unitAreaLocus A)}
    (hhit : ∀ j, ∀ᵐ ω ∂ρ, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j)
    {Kr : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ))} (hKr : Sat11Com.RetReg (atl D Wf) Kr)
    {ε : ℝ≥0∞}
    (hP : ∀ L : Set I.G.Mt, IsCompact L → ∃ (κl : ℝ) (Q : ℕ → Set (unitAreaLocus A)),
      (∀ j, ρ (Q j)ᶜ ≤ ε) ∧ ∀ j, ∀ ω ∈ Q j, secAtJ I.G j ω ∈ L →
        ∀ c, ∃ c', I.G.V.absP (labFrame I.G (atl D Wf)
            (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c') =
          I.G.V.absP (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c) ∧
          eucl (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c') ≤
            κl * eucl (I.G.V.incl (I.G.V.absP
              (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 *ᵥ c)))) :
    ∃ κ₂ : ℝ, 1 ≤ κ₂ ∧ ∃ RL : Set ((ℕ × (atl D Wf).𝒜) × (Fin p → ℝ)), MeasurableSet RL ∧
      (∀ j, ρ (PlaqueAtlasT.earlyPt (atl D Wf) j ⁻¹' RLᶜ) ≤ ε) ∧
      ∀ j ω, PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ PlaqueAtlasT.hitReg (atl D Wf) j →
        PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ RL → PlaqueAtlasT.earlyPt (atl D Wf) j ω ∈ Kr →
          LowBd I.G.V (labFrame I.G (atl D Wf) (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1) κ₂ := by
  obtain ⟨C₀, -, hL, -, hb⟩ := hKr.base
  obtain ⟨Rb, hRb0, hRb⟩ := Sat12Disc.exists_rowBd hKr
  obtain ⟨Zb, hZb0, hZb⟩ := exists_cube_bd hKr
  obtain ⟨B₁, B₂, hB₁, hB₂, hFr⟩ := exists_frame_bds hι D Wf hRb0 hZb0
  obtain ⟨κl, Q, hQ, hlift⟩ := hP _ hL
  obtain ⟨RL, h1, h2, h3⟩ := exists_visitSet hhit Q hQ
  refine ⟨max 1 (B₁ * B₂ * κl), le_max_left _ _, RL, h1, h2, fun j ω k1 k2 k3 => ?_⟩
  have hg : ω ∈ goodAt I.G j :=
    ((atl D Wf).earlyPt_mem_iff j ω).1 ((PlaqueAtlasT.earlyPt_mem_iff (atl D Wf) j ω).1 k1)
  obtain ⟨r1, r2⟩ := stratum_rows I.G (atl D Wf) hg k1.2
  obtain ⟨b1, b2⟩ := hRb j ω k1 k3
  have hF := hFr (PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 (PlaqueAtlasT.earlyPt (atl D Wf) j ω).2
    k1.2 (hZb _ k3) (by rw [← r1] at b1; exact b1) (by rw [r2]; exact b2)
  have h := lowBd_of_lift hB₁ hB₂ hF (hlift j ω (h3 j ω k1 k2) ⟨_, hb j ω k1 k3, rfl⟩)
  exact fun c hc => (h c hc).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (eucl_nonneg _))

variable {S : Set (Measure (unitAreaLocus A))} [Fact (ν (lab ⁻¹' S) ≠ 0)]

end Main

end Sat15Disc
end RationalBilliards
