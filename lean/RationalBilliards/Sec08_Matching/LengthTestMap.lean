/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LengthTestRow
import RationalBilliards.Sec08_Matching.LT10_OnCell

/-!
# Lemma 8.8, the length test on a patch, II: the map `𝖡` and one alternative

For the labels of the source and the partner, an integer `m` and the centre `a₀` of the ball of an
alternative, `BlL` is the map `𝖡 x = ι_{Ω(H₀πx, ·)|_F - a₀ Ω(x,y) ω} (v_* ∧ p_G)` of tex 3510–3513
in the coordinates of a frame of `F`. If the first graph test fails it is not small (`BlL_lower`,
tex 3514–3517), so the rows of one alternative have small volume (`AltCells.volTest`, tex
3524–3562); for `k = 1` the strip alone suffices (`AltCells.rem_empty`).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat10Len

open Dynamics Moduli StratumDisc2 Thm18 Thm18.StratumInputs StratumCharts StageChartsV2
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle
open Sat8Depth Thm18.Sat9Len Sat9Orth StageTestsV4 Sat8HH

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Map

variable (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p)

/-- the vector that represents the covector `Ω(H₀πx, ·) - a₀ Ω(x,y) ω` (tex 3510–3511), `x = F_a c`,
`ω = l ⬝ᵥ ·` -/
noncomputable def gvL (mm : ℤ) (a a' : ℕ × P.𝒜) (a₀ : ℝ) (l : Fin G.V.N → ℝ) :
    (Fin (p + 1) → ℝ) →ₗ[ℝ] (Fin G.V.N → ℝ) :=
  Real.exp mm • (G.V.J.transpose.mulVecLin ∘ₗ G.V.absP ∘ₗ (absProj G * gIncL G P a a').mulVecLin) -
    a₀ • ((G.V.Ωf.flip (labRow G P a)) ∘ₗ (labFrame G P a).mulVecLin).smulRight l

lemma gvL_apply (mm : ℤ) (a a' : ℕ × P.𝒜) (a₀ : ℝ) (l : Fin G.V.N → ℝ) (c : Fin (p + 1) → ℝ) :
    gvL G P mm a a' a₀ l c =
      Real.exp mm • (G.V.J.transpose *ᵥ G.V.absP ((absProj G * gIncL G P a a') *ᵥ c)) -
        (a₀ * G.V.Ωf (labFrame G P a *ᵥ c) (labRow G P a)) • l := by
  rw [mul_smul]; rfl

lemma gvL_dot (mm : ℤ) (a a' : ℕ × P.𝒜) (a₀ : ℝ) (l : Fin G.V.N → ℝ) (c : Fin (p + 1) → ℝ)
    (v : Fin G.V.N → ℝ) : gvL G P mm a a' a₀ l c ⬝ᵥ v =
      Real.exp mm * (G.V.absP ((absProj G * gIncL G P a a') *ᵥ c) ⬝ᵥ (G.V.J *ᵥ v)) -
        a₀ * G.V.Ωf (labFrame G P a *ᵥ c) (labRow G P a) * (l ⬝ᵥ v) := by
  rw [gvL_apply, sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    mulVec_transpose, ← dotProduct_mulVec]

/-- **The map `𝖡`** in the hyperplane coordinates of the frame `E` of `F` (tex 3510–3513) -/
noncomputable def BlL (mm : ℤ) (a a' : ℕ × P.𝒜) (a₀ : ℝ) (l : Fin G.V.N → ℝ) {k : ℕ}
    (E : Matrix (Fin G.V.N) (Fin k) ℝ) : (Fin (p + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  (WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.toLinearMap ∘ₗ E.transpose.mulVecLin ∘ₗ
    gvL G P mm a a' a₀ l

lemma BlL_ofLp (mm : ℤ) (a a' : ℕ × P.𝒜) (a₀ : ℝ) (l : Fin G.V.N → ℝ) {k : ℕ}
    (E : Matrix (Fin G.V.N) (Fin k) ℝ) (c : Fin (p + 1) → ℝ) :
    (BlL G P mm a a' a₀ l E c).ofLp = E.transpose *ᵥ gvL G P mm a a' a₀ l c := rfl

lemma norm_BlL (mm : ℤ) (a a' : ℕ × P.𝒜) (a₀ : ℝ) (l : Fin G.V.N → ℝ) {k : ℕ}
    (E : Matrix (Fin G.V.N) (Fin k) ℝ) (c : Fin (p + 1) → ℝ) :
    ‖BlL G P mm a a' a₀ l E c‖ = eucl (E.transpose *ᵥ gvL G P mm a a' a₀ l c) := by
  rw [eucl_eq_norm]; rfl

lemma BlL_dot (mm : ℤ) (a a' : ℕ × P.𝒜) (a₀ : ℝ) (l : Fin G.V.N → ℝ) {k : ℕ}
    (E : Matrix (Fin G.V.N) (Fin k) ℝ) (c : Fin (p + 1) → ℝ) (t : Fin k → ℝ) :
    (BlL G P mm a a' a₀ l E c).ofLp ⬝ᵥ t = gvL G P mm a a' a₀ l c ⬝ᵥ (E *ᵥ t) := by
  rw [BlL_ofLp, mulVec_transpose, ← dotProduct_mulVec]

/-- the pairing `Ω(x, y)` on the cone of a complete plaque is the coordinate `c 0` -/
lemma labFrame_pair {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (c : Fin (p + 1) → ℝ) :
    G.V.Ωf (labFrame G P a *ᵥ c) (labRow G P a) = c 0 := by
  have h1 : ∀ z : Fin p → ℝ, G.V.Ωf (labFrame G P a *ᵥ Fin.cons 1 z) (labRow G P a) = 1 :=
      fun z => by
    rw [labFrame_cons G P ha, ← labRow_eq G P ha z]
    exact G.dev_area _
  have h2 : c = Fin.cons 1 (Fin.tail c) + (c 0 - 1) • Fin.cons 1 (0 : Fin p → ℝ) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp [Fin.tail]
  conv_lhs => rw [h2]
  rw [mulVec_add, mulVec_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h1, h1]
  simp

/-- the bound of `𝖡 x` from the bound of `H₀πx` -/
lemma norm_BlL_le {mm : ℤ} {a a' : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) {a₀ : ℝ}
    {l : Fin G.V.N → ℝ} (hl : l ⬝ᵥ l = 1) {k : ℕ} {E : Matrix (Fin G.V.N) (Fin k) ℝ}
    (hE : E.transpose * E = 1) (c : Fin (p + 1) → ℝ) :
    ‖BlL G P mm a a' a₀ l E c‖ ≤
      eucl (Real.exp mm • G.V.absP ((absProj G * gIncL G P a a') *ᵥ c)) + |a₀| * |c 0| := by
  have hJ : ∀ v, eucl (G.V.J.transpose *ᵥ v) = eucl v := fun v => by
    have h1 : G.V.J * G.V.J.transpose = 1 := mul_eq_one_comm.1 G.V.J_orth
    unfold eucl
    congr 1
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, h1, one_mulVec]
  have hl1 : eucl l = 1 := by rw [eucl, hl, Real.sqrt_one]
  rw [norm_BlL]
  refine (eucl_orth_transpose hE _).trans ?_
  rw [gvL_apply, labFrame_pair G P ha, sub_eq_add_neg]
  refine (eucl_add_le _ _).trans ?_
  rw [eucl_neg, ← mulVec_smul, hJ, MixedCase.eucl_smul (a₀ * c 0) l, hl1, mul_one, abs_mul]

end Map

section Lower

variable (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p)

/-- **If the first graph test fails, `𝖡` is not small** (tex 3514–3517): "the first identification
modulo `P` with `F^*` is an isomorphism on compact frames … The maps subtracted are allowed maps."
`F` the flat plane of the label, `E` an orthonormal frame of it; `hlow`: the vectors
`H x - Ω(x,y) C a₁`
are seen by `F` (they lie in a complement of `P = F^⊥`); `hb`: `C b₀ ∈ G^⊥` pairs with `F` as `ω`.
-/
theorem BlL_lower {gq : ℕ} {mm : ℤ} {a a' : ℕ × P.𝒜} {a₀ : ℝ} {l : Fin G.V.N → ℝ} {k : ℕ}
    {E : Matrix (Fin G.V.N) (Fin k) ℝ} (hE : E.transpose * E = 1)
    {F : Submodule ℝ (Fin G.V.N → ℝ)} (hEF : LinearMap.range E.mulVecLin = F)
    {C : Matrix (Fin G.V.dV) (Fin gq) ℝ} {cP : ℝ}
    (hlow : ∀ (c : Fin (p + 1) → ℝ) (a₁ : Fin gq → ℝ), ∃ v ∈ F, eucl v ≤ 1 ∧
      cP * eucl ((absProj G * gIncL G P a a') *ᵥ c - C *ᵥ a₁) ≤
        G.V.absP ((absProj G * gIncL G P a a') *ᵥ c - C *ᵥ a₁) ⬝ᵥ (G.V.J *ᵥ v))
    {b₀ : Fin gq → ℝ} (hb : ∀ v ∈ F, G.V.absP (C *ᵥ b₀) ⬝ᵥ (G.V.J *ᵥ v) = l ⬝ᵥ v)
    (c : Fin (p + 1) → ℝ) :
    cP * Real.exp mm * eucl ((absProj G * gIncL G P a a') *ᵥ c -
      G.V.Ωf (labFrame G P a *ᵥ c) (labRow G P a) • (C *ᵥ ((Real.exp (-(mm : ℝ)) * a₀) • b₀))) ≤
      ‖BlL G P mm a a' a₀ l E c‖ := by
  set s := G.V.Ωf (labFrame G P a *ᵥ c) (labRow G P a) with hs
  obtain ⟨v, hvF, hv1, hv⟩ := hlow c ((s * (Real.exp (-(mm : ℝ)) * a₀)) • b₀)
  have e1 : s • (C *ᵥ ((Real.exp (-(mm : ℝ)) * a₀) • b₀)) =
      C *ᵥ ((s * (Real.exp (-(mm : ℝ)) * a₀)) • b₀) := by
    rw [mulVec_smul, mulVec_smul, smul_smul]
  rw [e1]
  obtain ⟨t, rfl⟩ : ∃ t, E *ᵥ t = v := by rw [← hEF] at hvF; exact hvF
  have h1 : G.V.absP ((absProj G * gIncL G P a a') *ᵥ c -
      C *ᵥ ((s * (Real.exp (-(mm : ℝ)) * a₀)) • b₀)) ⬝ᵥ (G.V.J *ᵥ (E *ᵥ t)) =
        Real.exp (-(mm : ℝ)) * ((BlL G P mm a a' a₀ l E c).ofLp ⬝ᵥ t) := by
    have he : Real.exp (-(mm : ℝ)) * Real.exp (mm : ℝ) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [BlL_dot, gvL_dot, map_sub, sub_dotProduct, mulVec_smul, map_smul, smul_dotProduct,
      hb _ hvF, smul_eq_mul, ← hs, mul_sub, ← mul_assoc (Real.exp _) (Real.exp _), he, one_mul]
    ring
  rw [h1] at hv
  have h2 : (BlL G P mm a a' a₀ l E c).ofLp ⬝ᵥ t ≤ ‖BlL G P mm a a' a₀ l E c‖ := by
    have h3 := (le_abs_self _).trans (dot_le_eucl (BlL G P mm a a' a₀ l E c).ofLp t)
    rw [eucl_orth hE] at hv1
    rw [eucl_eq_norm (BlL G P mm a a' a₀ l E c).ofLp] at h3
    exact h3.trans (mul_le_of_le_one_right (norm_nonneg _) hv1)
  have he : Real.exp (mm : ℝ) * Real.exp (-(mm : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc _ = Real.exp mm * (cP * eucl ((absProj G * gIncL G P a a') *ᵥ c -
          C *ᵥ ((s * (Real.exp (-(mm : ℝ)) * a₀)) • b₀))) := by ring
    _ ≤ Real.exp mm * (Real.exp (-(mm : ℝ)) * ((BlL G P mm a a' a₀ l E c).ofLp ⬝ᵥ t)) :=
        mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
    _ = (BlL G P mm a a' a₀ l E c).ofLp ⬝ᵥ t := by rw [← mul_assoc, he, one_mul]
    _ ≤ _ := h2

end Lower

section Allowed

variable (V : VModel)

/-- **The allowed maps of the first graph test** (tex 3320–3321: "with image in `G^⊥/P`"): `F/G` is
a line, so `G^⊥/P`, `P = F^⊥`, is a line; it is spanned by `J l`, `l` the unit vector of
`F ∩ G^⊥`, which lies in the complement `𝒩_a` of `P` -/
noncomputable def CgL (l : Fin V.N → ℝ) : Matrix (Fin V.dV) (Fin 1) ℝ :=
  Matrix.of fun i _ => V.incl (V.J *ᵥ l) i

lemma CgL_mulVec (l : Fin V.N → ℝ) (a : Fin 1 → ℝ) :
    CgL V l *ᵥ a = V.incl (a 0 • (V.J *ᵥ l)) := by
  funext i
  rw [map_smul]
  simp [CgL, mulVec, dotProduct, mul_comm]

lemma measurable_CgL {Y : Type*} [MeasurableSpace Y] {l : Y → Fin V.N → ℝ} (hl : Measurable l) :
    Measurable fun y => CgL V (l y) := by
  have h : Continuous fun l : Fin V.N → ℝ => CgL V l := by
    refine continuous_matrix fun i j => ?_
    have h1 : Continuous fun l : Fin V.N → ℝ => V.incl (V.J *ᵥ l) :=
      V.incl.continuous_of_finiteDimensional.comp (continuous_const.matrix_mulVec continuous_id)
    exact (continuous_apply i).comp h1
  exact h.measurable.comp hl

variable {q : ℕ}

/-- the constant of `hlow_gIncN` (it depends on the linear model only) -/
noncomputable def cPV (q : ℕ) : ℝ := (hlow_gIncN V (q := q)).choose

lemma cPV_pos : 0 < cPV V q := (hlow_gIncN V (q := q)).choose_spec.1

/-- **"the first identification modulo `P` with `F^*` is an isomorphism on compact frames"** (tex
3514–3515), for the increment along `𝒩_a ⊕ Q'` and the allowed maps; `U = F`, `P = F^⊥` -/
theorem hlow_CgL {F F' : Matrix (Fin V.dV) (Fin q) ℝ} {U : Submodule ℝ (Fin V.N → ℝ)}
    {l : Fin V.N → ℝ} (htr : IsUnit (annL V F F').det)
    (hU : ∀ u, u ∈ U ↔ ∀ c, V.absP (F *ᵥ c) ⬝ᵥ (V.J *ᵥ u) = 0) (hl : l ∈ U)
    (c : Fin q → ℝ) (a₁ : Fin 1 → ℝ) : ∃ u ∈ U, eucl u ≤ 1 ∧
      cPV V q * eucl (V.incl (V.absP (gIncN V F F' *ᵥ c)) - CgL V l *ᵥ a₁) ≤
        V.absP (V.incl (V.absP (gIncN V F F' *ᵥ c)) - CgL V l *ᵥ a₁) ⬝ᵥ (V.J *ᵥ u) := by
  refine (hlow_gIncN V (q := q)).choose_spec.2 htr (fun u hu => (hU u).2 hu) (fun a₁ => ?_) c a₁
  rw [CgL_mulVec, VModel.absP_incl]
  exact ⟨rfl, fun c => by rw [dotProduct_smul, (hU l).1 hl c, smul_zero]⟩

/-- the allowed direction pairs with every vector as the unit covector of `F/G` -/
theorem CgL_pairing (l u : Fin V.N → ℝ) :
    V.absP (CgL V l *ᵥ fun _ => 1) ⬝ᵥ (V.J *ᵥ u) = l ⬝ᵥ u := by
  rw [CgL_mulVec, VModel.absP_incl, one_smul, pairing_ln]

end Allowed

section Alternative

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}
  {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- **The second displacement coordinate** `ξ = Ω(H₀πx, q_j)`, `H₀ = e^m H` (tex 3401–3403), at the
source `ω` with the partner label `a'`, for the representative `q_j` with flat quotient coordinate
one
-/
noncomputable def xi2 (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1))
    {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas I.G Wf p)
    (ln : ℕ × P.𝒜 → Fin I.G.V.N → ℝ) (mm : ℤ) (j : ℕ) (ω : unitAreaLocus A) (a' : ℕ × P.𝒜) : ℝ :=
  Real.exp mm * (I.G.V.absP ((absProj I.G * gIncL I.G P (PlaqueAtlasT.earlyPt P j ω).1 a') *ᵥ
    srcCone I.G P j ω) ⬝ᵥ
      (I.G.V.J *ᵥ qFlat I FI Fg Fk j ω (ln (PlaqueAtlasT.earlyPt P j ω).1)))

/-- the unit covector takes the value one on `q_j` -/
lemma ln_qFlat (T : FlagLabelIn I FI Fg Fk P Kr) (hbg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω) {j : ℕ} {x : unitAreaLocus A} (hx : x ∈ T.H j) :
    T.ln (PlaqueAtlasT.earlyPt P j x).1 ⬝ᵥ
      qFlat I FI Fg Fk j x (T.ln (PlaqueAtlasT.earlyPt P j x).1) = 1 := by
  rw [qFlat, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ (ln_dot_ne T hbg hbk hx)]

/-- **The residual at a witness** (tex 3518–3520: "the absolute scalar residual is at most `ζ`,
since
`Ω(x,y) = 1`"): the covector of `𝖡 x` at the row of a hit takes on `q_j` the value `ξ - a₀` -/
theorem gvL_qFlat (T : FlagLabelIn I FI Fg Fk P Kr) (hbg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω) {j : ℕ} {ω : unitAreaLocus A} (hω : ω ∈ T.H j)
    (hc : P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ I.G.completeC) (mm : ℤ) (a' : ℕ × P.𝒜) (a₀ : ℝ) :
    gvL I.G P mm (PlaqueAtlasT.earlyPt P j ω).1 a' a₀ (T.ln (PlaqueAtlasT.earlyPt P j ω).1)
      (srcCone I.G P j ω) ⬝ᵥ qFlat I FI Fg Fk j ω (T.ln (PlaqueAtlasT.earlyPt P j ω).1) =
        xi2 I FI Fg Fk P T.ln mm j ω a' - a₀ := by
  rw [gvL_dot, labFrame_pair I.G P hc, ln_qFlat T hbg hbk hω, xi2]
  simp [srcCone]

/-- **What is known of the cells of one alternative** (a conclusion of the model, not an input): the
source label `b`, the partner label `b'`, the integer `mm`, the centre `a₀`; the cone frame
`c₀, cw` of
the cube with first direction `λ y`; the chart data of the cube; and in each occupied cell a hit
whose
second displacement coordinate is within `ζ` of `a₀` -/
structure AltCells (T : FlagLabelIn I FI Fg Fk P Kr) {𝒴 : Type} [PseudoMetricSpace 𝒴] (K : Set 𝒴)
    (Ψ : 𝒴 → I.G.Mt) (j : ℕ) (mm : ℤ) (b b' : ℕ × P.𝒜) (a₀ ζ CH Ca ρm lam : ℝ) {dP N : ℕ}
    (c₀ : Fin (p + 1) → ℝ) (cw : Fin (dP + 1) → Fin (p + 1) → ℝ) (y : (Fin (dP + 1) → ℝ) → 𝒴)
    (Al : Finset (Fin (dP + 1) → Fin (N + 1))) (Gd : unitAreaLocus A → Prop) : Prop where
  hb : P.cmp b.2 ∈ I.G.completeC
  hln : T.ln b ⬝ᵥ T.ln b = 1
  h0 : c₀ 0 = 1
  hw0 : ∀ i, cw i 0 = 0
  hlam : 0 < lam
  hy1 : labFrame I.G P b *ᵥ cw 0 = lam • labRow I.G P b
  hyK : ∀ t ∈ Icc (0 : Fin (dP + 1) → ℝ) 1, y t ∈ K ∧
    Ψ (y t) = P.plaqueEv (b.2, Fin.tail (affineCube c₀ cw t))
  hmesh : ∀ c : Fin (dP + 1) → Fin (N + 1), ∀ t ∈ gridCell (N + 1) c, ∀ t' ∈ gridCell (N + 1) c,
    dist (y t) (y t') < ρm
  hHc : eucl (Real.exp mm • I.G.V.absP ((absProj I.G * gIncL I.G P b b') *ᵥ c₀)) ≤ CH
  hHw : ∀ i, eucl (Real.exp mm • I.G.V.absP ((absProj I.G * gIncL I.G P b b') *ᵥ cw i)) ≤ CH
  ha₀ : |a₀| ≤ Ca
  hN : ((dP + 1 : ℕ) : ℝ) * CH / ((N + 1 : ℕ) : ℝ) < ρm
  hwit : ∀ c ∈ Al, ∃ ω, ω ∈ T.H j ∧ ω ∈ goodAt I.G j ∧ PlaqueAtlasT.earlyPt P j ω ∈ Kr ∧
    (PlaqueAtlasT.earlyPt P j ω).1 = b ∧ Gd ω ∧ |xi2 I FI Fg Fk P T.ln mm j ω b' - a₀| ≤ ζ ∧
    ∃ t ∈ gridCell (N + 1) c, srcCone I.G P j ω = affineCube c₀ cw t

namespace AltCells

variable {T : FlagLabelIn I FI Fg Fk P Kr} {𝒴 : Type} [PseudoMetricSpace 𝒴] {K : Set 𝒴}
  {Ψ : 𝒴 → I.G.Mt} {j : ℕ} {mm : ℤ} {b b' : ℕ × P.𝒜} {a₀ ζ CH Ca ρm lam : ℝ} {dP N : ℕ}
  {c₀ : Fin (p + 1) → ℝ} {cw : Fin (dP + 1) → Fin (p + 1) → ℝ} {y : (Fin (dP + 1) → ℝ) → 𝒴}
  {Al : Finset (Fin (dP + 1) → Fin (N + 1))} {Gd : unitAreaLocus A → Prop}

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
lemma mem_cube {c : Fin (dP + 1) → Fin (N + 1)} {t : Fin (dP + 1) → ℝ}
    (ht : t ∈ gridCell (N + 1) c) : t ∈ Icc (0 : Fin (dP + 1) → ℝ) 1 :=
  gridCell_subset_cube (Nat.succ_pos N) c ht

lemma cone0 (H : AltCells T K Ψ j mm b b' a₀ ζ CH Ca ρm lam c₀ cw y Al Gd) (t : Fin (dP + 1) → ℝ) :
    affineCube c₀ cw t 0 = 1 := by
  simp [affineCube, H.h0, H.hw0, Finset.sum_apply]

lemma norm_Bc (H : AltCells T K Ψ j mm b b' a₀ ζ CH Ca ρm lam c₀ cw y Al Gd) {k : ℕ}
    {E : Matrix (Fin I.G.V.N) (Fin k) ℝ} (hE : E.transpose * E = 1) :
    ‖BlL I.G P mm b b' a₀ (T.ln b) E c₀‖ ≤ CH + Ca := by
  refine (norm_BlL_le I.G P H.hb H.hln hE _).trans (add_le_add H.hHc ?_)
  rw [H.h0, abs_one, mul_one]; exact H.ha₀

lemma norm_Bw (H : AltCells T K Ψ j mm b b' a₀ ζ CH Ca ρm lam c₀ cw y Al Gd) {k : ℕ}
    {E : Matrix (Fin I.G.V.N) (Fin k) ℝ} (hE : E.transpose * E = 1) (i : Fin (dP + 1)) :
    ‖BlL I.G P mm b b' a₀ (T.ln b) E (cw i)‖ ≤ CH := by
  refine (norm_BlL_le I.G P H.hb H.hln hE _).trans ?_
  rw [H.hw0, abs_zero, mul_zero, add_zero]; exact H.hHw i

/-- the map varies little on a cell -/
lemma B_mesh (H : AltCells T K Ψ j mm b b' a₀ ζ CH Ca ρm lam c₀ cw y Al Gd) {k : ℕ}
    {E : Matrix (Fin I.G.V.N) (Fin k) ℝ} (hE : E.transpose * E = 1)
    {c : Fin (dP + 1) → Fin (N + 1)} {t t' : Fin (dP + 1) → ℝ} (ht : t ∈ gridCell (N + 1) c)
    (ht' : t' ∈ gridCell (N + 1) c) :
    ‖BlL I.G P mm b b' a₀ (T.ln b) E (affineCube c₀ cw t) -
      BlL I.G P mm b b' a₀ (T.ln b) E (affineCube c₀ cw t')‖ < ρm := by
  set B := BlL I.G P mm b b' a₀ (T.ln b) E
  have h1 := norm_affine_sub_le_of_mem_gridCell (B c₀) (fun i => B (cw i)) ht ht'
  have e : ∀ t, B (affineCube c₀ cw t) = B c₀ + ∑ i, t i • B (cw i) := fun t => by
    rw [affineCube, map_add, map_sum]; simp only [map_smul]
  rw [e, e]
  refine h1.trans_lt (lt_of_le_of_lt ?_ H.hN)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (Finset.sum_le_card_nsmul _ _ CH fun i _ => H.norm_Bw hE i).trans ?_
  simp

lemma norm_B_cube (H : AltCells T K Ψ j mm b b' a₀ ζ CH Ca ρm lam c₀ cw y Al Gd) {k : ℕ}
    {E : Matrix (Fin I.G.V.N) (Fin k) ℝ} (hE : E.transpose * E = 1) {t : Fin (dP + 1) → ℝ}
    (ht : t ∈ Icc (0 : Fin (dP + 1) → ℝ) 1) :
    ‖BlL I.G P mm b b' a₀ (T.ln b) E (affineCube c₀ cw t)‖ ≤ CH + Ca + ((dP + 1 : ℕ) : ℝ) * CH := by
  rw [affineCube, map_add, map_sum]
  refine (norm_add_le _ _).trans (add_le_add (H.norm_Bc hE) ?_)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ CH fun i _ => ?_).trans (by simp)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ht.2 i)).trans (H.norm_Bw hE i)

/-- the marked lift of a witness is the point of the chart in its cell -/
lemma lift_wit (H : AltCells T K Ψ j mm b b' a₀ ζ CH Ca ρm lam c₀ cw y Al Gd) {ω : unitAreaLocus A}
    (hg : ω ∈ goodAt I.G j) (hb : (PlaqueAtlasT.earlyPt P j ω).1 = b) {t : Fin (dP + 1) → ℝ}
    (ht : t ∈ Icc (0 : Fin (dP + 1) → ℝ) 1) (he : srcCone I.G P j ω = affineCube c₀ cw t) :
    Ψ (y t) = I.G.sec (SL2.aSL (-(j : ℝ)) • ω) := by
  rw [(H.hyK t ht).2, ← he, srcCone, Fin.tail_cons, ← hb]
  exact P.plaqueEv_earlyPt hg

/-- **The length bound for one alternative**, rank `k = l + 2 ≥ 2` (tex 3524–3562), from the theorem
on the stratum (`CellTest`, `discrete_volTest`).  `δ_r` is the length of the good rows,
`h_g λ ≤ 1`. -/
theorem volTest {l : ℕ} {Fg : FlatBundle FI 0 → bSub FI (l + 1)}
    {Fk : FlatBundle FI 0 → bSub FI (l + 1 + 1)} {T : FlagLabelIn I FI Fg Fk P Kr}
    (hbg : ∀ ω, piB FI (l + 1) (Fg ω).1 = ω) (hbk : ∀ ω, piB FI (l + 1 + 1) (Fk ω).1 = ω)
    {D₁ ε δr : ℝ} {L u : ℕ} {cθ : ℝ} {hcθ : 0 < cθ}
    {hθ : cθ * Real.exp (-(D₁ * u)) ≤ 1 / 4} {ζ' : ℝ} (hζ' : Real.exp T.Ce * ζ ≤ ζ')
    (H : AltCells T K Ψ j mm b b' a₀ ζ CH Ca ρm lam c₀ cw y Al fun ω =>
      GoodRow I FI Fg Fk (I.wCan FI Fg Fk) j ((L * u : ℕ) : ℝ) (D₁ * u) ε δr (τB FI ω))
    {Cc : ℝ} (hCc : CH + Ca + ((dP + 1 : ℕ) : ℝ) * CH ≤ Cc)
    (hCT : CellTest I FI K Ψ (orthFrames I.G.V.N (l + 2)) Cc D₁ ε L cθ hcθ u hθ ζ' ρm)
    {E : Fin I.G.V.N → Fin (l + 2) → ℝ} (hE : E ∈ orthFrames I.G.V.N (l + 2))
    (hEF : LinearMap.range (Matrix.of E).mulVecLin = T.Gp b ⊔ Submodule.span ℝ {T.ln b})
    (σ δv hg sR : ℝ) (mg N₀ : ℕ) (hσ : 0 < σ) (hδv : 0 ≤ δv) (hhg : 0 < hg) (hmg : 1 ≤ mg * hg)
    (hsp1 : lam * hg ≤ 1) (hδr : δr / (lam * hg) ≤ δv) :
    let V := lenPar (l + 2) (Nat.succ_pos _) cθ D₁ u hcθ hθ σ δv hg sR mg N₀ hσ hδv hhg hmg
    let Bl : (Fin (p + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (l + 2)) :=
      BlL I.G P mm b b' a₀ (T.ln b) (Matrix.of E)
    ∀ x ∈ remSet Al (Bl c₀) (fun i => Bl (cw i)) V.κg,
      VolTest V (Bl c₀) (fun i => Bl (cw i)) (remSet Al (Bl c₀) (fun i => Bl (cw i)) V.κg) x := by
  intro V Bl
  have hcell : ∀ t ∈ remSet Al (Bl c₀) (fun i => Bl (cw i)) V.κg,
      ∃ c ∈ Al, t ∈ gridCell (N + 1) c := fun t ht => by simpa using ht.1
  have hcube : ∀ t ∈ remSet Al (Bl c₀) (fun i => Bl (cw i)) V.κg,
      t ∈ Icc (0 : Fin (dP + 1) → ℝ) 1 := fun t ht => by
    obtain ⟨c, -, h⟩ := hcell t ht
    exact mem_cube h
  refine cellTest_fits hCT σ δv hg sR mg N₀ hσ hδv hhg hmg (sp := lam * hg) (δr := δr)
    (mul_pos H.hlam hhg) hsp1 hδr (Fg := Fg) (Fk := Fk) (w := I.wCan FI Fg Fk) (j := j) E hE y Bl
    c₀ cw
    Al (fun t ht => (H.hyK t (hcube t ht)).1)
      (fun t ht => (H.norm_B_cube hE (hcube t ht)).trans hCc)
    (fun x hx s hs hxs => ?_) (fun t ht => ?_)
  · -- the chord is the horocycle
    have e : affineCube c₀ cw (x + s • Pi.single 0 1) = affineCube c₀ cw x + s • cw 0 := by
      simp only [affineCube, Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib]
      rw [add_assoc]
      congr 2
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [hi]
      · simp
    rw [(H.hyK _ (hcube _ hxs)).2, (H.hyK _ (hcube _ hx)).2, e,
      plaque_chord P H.hb (H.cone0 x) (H.hw0 0) H.hy1 s]
    congr 2
    field_simp
  · obtain ⟨c, hc, htc⟩ := hcell t ht
    obtain ⟨ω, hωH, hωg, hωK, hωb, hgood, hξ, t₀, ht₀, he⟩ := H.hwit c hc
    have hl := H.lift_wit hωg hωb (mem_cube ht₀) he
    refine ⟨τB FI ω, hgood, y t₀, (H.hyK t₀ (mem_cube ht₀)).1, H.hmesh c t htc t₀ ht₀, ?_,
      srcCone I.G P j ω, ?_, ?_, fun q' hq' => ?_⟩
    · rw [hl]
      refine isRowLift_sec (T.hHg j hωH) (T.heqk j ω hωH) (T.hFp j ω hωH) ?_
      rw [hωb]; exact hEF
    · rw [he]; exact (H.norm_B_cube hE (mem_cube ht₀)).trans hCc
    · rw [he]
      refine lt_of_le_of_lt ?_ (H.B_mesh hE htc ht₀)
      rw [dist_eq_norm]
      refine (Sat9Len.norm_le_eucl _).trans_eq ?_
      rw [eucl_eq_norm]; rfl
    · rw [hl] at hq'
      obtain ⟨ν, hν, hνq⟩ := exists_ratio T hbg hbk hωH hωK hq'
      rw [BlL_dot, hνq, dotProduct_smul, ← hωb,
        gvL_qFlat T hbg hbk hωH (by rw [hωb]; exact H.hb), smul_eq_mul, abs_mul]
      exact (mul_le_mul hν hξ (abs_nonneg _) (Real.exp_pos _).le).trans hζ'

/-- **`k = 1`: the strip alone** (tex 3492–3494, 3569–3570: "since `G = 0` and `q_j = v_*`"): every
point of an occupied cell is in the linear strip -/
theorem rem_empty {Fg : FlatBundle FI 0 → bSub FI 0} {Fk : FlatBundle FI 0 → bSub FI (0 + 1)}
    {T : FlagLabelIn I FI Fg Fk P Kr}
    (hbg : ∀ ω, piB FI 0 (Fg ω).1 = ω) (hbk : ∀ ω, piB FI (0 + 1) (Fk ω).1 = ω)
    (H : AltCells T K Ψ j mm b b' a₀ ζ CH Ca ρm lam c₀ cw y Al Gd)
    {E : Matrix (Fin I.G.V.N) (Fin 1) ℝ} (hE : E.transpose * E = 1)
    (hEF : LinearMap.range E.mulVecLin = T.Gp b ⊔ Submodule.span ℝ {T.ln b}) {κg : ℝ}
    (hκ : ζ + ρm ≤ κg) :
    remSet Al (BlL I.G P mm b b' a₀ (T.ln b) E c₀) (fun i => BlL I.G P mm b b' a₀ (T.ln b) E (cw i))
      κg = ∅ := by
  refine eq_empty_of_forall_notMem fun t ht => ht.2 ?_
  obtain ⟨c, hc, htc⟩ : ∃ c ∈ Al, t ∈ gridCell (N + 1) c := by simpa using ht.1
  obtain ⟨ω, hωH, hωg, hωK, hωb, -, hξ, t₀, ht₀, he⟩ := H.hwit c hc
  set B := BlL I.G P mm b b' a₀ (T.ln b) E with hB
  have e : affineCube (B c₀) (fun i => B (cw i)) t = B (affineCube c₀ cw t) :=
    affineCube_map B c₀ cw t
  show ‖affineCube (B c₀) (fun i => B (cw i)) t‖ ≤ κg
  rw [e]
  have h1 := H.B_mesh hE htc ht₀
  rw [← hB, ← he] at h1
  -- the frame vector is a multiple of `q_j`
  set q := qFlat I FI Fg Fk j ω (T.ln b) with hq
  have hqF : q ∈ LinearMap.range E.mulVecLin := by
    rw [hEF, hq, qFlat]
    refine Submodule.smul_mem _ _ ?_
    have h2 := T.hvF hbk j ω hωH
    rwa [hωb] at h2
  obtain ⟨s, hs⟩ := hqF
  have hs' : E *ᵥ s = q := hs
  have hlq : T.ln b ⬝ᵥ q = 1 := by
    have h2 := ln_qFlat T hbg hbk hωH
    rwa [hωb] at h2
  have hs1 : 1 ≤ |s 0| := by
    have h2 := dot_le_eucl (T.ln b) q
    have hln1 : eucl (T.ln b) = 1 := by rw [eucl, H.hln, Real.sqrt_one]
    rw [hlq, abs_one, hln1, one_mul, ← hs', eucl_orth hE] at h2
    have h3 : eucl s = |s 0| := by
      rw [eucl, dotProduct, Fin.sum_univ_one, ← sq, Real.sqrt_sq_eq_abs]
    rwa [h3] at h2
  have hres : |(B (srcCone I.G P j ω)).ofLp ⬝ᵥ s| ≤ ζ := by
    rw [hB, BlL_dot, hs', hq, ← hωb, gvL_qFlat T hbg hbk hωH (by rw [hωb]; exact H.hb)]
    exact hξ
  have hn : ‖B (srcCone I.G P j ω)‖ ≤ ζ := by
    have h3 : ‖B (srcCone I.G P j ω)‖ = |(B (srcCone I.G P j ω)).ofLp 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    rw [h3]
    rw [dotProduct, Fin.sum_univ_one, abs_mul] at hres
    exact (le_mul_of_one_le_right (abs_nonneg _) hs1).trans hres
  have h4 := norm_sub_norm_le (B (affineCube c₀ cw t)) (B (srcCone I.G P j ω))
  linarith

end AltCells

end Alternative

end Sat10Len
end RationalBilliards
