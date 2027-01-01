/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.SuccessorFromPartnerTests
import RationalBilliards.Sec10_Mixed.MessageCells
import RationalBilliards.Sec10_Mixed.PlanesOfSource
import RationalBilliards.Sec10_Mixed.PartnerGraphs

/-!
# The two successor estimates of the mixed case

The partner is drawn "from the unweighted outer labels in these cells" (tex 4184–4188), so its
matching cell is that of the source and its plane is within two meshes; with the success of the
tests this gives the hypotheses of Lemma 9.6 in both spaces (`nearTests`, tex 4153–4168,
4448–4484).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology InnerProductSpace

namespace RationalBilliards
namespace Sat15Mix

open ExperimentCore DiscreteAssembly DiscreteLoss MixedAssembly MixedRelCounts StratumMixed Sat11Com
  Sat12Mix StageIncV3 Sat13Mix MixedCase StageMixedV6 StageMixedV7 StageGraphObjs LabelMeas
  StageDiscV7 Sat9Mix Sat14Mix MixedForecast StageMixedV8

section Euclid
variable {d : ℕ}

lemma mem_toLp {U : Submodule ℝ (Fin d → ℝ)} {V : Submodule ℝ (En d)}
    (h : U.map (toE d).toLinearMap = V) {v : Fin d → ℝ} : v ∈ U ↔ (WithLp.toLp 2 v : En d) ∈ V := by
  rw [← h]
  exact ⟨fun hv => ⟨v, hv, rfl⟩, fun ⟨w, hw, e⟩ => (toE d).injective e ▸ hw⟩

/-- the subspace of `Fin d → ℝ` of a subspace of the Euclidean model -/
noncomputable def unE (V : Submodule ℝ (En d)) : Submodule ℝ (Fin d → ℝ) :=
  V.map (toE d).symm.toLinearMap

lemma mem_unE {V : Submodule ℝ (En d)} {v : Fin d → ℝ} :
    v ∈ unE V ↔ (WithLp.toLp 2 v : En d) ∈ V :=
  ⟨fun ⟨w, hw, e⟩ => by
    have : (WithLp.toLp 2 v : En d) = w := by rw [← e]; rfl
    rw [this]; exact hw, fun hv => ⟨_, hv, (toE d).symm_apply_apply v⟩⟩

lemma finrank_unE (V : Submodule ℝ (En d)) :
    Module.finrank ℝ (unE V) = Module.finrank ℝ V := LinearEquiv.finrank_map_eq _ _

lemma finrank_of_map {U : Submodule ℝ (Fin d → ℝ)} {V : Submodule ℝ (En d)}
    (h : U.map (toE d).toLinearMap = V) : Module.finrank ℝ U = Module.finrank ℝ V := by
  rw [← h]; exact (LinearEquiv.finrank_map_eq _ _).symm

/-- the linear form of the tests is `Ω(·, y)` on the plane -/
lemma phi_eq {k : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} {F : Matrix (Fin d) (Fin k) ℝ}
    {y : Fin d → ℝ} (hF : IsUnit (F.transpose * F).det) {v : En d} (hv : v ∈ colS F) :
    dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v = omCLM J v (WithLp.toLp 2 y) := by
  obtain ⟨c, rfl⟩ := mem_colS.1 hv
  rw [dotCLM_apply, omCLM_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
    WithLp.ofLp_toLp, projM_frame hF]

/-- the orthogonal projection does not increase the norm -/
lemma eucl_projM_le {ι : Type*} [Fintype ι] [DecidableEq ι] {F : Matrix (Fin d) ι ℝ}
    (hF : IsUnit (F.transpose * F).det) (v : Fin d → ℝ) : eucl (projM F *ᵥ v) ≤ eucl v := by
  have h := (colS F).norm_starProjection_apply_le (WithLp.toLp 2 v : En d)
  rw [starProjection_colS hF] at h
  rwa [eucl_eq_norm, eucl_eq_norm]

/-- the bound of the linear form of the tests: `|φ v| ≤ ‖J‖ ‖y‖ ‖v‖` -/
lemma phi_le {k : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} {F : Matrix (Fin d) (Fin k) ℝ}
    {y : Fin d → ℝ} (hF : IsUnit (F.transpose * F).det) {Cy : ℝ} (hy : eucl y ≤ Cy) (v : En d) :
    |dotCLM ((projM F).transpose *ᵥ (J *ᵥ y)) v| ≤ matN J * Cy * ‖v‖ := by
  rw [dotCLM_apply, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  calc _ ≤ eucl (projM F *ᵥ WithLp.ofLp v) * eucl (J *ᵥ y) := Sat7Rel.abs_dot_le_eucl _ _
    _ ≤ eucl (WithLp.ofLp v) * (matN J * Cy) := mul_le_mul (eucl_projM_le hF _)
        ((eucl_mulVec_le J y).trans (mul_le_mul_of_nonneg_left hy (matN_nonneg J)))
        (eucl_nonneg _) (eucl_nonneg _)
    _ = _ := by rw [mul_comm, eucl_eq_norm]

end Euclid

variable {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}

/-- **The numbers of the two successor estimates** (tex 4153-4168, 4448-4484).  `lb j ω` the plaque
label of the earlier point, `Fr, Nr, Zr` the frames of `D̃`, `𝒩_a`, `Q'` of a label, `al` the
coefficient `α`, `yv` the second row, `T` the parameters of the tests, `cz, ct` the constants of the
meshes, `q` whether `Q' ≠ 0`, `R` the number of meshes:
* `Cy, hCy` (C): bounded second rows at the retained visits;
* `hc, hcr, hCu, hCw` (C): the constants of the tests are not negative;
* the constant `Cs` of the flat splitting is a parameter (`SplLab`, a condition of the stage);
* `hsm` (C): the graphs are small against `e^{-2h}` at late visits (tex 4425-4427, 4466);
* `hrt` (C): "require `r_j/t_j ≤ e^{-10h}` on late visits" (tex 4460-4461);
* `hR₁, hR₂` (C): the number of meshes. -/
structure NearNum {X 𝒜 : Type} (h : ℕ) (J : Matrix (Fin K.d) (Fin K.d) ℝ)
    (Ret : ℕ → ℕ → Set X) (lb : ℕ → X → ℕ × 𝒜)
    (al : ℕ × 𝒜 → ℝ) (yv : ℕ × 𝒜 → Fin K.d → ℝ) (Cs Cp : ℝ) (T : MixPar) (cz ct R : ℝ) (q : Bool)
        where
  Cy : ℝ
  hCy : 0 ≤ Cy ∧ ∀ N j, ∀ ω ∈ Ret N j, eucl (yv (lb j ω)) ≤ Cy
  hc : 0 ≤ T.c ∧ 0 ≤ T.cr ∧ 0 ≤ T.Cu ∧ 0 ≤ T.Cw
  hsm : ∀ N j, ∀ ω ∈ Ret N j, hSize Cs (matN J * Cy) T.Cu Cp 1 *
    (T.c * Real.exp (-(j : ℝ)) * |al (lb j ω)|) * Cs +
      (matN J * Cy * T.Cw + 1) * (T.cr * Real.exp (-(j : ℝ))) ≤ smallC K h
  hrt : q = true → ∀ N j, ∀ ω ∈ Ret N j, Cs * T.c * |al (lb j ω)| ≤
    Real.exp (-(10 * (h : ℝ))) * T.cr
  hR₁ : 4 * (2 * (matN J * Cy * T.Cu * Cp + K.C * K.C * K.Cα)) * (Cs * T.c) * Real.exp 1 ≤ R * cz
  hR₂ : q = true → 4 * (2 * (matN J * Cy * T.Cw + K.C * K.C *
    (1 + hSize Cs (matN J * Cy) T.Cu Cp 1))) * T.cr ≤ R * ct

/-- **the flat splitting at a plaque label `a`** with one constant `Cs` (classes: `spl`, `inj`,
`late` (C); tex 4153-4168):
* `spl`: `V = D̃ ⊕ Q' ⊕ 𝒩_a` with bound `Cs`; `inj`: the frame of `𝒩_a` is independent ("Then
  `𝒩_a ⊕ Q'` is complementary to `D̃` throughout a sufficiently small neighborhood … Compactness
  gives a finite family"; "The inverse stays bounded at the earlier hits"); a condition on the
  label, so part of the restriction of the earlier points;
* `late`: two meshes are small against the splitting ("throughout a sufficiently small
  neighborhood", tex 4166; "We work at late retained hits", tex 4149). -/
structure SplLab {𝒜 : Type} {k na nq : ℕ} (K : MixedConstants)
    (Fr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin k) ℝ)
    (Nr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin na) ℝ) (Zr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin nq) ℝ)
    (al : ℕ × 𝒜 → ℝ) (cz ct Cs : ℝ) (a : ℕ × 𝒜) : Prop where
  spl : SplitBd (Fr a) (Nr a) (Zr a) Cs
  inj : Function.Injective (Nr a).mulVec
  late : Cs * (K.d * (cz * Real.exp (-(a.1 : ℝ)) * |al a| + ct * Real.exp (-(a.1 : ℝ)))) ≤ 1 / 2

/-- the bin of a coordinate: points in one cell differ by less than the mesh -/
lemma abs_sub_le_of_bin {n : ℕ} {r : ℝ} (hr : 0 < r) {u v : Fin n → ℝ} (h : bin r u = bin r v)
    (i : Fin n) : |u i - v i| ≤ r := by
  have h1 : ⌊u i / r⌋ = ⌊v i / r⌋ := congrFun h i
  have h2 := Int.abs_sub_lt_one_of_floor_eq_floor h1
  rw [← sub_div, abs_div, abs_of_pos hr, div_lt_one hr] at h2
  exact h2.le

/-- the distance to a plane, from the Euclidean model -/
lemma distTo_le_of {d : ℕ} {U : Submodule ℝ (Fin d → ℝ)} {V : Submodule ℝ (En d)}
    (h : U.map (toE d).toLinearMap = V) {v : Fin d → ℝ} {e : En d} (he : e ∈ V) :
    distTo U v ≤ ‖(WithLp.toLp 2 v : En d) - e‖ := by
  refine (distTo_le U v (e := WithLp.ofLp e) ((mem_toLp h).2 he)).trans (le_of_eq ?_)
  rw [eucl_eq_norm]; rfl

section Main

variable {𝒜 : Type} {p : ℕ} {k na nq : ℕ}

/-- the facts at the plaque label of a retained source (proved for the stage: `Sat15Mix.srcFr`) -/
structure SrcFr (J : Matrix (Fin K.d) (Fin K.d) ℝ) (Kf : Submodule ℝ (Fin K.d → ℝ))
    (Fr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin k) ℝ) (Zr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin nq) ℝ)
    (al : ℕ × 𝒜 → ℝ) (Db Dt : Submodule ℝ (Fin K.d → ℝ)) (a : ℕ × 𝒜) : Prop where
  gF : IsUnit ((Fr a).transpose * Fr a).det
  gFZ : IsUnit ((Matrix.fromCols (Fr a) (Zr a)).transpose * Matrix.fromCols (Fr a) (Zr a)).det
  hDt : Dt.map (toE K.d).toLinearMap = colS (Fr a)
  hDb : Db.map (toE K.d).toLinearMap = colS (Matrix.fromCols (Fr a) (Zr a))
  hQ : ∀ q ∈ colS (Zr a), ∀ v, omCLM J q v = 0
  hK : ∀ q ∈ colS (Zr a), WithLp.ofLp q ∈ Kf
  hα : al a ≠ 0

/-- **the projectors of two labels in one cell are near** (tex 4172-4174, 4181): the cell of `D̃` at
mesh `c_r d` if `Q' ≠ 0`, that of `D̃ + Q' = D̃` at mesh `cd|α|` otherwise -/
theorem close_of_cell {C : CellDat 𝒜 p K.d} {Fr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin k) ℝ}
    {Zr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin nq) ℝ} (hcz : 0 < C.cz) (hct : 0 < C.ct)
    (hZt : ∀ a i, C.Zt a i = projM (Fr a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
    (hZb : ∀ a i, C.Zb a i = projM (Matrix.fromCols (Fr a) (Zr a)) (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm i).2)
    (hq : C.q = false → nq = 0) {a a' : ℕ × 𝒜} (hα : C.al a ≠ 0) (h : C.lcode a' = C.lcode a)
    (v : Fin K.d → ℝ) : eucl (projM (Fr a) *ᵥ v - projM (Fr a') *ᵥ v) ≤
      K.d * (C.cz * Real.exp (-(a.1 : ℝ)) * |C.al a| + C.ct * Real.exp (-(a.1 : ℝ))) * eucl v := by
  have hαp := abs_pos.2 hα
  have hj : a'.1 = a.1 := congrArg (fun x => x.1.1) h
  have hs : sgnBin (C.al a') = sgnBin (C.al a) := congrArg (fun x => x.1.2.1) h
  have hmt : C.mt a' = C.mt a := by rw [CellDat.mt, CellDat.mt, hj]
  have hmb : C.mb a' = C.mb a := by rw [CellDat.mb, CellDat.mb, hj, hs]
  have hmt0 : 0 < C.mt a := mul_pos hct (Real.exp_pos _)
  have hmb0 : 0 < C.mb a := mul_pos (mul_pos hcz (Real.exp_pos _)) (Real.exp_pos _)
  have hmb1 : C.mb a ≤ C.cz * Real.exp (-(a.1 : ℝ)) * |C.al a| := by
    refine mul_le_mul_of_nonneg_left ?_ (mul_pos hcz (Real.exp_pos _)).le
    calc Real.exp ((sgnBin (C.al a)).1 : ℝ) ≤ Real.exp (Real.log |C.al a|) :=
          Real.exp_le_exp.2 (Int.floor_le _)
      _ = _ := Real.exp_log hαp
  have hcode2 : bin (C.mb a') (C.Zb a') = bin (C.mb a) (C.Zb a) := congrArg (fun x => x.2.1) h
  have hcode3 : (if C.q then bin (C.mt a') (C.Zt a') else 0) =
      if C.q then bin (C.mt a) (C.Zt a) else 0 := congrArg (fun x => x.2.2) h
  refine eucl_sub_le_of_entries (δ := C.cz * Real.exp (-(a.1 : ℝ)) * |C.al a| +
    C.ct * Real.exp (-(a.1 : ℝ))) (fun r c => ?_) v
  set i : Fin (K.d * K.d) := finProdFinEquiv (r, c) with hi
  have hrc : finProdFinEquiv.symm i = (r, c) := finProdFinEquiv.symm_apply_apply _
  by_cases hb : C.q = true
  · rw [ite_eq_left hb, ite_eq_left hb, hmt] at hcode3
    have h1 := abs_sub_le_of_bin hmt0 hcode3 i
    rw [hZt, hZt, hrc, abs_sub_comm] at h1
    exact h1.trans (le_add_of_nonneg_left (by positivity))
  · have h0 := hq (by simpa using hb)
    subst h0
    rw [hmb] at hcode2
    have h1 := abs_sub_le_of_bin hmb0 hcode2 i
    have e : ∀ a, projM (Matrix.fromCols (Fr a) (Zr a)) = projM (Fr a) := fun a => by
      have e1 : Matrix.fromCols (Fr a) (Zr a) =
          (Fr a).submatrix id (Equiv.sumEmpty (Fin k) (Fin 0)) := by
        ext r c
        rcases c with c | c
        · rfl
        · exact c.elim0
      rw [e1, projM_submatrix]
    rw [hZb, hZb, e, e, hrc, abs_sub_comm] at h1
    exact (h1.trans hmb1).trans (le_add_of_nonneg_right (mul_pos hct (Real.exp_pos _)).le)

/-- **"Two labels in the same cells give a graph"** (tex 4164-4168, 4181), at a label with the flat
splitting -/
theorem trM_of_lcode {C : CellDat 𝒜 p K.d} {J : Matrix (Fin K.d) (Fin K.d) ℝ}
    {Kf : Submodule ℝ (Fin K.d → ℝ)} {Fr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin k) ℝ}
    {Nr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin na) ℝ} {Zr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin nq) ℝ}
    (hcz : 0 < C.cz) (hct : 0 < C.ct)
    (hZt : ∀ a i, C.Zt a i = projM (Fr a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
    (hZb : ∀ a i, C.Zb a i = projM (Matrix.fromCols (Fr a) (Zr a)) (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm i).2)
    (hq : C.q = false → nq = 0) (hdim : k + nq + na = K.d) {Db Dt : Submodule ℝ (Fin K.d → ℝ)}
    {a a' : ℕ × 𝒜} (F : SrcFr J Kf Fr Zr C.al Db Dt a) {Cs : ℝ} (hCs : 1 ≤ Cs)
    (hs : SplLab K Fr Nr Zr C.al C.cz C.ct Cs a) (h : C.lcode a' = C.lcode a) :
    trM (Fr a) (Fr a') (Nr a) (Zr a) := by
  have hl := hs.late
  have hcl := close_of_cell hcz hct hZt hZb hq F.hα h
  set ε := (K.d : ℝ) * (C.cz * Real.exp (-(a.1 : ℝ)) * |C.al a| +
    C.ct * Real.exp (-(a.1 : ℝ))) with hε
  have hε0 : 0 ≤ ε := by
    have := Real.exp_pos (-(a.1 : ℝ))
    have := abs_nonneg (C.al a)
    positivity
  have hε1 : ε ≤ 1 / 2 := (le_mul_of_one_le_left hε0 hCs).trans hl
  exact trM_of_close hs.spl (inj_of_gram_unit F.gF) hs.inj
    (inj_right (inj_of_gram_unit F.gFZ)) hdim (by linarith) (by linarith) hcl

/-- **the transversality of a pair and the bound of the bracket on `𝒩_a`** (`Sat14Mix.BrBd`, tex
4158-4168), for a frame `F₁` of the plane of the source -/
theorem brBd_geoOf {k₀ : ℕ} {J : Matrix (Fin K.d) (Fin K.d) ℝ}
    {D0 : Matrix (Fin K.d) (Fin k₀) ℝ} {F F₁ F' : Matrix (Fin K.d) (Fin k) ℝ}
    {N : Matrix (Fin K.d) (Fin na) ℝ} {Z : Matrix (Fin K.d) (Fin nq) ℝ} {y pv z₀ : Fin K.d → ℝ}
    {da Cs : ℝ} (hCs : 0 ≤ Cs) (hs : SplitBd F N Z Cs) (htr : trM F F' N Z)
    (hg : IsUnit (F₁.transpose * F₁).det) (hc : colS F₁ = colS F) :
    BrBd (geoOf J D0 F₁ F' N Z y pv z₀ da) Cs := by
  have h1 : trM F₁ F' N Z := ⟨htr.1, htr.2.1, hc ▸ htr.2.2.1, htr.2.2.2⟩
  have h2 : SplitBd F₁ N Z Cs := fun x hx => hs x (hc ▸ hx)
  exact ⟨h1, hCs, fun v hv => norm_le_barM h2 (geoOf_H_mem hg h1 hv)⟩

/-- the graph tests (10.4) of a pair of planes given by frames, at the visit `j` -/
def PairOKT (J : Matrix (Fin K.d) (Fin K.d) ℝ) (F F' : Matrix (Fin K.d) (Fin k) ℝ)
    (N : Matrix (Fin K.d) (Fin na) ℝ) (Z : Matrix (Fin K.d) (Fin nq) ℝ) (p y : Fin K.d → ℝ) (α : ℝ)
    (x : En K.d) (T : MixPar) (j : ℕ) : Prop :=
  MixedTests ((dj j * α) • mCLM ((dj j * α)⁻¹ • (barM F Z * graphMat F (gH F F' N Z))))
    (dj j • mCLM ((dj j)⁻¹ • graphMat F (gD F F' N Z)))
    (dotCLM ((projM F).transpose *ᵥ (J *ᵥ y))) x
    (WithLp.toLp 2 (barM F Z *ᵥ p)) (T.c * dj j * |α|) (T.cr * dj j) T.τ T.Cu T.Cw

/-- the tests depend on the frames and vectors only -/
theorem PairOKT.congr {J : Matrix (Fin K.d) (Fin K.d) ℝ} {F F' : Matrix (Fin K.d) (Fin k) ℝ}
    {N N' : Matrix (Fin K.d) (Fin na) ℝ} {Z Z' : Matrix (Fin K.d) (Fin nq) ℝ}
    {p p' y y' : Fin K.d → ℝ} {α α' : ℝ} {x : En K.d} {T : MixPar} {j : ℕ} (h1 : N = N')
    (h2 : Z = Z') (h3 : p = p') (h4 : y = y') (h5 : α = α')
    (h : PairOKT J F F' N' Z' p' y' α' x T j) : PairOKT J F F' N Z p y α x T j := by
  subst h1 h2 h3 h4 h5; exact h

/-- **The two successor estimates, from the success sets and the equal cells** (tex 4157-4185,
4300-4327, 4448-4484).  Hypotheses, all proved for the stage or numbers:
* `H` (the cells are the code), `hsf` (the frames at a retained source), `hZl` (`Q'` is that of the
  ergodic label, tex 4432-4433);
* `hker` (D): the partner has the matching cell of the source ("Resample from the unweighted outer
  labels in these cells", tex 4184-4188);
* `hsuc` (D): a partner in the success set satisfies the graph tests, read with some frame `F₁` of
  `D̃` (that of the label of the patch, which lies on the same enlarged section);
* `Nm` (C): the numbers. -/
noncomputable def nearTests {C : CellDat 𝒜 p K.d} {e : S.Msg → MCode K.d}
    {ι : ℕ → S.X → (ℕ × 𝒜) × (Fin p → ℝ)} (H : CodeOf S C e ι) (hG : GridGiven S) (hρ : 0 < C.ρb)
    {Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} (G : MixedGridL (H.objs hG hρ h) Db Dt)
    (hGq : G.q = C.q) (hGcz : G.cz = C.cz) (hGct : G.ct = C.ct)
    {J : Matrix (Fin K.d) (Fin K.d) ℝ} {Kf : Submodule ℝ (Fin K.d → ℝ)}
    {Fr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin k) ℝ} {Nr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin na) ℝ}
    {Zr : ℕ × 𝒜 → Matrix (Fin K.d) (Fin nq) ℝ} {ph : ℕ × 𝒜 → Fin K.d → ℝ}
    (hZt : ∀ a i, C.Zt a i = projM (Fr a) (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2)
    (hZb : ∀ a i, C.Zb a i = projM (Matrix.fromCols (Fr a) (Zr a)) (finProdFinEquiv.symm i).1
      (finProdFinEquiv.symm i).2)
    (hq : C.q = false → nq = 0) (hdim : k + nq + na = K.d)
    (hcz : 0 < C.cz) (hct : 0 < C.ct)
    (hsf : ∀ N j, ∀ ω ∈ S.Ret N j, SrcFr J Kf Fr Zr C.al (Db j ω) (Dt j ω) (ι j ω).1)
    (hZl : ∀ N j ζ ω ω', ω ∈ S.Lab ζ ∩ S.Ret N j → ω' ∈ S.Lab ζ ∩ S.Ret N j →
      colS (Zr (ι j ω).1) = colS (Zr (ι j ω').1))
    {T : MixPar} (hτ : T.τ = Real.exp (-(12 * (h : ℝ))))
    (pt : S.Pt → ℕ × 𝒜)
    (hker : ∀ N ζ j msg, ∀ᵐ a ∂(S.κ N ζ j msg), ∀ ω,
      (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = msg) → a ∈ S.Suc N j ω →
        C.lcode (pt a) = C.lcode (ι j ω).1)
    (hsuc : ∀ N j ω, ω ∈ S.Ret N j → ∀ a ∈ S.Suc N j ω,
      ∃ (F₁ : Matrix (Fin K.d) (Fin k) ℝ) (x : En K.d), IsUnit (F₁.transpose * F₁).det ∧
        colS F₁ = colS (Fr (ι j ω).1) ∧ PairOKT J F₁ (Fr (pt a)) (Nr (ι j ω).1) (Zr (ι j ω).1)
          (ph (ι j ω).1) (C.yv (ι j ω).1) (C.al (ι j ω).1) x T j)
    {Cp R : ℝ} (hp : ∀ N j, ∀ ω ∈ S.Ret N j, eucl (ph (ι j ω).1) ≤ Cp) (hCp : 0 ≤ Cp)
    {Cs : ℝ} (hCs : 1 ≤ Cs)
    (hspl : ∀ N j, ∀ ω ∈ S.Ret N j, SplLab K Fr Nr Zr C.al C.cz C.ct Cs (ι j ω).1)
    (Nm : NearNum (K := K) h J S.Ret (fun j ω => (ι j ω).1) C.al C.yv Cs Cp T C.cz C.ct R C.q) :
    NearTests (H.objs hG hρ h) Db Dt G J Kf (fun j ω => ph (ι j ω).1) R := by
  classical
  have hhS : hSize Cs (matN J * Nm.Cy) T.Cu Cp T.τ ≤ hSize Cs (matN J * Nm.Cy) T.Cu Cp 1 := by
    unfold hSize
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (zero_le_one.trans hCs)
    rw [hτ]; exact Real.exp_le_one_iff.2 (by simp)
  have hτ0 : 0 ≤ T.τ := by rw [hτ]; exact (Real.exp_pos _).le
  have hτ1 : T.τ ≤ 1 := by rw [hτ]; exact Real.exp_le_one_iff.2 (by simp)
  have hCs0 : 0 ≤ Cs := zero_le_one.trans hCs
  have hCφ : 0 ≤ matN J * Nm.Cy := mul_nonneg (matN_nonneg J) Nm.hCy.1
  have hS1 : 0 ≤ hSize Cs (matN J * Nm.Cy) T.Cu Cp 1 :=
    mul_nonneg hCs0 (add_nonneg (mul_nonneg (mul_nonneg hCφ Nm.hc.2.2.1) hCp) zero_le_one)
  -- the graph complement of a partner in the same cells
  have htr : ∀ N j ω, ω ∈ S.Ret N j → ∀ a' : ℕ × 𝒜, C.lcode a' = C.lcode (ι j ω).1 →
      trM (Fr (ι j ω).1) (Fr a') (Nr (ι j ω).1) (Zr (ι j ω).1) := by
    intro N j ω hω a' ha'
    exact trM_of_lcode hcz hct hZt hZb hq hdim (hsf N j ω hω) hCs (hspl N j ω hω) ha'
  -- the same facts with another frame of the plane of the source
  have hF₁ : ∀ N j ω, ω ∈ S.Ret N j → ∀ (F₁ F' : Matrix (Fin K.d) (Fin k) ℝ),
      IsUnit (F₁.transpose * F₁).det → colS F₁ = colS (Fr (ι j ω).1) →
      trM (Fr (ι j ω).1) F' (Nr (ι j ω).1) (Zr (ι j ω).1) →
      SplitBd F₁ (Nr (ι j ω).1) (Zr (ι j ω).1) Cs ∧ trM F₁ F' (Nr (ι j ω).1) (Zr (ι j ω).1) ∧
        (∀ v : En K.d, |dotCLM ((projM F₁).transpose *ᵥ (J *ᵥ C.yv (ι j ω).1)) v| ≤
          matN J * Nm.Cy * ‖v‖) ∧
        colS (Matrix.fromCols F₁ (Zr (ι j ω).1)) =
          colS (Matrix.fromCols (Fr (ι j ω).1) (Zr (ι j ω).1)) := by
    intro N j ω hω F₁ F' h1 h2 h3
    refine ⟨fun x hx => (hspl N j ω hω).spl x (h2 ▸ hx), ⟨h3.1, h3.2.1, h2 ▸ h3.2.2.1, h3.2.2.2⟩,
      fun v => phi_le h1 (Nm.hCy.2 N j ω hω) v, ?_⟩
    rw [colS_fromCols, colS_fromCols, h2]
  have hform : ∀ (v y : Fin K.d → ℝ), v ⬝ᵥ J *ᵥ y =
      omCLM J (WithLp.toLp 2 v) (WithLp.toLp 2 y) := fun v y => (omCLM_apply J _ _).symm
  have hr0 : ∀ j ω, 0 ≤ T.c * dj j * |C.al (ι j ω).1| := fun j ω =>
    mul_nonneg (mul_nonneg Nm.hc.1 (dj_pos j).le) (abs_nonneg _)
  -- the plane `Q'` of the sources of a message
  let Qm : ℕ → S.Ξ → ℕ → S.Msg → Submodule ℝ (En K.d) := fun N ζ j msg =>
    if hh : ∃ ω, ω ∈ S.Lab ζ ∩ S.Ret N j ∧ S.msg N j ω = msg then colS (Zr (ι j hh.choose).1) else ⊥
  have hQm : ∀ N ζ j msg ω, ω ∈ S.Lab ζ ∩ S.Ret N j → S.msg N j ω = msg →
      Qm N ζ j msg = colS (Zr (ι j ω).1) := by
    intro N ζ j msg ω hω hm
    have hh : ∃ ω, ω ∈ S.Lab ζ ∩ S.Ret N j ∧ S.msg N j ω = msg := ⟨ω, hω, hm⟩
    show (if hh : _ then _ else _) = _
    rw [dite_eq_left hh]
    exact hZl N j ζ _ _ hh.choose_spec.1 hω
  exact
  { Db' := fun N ζ j msg a => unE (colS (Fr (pt a)) ⊔ Qm N ζ j msg)
    Dt' := fun _ _ _ _ a => unE (colS (Fr (pt a)))
    Cy := Nm.Cy
    hCy := fun N j ω hω => by rw [← H.row N j ω hω]; exact Nm.hCy.2 N j ω hω
    Cp := Cp
    hCp := hp
    cr := Cs * T.c
    hcr := mul_nonneg hCs0 Nm.hc.1
    ct := T.cr
    hct := Nm.hc.2.1
    Cu := T.Cu
    hCu := Nm.hc.2.2.1
    Cw := T.Cw
    hCw := Nm.hc.2.2.2
    Cr := hSize Cs (matN J * Nm.Cy) T.Cu Cp 1
    hCr := hS1
    hq0 := fun hf N j ω hω => by
      have F := hsf N j ω hω
      have h0 := hq (hGq ▸ hf)
      subst h0
      have e1 : colS (Zr (ι j ω).1) = ⊥ := by
        refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
        obtain ⟨c, rfl⟩ := mem_colS.1 hv
        have : Zr (ι j ω).1 *ᵥ c = 0 := by funext r; simp [Matrix.mulVec, dotProduct]
        rw [this]; rfl
      have e2 := F.hDb
      rw [colS_fromCols, e1, sup_bot_eq, ← F.hDt] at e2
      exact Submodule.map_injective_of_injective (toE K.d).injective e2
    near₁ := by
      intro N ζ j msg
      filter_upwards [hker N ζ j msg] with a ha ω hω has
      have hR : ω ∈ S.Ret N j := hω.1.1.2
      have F := hsf N j ω hR
      have hcell := ha ω hω has
      obtain ⟨F₁, x₁, hg₁, hc₁, ⟨u, hu1, hu2⟩, -, -⟩ := hsuc N j ω hR a has
      obtain ⟨g1, g2, g3, g4⟩ := hF₁ N j ω hR F₁ _ hg₁ hc₁ (htr N j ω hR _ hcell)
      have hDb := F.hDb.trans g4.symm
      have hp' : ‖(WithLp.toLp 2 (ph (ι j ω).1) : En K.d)‖ ≤ Cp := by
        rw [← eucl_eq_norm]; exact hp N j ω hR
      obtain ⟨L, h1, h2, h3, h4⟩ := graph_bar hg₁ g1 (gram_unit (inj_fromCols
          (inj_of_gram_unit hg₁) (inj_right g2.1) (g2.2.2.1.disjoint.mono_right (by
            rw [colS_fromCols]; exact le_sup_right)))) g2
        hCs0 hCφ Nm.hc.2.2.1 (hr0 j ω) (dj_pos j) F.hα hτ0 hCp g3
        (fun v hv => phi_eq hg₁ hv) F.hQ hp' hu1 hu2
      obtain ⟨M, hM⟩ := exists_mat L
      have hy : S.y N j ω = C.yv (ι j ω).1 := (H.row N j ω hR).symm
      have hrj : rj (H.objs hG hρ h) (Cs * T.c) j ω =
          Cs * (T.c * dj j * |C.al (ι j ω).1|) := by
        unfold rj dj
        show _ * _ * |C.al (ι j ω).1| = _
        ring
      refine ⟨M, u, ?_, fun v hv => ?_, fun v hv => ?_, fun x hx => ?_, ?_⟩
      · rw [hrj]
        exact hu1.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hr0 j ω) hCs)
          Nm.hc.2.2.1)
      · have h5 := h1 _ ((mem_toLp hDb).1 hv)
        rw [eucl_eq_norm, eucl_eq_norm, hM]
        refine h5.trans ?_
        have h6 := Nm.hsm N j ω hR
        have h7 : 0 ≤ (matN J * Nm.Cy * T.Cw + 1) * (T.cr * Real.exp (-(j : ℝ))) :=
          mul_nonneg (add_nonneg (mul_nonneg hCφ Nm.hc.2.2.2) zero_le_one)
            (mul_nonneg Nm.hc.2.1 (Real.exp_pos _).le)
        have h8 : hSize Cs (matN J * Nm.Cy) T.Cu Cp T.τ * (T.c * dj j * |C.al (ι j ω).1|) * Cs
            ≤ smallC K h := by
          refine le_trans ?_ h6
          refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhS (hr0 j ω))
            hCs0) ?_
          exact le_add_of_nonneg_right h7
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right h8 (norm_nonneg _)
      · obtain ⟨e, he, h5⟩ := h2 _ ((mem_toLp hDb).1 hv)
        refine (distTo_le_of hDb he).trans ?_
        have e1 : (WithLp.toLp 2 (M *ᵥ v - (v ⬝ᵥ J *ᵥ S.y N j ω) • (u • ph (ι j ω).1)) : En K.d) =
            L (WithLp.toLp 2 v) - omCLM J (WithLp.toLp 2 v) (WithLp.toLp 2 (C.yv (ι j ω).1)) •
              (u • WithLp.toLp 2 (ph (ι j ω).1)) := by
          rw [← hM, hform, hy]; rfl
        rw [e1, hrj, eucl_eq_norm, ← hτ]
        refine h5.trans (le_of_eq ?_)
        ring
      · rw [mem_unE, hQm N ζ j msg ω hω.1.1 hω.2] at hx
        obtain ⟨v, hv, hxv⟩ := h3 _ hx
        refine ⟨WithLp.ofLp v, (mem_toLp hDb).2 hv, ?_⟩
        have h5 := hM (WithLp.ofLp v)
        rw [WithLp.toLp_ofLp] at h5
        rw [← h5] at hxv
        exact congrArg WithLp.ofLp hxv
      · rw [finrank_unE, hQm N ζ j msg ω hω.1.1 hω.2, h4, finrank_of_map hDb]
    near₂ := by
      intro hq1 N ζ j msg
      filter_upwards [hker N ζ j msg] with a ha ω hω has
      have hR : ω ∈ S.Ret N j := hω.1.1.2
      have F := hsf N j ω hR
      have hcell := ha ω hω has
      obtain ⟨F₁, x₁, hg₁, hc₁, ⟨u, hu1, hu2⟩, hw1, hw2⟩ := hsuc N j ω hR a has
      obtain ⟨g1, g2, g3, g4⟩ := hF₁ N j ω hR F₁ _ hg₁ hc₁ (htr N j ω hR _ hcell)
      have hDt := F.hDt.trans hc₁.symm
      have hp' : ‖(WithLp.toLp 2 (ph (ι j ω).1) : En K.d)‖ ≤ Cp := by
        rw [← eucl_eq_norm]; exact hp N j ω hR
      obtain ⟨L, w, hw, hwt, h1, h2, h3, h4⟩ := graph_full hg₁ g1 (gram_unit (inj_fromCols
          (inj_of_gram_unit hg₁) (inj_right g2.1) (g2.2.2.1.disjoint.mono_right (by
            rw [colS_fromCols]; exact le_sup_right)))) g2
        hCs0 hCφ Nm.hc.2.2.1 (hr0 j ω) (dj_pos j) F.hα g3
        (fun v hv => phi_eq hg₁ hv) hp' hu1 hu2 hw1 hw2
      obtain ⟨M, hM⟩ := exists_mat L
      have hy : S.y N j ω = C.yv (ι j ω).1 := (H.row N j ω hR).symm
      have hrj : rj (H.objs hG hρ h) (Cs * T.c) j ω =
          Cs * (T.c * dj j * |C.al (ι j ω).1|) := by
        unfold rj dj
        show _ * _ * |C.al (ι j ω).1| = _
        ring
      refine ⟨M, WithLp.ofLp w, F.hK _ hw, ?_, fun v hv => ?_, fun v hv => ?_, fun x hx => ?_, ?_⟩
      · rw [eucl_eq_norm]; exact hwt
      · have h5 := h1 _ ((mem_toLp hDt).1 hv)
        rw [eucl_eq_norm, eucl_eq_norm, hM]
        refine h5.trans (mul_le_mul_of_nonneg_right (le_trans ?_ (Nm.hsm N j ω hR))
          (norm_nonneg _))
        refine add_le_add ?_ (mul_le_mul_of_nonneg_right (add_le_add le_rfl hτ1)
          (mul_nonneg Nm.hc.2.1 (dj_pos j).le))
        refine (mul_le_mul_of_nonneg_right hhS (hr0 j ω)).trans ?_
        exact le_mul_of_one_le_right (mul_nonneg hS1 (hr0 j ω)) hCs
      · have h5 := h2 _ ((mem_toLp hDt).1 hv)
        have h0 : (0 : En K.d) ∈ colS F₁ := Submodule.zero_mem _
        refine (distTo_le_of hDt h0).trans ?_
        have e1 : (WithLp.toLp 2 (M *ᵥ v - (v ⬝ᵥ J *ᵥ S.y N j ω) • WithLp.ofLp w) : En K.d) =
            L (WithLp.toLp 2 v) - omCLM J (WithLp.toLp 2 v) (WithLp.toLp 2 (C.yv (ι j ω).1)) •
              w := by
          rw [← hM, hform, hy]; rfl
        rw [sub_zero, e1, hrj, eucl_eq_norm, ← hτ]
        refine h5.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl ?_) (norm_nonneg _))
        exact mul_le_mul hhS (le_mul_of_one_le_left (hr0 j ω) hCs) (hr0 j ω) hS1
      · rw [mem_unE] at hx
        obtain ⟨v, hv, hxv⟩ := h3 _ hx
        refine ⟨WithLp.ofLp v, (mem_toLp hDt).2 hv, ?_⟩
        have h5 := hM (WithLp.ofLp v)
        rw [WithLp.toLp_ofLp] at h5
        rw [← h5] at hxv
        exact congrArg WithLp.ofLp hxv
      · rw [finrank_unE, h4, finrank_of_map hDt]
    hrt := fun hq1 N j ω hω => by
      have h1 := mul_le_mul_of_nonneg_left (Nm.hrt (hGq ▸ hq1) N j ω hω)
        (Real.exp_pos (-(j : ℝ))).le
      unfold rj
      show _ * _ * |C.al (ι j ω).1| ≤ _
      calc _ = Real.exp (-(j : ℝ)) * (Cs * T.c * |C.al (ι j ω).1|) := by ring
        _ ≤ _ := h1
        _ = _ := by ring
    hR₁ := by rw [hGcz]; exact Nm.hR₁
    hR₂ := fun hq1 => by rw [hGct]; exact Nm.hR₂ (hGq ▸ hq1) }

end Main

end Sat15Mix
end RationalBilliards
