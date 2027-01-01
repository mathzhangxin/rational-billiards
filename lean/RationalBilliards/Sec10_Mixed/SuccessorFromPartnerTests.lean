/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.PairSetting

/-!
# The two successor estimates from the tests of the partners

"`A p̂ ≡ (α₁/α) p̂₁` modulo" the next plane (tex 4452–4454; `ph_transport`), so the tests (10.4) at
a successful partner give the hypotheses of Lemma 9.6 in both spaces of Section 10.5
(`NearTests.toNear`, tex 4450–4476).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat14Mix

open ExperimentCore DiscreteAssembly DiscreteLoss MixedAssembly MixedRelCounts StratumMixed Sat11Com
  Sat12Mix MixedCase StageIncV3 Sat13Mix

variable {K : MixedConstants} {p₀ : ℝ} {S : Skeleton K.dc p₀} {h : ℕ}

/-- **the transport of `p̂`** (tex 4452–4454: "`A p̂ ≡ (α₁/α) p̂₁` modulo `Ê_{ℓ,1}`"), with the sign
of the mixed vector, modulo the next plane -/
def PhTr (Mo : MixedObjects S h) (Db : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ))
    (ph : ℕ → S.X → Fin K.d → ℝ) : Prop :=
  ∀ N j l, ∀ ω ∈ S.Ret N j ∩ S.Ret N (j + l), ∃ κ : ℝ,
    |κ| * |Mo.alpha j ω| = |Mo.alpha (j + l) ω| ∧
    S.A (S.out N j (j + l) ω) *ᵥ ph j ω - κ • ph (j + l) ω ∈ Db (j + l) ω

/-- the norm of a matrix -/
noncomputable def matN {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) J‖

lemma matN_nonneg {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ matN J := norm_nonneg _

lemma eucl_mulVec_le {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    eucl (J *ᵥ v) ≤ matN J * eucl v := by
  have h1 := (Matrix.toEuclideanCLM (𝕜 := ℝ) J).le_opNorm (WithLp.toLp 2 v)
  rwa [Matrix.toEuclideanCLM_toLp, ← eucl_eq_norm, ← eucl_eq_norm] at h1

/-- the scale `r_j = c e^{-j} |α_j|` of the planes (tex 4171–4173, 4459) -/
noncomputable def rj (Mo : MixedObjects S h) (c : ℝ) (j : ℕ) (ω : S.X) : ℝ :=
  c * Real.exp (-(j : ℝ)) * |Mo.alpha j ω|

/-- the smallness of a graph that keeps the transported vectors comparable at gap `h` -/
noncomputable def smallC (K : MixedConstants) (h : ℕ) : ℝ :=
  (2 * (K.C * Real.exp h) * (K.C * Real.exp h) + 1)⁻¹

/-- **Data for Lemma 9.6 at the successors** (tex 4460–4482).  `J` the symplectic form, `Kf` the
relative directions, `ph` the vectors `p̂` of the sources:
* `Db', Dt'` (D): the planes of the partner label;
* `Cy, hCy` (C): bounded second rows; `Cp, hCp` (C): bounded `p̂`;
* `cr, ct, hcr, hct` (D): the scales `r_j = c_r e^{-j}|α_j|`, `t_j = c_t e^{-j}`;
* `Cu, Cw, Cr, hCu, hCw, hCr` (C): the constants of the tests;
* `near₁`: for almost every partner that succeeds, the plane `D̃ + Q'` of the partner is the graph
  of `H` over that of the source ("Two labels in the same cells give a graph", tex 4181), small on
  late visits, and the first test of Lemma 10.2, `H v = Ω(v, y) u p̂ + O(e^{-12h} r_j |v|)` modulo
  the plane, `|u| ≪ r_j` (tex 4333–4343, 4460–4462);
* `near₂`: if `Q' ≠ 0`, the same for `D̃` with main vector `w` in the relative directions,
  `|w| ≪ t_j` and error `e^{-12h} t_j + O(r_j)` (tex 4463–4465);
* `hrt` (D): "require `r_j/t_j ≤ e^{-10h}` on late visits" (tex 4460–4461);
* `hR₁, hR₂` (C): the number of meshes. -/
structure NearTests (Mo : MixedObjects S h) (Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ))
    (G : MixedGridL Mo Db Dt) (J : Matrix (Fin K.d) (Fin K.d) ℝ) (Kf : Submodule ℝ (Fin K.d → ℝ))
    (ph : ℕ → S.X → Fin K.d → ℝ) (R : ℝ) where
  Db' : ℕ → S.Ξ → ℕ → S.Msg → S.Pt → Submodule ℝ (Fin K.d → ℝ)
  Dt' : ℕ → S.Ξ → ℕ → S.Msg → S.Pt → Submodule ℝ (Fin K.d → ℝ)
  Cy : ℝ
  hCy : ∀ N j, ∀ ω ∈ S.Ret N j, eucl (S.y N j ω) ≤ Cy
  Cp : ℝ
  hCp : ∀ N j, ∀ ω ∈ S.Ret N j, eucl (ph j ω) ≤ Cp
  cr : ℝ
  hcr : 0 ≤ cr
  ct : ℝ
  hct : 0 ≤ ct
  Cu : ℝ
  hCu : 0 ≤ Cu
  Cw : ℝ
  hCw : 0 ≤ Cw
  Cr : ℝ
  hCr : 0 ≤ Cr
  hq0 : G.q = false → ∀ N j, ∀ ω ∈ S.Ret N j, Db j ω = Dt j ω
  near₁ : ∀ N ζ j msg, ∀ᵐ a ∂(S.κ N ζ j msg), ∀ ω,
    (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = msg) → a ∈ S.Suc N j ω →
    ∃ (Hm : Matrix (Fin K.d) (Fin K.d) ℝ) (u : ℝ), |u| ≤ Cu * rj Mo cr j ω ∧
      (∀ v ∈ Db j ω, eucl (Hm *ᵥ v) ≤ smallC K h * eucl v) ∧
      (∀ v ∈ Db j ω, distTo (Db j ω) (Hm *ᵥ v - (v ⬝ᵥ J *ᵥ S.y N j ω) • (u • ph j ω)) ≤
        (Real.exp (-(12 * (h : ℝ))) * rj Mo cr j ω) * eucl v) ∧
      (∀ x ∈ Db' N ζ j msg a, ∃ v ∈ Db j ω, x = v + Hm *ᵥ v) ∧
      Module.finrank ℝ (Db' N ζ j msg a) = Module.finrank ℝ (Db j ω)
  near₂ : G.q = true → ∀ N ζ j msg, ∀ᵐ a ∂(S.κ N ζ j msg), ∀ ω,
    (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = msg) → a ∈ S.Suc N j ω →
    ∃ (Hm : Matrix (Fin K.d) (Fin K.d) ℝ) (w : Fin K.d → ℝ), w ∈ Kf ∧
      eucl w ≤ Cw * (ct * Real.exp (-(j : ℝ))) ∧
      (∀ v ∈ Dt j ω, eucl (Hm *ᵥ v) ≤ smallC K h * eucl v) ∧
      (∀ v ∈ Dt j ω, distTo (Dt j ω) (Hm *ᵥ v - (v ⬝ᵥ J *ᵥ S.y N j ω) • w) ≤
        (Real.exp (-(12 * (h : ℝ))) * (ct * Real.exp (-(j : ℝ))) + Cr * rj Mo cr j ω) * eucl v) ∧
      (∀ x ∈ Dt' N ζ j msg a, ∃ v ∈ Dt j ω, x = v + Hm *ᵥ v) ∧
      Module.finrank ℝ (Dt' N ζ j msg a) = Module.finrank ℝ (Dt j ω)
  hrt : G.q = true → ∀ N j, ∀ ω ∈ S.Ret N j,
    rj Mo cr j ω ≤ Real.exp (-(10 * (h : ℝ))) * (ct * Real.exp (-(j : ℝ)))
  hR₁ : 4 * (2 * (matN J * Cy * Cu * Cp + K.C * K.C * K.Cα)) * cr * Real.exp 1 ≤ R * G.cz
  hR₂ : G.q = true → 4 * (2 * (matN J * Cy * Cw + K.C * K.C * (1 + Cr))) * ct ≤ R * G.ct

/-- the graph is small after the transport (tex 4466: "the transported graphs stay small") -/
lemma small_after {n : ℕ} {A Hm : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ v, eucl (A *ᵥ v) ≤ c * eucl v) (h2 : ∀ v, eucl v ≤ c * eucl (A *ᵥ v)) {v : Fin n → ℝ}
    (hv : eucl (Hm *ᵥ v) ≤ (2 * c * c + 1)⁻¹ * eucl v) :
    eucl (A *ᵥ (Hm *ᵥ v)) ≤ eucl (A *ᵥ v) / 2 := by
  have hp : (0 : ℝ) < 2 * c * c + 1 := by positivity
  have h3 : (2 * c * c + 1)⁻¹ * (2 * c * c) ≤ 1 := by
    rw [inv_mul_le_iff₀ hp]; linarith
  have h4 := eucl_nonneg (A *ᵥ v)
  calc eucl (A *ᵥ (Hm *ᵥ v)) ≤ c * ((2 * c * c + 1)⁻¹ * (c * eucl (A *ᵥ v))) :=
        (h1 _).trans (mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left (h2 v)
          (inv_nonneg.2 hp.le))) hc)
    _ = ((2 * c * c + 1)⁻¹ * (2 * c * c)) * eucl (A *ᵥ v) / 2 := by ring
    _ ≤ 1 * eucl (A *ᵥ v) / 2 := by gcongr
    _ = _ := by rw [one_mul]

/-- the coordinates of two transported planes with equal dimensions differ by the gap -/
lemma lip_map {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : Function.Injective A.mulVecLin)
    {E F : Submodule ℝ (Fin n → ℝ)} (hd : Module.finrank ℝ F = Module.finrank ℝ E)
    (h0 : 0 < Module.finrank ℝ E) {δ : ℝ}
    (h : ∀ x ∈ F.map A.mulVecLin, distTo (E.map A.mulVecLin) x ≤ δ * eucl x) (i : Fin (n * n)) :
    |projCoord rfl (E.map A.mulVecLin) i - projCoord rfl (F.map A.mulVecLin) i| ≤ 4 * δ := by
  have e : ∀ U : Submodule ℝ (Fin n → ℝ), Module.finrank ℝ (U.map A.mulVecLin) =
      Module.finrank ℝ U := fun U =>
    (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hA U)).symm
  exact Sat7Rel.projCoord_lip rfl (by rw [e, e, hd]) (by rw [e, hd]; exact h0) h i

set_option maxHeartbeats 1000000 in
/-- **The data of the two successor estimates from the tests** (tex 4448–4476): the chart norms
(`H`),
the ratio of `α` (`hr`), the transport of the planes (`hTb, hTt`), of `p̂` (`hph`) and of the
symplectic form (`hJ`), and `A w = w` on the relative directions (`hKf`) are proved for the stage.
-/
noncomputable def NearTests.toNear {Mo : MixedObjects S h}
    {Db Dt : ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {G : MixedGridL Mo Db Dt}
    {J : Matrix (Fin K.d) (Fin K.d) ℝ} {Kf : Submodule ℝ (Fin K.d → ℝ)}
    {ph : ℕ → S.X → Fin K.d → ℝ} {R : ℝ} (D : NearTests Mo Db Dt G J Kf ph R)
    (H : Sat12Mix.GridGiven S) (hr : RatioAll Mo) (hTb : PlaneTr S Db)
    (hph : PhTr Mo Db ph)
    (hJ : ∀ N j l ω, (S.A (S.out N j (j + l) ω)).transpose * J * S.A (S.out N j (j + l) ω) = J)
    (hKf : ∀ N j l ω, ∀ w ∈ Kf, S.A (S.out N j (j + l) ω) *ᵥ w = w)
    {kb kt : ℕ} (hkb : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (Db j ω) = kb) (hb0 : 0 < kb)
    (hkt : ∀ N j, ∀ ω ∈ S.Ret N j, Module.finrank ℝ (Dt j ω) = kt) (ht0 : 0 < kt) :
    MixedNearL G R where
  Db' := D.Db'
  Dt' := D.Dt'
  Lz := 4
  hnearAt := by
    intro N ζ j msg
    have h2 := ae_all_iff.2 fun hq : G.q = true => D.near₂ hq N ζ j msg
    filter_upwards [D.near₁ N ζ j msg, h2] with a h1 h2 ω hω ha
    have hR0 : ω ∈ S.Ret N j := hω.1.1.2
    have hR1 : ω ∈ S.Ret N (j + h) := hω.1.2
    have hCe : 0 ≤ K.C * Real.exp h := mul_nonneg K.hC (Real.exp_pos _).le
    set A := S.A (S.out N j (j + h) ω) with hA
    have hn1 : ∀ v, eucl (A *ᵥ v) ≤ K.C * Real.exp h * eucl v := fun v =>
      (norm_pair K.hC (H.norm N j h ω hR0 hR1 v)).1
    have hn2 : ∀ v, eucl v ≤ K.C * Real.exp h * eucl (A *ᵥ v) := fun v =>
      (norm_pair K.hC (H.norm N j h ω hR0 hR1 v)).2
    have hinj : Function.Injective A.mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h3 := hn2 v
      rw [show A *ᵥ v = 0 from hv] at h3
      have h4 : eucl (0 : Fin K.d → ℝ) = 0 := by rw [eucl_eq_norm]; simp
      rw [h4, mul_zero] at h3
      have h5 := le_antisymm h3 (eucl_nonneg _)
      rw [eucl_eq_norm, norm_eq_zero] at h5
      simpa using congrArg WithLp.ofLp h5
    have hCy : 0 ≤ D.Cy := (eucl_nonneg _).trans (D.hCy N j ω hR0)
    have hCp : 0 ≤ D.Cp := (eucl_nonneg _).trans (D.hCp N j ω hR0)
    have hc₁ : 0 ≤ matN J * D.Cy := mul_nonneg (matN_nonneg _) hCy
    -- the next second row
    have hrow : ∀ v₁ : Fin K.d → ℝ, |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (A *ᵥ S.y N j ω))| ≤
        matN J * D.Cy * eucl v₁ := fun v₁ => by
      have h3 : Real.exp h • (A *ᵥ S.y N j ω) = S.y N (j + h) ω := by
        rw [H.row N j h ω ⟨hR0, hR1⟩, Matrix.smul_mulVec]
      rw [h3]
      calc _ ≤ eucl v₁ * eucl (J *ᵥ S.y N (j + h) ω) := Sat7Rel.abs_dot_le_eucl _ _
        _ ≤ eucl v₁ * (matN J * D.Cy) := mul_le_mul_of_nonneg_left ((eucl_mulVec_le J _).trans
            (mul_le_mul_of_nonneg_left (D.hCy _ _ ω hR1) (matN_nonneg _))) (eucl_nonneg _)
        _ = _ := mul_comm _ _
    -- the next key
    have hmsg : S.msgOf (S.out N j (j + h) ω) = S.msg N (j + h) ω :=
      (S.hmsg_out N j (j + h) ω ⟨hR0, hR1⟩).symm
    have hkj : ((G.key (S.msgOf (S.out N j (j + h) ω))).2.1 : ℝ) = (j : ℝ) + h := by
      rw [hmsg]
      show ((G.jv (S.msg N (j + h) ω) : ℕ) : ℝ) = _
      rw [G.hjv N (j + h) ω hR1]; push_cast; ring
    obtain ⟨hα0, hr1, hr2⟩ := hr N j h ω ⟨hR0, hR1⟩
    have hαp := abs_pos.2 hα0
    obtain ⟨κ, hκ, hAp⟩ := hph N j h ω ⟨hR0, hR1⟩
    have hrj0 : 0 ≤ rj Mo D.cr j ω :=
      mul_nonneg (mul_nonneg D.hcr (Real.exp_pos _).le) (abs_nonneg _)
    have hrj1 : Real.exp (-(h : ℝ)) * |κ| * rj Mo D.cr j ω = rj Mo D.cr (j + h) ω := by
      unfold rj
      rw [← hκ]
      push_cast
      rw [neg_add, Real.exp_add]; ring
    have he8 : Real.exp (-(8 * (h : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
    constructor
    · obtain ⟨Hm, u, hu, hsm, hH, hgr, hdim⟩ := h1 ω hω ha
      refine ⟨Hm, J, S.y N j ω, ph j ω, ph (j + h) ω, K.C * Real.exp h, K.C * Real.exp h,
        matN J * D.Cy, u, κ, rj Mo D.cr j ω, rj Mo D.cr (j + h) ω, D.Cu, D.Cp, K.C, K.C, K.Cα, hc₁,
        hrj0, K.hC, K.hC, hCe, hCe, le_rfl, le_rfl, hn1, hn2, hJ N j h ω, hrow, hH, fun v hv =>
          small_after hCe hn1 hn2 (hsm v hv), ?_, D.hCp _ _ ω hR1, hu, ?_, hrj1.symm, hgr,
        fun δ' hδ i => lip_map hinj hdim (by rw [hkb N j ω hR0]; exact hb0) hδ i, ?_⟩
      · rw [← hTb N j h ω ⟨hR0, hR1⟩]; exact hAp
      · rw [← hκ] at hr2
        have h3 : 1 ≤ K.Cα * Real.exp h * |κ| := by
          have h4 : 1 * |Mo.alpha j ω| ≤ K.Cα * Real.exp h * |κ| * |Mo.alpha j ω| := by
            rw [one_mul]; exact hr2.trans (le_of_eq (by ring))
          exact le_of_mul_le_mul_right h4 hαp
        calc Real.exp (-(h : ℝ)) ≤ Real.exp (-(h : ℝ)) * (K.Cα * Real.exp h * |κ|) :=
              le_mul_of_one_le_right (Real.exp_pos _).le h3
          _ = Real.exp (-(h : ℝ)) * Real.exp h * (K.Cα * |κ|) := by ring
          _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      · have hα1 : Mo.alpha (j + h) ω ≠ 0 := (hr N (j + h) 0 ω ⟨hR1, hR1⟩).1
        have hbin : ((G.key (S.msgOf (S.out N j (j + h) ω))).2.2.1.1 : ℝ) =
            (⌊Real.log |Mo.alpha (j + h) ω|⌋ : ℝ) := by
          rw [hmsg]
          show (((Mo.msgBin (S.msg N (j + h) ω)).1 : ℤ) : ℝ) = _
          rw [Mo.hmsgBin N (j + h) ω hR1]; rfl
        have hαe : |Mo.alpha (j + h) ω| ≤ Real.exp 1 *
            Real.exp (⌊Real.log |Mo.alpha (j + h) ω|⌋ : ℝ) := by
          rw [← Real.exp_add, ← Real.log_le_iff_le_exp (abs_pos.2 hα1)]
          have h9 := (Int.lt_floor_add_one (Real.log |Mo.alpha (j + h) ω|)).le
          linarith
        unfold meshR
        rw [hkj, hbin]
        set E := Real.exp (⌊Real.log |Mo.alpha (j + h) ω|⌋ : ℝ) with hE
        set F := Real.exp (-((j : ℝ) + h)) with hF
        have hF0 : 0 < F := Real.exp_pos _
        have hE0 : 0 < E := Real.exp_pos _
        have hX : 0 ≤ matN J * D.Cy * D.Cu * D.Cp := mul_nonneg (mul_nonneg hc₁ D.hCu) hCp
        have hY : 0 ≤ K.C * K.C * K.Cα := mul_nonneg (mul_nonneg K.hC K.hC)
          (zero_le_one.trans K.hCα)
        have hrE : rj Mo D.cr (j + h) ω ≤ D.cr * F * (Real.exp 1 * E) := by
          unfold rj
          rw [show (((j + h : ℕ) : ℝ)) = (j : ℝ) + h by push_cast; ring]
          exact mul_le_mul_of_nonneg_left hαe (mul_nonneg D.hcr hF0.le)
        have hrj2 : 0 ≤ rj Mo D.cr (j + h) ω :=
          mul_nonneg (mul_nonneg D.hcr (Real.exp_pos _).le) (abs_nonneg _)
        calc _ ≤ 4 * (2 * (matN J * D.Cy * D.Cu * D.Cp + K.C * K.C * K.Cα) *
              (D.cr * F * (Real.exp 1 * E))) := by
              refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left
                (add_le_add le_rfl (mul_le_of_le_one_right hY he8)) (by norm_num)) hrE hrj2
                (by positivity)) (by norm_num)
          _ = (4 * (2 * (matN J * D.Cy * D.Cu * D.Cp + K.C * K.C * K.Cα)) * D.cr * Real.exp 1) *
              (F * E) := by ring
          _ ≤ (R * G.cz) * (F * E) := mul_le_mul_of_nonneg_right D.hR₁ (by positivity)
          _ = _ := by ring
    · by_cases hq : G.q = true
      swap
      · left; simp [dimT, hq]
      right
      obtain ⟨Hm, w, hw, hwt, hsm, hH, hgr, hdim⟩ := h2 hq ω hω ha
      have ht : 0 ≤ D.ct * Real.exp (-(j : ℝ)) := mul_nonneg D.hct (Real.exp_pos _).le
      refine ⟨Hm, J, S.y N j ω, w, K.C * Real.exp h, K.C * Real.exp h, matN J * D.Cy,
        rj Mo D.cr j ω, D.ct * Real.exp (-(j : ℝ)), D.ct * Real.exp (-((j : ℝ) + h)), D.Cw, D.Cr,
        K.C, K.C, hc₁, hrj0, ht, K.hC, K.hC, D.hCr, hCe, hCe, le_rfl, le_rfl, hn1, hn2, hJ N j h ω,
        hrow, hH, fun v hv => small_after hCe hn1 hn2 (hsm v hv), hKf N j h ω w hw, hwt,
        D.hrt hq N j ω hR0, ?_, hgr, fun δ' hδ i =>
          lip_map hinj hdim (by rw [hkt N j ω hR0]; exact ht0) hδ _, ?_⟩
      · rw [neg_add, Real.exp_add]; ring
      · unfold meshT
        rw [hkj]
        set F := Real.exp (-((j : ℝ) + h)) with hF
        have hF0 : 0 < F := Real.exp_pos _
        have hCC : 0 ≤ K.C * K.C := mul_nonneg K.hC K.hC
        have he9 : Real.exp (-(9 * (h : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
        have he7 : Real.exp (-(7 * (h : ℝ))) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
        have h3 : K.C * K.C * (Real.exp (-(9 * (h : ℝ))) + D.Cr * Real.exp (-(7 * (h : ℝ)))) ≤
            K.C * K.C * (1 + D.Cr) := mul_le_mul_of_nonneg_left
          (add_le_add he9 (mul_le_of_le_one_right D.hCr he7)) hCC
        calc _ ≤ 4 * (2 * (matN J * D.Cy * D.Cw + K.C * K.C * (1 + D.Cr)) * (D.ct * F)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (add_le_add le_rfl h3) (by norm_num)) (mul_nonneg D.hct hF0.le)) (by norm_num)
          _ = (4 * (2 * (matN J * D.Cy * D.Cw + K.C * K.C * (1 + D.Cr))) * D.ct) * F := by ring
          _ ≤ (R * G.ct) * F := mul_le_mul_of_nonneg_right (D.hR₂ hq) hF0.le
          _ = _ := by ring

/-! ## 2. The transport of `p̂` at the good sources -/

section Ph

open Dynamics Moduli Thm18 Thm18.StratumInputs LabelMeas Sat10Mix GeomCoords StageCodingV3
  Sat10Inc StratumCharts CaseQFree CoordData Sat11Mix GeomAtlas Sat8Rel Centered MixedCoset
  StageTestsV4 StageGoodBlocks StageDiscV7 StageGraphObjs Sat9Mix StageMixedV6 StageMixRelV9
  MixedForecast StageMixedV7 StageMixedV8

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ} [hS : IsAbelianStratum g κ A]
  {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)} {I : StratumInputs 𝔐 μ}
  {lab : unitAreaLocus A → Measure (unitAreaLocus A)}
  {Wst : Measure (unitAreaLocus A) → I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {p dw dq : ℕ}
  {D : AtlasData I.G lab Wst p} {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)}
  {Dl : Lbl I → I.CoordData dw dq} {dq' : ℕ} {Dq : ∀ η, CDQ.CoordDataQ (Dl η) dq'} {top : Prop}
  {Kd : DiscreteConstants} (hd : Kd.d = I.G.V.dV)

/-- **The definition of `α p̂` at a good source, with its vector `z₀`** (tex 4137–4140): `α p̂ + z₀
=
v̂ + z₀` modulo `W` -/
theorem pin_src {j : ℕ} {ω : unitAreaLocus A} (h : ω ∈ SrcGood Dl Dq top Wst lab j)
    (hp : p = dw + 1) {pv : Fin Kd.d → ℝ} {α : ℝ}
    (hP : LabGeo D Wf Dl Dq top (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 →
      D.cmpOf (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1.2 ∈ I.G.completeC →
      PinL D Wf Dl Dq hd (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 pv α) :
    α ≠ 0 ∧ ∃ u, α • (rowCastL I.G hd).symm pv + zAt lab Dl Dq (secAtJ I.G j ω) =
      mixAt lab Dl Dq (secAtJ I.G j ω) + planeAt lab Dl (secAtJ I.G j ω) *ᵥ u := by
  obtain ⟨h1, h2⟩ := labGeo_early (D := D) (Wf := Wf) h hp
  have h3 := hP h1 h2
  have h0 := h3.ne_zero hd h1
  obtain ⟨⟨u, hu⟩, -⟩ := h3
  set a := (StageChartsV2.PlaqueAtlasT.earlyPt (atl D Wf) j ω).1 with ha
  have e : a = (j, D.codeOf (secAtJ I.G j ω)) := early_eq (D := D) (Wf := Wf) h.1
  have hl : D.lbl a.2 = lab (I.G.pr (secAtJ I.G j ω)) := by rw [e]; exact D.lbl_codeOf h.1.2
  have hq : (Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (lbase D Wf a) =
      (Dl (lab (I.G.pr (secAtJ I.G j ω)))).qc (secAtJ I.G j ω) := by
    rw [e]; exact qc_codeOf h.2.2.2.1 hp j
  have hz : zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2 = zAt lab Dl Dq (secAtJ I.G j ω) := by
    show zU (Dq (D.lbl a.2)) ((Dl (D.lbl a.2)).qc (lbase D Wf a)) = _
    rw [hl, hq]; rfl
  have h4 : α • (rowCastL I.G hd).symm pv + zU (Dq (D.lbl a.2)) (secC D Wf Dl a).2 =
      vecU I (atl D Wf) D.lbl Dl Dq a + Mw (Dl (D.lbl a.2)) (lbase D Wf a) *ᵥ u := by
    apply (rowCastL I.G hd).injective
    rw [map_add, map_smul, LinearEquiv.apply_symm_apply]
    exact hu
  have h5 : vecU I (atl D Wf) D.lbl Dl Dq a = mixAt lab Dl Dq (secAtJ I.G j ω) := by
    show mixU (Dq (D.lbl _)) (lbase D Wf _) = mixU (Dq (lab _)) _
    rw [hl]; exact mixU_congr _ hq
  have h6 : Mw (Dl (D.lbl a.2)) (lbase D Wf a) = planeAt lab Dl (secAtJ I.G j ω) := by
    show _ = Mw (Dl (lab _)) _
    rw [hl]; exact Mw_congr _ (congrArg Prod.fst hq)
  rw [hz, h5, h6] at h4
  exact ⟨h0, u, h4⟩

/-- **`A p̂ ≡ (α₁/α) p̂₁` modulo the next plane** (tex 4452–4454: "Since `A` fixes `z₀` and carries
the actual mixed vector to its next representative modulo `Ê_{ℓ,1}`"), up to the sign of the mixed
vector -/
theorem ph_transport {j j' : ℕ} {ω : unitAreaLocus A} {ph ph' : Fin I.G.V.dV → ℝ} {α α' : ℝ}
    (hα : α ≠ 0)
    (e : ∃ u, α • ph + zAt lab Dl Dq (secAtJ I.G j ω) =
      mixAt lab Dl Dq (secAtJ I.G j ω) + planeAt lab Dl (secAtJ I.G j ω) *ᵥ u)
    (e' : ∃ u, α' • ph' + zAt lab Dl Dq (secAtJ I.G j' ω) =
      mixAt lab Dl Dq (secAtJ I.G j' ω) + planeAt lab Dl (secAtJ I.G j' ω) *ᵥ u)
    (hzK : zAt lab Dl Dq (secAtJ I.G j ω) ∈ I.G.V.K)
    (ht : TermVec lab Dl Dq j ω) (ht' : TermVec lab Dl Dq j' ω) (hg : ω ∈ I.G.good)
    (hi : Function.Injective (planeAt lab Dl (secAtJ I.G j ω)).mulVec)
    (hi' : Function.Injective (planeAt lab Dl (secAtJ I.G j' ω)).mulVec) :
    ∃ c : ℝ, |c| * |α| = |α'| ∧
      I.G.ρ (γint I.G j j' ω) ph - c • ph' ∈ Sat13Mix.dbAt lab Dl Dq (secAtJ I.G j' ω) := by
  obtain ⟨u, hu⟩ := e
  obtain ⟨u', hu'⟩ := e'
  obtain ⟨r, hr, hv, hz⟩ := ht.both
  obtain ⟨r', hr', hv', hz'⟩ := ht'.both
  set T := I.G.ρ (γint I.G j j' ω) with hT
  set M := mixAt lab Dl Dq (secAtJ I.G j ω) + planeAt lab Dl (secAtJ I.G j ω) *ᵥ u with hM
  set M' := mixAt lab Dl Dq (secAtJ I.G j' ω) + planeAt lab Dl (secAtJ I.G j' ω) *ᵥ u' with hM'
  have hrr : r' * r' = 1 := by rw [← abs_mul_abs_self, hr', one_mul]
  have hmem : ∀ (i : ℕ) (u), mixAt lab Dl Dq (secAtJ I.G i ω) +
      planeAt lab Dl (secAtJ I.G i ω) *ᵥ u ∈ Sat13Mix.dtAt lab Dl Dq (secAtJ I.G i ω) :=
    fun i u => Submodule.add_mem _
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨u, rfl⟩))
  have h1 : T M ∈ Sat13Mix.dtAt lab Dl Dq (secAtJ I.G j' ω) := by
    rw [Sat13Mix.map_dtAt ht ht' hg hi hi']
    exact ⟨M, hmem j u, rfl⟩
  have hTz : T (zAt lab Dl Dq (secAtJ I.G j ω)) = zAt lab Dl Dq (secAtJ I.G j ω) :=
    I.G.ρ_K _ _ hzK
  refine ⟨r * r' * α' / α, ?_, Submodule.mem_sup_left ?_⟩
  · rw [abs_div, abs_mul, abs_mul, hr, hr', one_mul, one_mul,
      div_mul_cancel₀ _ (abs_pos.2 hα).ne']
  · have h2 : α • T ph = T M - zAt lab Dl Dq (secAtJ I.G j ω) := by
      rw [← map_smul, eq_sub_of_add_eq hu, map_sub, hTz]
    have h3 : (r * r' * α') • ph' = (r * r') • M' - zAt lab Dl Dq (secAtJ I.G j ω) := by
      rw [mul_smul, eq_sub_of_add_eq hu', smul_sub, hz, hz', smul_smul, mul_assoc, hrr, mul_one]
    have h4 : T ph - (r * r' * α' / α) • ph' = α⁻¹ • (T M - (r * r') • M') := by
      have h5 : T ph = α⁻¹ • (α • T ph) := by rw [smul_smul, inv_mul_cancel₀ hα, one_smul]
      rw [h5, h2, div_eq_inv_mul, mul_smul, h3, ← smul_sub]
      congr 1
      abel
    rw [h4]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ (hmem j' u')))

end Ph

end Sat14Mix
end RationalBilliards
