/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.FlatLineData
import RationalBilliards.Sec08_Matching.LT07_BothCases

/-!
# Lemma 8.8, the length test on a patch, I: the row of a hit in flat coordinates

Paper, tex 1946–1956, 3496–3520, 3551–3561.  Facts used by `Sec08_Matching/LengthTestStage.lean`,
all proved:

* `exists_orthFrame`: a plane of the flag has an orthonormal frame in the flat coordinates; the set
  `orthFrames` of these frames is compact;
* `toBase_sec`, `isRowLift_sec`: at a complete visit the marked lift `sec (a_{-j} x)` is a lift of
  the
  row `a_{-j} Y`, and an orthonormal frame of the label plane `F_a` is a frame of `a_{-j} F_Y`;
* `repCoord_eq`: the vector `q_j` of the length test (`Sat9Len.qRep`, Hodge quotient norm one) is
  the
  flat representative `flatRep` divided by its Hodge quotient norm;
* `plaque_chord`: along the direction `F_a w = λ y` of a plaque the points move by the horocycle.
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat10Len

open Dynamics Moduli StratumDisc2 Thm18 Thm18.StratumInputs StratumCharts StageChartsV2
open FlatGr Cor59Alg MixedCase Thm18.Cover Thm18.Cover.FlatBundle
open Sat8Depth Thm18.Sat9Len Sat9Orth StageTestsV4

/-! ### Euclidean algebra -/

section Alg

variable {n k : ℕ}

lemma dot_le_eucl (u v : Fin n → ℝ) : |u ⬝ᵥ v| ≤ eucl u * eucl v := by
  rw [eucl_eq_norm, eucl_eq_norm]
  have h := abs_real_inner_le_norm (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 u)
  rw [EuclideanSpace.inner_toLp_toLp] at h
  rw [mul_comm]
  simpa using h

/-- an orthonormal frame is an isometry -/
lemma eucl_orth {E : Matrix (Fin n) (Fin k) ℝ} (hE : E.transpose * E = 1) (t : Fin k → ℝ) :
    eucl (E *ᵥ t) = eucl t := by
  unfold eucl
  congr 1
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hE,
    Matrix.one_mulVec]

/-- the coordinates of a covector in an orthonormal frame: a contraction -/
lemma eucl_orth_transpose {E : Matrix (Fin n) (Fin k) ℝ} (hE : E.transpose * E = 1)
    (g : Fin n → ℝ) : eucl (E.transpose *ᵥ g) ≤ eucl g := by
  have h1 : eucl (E.transpose *ᵥ g) ^ 2 = g ⬝ᵥ (E *ᵥ (E.transpose *ᵥ g)) := by
    rw [MixedCase.eucl_sq, Matrix.dotProduct_mulVec (E.transpose *ᵥ g), ← Matrix.dotProduct_mulVec,
      Matrix.dotProduct_mulVec g, ← Matrix.mulVec_transpose]
  have h2 := (le_abs_self _).trans (dot_le_eucl g (E *ᵥ (E.transpose *ᵥ g)))
  rw [← h1, eucl_orth hE] at h2
  rcases (eucl_nonneg (E.transpose *ᵥ g)).eq_or_lt with h | h
  · rw [← h]; exact eucl_nonneg _
  · nlinarith

lemma injective_orth {E : Matrix (Fin n) (Fin k) ℝ} (hE : E.transpose * E = 1) :
    Function.Injective E.mulVec := fun a b h => by
  have h1 := congrArg (fun v => E.transpose *ᵥ v) h
  simpa only [Matrix.mulVec_mulVec, hE, Matrix.one_mulVec] using h1

/-- the orthonormal frames, as functions -/
def orthFrames (n k : ℕ) : Set (Fin n → Fin k → ℝ) :=
  {E | (Matrix.of E).transpose * Matrix.of E = 1}

lemma isCompact_orthFrames (n k : ℕ) : IsCompact (orthFrames n k) := by
  have hcl : IsClosed (orthFrames n k) := by
    refine isClosed_eq ?_ continuous_const
    have h : Continuous fun E : Fin n → Fin k → ℝ => (Matrix.of E : Matrix (Fin n) (Fin k) ℝ) :=
      continuous_id
    exact h.matrix_transpose.matrix_mul h
  refine Metric.isCompact_of_isClosed_isBounded hcl ?_
  refine (Metric.isBounded_closedBall (x := (0 : Fin n → Fin k → ℝ)) (r := 1)).subset fun E hE => ?_
  rw [mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  have h1 : ∑ i, E i j * E i j = 1 := by
    have h := congrFun (congrFun hE j) j
    simpa [Matrix.mul_apply] using h
  have h2 : E i j * E i j ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun i => E i j * E i j) (fun _ _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  exact abs_le_of_sq_le_sq (by nlinarith) zero_le_one

end Alg

/-! ### Rows of complete visits -/

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)} {𝔐 : SurfaceModel g κ A}

section Rows

variable {I : StratumInputs 𝔐 μ} {FI : FlatInputs I.G} {r : ℕ}

/-- a plane of the bundle has an orthonormal frame in the flat coordinates -/
theorem exists_orthFrame {k : ℕ} {z : FlatBundle FI k} {p : I.G.Mt}
    {U : Submodule ℝ (Fin I.G.V.N → ℝ)} (h : FlatPlaneAt FI z p U) :
    ∃ E ∈ orthFrames I.G.V.N k, LinearMap.range (Matrix.of E).mulVecLin = U := by
  obtain ⟨Q, -, rfl⟩ := h
  have hinj : Function.Injective (colFrame k Q.1).mulVec := colFrame_injective Q.2.1 Q.2.2
  have hk : k ≤ I.G.V.N := by
    have h1 := LinearMap.finrank_le_finrank_of_injective
      (f := (colFrame k Q.1).mulVecLin) hinj
    simpa using h1
  obtain ⟨c, hc, he⟩ := oFr_eq_mul hk ((gramDet_pos_iff _).2 hinj)
  refine ⟨oFr (colFrame k Q.1), oFr_orth hk _, ?_⟩
  rw [← CanonFr.range_colFrame' Q.2.1 Q.2.2]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    refine ⟨c *ᵥ t, ?_⟩
    change _ = oFr (colFrame k Q.1) *ᵥ t
    rw [he, mulVecLin_apply, mulVec_mulVec]
  · rintro _ ⟨t, rfl⟩
    refine ⟨c⁻¹ *ᵥ t, ?_⟩
    change oFr (colFrame k Q.1) *ᵥ (c⁻¹ *ᵥ t) = _
    rw [he, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hc, Matrix.mul_one,
      mulVecLin_apply]

/-- the marked lift of `h x` lies over the row `h Y` -/
theorem toBase_sec {x : unitAreaLocus A} (hx : x ∈ I.G.good) (h : SL(2, ℝ)) :
    toBase FI (I.G.sec (h • x)) = h • τB FI x := by
  rw [← toBase_deck FI (I.G.deckElt h x), I.G.deckElt_spec h hx]
  rfl

/-- **An orthonormal frame of the plane `F` of the label is a frame of `a_{-j} F_Y` at the marked
lift**
-/
theorem isRowLift_sec {Fk : FlatBundle FI 0 → bSub FI (r + 1)} {j : ℕ} {x : unitAreaLocus A}
    (hx : x ∈ I.G.good) (heq : (Fk (τB FI (SL2.aSL (-(j : ℝ)) • x))).1 =
      SL2.aSL (-(j : ℝ)) • (Fk (τB FI x)).1) {U : Submodule ℝ (Fin I.G.V.N → ℝ)}
    (hU : FlatPlaneAt FI (Fk (τB FI (SL2.aSL (-(j : ℝ)) • x))).1
      (I.G.sec (SL2.aSL (-(j : ℝ)) • x)) U)
    {E : Matrix (Fin I.G.V.N) (Fin (r + 1)) ℝ} (hE : LinearMap.range E.mulVecLin = U) :
    IsRowLift I FI Fk j (τB FI x) (I.G.sec (SL2.aSL (-(j : ℝ)) • x)) E := by
  obtain ⟨Q, hQ, hUQ⟩ := hU
  refine ⟨toBase_sec hx _, Q, (mem_bSub_mk FI _ _).1 (by rw [hQ]; exact (Fk _).2),
    by rw [hQ, heq], fun t => ?_⟩
  rw [← hUQ, ← hE]
  exact ⟨t, rfl⟩

/-- **The representative `q_j` of the length test in flat coordinates** -/
theorem repCoord_eq {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
    {j : ℕ} {x : unitAreaLocus A} (hx : x ∈ I.G.good) {k : ℕ}
    {E : Matrix (Fin I.G.V.N) (Fin k) ℝ} {q : Fin k → ℝ}
    (hq : IsRepCoord I FI Fg (I.wCan FI Fg Fk) j (τB FI x) (I.G.sec (SL2.aSL (-(j : ℝ)) • x)) E q) :
    E *ᵥ q = (DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) j (τB FI x))⁻¹ •
      flatRep I FI Fg Fk j x := by
  set h := SL2.aSL (-(j : ℝ)) with hh
  set p := I.G.sec (h • x) with hp
  set γ := I.G.deckElt h x with hγ
  have hb : toBase FI p = h • τB FI x := toBase_sec hx h
  have hdk : dkB FI p = (deckB FI h (τB FI x))⁻¹ * dkB FI (I.G.sec x) * γ := by
    have h1 := dkB_deck FI γ p
    rw [hγ, hp, I.G.deckElt_spec h hx, dkB_smul] at h1
    rw [hp, hγ, eq_comm, ← eq_mul_inv_iff_mul_eq]
    exact h1
  have hinv : ∀ δ : I.G.Γ, I.G.ρabs δ⁻¹ * I.G.ρabs δ = 1 := fun δ => by
    rw [← I.G.ρabs_mul, inv_mul_cancel, I.G.ρabs_one]
  have h1 : E *ᵥ q = I.G.ρabs (dkB FI p)⁻¹ *ᵥ
      (I.G.bframe (secB FI (toBase FI p)) *ᵥ qRep I FI Fg (I.wCan FI Fg Fk) j (τB FI x)) := by
    have h2 := congrArg (fun v => I.G.ρabs (dkB FI p)⁻¹ *ᵥ v) hq
    simp only [mulVec_mulVec, ← Matrix.mul_assoc] at h2
    rw [hinv, Matrix.one_mul] at h2
    rw [h2]
    simp only [mulVec_mulVec]
  rw [h1, qRep, mulVec_smul, mulVec_smul]
  congr 1
  rw [hb, Abw, ← hh, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, bframe_mul_cocB,
    ← Matrix.mul_assoc, ← I.G.ρabs_mul, hdk]
  rw [flatRep, mulVec_mulVec, mulVec_mulVec, ← I.G.ρabs_mul]
  congr 3
  rw [hγ, hh]
  group

/-- **The representative of `F_j/G_j` with flat quotient coordinate one**, for the unit covector `l`
of the label ("The scalar coordinate is pairing with the earlier flat unit `v_j` in `F/G`",
tex 3377) -/
noncomputable def qFlat (I : StratumInputs 𝔐 μ) (FI : FlatInputs I.G) {r : ℕ}
    (Fg : FlatBundle FI 0 → bSub FI r) (Fk : FlatBundle FI 0 → bSub FI (r + 1)) (j : ℕ)
    (x : unitAreaLocus A) (l : Fin I.G.V.N → ℝ) : Fin I.G.V.N → ℝ :=
  (l ⬝ᵥ flatRep I FI Fg Fk j x)⁻¹ • flatRep I FI Fg Fk j x

variable {Fg : FlatBundle FI 0 → bSub FI r} {Fk : FlatBundle FI 0 → bSub FI (r + 1)}
  {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ}
  {P : PlaqueAtlas I.G Wf p} {Kr : Set ((ℕ × P.𝒜) × (Fin p → ℝ))}

/-- the flat coordinate of the representative does not vanish -/
theorem ln_dot_ne (T : FlagLabelIn I FI Fg Fk P Kr) (hbg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω) {j : ℕ} {x : unitAreaLocus A} (hx : x ∈ T.H j) :
    T.ln (PlaqueAtlasT.earlyPt P j x).1 ⬝ᵥ flatRep I FI Fg Fk j x ≠ 0 := by
  intro h0
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.1 (T.hvF hbk j x hx)
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
  refine T.hvG hbg j x hx ?_
  have h1 : c = 0 := by
    rw [← he, dotProduct_add, T.hlnG j x hx u hu, dotProduct_smul, T.hln1 j x hx, zero_add,
      smul_eq_mul, mul_one] at h0
    exact h0
  rw [← he, h1, zero_smul, add_zero]
  exact hu

/-- **the two normalizations of `q_j`** (tex 1946–1952): `E q = ν q^{flat}`, `|ν| ≤ e^{C_e}` on the
compact restriction -/
theorem exists_ratio (T : FlagLabelIn I FI Fg Fk P Kr) (hbg : ∀ ω, piB FI r (Fg ω).1 = ω)
    (hbk : ∀ ω, piB FI (r + 1) (Fk ω).1 = ω) {j : ℕ} {x : unitAreaLocus A} (hx : x ∈ T.H j)
    (hK : PlaqueAtlasT.earlyPt P j x ∈ Kr) {k : ℕ}
    {E : Matrix (Fin I.G.V.N) (Fin k) ℝ} {q : Fin k → ℝ}
    (hq : IsRepCoord I FI Fg (I.wCan FI Fg Fk) j (τB FI x) (I.G.sec (SL2.aSL (-(j : ℝ)) • x)) E q) :
    ∃ ν : ℝ, |ν| ≤ Real.exp T.Ce ∧
      E *ᵥ q = ν • qFlat I FI Fg Fk j x (T.ln (PlaqueAtlasT.earlyPt P j x).1) := by
  set s := T.ln (PlaqueAtlasT.earlyPt P j x).1 ⬝ᵥ flatRep I FI Fg Fk j x with hs
  set D := DqΩ (Abw FI) (fun ω => frS FI r (Fg ω).1) (I.wCan FI Fg Fk) j (τB FI x) with hD
  have hs0 : s ≠ 0 := ln_dot_ne T hbg hbk hx
  have hD0 : 0 < D := (T.hpos j x hx).2
  refine ⟨D⁻¹ * s, ?_, ?_⟩
  · have h1 := (abs_le.1 (T.hCe j x hx hK)).2
    rw [hodLog, ← hD, ← hs, ← Real.log_div (abs_ne_zero.2 hs0) hD0.ne'] at h1
    have h2 : |s| / D ≤ Real.exp T.Ce :=
      (Real.log_le_iff_le_exp (div_pos (abs_pos.2 hs0) hD0)).1 h1
    rwa [abs_mul, abs_of_pos (inv_pos.2 hD0), inv_mul_eq_div]
  · rw [repCoord_eq (T.hHg j hx) hq, qFlat, ← hs, ← hD, smul_smul, mul_assoc, mul_inv_cancel₀ hs0,
      mul_one]

end Rows

/-! ### Chords of a plaque -/

section Chords

variable {G : Cover (g := g) (κ := κ) μ} {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p)

/-- **Along the direction `F_a w = λ y` a plaque is a horocycle** (tex 3551, 3561: "Flat
identification on the chord is exactly the initial shear"): `ev(a, z + σ w) = u_{σλ} ev(a, z)` -/
theorem plaque_chord {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) {c w : Fin (p + 1) → ℝ}
    (hc : c 0 = 1) (hw : w 0 = 0) {lam : ℝ} (hlam : labFrame G P a *ᵥ w = lam • labRow G P a)
    (σ : ℝ) : P.plaqueEv (a.2, Fin.tail (c + σ • w)) =
      SL2.uSL (σ * lam) • P.plaqueEv (a.2, Fin.tail c) := by
  have h1 : ∀ z, G.comp (P.plaqueEv (a.2, z)) = P.cmp a.2 := fun z =>
    P.comp_plaqueEv (y := (a.2, z)) ha
  have hrow : ∀ c : Fin (p + 1) → ℝ, c 0 = 1 →
      (G.dev (P.plaqueEv (a.2, Fin.tail c))).1 = labFrame G P a *ᵥ c := fun c hc => by
    rw [← labFrame_cons G P ha, ← hc, Fin.cons_self_tail]
  refine G.eq_of_dev_fst_eq (p := SL2.uSL (σ * lam) • P.plaqueEv (a.2, Fin.tail c)) ?_ ?_ ?_
  · rw [G.comp_u, h1]; exact ha
  · rw [G.comp_u, h1, h1]
  · rw [hrow _ (by simp [hc, hw]), mulVec_add, mulVec_smul, hlam, G.dev_smul]
    simp only [SL2.uSL, SL2.u, prodMatTwoRealAct]
    rw [← hrow c hc, ← labRow_eq G P ha (Fin.tail c)]
    simp [smul_smul]

end Chords

end Sat10Len
end RationalBilliards
