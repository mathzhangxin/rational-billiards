/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec09_Counting.DiscreteNearTests

/-!
# The fine cells of the messages as cells of the two planes

Paper, tex 2848, 2877–2880 (the cells), 3881–3896 (the next meshes), 3924–3937 (gaps). With the
cells of the paper the meshes are `C_z c_r e^{-j}` for the full plane if `Q ≠ 0` ("mesh
`t_* = c_r d`", tex 3887), `C_z c e^{-m}` for the full plane if `Q = 0` ("all `Q` terms and meshes
disappear", tex 2880), and `C_z c e^{-m}` for the absolute plane (tex 3872), and the two statements
are theorems.

* `PlaneCode`: the coordinates of the message code are Lipschitz coordinates of the planes, the fine
cells
  are cells of the two planes at these meshes;
* `PlaneCode.near_gap`: **the gap bound** `R e^{4l}` ("Pulling back a unit vector gives gap
expansion at
  most `C² e^{2l}`.  Thus the projected planes have diameter at most `O(e^{4l})` in units of their
  new
  mesh", tex 3931–3933), from the chart norms and the change of the depth;
* `scale_le_full`, `scale_le_abs`: the next widths (tex 3882–3883).
-/

open MeasureTheory Set Filter Matrix
open scoped ENNReal NNReal MatrixGroups Topology

namespace RationalBilliards
namespace Sat12Disc

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageDiscV7 NearTwoMesh Disc38AbsTest
  RelPrefix58 StageTestsV4 Sat7Rel MixedCase StageRelV6 ChartRestStage Sat10Len
open Dynamics Moduli Thm18 StageCodingV3 StageGoodBlocks StageGraphObjs StageChartsV2 StratumCharts

section Core

/-- **two planes, close before an expansion, have close cells after it** (tex 3896–3899, 3924–3933)
-/
theorem cells_near {d : ℕ} {E E₀ : Submodule ℝ (Fin d → ℝ)} {B : Matrix (Fin d) (Fin d) ℝ}
    {b δ M ρ x y : ℝ} (hb : 0 ≤ b) (hδ : 0 ≤ δ) (hM : 0 < M)
    (hup : ∀ v, eucl (B *ᵥ v) ≤ b * eucl v) (hlow : ∀ v, eucl v ≤ b * eucl (B *ᵥ v))
    (hdim : Module.finrank ℝ E = Module.finrank ℝ E₀)
    (h : ∀ v ∈ E₀, distTo E v ≤ δ * eucl v) {i : Fin (d * d)}
    (hx : |x * M - projCoord rfl (E.map B.mulVecLin) i| ≤ M)
    (hy : |y * M - projCoord rfl (E₀.map B.mulVecLin) i| ≤ M)
    (hr : 4 * (b ^ 2 * δ) ≤ ρ * M) : |x - y| ≤ 2 + ρ := by
  have hinj : Function.Injective B.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h4 := hlow v
    rw [show B *ᵥ v = 0 from hv] at h4
    have h5 : eucl v ≤ 0 := by simpa [eucl_eq_norm] using h4
    rw [eucl_eq_norm] at h5
    simpa using congrArg WithLp.ofLp (norm_le_zero_iff.1 h5)
  have key : |projCoord rfl (E.map B.mulVecLin) i - projCoord rfl (E₀.map B.mulVecLin) i| ≤
      4 * (b ^ 2 * δ) := by
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ E₀) with h0 | h0
    · have e1 : E = ⊥ := Submodule.finrank_eq_zero.1 (hdim.trans h0)
      have e2 : E₀ = ⊥ := Submodule.finrank_eq_zero.1 h0
      rw [e1, e2, sub_self, abs_zero]; positivity
    · refine projCoord_lip rfl ?_ ?_ ?_ i
      · rw [finrank_map_inj hinj, finrank_map_inj hinj]; exact hdim
      · rw [finrank_map_inj hinj]; exact h0
      · rintro _ ⟨v, hv, rfl⟩
        calc distTo (E.map B.mulVecLin) (B *ᵥ v) ≤ b * distTo E v :=
              distTo_map_mulVec_le B E hb hup v
          _ ≤ b * (δ * (b * eucl (B *ᵥ v))) := by
              refine mul_le_mul_of_nonneg_left ((h v hv).trans ?_) hb
              exact mul_le_mul_of_nonneg_left (hlow v) hδ
          _ = _ := by simp only [mulVecLin_apply]; ring
  have h1 : |(x - y) * M| ≤ M + M + 4 * (b ^ 2 * δ) := by
    have e : (x - y) * M = (x * M - projCoord rfl (E.map B.mulVecLin) i) -
        (y * M - projCoord rfl (E₀.map B.mulVecLin) i) +
        (projCoord rfl (E.map B.mulVecLin) i - projCoord rfl (E₀.map B.mulVecLin) i) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hx hy)) key)
  rw [abs_mul, abs_of_pos hM] at h1
  have h2 : |x - y| * M ≤ (2 + ρ) * M := by linarith
  exact le_of_mul_le_mul_right h2 hM

end Core

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ} {K : DiscreteConstants} (hd : K.d = G.V.dV)
  {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas G Wf p}

/-- the side of the cells of the absolute plane at the integer `m` (tex 2877) -/
noncomputable def sideA (C : CodeIn P) (m : ℤ) : ℝ := C.c * Real.exp (-(m : ℝ))

/-- `1` if a coarser graph into the kernel is present (`Q ≠ 0`), else `0` -/
def κQ (q : Bool) : ℝ := if q then 1 else 0

lemma κQ_nonneg (q : Bool) : 0 ≤ κQ q := by unfold κQ; split_ifs <;> norm_num

/-- the mesh of the full plane at the integer `m` and the visit `j`: `c_r d` if `Q ≠ 0` (tex 2880,
3887),
the side of the plane cells if `Q = 0` -/
noncomputable def sideF (C : CodeIn P) (q : Bool) (m : ℤ) (j : ℕ) : ℝ :=
  if q then C.cr * Real.exp (-(j : ℝ)) else sideA C m

lemma sideA_pos (C : CodeIn P) (m : ℤ) : 0 < sideA C m := mul_pos C.hc (Real.exp_pos _)

lemma sideF_pos (C : CodeIn P) (q : Bool) (m : ℤ) (j : ℕ) : 0 < sideF C q m j := by
  unfold sideF
  split_ifs
  · exact mul_pos C.hcr (Real.exp_pos _)
  · exact sideA_pos C m

/-- the sides of all cells against the mesh of the full plane, "since the fine mesh is then at most
the
coarser one at the source" (tex 3935) -/
lemma sides_le (C : CodeIn P) {q : Bool} {m : ℤ} {j : ℕ}
    (hr : q = true → sideA C m ≤ C.cr * Real.exp (-(j : ℝ))) :
    sideA C m + κQ q * (C.cr * Real.exp (-(j : ℝ))) ≤ 2 * sideF C q m j := by
  have h := sideA_pos C m
  cases q
  · simp only [κQ, sideF]; simp; linarith
  · have := hr rfl
    simp only [κQ, sideF, ite_true]; linarith

/-- **a fine mesh at the next visit is at least a compact multiple of `e^{-2l}` times its present
value**
(tex 3929–3930) -/
lemma sideA_le (C : CodeIn P) {m m' : ℤ} {t : ℝ} (h : (m' : ℝ) - m ≤ t) :
    sideA C m ≤ Real.exp t * sideA C m' := by
  unfold sideA
  calc C.c * Real.exp (-(m : ℝ)) ≤ C.c * (Real.exp t * Real.exp (-(m' : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ C.hc.le
        rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    _ = _ := by ring

/-- the same for the full plane: "a relative mesh changes by `e^{-l}`" (tex 3930) -/
lemma sideF_le (C : CodeIn P) (q : Bool) {m m' : ℤ} {t : ℝ} {j l : ℕ}
    (h : (m' : ℝ) - m ≤ t) (hl : (l : ℝ) ≤ t) :
    sideF C q m j ≤ Real.exp t * sideF C q m' (j + l) := by
  unfold sideF
  split_ifs
  · have h1 : Real.exp (-(j : ℝ)) ≤ Real.exp t * Real.exp (-((j + l : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      push_cast; linarith
    calc _ ≤ C.cr * (Real.exp t * Real.exp (-((j + l : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 C.hcr.le
      _ = _ := by ring
  · exact sideA_le C h

/-- **The fine cells of the messages are cells of the two planes of the plaque.**  `Ret`: the
retained
sources; `mt`: the integer of the message; `z`: the coordinates of its fine cells; `q`: whether `Q ≠ 0` -/
structure PlaneCode (C : CodeIn P) (q : Bool) (Ret : ℕ → ℕ → Set (unitAreaLocus A))
    (mt : ℕ → ℕ → unitAreaLocus A → ℤ) {n : ℕ} (z : ℕ → ℕ → unitAreaLocus A → Fin n → ℝ) where
  Lp : ℝ
  /-- (D) a number -/
  hLp : 0 ≤ Lp
  /-- (G; choice of the coordinates C: the candidates may carry different ergodic labels, so the
  graph
  coordinates `gc` have to record the full plane `D`, for instance the entries of its projector, and
  not
  only `D/S` relative to `S(η)`)
  **the coordinates `pc, gc` of the message code are Lipschitz coordinates of the plaque planes in
  each patch** (tex 2848, 2877): two retained sources in one patch whose coordinates differ by at
  most
  `s, s'` have their planes within `L_p (s + κ_Q s')` -/
  hF : ∀ N j ω ω', ω ∈ Ret N j → ω' ∈ Ret N j →
    C.pidx (PlaqueAtlasT.earlyPt P j ω).1 = C.pidx (PlaqueAtlasT.earlyPt P j ω').1 →
    ∀ s s' : ℝ, 0 ≤ s → 0 ≤ s' →
    (∀ k, |C.pc (PlaqueAtlasT.earlyPt P j ω).1 k - C.pc (PlaqueAtlasT.earlyPt P j ω').1 k| ≤ s) →
    (∀ k, |C.gc (PlaqueAtlasT.earlyPt P j ω).1 k - C.gc (PlaqueAtlasT.earlyPt P j ω').1 k| ≤ s') →
    ∀ v ∈ EplS G P hd N j ω', distTo (EplS G P hd N j ω) v ≤ Lp * (s + κQ q * s') * eucl v
  /-- (G) the same for the absolute planes, along the plane cells only (tex 2877) -/
  hA : ∀ N j ω ω', ω ∈ Ret N j → ω' ∈ Ret N j →
    C.pidx (PlaqueAtlasT.earlyPt P j ω).1 = C.pidx (PlaqueAtlasT.earlyPt P j ω').1 →
    ∀ s : ℝ, 0 ≤ s →
    (∀ k, |C.pc (PlaqueAtlasT.earlyPt P j ω).1 k - C.pc (PlaqueAtlasT.earlyPt P j ω').1 k| ≤ s) →
    ∀ v ∈ (EplS G P hd N j ω').map (absK G hd).mulVecLin,
      distTo ((EplS G P hd N j ω).map (absK G hd).mulVecLin) v ≤ Lp * s * eucl v
  Cz : ℝ
  /-- (D) the unit of the coordinates in sides of the cells -/
  hCz : 1 ≤ Cz
  /-- (D) the places of the coordinates (entries of the orthogonal projector) of the full plane -/
  e₁ : Fin (K.d * K.d) → Fin n
  /-- (D) and of the absolute plane -/
  e₂ : Fin (K.d * K.d) → Fin n
  /-- (D) every coordinate of the grid belongs to a group -/
  hcov : ∀ i : Fin n, (∃ i₁, e₁ i₁ = i) ∨ ∃ i₂, e₂ i₂ = i
  /-- (D) the message records the cell of the full plane (tex 2877–2880) -/
  hz₁ : ∀ N j ω, ω ∈ Ret N j → ∀ i,
    |z N j ω (e₁ i) * (Cz * sideF C q (mt N j ω) j) - projCoord rfl (EplS G P hd N j ω) i| ≤
      Cz * sideF C q (mt N j ω) j
  /-- (D) and the cell of the absolute plane (tex 2877) -/
  hz₂ : ∀ N j ω, ω ∈ Ret N j → ∀ i,
    |z N j ω (e₂ i) * (Cz * sideA C (mt N j ω)) -
      projCoord rfl ((EplS G P hd N j ω).map (absK G hd).mulVecLin) i| ≤ Cz * sideA C (mt N j ω)

/-- the absolute map carries absolute parts to absolute parts -/
lemma amAbs_absK (l j : ℕ) (ω : unitAreaLocus A) (v : Fin K.d → ℝ) :
    amAbs G hd (blockMat G hd l j ω) *ᵥ (absK G hd *ᵥ v) =
      absK G hd *ᵥ (blockMat G hd l j ω *ᵥ v) := by
  have h0 : absK G hd *ᵥ (v - absK G hd *ᵥ v) = 0 := by
    rw [Matrix.mulVec_sub, absK_idem, sub_self]
  have h1 := blockMat_fix G hd l j ω h0
  rw [amAbs_mulVec, absK_idem, sub_self, add_zero]
  rw [Matrix.mulVec_sub] at h1
  have h2 : blockMat G hd l j ω *ᵥ (absK G hd *ᵥ v) =
      blockMat G hd l j ω *ᵥ v - (v - absK G hd *ᵥ v) := by rw [← h1]; abel
  rw [h2, Matrix.mulVec_sub, h0, sub_zero]

lemma map_absK (l j : ℕ) (ω : unitAreaLocus A) (E : Submodule ℝ (Fin K.d → ℝ)) :
    (E.map (blockMat G hd l j ω).mulVecLin).map (absK G hd).mulVecLin =
      (E.map (absK G hd).mulVecLin).map (amAbs G hd (blockMat G hd l j ω)).mulVecLin := by
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, mulVecLin_apply]
  exact (amAbs_absK hd l j ω v).symm

/-- the absolute plane of a source is the absolute part of its plane, for a complement of `S` -/
lemma eplAbs_eq {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) {k₂ : ℕ}
    (L : ℕ × P.𝒜 → Matrix (Fin (p + 1)) (Fin k₂) ℝ) (Lr : Matrix (Fin k₂) (Fin (p + 1)) ℝ)
    (hLF : ∀ c : Fin (p + 1) → ℝ, labFrame G P a *ᵥ (c - L a *ᵥ (Lr *ᵥ c)) ∈ G.V.K) :
    eplAbs G P hd L a = (planeOf G P hd a).map (absK G hd).mulVecLin := by
  have e : ∀ c, frAbs G P hd L a *ᵥ c = absK G hd *ᵥ (coneMatK G P hd a *ᵥ (L a *ᵥ c)) := fun c =>
      by
    rw [frAbs_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      coneMatK_eq_labFrame G P hd ha, absK_mulVec_rowCast]
  ext v
  rw [mem_eplAbs_iff]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨coneMatK G P hd a *ᵥ (L a *ᵥ c), (mem_planeOf_iff G P hd a _).2 ⟨_, rfl⟩, (e c).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨c, rfl⟩ := (mem_planeOf_iff G P hd a _).1 hw
    refine ⟨Lr *ᵥ c, ?_⟩
    have h1 := absProj_mulVec_of_mem_K G (hLF c)
    rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_eq_zero] at h1
    rw [e, mulVecLin_apply, coneMatK_eq_labFrame G P hd ha, coneMatK_eq_labFrame G P hd ha,
      absK_mulVec_rowCast, absK_mulVec_rowCast, h1]

variable {hd} {C : CodeIn P} {q : Bool} {k₂ : ℕ} {Ret : ℕ → ℕ → Set (unitAreaLocus A)}
  {mt : ℕ → ℕ → unitAreaLocus A → ℤ} {n : ℕ} {z : ℕ → ℕ → unitAreaLocus A → Fin n → ℝ}

/-- the radius of the occupied cells across a gap, in units `e^{4l}` -/
noncomputable def PlaneCode.Rg (Pc : PlaneCode hd C q Ret mt z) (cw : ℝ) : ℝ :=
  2 + 4 * (K.C ^ 2 + cAbs G hd K.C ^ 2) * (2 * Pc.Lp) * Real.exp cw

lemma PlaneCode.Rg_nonneg (Pc : PlaneCode hd C q Ret mt z) (cw : ℝ) : 0 ≤ Pc.Rg cw := by
  have := Pc.hLp
  unfold PlaneCode.Rg; positivity

/-- **The bound of the occupied successor cells across a gap** (tex 3924–3937): two retained sources
in
one cell, with one block matrix across the gap `l` and one next integer, have their next cells
within
`R e^{4l}` -/
theorem PlaneCode.near_gap (Pc : PlaneCode hd C q Ret mt z)
    (hc : ∀ N j ω, ω ∈ Ret N j → P.cmp (PlaqueAtlasT.earlyPt P j ω).1.2 ∈ G.completeC)
    (hrkA : ∀ N j ω, ω ∈ Ret N j →
      Module.finrank ℝ ((EplS G P hd N j ω).map (absK G hd).mulVecLin) = k₂)
    (hEt : ∀ N j l ω, ω ∈ Ret N j → ω ∈ Ret N (j + l) →
      EplS G P hd N (j + l) ω = (EplS G P hd N j ω).map (blockMat G hd l j ω).mulVecLin)
    {N j l : ℕ} {ω ω' : unitAreaLocus A} (h1 : ω ∈ Ret N j) (h2 : ω ∈ Ret N (j + l))
    (h1' : ω' ∈ Ret N j) (h2' : ω' ∈ Ret N (j + l))
    (hB : blockMat G hd l j ω = blockMat G hd l j ω')
    (hup : ∀ v, eucl (blockMat G hd l j ω *ᵥ v) ≤ K.C * Real.exp l * eucl v)
    (hlow : ∀ v, eucl v ≤ K.C * Real.exp l * eucl (blockMat G hd l j ω *ᵥ v))
    (hm' : mt N (j + l) ω = mt N (j + l) ω')
    (hp : C.pidx (PlaqueAtlasT.earlyPt P j ω).1 = C.pidx (PlaqueAtlasT.earlyPt P j ω').1)
    (hpc : cellZ (C.c * Real.exp (-(mt N j ω : ℝ))) (C.pc (PlaqueAtlasT.earlyPt P j ω).1) =
      cellZ (C.c * Real.exp (-(mt N j ω : ℝ))) (C.pc (PlaqueAtlasT.earlyPt P j ω').1))
    (hgc : cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc (PlaqueAtlasT.earlyPt P j ω).1) =
      cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc (PlaqueAtlasT.earlyPt P j ω').1))
    (hrat : q = true → sideA C (mt N j ω) ≤ C.cr * Real.exp (-(j : ℝ)))
    {cw : ℝ} (hcw : 0 ≤ cw) (hst : (mt N (j + l) ω : ℝ) - mt N j ω ≤ 2 * l + cw) (i : Fin n) :
    |z N (j + l) ω i - z N (j + l) ω' i| ≤ Pc.Rg cw * Real.exp (4 * l) := by
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hs := sideA_pos C (mt N j ω)
  have hs' := mul_pos C.hcr (Real.exp_pos (-(j : ℝ)))
  have hLp := Pc.hLp
  have hLp2 : 0 ≤ 2 * Pc.Lp := by linarith
  have hCz : 0 < Pc.Cz := one_pos.trans_le Pc.hCz
  have hK := K.hC
  have hcA := cAbs_nonneg G hd hK
  have he4 : Real.exp (2 * (l : ℝ)) * Real.exp (2 * l + cw) = Real.exp cw * Real.exp (4 * l) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (l : ℝ) ^ 2 = Real.exp (2 * l) := by
    rw [← Real.exp_natCast_mul]; norm_num
  -- the two cases
  have fin : ∀ {b s s₁ : ℝ}, 0 ≤ s → 0 ≤ s₁ → b ^ 2 ≤ K.C ^ 2 + cAbs G hd K.C ^ 2 →
      s ≤ Real.exp (2 * l + cw) * s₁ →
      4 * ((b * Real.exp l) ^ 2 * ((2 * Pc.Lp) * s)) ≤
        (4 * (K.C ^ 2 + cAbs G hd K.C ^ 2) * (2 * Pc.Lp) * Real.exp cw * Real.exp (4 * l)) *
          (Pc.Cz * s₁) := fun {b s s₁} hs₀ hs₁ hb hs => by
    calc 4 * ((b * Real.exp l) ^ 2 * ((2 * Pc.Lp) * s))
        = 4 * b ^ 2 * (2 * Pc.Lp) * Real.exp (2 * l) * s := by rw [mul_pow, he2]; ring
      _ ≤ 4 * (K.C ^ 2 + cAbs G hd K.C ^ 2) * (2 * Pc.Lp) * Real.exp (2 * l) *
          (Real.exp (2 * l + cw) * s₁) := by gcongr
      _ = 4 * (K.C ^ 2 + cAbs G hd K.C ^ 2) * (2 * Pc.Lp) * (Real.exp (2 * l) * Real.exp (2 * l +
          cw)) *
          s₁ := by ring
      _ = (4 * (K.C ^ 2 + cAbs G hd K.C ^ 2) * (2 * Pc.Lp) * Real.exp cw * Real.exp (4 * l)) *
          (1 * s₁) := by rw [he4]; ring
      _ ≤ _ := by gcongr; exact Pc.hCz
  have fin2 : ∀ {t : ℝ}, |t| ≤ 2 + 4 * (K.C ^ 2 + cAbs G hd K.C ^ 2) * (2 * Pc.Lp) * Real.exp cw *
      Real.exp (4 * l) → |t| ≤ Pc.Rg cw * Real.exp (4 * l) := fun ht => by
    refine ht.trans ?_
    unfold PlaneCode.Rg
    rw [add_mul]
    refine add_le_add ?_ le_rfl
    exact le_mul_of_one_le_right (by norm_num) (Real.one_le_exp (by positivity))
  rcases Pc.hcov i with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · refine fin2 (cells_near (i := i) (E := EplS G P hd N j ω) (E₀ := EplS G P hd N j ω')
      (B := blockMat G hd l j ω) (b := K.C * Real.exp l)
      (δ := (2 * Pc.Lp) * sideF C q (mt N j ω) j) (M := Pc.Cz * sideF C q (mt N (j + l) ω) (j + l))
      (by positivity) (mul_nonneg hLp2 (sideF_pos C q _ _).le)
      (mul_pos hCz (sideF_pos C q _ _)) hup hlow ?_ ?_ ?_ ?_ ?_)
    · exact (finrank_planeOf G P hd (hc N j ω h1)).trans (finrank_planeOf G P hd (hc N j ω'
        h1')).symm
    · intro v hv
      refine (Pc.hF N j ω ω' h1 h1' hp _ _ hs.le hs'.le (abs_sub_le_of_cellZ hs hpc)
        (abs_sub_le_of_cellZ hs' hgc) v hv).trans (mul_le_mul_of_nonneg_right ?_ (eucl_nonneg _))
      calc _ ≤ Pc.Lp * (2 * sideF C q (mt N j ω) j) :=
            mul_le_mul_of_nonneg_left (sides_le C hrat) hLp
        _ = _ := by ring
    · rw [← hEt N j l ω h1 h2]; exact Pc.hz₁ N (j + l) ω h2 i
    · rw [hB, ← hEt N j l ω' h1' h2', hm']; exact Pc.hz₁ N (j + l) ω' h2' i
    · exact fin (sideF_pos C q _ _).le (sideF_pos C q _ _).le (by nlinarith [sq_nonneg (cAbs G hd
        K.C)])
        (sideF_le C q hst (by linarith))
  · refine fin2 (cells_near (i := i) (E := (EplS G P hd N j ω).map (absK G hd).mulVecLin)
      (E₀ := (EplS G P hd N j ω').map (absK G hd).mulVecLin)
      (B := amAbs G hd (blockMat G hd l j ω)) (b := cAbs G hd K.C * Real.exp l)
      (δ := (2 * Pc.Lp) * sideA C (mt N j ω)) (M := Pc.Cz * sideA C (mt N (j + l) ω))
      (by positivity) (mul_nonneg hLp2 hs.le) (mul_pos hCz (sideA_pos C _))
      (eucl_amAbs_le G hd hK l hup) (eucl_le_amAbs G hd hK l j ω hlow) ?_ ?_ ?_ ?_ ?_)
    · exact (hrkA N j ω h1).trans (hrkA N j ω' h1').symm
    · intro v hv
      refine (Pc.hA N j ω ω' h1 h1' hp _ hs.le (abs_sub_le_of_cellZ hs hpc) v hv).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hs.le) (eucl_nonneg
            _))
    · rw [← map_absK, ← hEt N j l ω h1 h2]; exact Pc.hz₂ N (j + l) ω h2 i
    · rw [hB, ← map_absK, ← hEt N j l ω' h1' h2', hm']; exact Pc.hz₂ N (j + l) ω' h2' i
    · exact fin (sideA_pos C _).le (sideA_pos C _).le (by nlinarith [sq_nonneg K.C]) (sideA_le C
        hst)

/-- **the next width against the test scale** (tex 3882–3883, 3887), in the full plane -/
lemma scale_le_full {W : ℕ → unitAreaLocus A → ℝ} {Tp : TestPar} (hwc : Tp.c = C.c)
    (hwr : Tp.cr = κQ q * C.cr) {N j h : ℕ} {ω : unitAreaLocus A} {m' : ℤ} {cw Cz : ℝ} (hcw : 0 ≤
        cw)
    (hCz : 1 ≤ Cz) (hst : (m' : ℝ) ≤ W j ω + 2 * h + cw)
    (hrat : q = true → C.c * Real.exp (-W j ω) ≤ C.cr * Real.exp (-(j : ℝ))) :
    DiscreteBuilder23.testScaleD W Tp N j ω ≤
      2 * Real.exp cw * Real.exp (2 * h) * (Cz * sideF C q m' (j + h)) := by
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  have hs := sideF_pos C q m' (j + h)
  have h1 : DiscreteBuilder23.testScaleD W Tp N j ω ≤
      2 * (Real.exp (2 * h + cw) * sideF C q m' (j + h)) := by
    unfold DiscreteBuilder23.testScaleD
    rw [hwc, hwr]
    cases q
    · have e1 : C.c * Real.exp (-W j ω) ≤ Real.exp (2 * h + cw) * sideA C m' := by
        unfold sideA
        calc C.c * Real.exp (-W j ω) ≤ C.c * (Real.exp (2 * h + cw) * Real.exp (-(m' : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ C.hc.le
              rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
          _ = _ := by ring
      have e2 := mul_pos (Real.exp_pos (2 * h + cw)) (sideA_pos C m')
      simp only [κQ, sideF]; simp; linarith
    · have e1 := hrat rfl
      have e2 : C.cr * Real.exp (-(j : ℝ)) ≤
          Real.exp (2 * h + cw) * (C.cr * Real.exp (-((j + h : ℕ) : ℝ))) := by
        calc _ ≤ C.cr * (Real.exp (2 * h + cw) * Real.exp (-((j + h : ℕ) : ℝ))) := by
              refine mul_le_mul_of_nonneg_left ?_ C.hcr.le
              rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
              push_cast; linarith
          _ = _ := by ring
      simp only [κQ, sideF, ite_true, one_mul]; linarith
  refine h1.trans ?_
  calc 2 * (Real.exp (2 * h + cw) * sideF C q m' (j + h))
      = 2 * Real.exp cw * Real.exp (2 * h) * (1 * sideF C q m' (j + h)) := by
        rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- **and in the absolute plane** -/
lemma scale_le_abs {W : ℕ → unitAreaLocus A → ℝ} {Tp : TestPar} (hwc : Tp.c = C.c) {κ₂ : ℝ}
    (hκ : 0 ≤ κ₂) {N j h : ℕ} {ω : unitAreaLocus A} {m' : ℤ} {cw Cz : ℝ}
    (hCz : 1 ≤ Cz) (hst : (m' : ℝ) ≤ W j ω + 2 * h + cw) :
    ρsAbs W Tp κ₂ N j ω ≤ κ₂ * Real.exp cw * Real.exp (2 * h) * (Cz * sideA C m') := by
  have hs := sideA_pos C m'
  have h1 : Tp.c * Real.exp (-W j ω) ≤ Real.exp (2 * h + cw) * sideA C m' := by
    unfold sideA
    rw [hwc]
    calc C.c * Real.exp (-W j ω) ≤ C.c * (Real.exp (2 * h + cw) * Real.exp (-(m' : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ C.hc.le
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ = _ := by ring
  unfold ρsAbs
  calc κ₂ * (Tp.c * Real.exp (-W j ω)) ≤ κ₂ * (Real.exp (2 * h + cw) * sideA C m') :=
        mul_le_mul_of_nonneg_left h1 hκ
    _ = κ₂ * Real.exp cw * Real.exp (2 * h) * (1 * sideA C m') := by rw [Real.exp_add]; ring
    _ ≤ _ := by gcongr

/-- **the main term in the full plane if `Q ≠ 0`** (tex 3885–3894): "The absolute increment costs
`O(cD_j)`
in the full graph … As `A` fixes `K`, the full gap is `O(e^{-h} t_*)`", `t_* = c_r e^{-j}`, with
"the ratio
of fine to coarse width below `e^{-10h}`" (used here: below `e^{-h}`).  `v = H_* x` is the increment
at the
bounded vector `x`, `|F c| ≤ R_b` -/
theorem main_full {h : ℕ} {Tp : TestPar} {Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)} {κ₂ : ℝ}
    {W : ℕ → unitAreaLocus A → ℝ} (L : IncLip G hd P h C Ret Sc κ₂ (κQ q)) (hq : q = true)
    (hwc : Tp.c = C.c) (hwr : Tp.cr = κQ q * C.cr) {N j : ℕ} {ω : unitAreaLocus A}
    (h1 : ω ∈ Ret N j) (h2 : ω ∈ Ret N (j + h)) {a : ℕ × P.𝒜} (ha : a ∈ Sc N j ω) {m : ℤ}
    (hm : W j ω - m < 2)
    (hp : cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc a) =
      cellZ (C.c * Real.exp (-(m : ℝ))) (C.pc (PlaqueAtlasT.earlyPt P j ω).1))
    (hg : cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc a) =
      cellZ (C.cr * Real.exp (-(j : ℝ))) (C.gc (PlaqueAtlasT.earlyPt P j ω).1))
    (hup : ∀ v, eucl (blockMat G hd h j ω *ᵥ v) ≤ K.C * Real.exp h * eucl v)
    (hrat : C.c * Real.exp (-W j ω) ≤ Real.exp (-(h : ℝ)) * (C.cr * Real.exp (-(j : ℝ))))
    {Rb c₁ : ℝ} (hc₁ : 0 ≤ c₁) {c : Fin (p + 1) → ℝ}
    (hx : eucl (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c) ≤ Rb) (E : Submodule ℝ (Fin K.d
        → ℝ)) :
    Real.exp (-(h : ℝ)) * c₁ * distTo E (blockMat G hd h j ω *ᵥ
        (gIncLK G P hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ c)) ≤
      c₁ * (L.CL * Real.exp 2 * Rb * (2 + (1 + K.C) * entrySum (absK G hd))) *
        (C.cr * Real.exp (-((j + h : ℕ) : ℝ))) := by
  set v := gIncLK G P hd (PlaqueAtlasT.earlyPt P j ω).1 a *ᵥ c with hv
  set u := absK G hd *ᵥ v with hu
  set D := C.cr * Real.exp (-(j : ℝ)) with hD
  have hD0 : 0 < D := mul_pos C.hcr (Real.exp_pos _)
  have hs := Sat11Row.entrySum_nonneg' (absK G hd)
  set s := entrySum (absK G hd)
  have hCL := L.hCL
  have hK := K.hC
  have hRb : 0 ≤ Rb := (eucl_nonneg _).trans hx
  have hee : 0 < Real.exp (-(h : ℝ)) := Real.exp_pos _
  have he1 : Real.exp (-(h : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by simp)
  have hrat1 : C.c * Real.exp (-W j ω) ≤ D := hrat.trans (mul_le_of_le_one_left hD0.le he1)
  have hκ1 : κQ q = 1 := by rw [hq]; rfl
  have e1 : eucl v ≤ L.CL * Real.exp 2 * (2 * D) * Rb := by
    refine (L.hH (W := W) (Tp := Tp) (κQ_nonneg _) hwc.ge hwr.ge h1 h2 ha hm hp hg c).trans ?_
    have h3 : DiscreteBuilder23.testScaleD W Tp N j ω ≤ 2 * D := by
      unfold DiscreteBuilder23.testScaleD
      rw [hwc, hwr, hκ1, one_mul]; linarith
    have h4 : 0 ≤ DiscreteBuilder23.testScaleD W Tp N j ω := by
      unfold DiscreteBuilder23.testScaleD
      rw [hwc, hwr, hκ1, one_mul]
      exact add_nonneg (mul_pos C.hc (Real.exp_pos _)).le hD0.le
    have h5 := eucl_nonneg (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c)
    gcongr
  have e2 : eucl u ≤ L.CL * Real.exp 2 * (Real.exp (-(h : ℝ)) * D) * (s * Rb) := by
    refine (L.hHu h1 h2 ha hm hp c).trans ?_
    have h3 : eucl (absK G hd *ᵥ (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c)) ≤ s * Rb :=
      (eucl_mulVec_le _ _).trans (mul_le_mul_of_nonneg_left hx hs)
    have h4 := eucl_nonneg (absK G hd *ᵥ (coneMatK G P hd (PlaqueAtlasT.earlyPt P j ω).1 *ᵥ c))
    have h5 := (mul_pos C.hc (Real.exp_pos (-W j ω))).le
    gcongr
  have e3 : blockMat G hd h j ω *ᵥ v = v + -u + blockMat G hd h j ω *ᵥ u := by
    have h3 : absK G hd *ᵥ (v - u) = 0 := by rw [Matrix.mulVec_sub, hu, absK_idem, sub_self]
    have h4 := blockMat_fix G hd h j ω h3
    rw [Matrix.mulVec_sub, sub_eq_iff_eq_add] at h4
    rw [h4]; abel
  have e4 : eucl (-u) = eucl u := by rw [eucl_eq_norm, eucl_eq_norm, WithLp.toLp_neg, norm_neg]
  have e5 : distTo E (blockMat G hd h j ω *ᵥ v) ≤
      eucl v + eucl u + K.C * Real.exp h * eucl u := by
    refine (distTo_le_eucl _ _).trans ?_
    rw [e3]
    refine (eucl_add_le _ _).trans (add_le_add ((eucl_add_le _ _).trans (by rw [e4])) (hup u))
  have he : Real.exp (h : ℝ) * Real.exp (-(h : ℝ)) = 1 := by rw [← Real.exp_add]; simp
  have hu0 := eucl_nonneg u
  have e6 : eucl v + eucl u + K.C * Real.exp h * eucl u ≤
      L.CL * Real.exp 2 * Rb * (2 + (1 + K.C) * s) * D := by
    have h3 : eucl u ≤ L.CL * Real.exp 2 * D * (s * Rb) := by
      refine e2.trans ?_
      have : Real.exp (-(h : ℝ)) * D ≤ D := mul_le_of_le_one_left hD0.le he1
      gcongr
    have h4 : K.C * Real.exp h * eucl u ≤ K.C * (L.CL * Real.exp 2 * D * (s * Rb)) := by
      calc K.C * Real.exp h * eucl u ≤
            K.C * Real.exp h * (L.CL * Real.exp 2 * (Real.exp (-(h : ℝ)) * D) * (s * Rb)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg hK (Real.exp_pos _).le)
        _ = K.C * (Real.exp h * Real.exp (-(h : ℝ))) * (L.CL * Real.exp 2 * D * (s * Rb)) := by ring
        _ = _ := by rw [he, mul_one]
    calc _ ≤ L.CL * Real.exp 2 * (2 * D) * Rb + L.CL * Real.exp 2 * D * (s * Rb) +
          K.C * (L.CL * Real.exp 2 * D * (s * Rb)) := add_le_add (add_le_add e1 h3) h4
      _ = _ := by ring
  have e7 : Real.exp (-(h : ℝ)) * D = C.cr * Real.exp (-((j + h : ℕ) : ℝ)) := by
    rw [hD, show -((j + h : ℕ) : ℝ) = -(h : ℝ) + -(j : ℝ) by push_cast; ring, Real.exp_add]; ring
  calc _ ≤ Real.exp (-(h : ℝ)) * c₁ * (L.CL * Real.exp 2 * Rb * (2 + (1 + K.C) * s) * D) :=
        mul_le_mul_of_nonneg_left (e5.trans e6) (mul_nonneg hee.le hc₁)
    _ = c₁ * (L.CL * Real.exp 2 * Rb * (2 + (1 + K.C) * s)) * (Real.exp (-(h : ℝ)) * D) := by ring
    _ = _ := by rw [e7]

/-- the ratio of the widths at a late visit, for the depth and for the integer of the message -/
lemma ratio_le (C : CodeIn P) {W D : ℝ} {h : ℕ} {m : ℤ} (hm : W - m < 2)
    (hr : Real.exp (h + 2) * (C.c * Real.exp (-W)) ≤ D) :
    sideA C m ≤ D ∧ C.c * Real.exp (-W) ≤ Real.exp (-(h : ℝ)) * D ∧ C.c * Real.exp (-W) ≤ D := by
  have hx := (mul_pos C.hc (Real.exp_pos (-W))).le
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  refine ⟨((side_le C.hc.le hm).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (by linarith)) hx)).trans hr, ?_,
    (le_mul_of_one_le_left hx (Real.one_le_exp (by linarith))).trans hr⟩
  calc C.c * Real.exp (-W) ≤ Real.exp 2 * (C.c * Real.exp (-W)) :=
        le_mul_of_one_le_left hx (Real.one_le_exp (by norm_num))
    _ = Real.exp (-(h : ℝ)) * (Real.exp (h + 2) * (C.c * Real.exp (-W))) := by
        have e : Real.exp 2 = Real.exp (-(h : ℝ)) * Real.exp (h + 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [e]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le

/-- the chart norms as bounds of the block matrix -/
lemma eucl_of_norm {B : Matrix (Fin K.d) (Fin K.d) ℝ} {l : ℕ}
    (hN : ∀ v : Fin K.d → ℝ, nsq v ≤ K.C ^ 2 * nsq ((Real.exp l • B) *ᵥ v) ∧
      nsq ((Real.exp l • B) *ᵥ v) ≤ (K.C * Real.exp (2 * l)) ^ 2 * nsq v) :
    (∀ v, eucl (B *ᵥ v) ≤ K.C * Real.exp l * eucl v) ∧
      ∀ v, eucl v ≤ K.C * Real.exp l * eucl (B *ᵥ v) := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · have h1 := eucl_le_of_nsq (mul_nonneg K.hC (Real.exp_pos _).le) (hN v).2
    rw [Matrix.smul_mulVec, eucl_smul7, abs_of_pos (Real.exp_pos _)] at h1
    have e2 : K.C * Real.exp (2 * l) = Real.exp l * (K.C * Real.exp l) := by
      rw [show (2 : ℝ) * l = l + l by ring, Real.exp_add]; ring
    rw [e2, mul_assoc] at h1
    exact le_of_mul_le_mul_left h1 (Real.exp_pos _)
  · have h1 := eucl_le_of_nsq K.hC (hN v).1
    rw [Matrix.smul_mulVec, eucl_smul7, abs_of_pos (Real.exp_pos _)] at h1
    linarith

end Sat12Disc
end RationalBilliards
