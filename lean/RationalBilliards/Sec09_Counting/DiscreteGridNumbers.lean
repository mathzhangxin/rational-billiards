/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec08_Matching.PlaquePlaneContents
import RationalBilliards.Sec09_Counting.GridOfMessages
import RationalBilliards.Sec09_Counting.IncrementsOfMessageCode

/-!
# The numbers of the grid of the discrete stage

`exists_gridNum`: the constants can be chosen in the order of tex 4053–4070: "First fix `B`, and
the exponent of the polynomial overhead … Next choose the compact bounds and coarse patches … Then
choose `h`". With them all estimates of the grid of Section 9 hold (`std_all`).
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
  [hS : IsAbelianStratum g κ A] {𝔐 : SurfaceModel g κ A} {μ : Measure (unitAreaLocus A)}
  (I : StratumInputs 𝔐 μ) {K : DiscreteConstants} (hd : K.d = I.G.V.dV)

/-- the number of the coordinates of the fine cells -/
def nG (K : DiscreteConstants) : ℕ := K.d * K.d + K.d * K.d

/-- the constant of the counts of the next keys: patches, coarse first-row cells, selected patches,
remainders (tex 3903–3911) -/
noncomputable def cKey (K : DiscreteConstants) (p : ℕ) (cW δ : ℝ) (Np Kp Nt : ℕ) : ℝ :=
  (2 * cW + 7) * ((Np * (Fintype.card (Fin p → Fin (⌈1 / δ⌉.toNat + 1)) *
    ((Kp + 1) * (3 * (2 * Fintype.card (Rst K Nt)))))) : ℕ)

/-- the radius of the occupied cells across a gap (tex 3931–3933) -/
noncomputable def rGap (cw : ℝ) : ℝ :=
  2 + 4 * (K.C ^ 2 + cAbs I.G hd K.C ^ 2) * (2 * Ldd K) * Real.exp cw

/-- the radius of the successor cells (tex 3896–3900) -/
noncomputable def rNext (q : Bool) (Rb κ₂ cw : ℝ) : ℝ :=
  max 0 (max
    (4 * (2 * (cMainF (I := I) hd q Rb (CLs K I.G.V κ₂) cw +
      cRow I.G hd Rb * K.C * Rb * (2 * Real.exp cw) + K.C ^ 2 * (2 * Real.exp cw))))
    (4 * (2 * (cMain (I := I) hd Rb (CLs K I.G.V κ₂) cw + cRow I.G hd Rb * cAbs I.G hd K.C *
      (entrySum (absK I.G hd) * Rb) * (κ₂ * Real.exp cw) +
      cAbs I.G hd K.C ^ 2 * (κ₂ * Real.exp cw)))))

/-- the constant `c_l` of the plane frames -/
noncomputable def clS (K : DiscreteConstants) (Rb : ℝ) : ℝ := K.C₀ / (2 * (Rb + 1))

/-- **The numbers of the grid** (C; tex 4053–4070), see the head of the file.  `UseFr`: `k < 2n` -/
structure GridNum (q : Bool) (UseFr : Prop) (p h jl₀ Np Kp Nt : ℕ) (cW Rb κ₂ ρ Wl c cr δ γ : ℝ) :
    Prop where
  /-- (C) the bound of the lifts can be enlarged -/
  hκ : 1 ≤ κ₂
  /-- (C) small patches (tex 2841–2842, 3063) -/
  hs : PatchSmall K I.G.V κ₂ ρ
  /-- (C) small patches of the second row -/
  hρ : Sat11Row.CxR I.G hd Rb * (I.G.V.dV * ρ) ≤ 1 / 2
  /-- (C) "First fix `B`" (tex 4053) -/
  hB : 4 * (nG K : ℝ) + 2 * K.d ≤ K.B
  /-- (C) the constants of the gaps and of the next cells (tex 4062–4063) -/
  hCgap : cKey K p cW δ Np Kp Nt * (2 * rGap I hd (cW + 2) + 2) ^ nG K *
    (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * (K.C + 1) ^ K.d) ≤ K.Cgap
  /-- (C) -/
  hCrest : cKey K p cW δ Np Kp Nt * (2 * (rNext I hd q Rb κ₂ (cW + 2) + 1) + 2) ^ nG K ≤ K.Crest
  /-- (C) `h` large (tex 3795–3822) -/
  hh : UseFr → 0 < K.C₀ ∧
    2 * (max 1 K.C) ^ 2 * clS K Rb * K.ρb * Real.exp (-(2 * h)) ≤ 1
  /-- (C) `h` large, at `k = 2n` (tex 3816–3822) -/
  hh' : ¬ UseFr → 4 * Real.exp (-(6 * h)) / (1 / 2) ≤ K.C₀ * K.ρb * Real.exp (-(4 * h)) ∧
    2 * (max 1 (K.C * Real.exp h)) ^ 2 *
      (Real.exp (-(6 * h)) / Sat11Row.d0R I.G hd Rb (1 / 2)) ≤ 1 ∧
    Rb / Sat11Row.d0R I.G hd Rb (1 / 2) ≤ K.KJ * Real.exp (γ * h)
  /-- (C) late visits (tex 3845–3846, 4068) -/
  hl₁ : K.C ^ 2 * Real.exp (2 * h) * (CLs K I.G.V κ₂ * Real.exp 2) *
    (c * Real.exp (-Wl) + κQ q * cr * Real.exp (-(jl₀ : ℝ))) ≤ 1 / 2
  /-- (C) late visits, the absolute plane -/
  hl₂ : cAbs I.G hd K.C ^ 2 * Real.exp (2 * h) * (CLs K I.G.V κ₂ * Real.exp 2) *
    (κ₂ * (c * Real.exp (-Wl))) ≤ 1 / 2
  /-- (C) late visits, the plane frames -/
  hl₃ : UseFr → Ldd K * (c * Real.exp (2 - Wl) + κQ q * (cr * Real.exp (-(jl₀ : ℝ)))) ≤
    clS K Rb * K.ρb * Real.exp (-(4 * h))

/-! ## The numbers exist -/

lemma tendsto_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun h : ℕ => Real.exp (-(a * h))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)

/-- the inequalities for large `h` -/
theorem eventually_hh {Rb γ : ℝ} (hγ : 0 < γ) (hC₀ : 0 < K.C₀) :
    ∀ᶠ h : ℕ in atTop,
      2 * (max 1 K.C) ^ 2 * clS K Rb * K.ρb * Real.exp (-(2 * h)) ≤ 1 ∧
      4 * Real.exp (-(6 * h)) / (1 / 2) ≤ K.C₀ * K.ρb * Real.exp (-(4 * h)) ∧
      2 * (max 1 (K.C * Real.exp h)) ^ 2 *
        (Real.exp (-(6 * h)) / Sat11Row.d0R I.G hd Rb (1 / 2)) ≤ 1 ∧
      Rb / Sat11Row.d0R I.G hd Rb (1 / 2) ≤ K.KJ * Real.exp (γ * h) := by
  have t := tendsto_exp_neg_mul (a := 2) (by norm_num)
  have hd0 : 0 < Sat11Row.d0R I.G hd Rb (1 / 2) := by
    have := Sat11Row.CxR_nonneg (G := I.G) (hd := hd) Rb
    unfold Sat11Row.d0R; positivity
  have ev : ∀ M : ℝ, ∀ {b : ℝ}, 0 < b → ∀ᶠ h : ℕ in atTop, M * Real.exp (-(2 * (h : ℝ))) ≤ b :=
    fun M b hb => by
      have h1 := t.const_mul M
      rw [mul_zero] at h1
      exact h1.eventually_le_const hb
  have hρ := K.hρb
  have hCρ : 0 < K.C₀ * K.ρb := mul_pos hC₀ hρ
  have e4 : Tendsto (fun h : ℕ => K.KJ * Real.exp (γ * h)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hγ)).const_mul_atTop
      K.hKJ
  filter_upwards [ev (2 * (max 1 K.C) ^ 2 * clS K Rb * K.ρb) one_pos, ev 8 hCρ,
    ev (2 * (1 + K.C) ^ 2 / Sat11Row.d0R I.G hd Rb (1 / 2)) one_pos,
    e4.eventually_ge_atTop (Rb / Sat11Row.d0R I.G hd Rb (1 / 2))] with h h1 h2 h3 h4
  have hh0 : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  refine ⟨h1, ?_, ?_, h4⟩
  · have e : Real.exp (-(6 * (h : ℝ))) = Real.exp (-(2 * h)) * Real.exp (-(4 * h)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(4 * (h : ℝ)))).le
    linarith
  · have hC := K.hC
    have a1 : max 1 (K.C * Real.exp h) ≤ (1 + K.C) * Real.exp h := by
      have h5 : (1 : ℝ) ≤ Real.exp h := Real.one_le_exp hh0
      refine max_le ?_ ?_ <;> nlinarith
    have a2 : (max 1 (K.C * Real.exp h)) ^ 2 ≤ ((1 + K.C) * Real.exp h) ^ 2 :=
      pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) a1 2
    have a3 : Real.exp (h : ℝ) ^ 2 * Real.exp (-(6 * h)) ≤ Real.exp (-(2 * h)) := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by push_cast; linarith)
    calc _ ≤ 2 * ((1 + K.C) * Real.exp h) ^ 2 *
          (Real.exp (-(6 * h)) / Sat11Row.d0R I.G hd Rb (1 / 2)) := by gcongr
      _ = 2 * (1 + K.C) ^ 2 / Sat11Row.d0R I.G hd Rb (1 / 2) *
          (Real.exp (h : ℝ) ^ 2 * Real.exp (-(6 * h))) := by ring
      _ ≤ 2 * (1 + K.C) ^ 2 / Sat11Row.d0R I.G hd Rb (1 / 2) * Real.exp (-(2 * h)) := by gcongr
      _ ≤ 1 := h3

/-- a linear combination of `e^{-W}` and `e^{-j}` is small for large `W`, `j` -/
lemma exists_late (M₁ M₂ : ℝ) {b : ℝ} (hb : 0 < b) :
    ∃ (W₀ : ℝ) (j₀ : ℕ), ∀ W, W₀ ≤ W → ∀ j : ℕ, j₀ ≤ j →
      M₁ * Real.exp (-W) + M₂ * Real.exp (-(j : ℝ)) ≤ b := by
  have t := Real.tendsto_exp_neg_atTop_nhds_zero
  have h1 : ∀ᶠ W : ℝ in atTop, M₁ * Real.exp (-W) ≤ b / 2 := by
    have := t.const_mul M₁
    rw [mul_zero] at this
    exact this.eventually_le_const (by linarith)
  have h2 : ∀ᶠ j : ℕ in atTop, M₂ * Real.exp (-(j : ℝ)) ≤ b / 2 := by
    have := (t.comp tendsto_natCast_atTop_atTop).const_mul M₂
    rw [mul_zero] at this
    exact this.eventually_le_const (by linarith)
  obtain ⟨W₀, hW⟩ := eventually_atTop.1 h1
  obtain ⟨j₀, hj⟩ := eventually_atTop.1 h2
  exact ⟨W₀, j₀, fun W h W' h' => by linarith [hW W h, hj W' h']⟩

/-- **The numbers of the grid exist, in the order of the paper** (tex 4053–4070): the numbers of the
first stage are arbitrary, `ρ` is small against them, `B, C_gap, C_rest` large, then `h` large,
then, for all widths, `W_l` and the first late visit large -/
theorem exists_gridNum {q : Bool} {UseFr : Prop} {p : ℕ} {Rb cW κ₂ γ : ℝ} (hRb : 0 ≤ Rb)
    (hκ : 1 ≤ κ₂) (hγ : 0 < γ) (hC₀ : 0 < K.C₀) {ρ : ℝ} (hs : PatchSmall K I.G.V κ₂ ρ)
    (hρ : Sat11Row.CxR I.G hd Rb * (I.G.V.dV * ρ) ≤ 1 / 2) {Np Kp Nt : ℕ} {δ : ℝ}
    (hB : 4 * (nG K : ℝ) + 2 * K.d ≤ K.B)
    (hCgap : cKey K p cW δ Np Kp Nt * (2 * rGap I hd (cW + 2) + 2) ^ nG K *
      (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * (K.C + 1) ^ K.d) ≤ K.Cgap)
    (hCrest : cKey K p cW δ Np Kp Nt * (2 * (rNext I hd q Rb κ₂ (cW + 2) + 1) + 2) ^ nG K ≤
      K.Crest) :
    ∀ᶠ h : ℕ in atTop, ∀ c cr : ℝ, 0 < c → 0 < cr → ∃ (W₀ : ℝ) (j₀ : ℕ), ∀ Wl, W₀ ≤ Wl →
      ∀ jl₀ : ℕ, j₀ ≤ jl₀ → GridNum I hd q UseFr p h jl₀ Np Kp Nt cW Rb κ₂ ρ Wl c cr δ γ := by
  filter_upwards [eventually_hh I hd (Rb := Rb) hγ hC₀] with h hh c cr hc hcr
  have hCL := CLs_nonneg K I.G.V (zero_le_one.trans hκ)
  have hκ0 := zero_le_one.trans hκ
  have hL := Ldd_nonneg K
  have hκQ := κQ_nonneg q
  have hcl : 0 < clS K Rb := by unfold clS; positivity
  have hρb := K.hρb
  obtain ⟨W₁, j₁, h₁⟩ := exists_late (b := 1 / 2)
    (M₁ := K.C ^ 2 * Real.exp (2 * h) * (CLs K I.G.V κ₂ * Real.exp 2) * c)
    (M₂ := K.C ^ 2 * Real.exp (2 * h) * (CLs K I.G.V κ₂ * Real.exp 2) * (κQ q * cr))
    (by norm_num)
  obtain ⟨W₂, j₂, h₂⟩ := exists_late (b := 1 / 2)
    (M₁ := cAbs I.G hd K.C ^ 2 * Real.exp (2 * h) * (CLs K I.G.V κ₂ * Real.exp 2) * (κ₂ * c))
    (M₂ := 0) (by norm_num)
  obtain ⟨W₃, j₃, h₃⟩ := exists_late (b := clS K Rb * K.ρb * Real.exp (-(4 * h)))
    (M₁ := Ldd K * (c * Real.exp 2)) (M₂ := Ldd K * (κQ q * cr))
    (by positivity)
  refine ⟨max W₁ (max W₂ W₃), max j₁ (max j₂ j₃), fun Wl hW jl₀ hj => ?_⟩
  have w1 := (le_max_left _ _).trans hW
  have w2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hW
  have w3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hW
  have k1 := (le_max_left _ _).trans hj
  have k2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hj
  have k3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hj
  exact
  { hκ := hκ
    hs := hs
    hρ := hρ
    hB := hB
    hCgap := hCgap
    hCrest := hCrest
    hh := fun _ => ⟨hC₀, hh.1⟩
    hh' := fun _ => hh.2
    hl₁ := le_trans (le_of_eq (by ring)) (h₁ Wl w1 jl₀ k1)
    hl₂ := le_trans (le_of_eq (by ring)) (h₂ Wl w2 jl₀ k2)
    hl₃ := fun _ => le_trans (le_of_eq (by
        rw [show (2 : ℝ) - Wl = 2 + -Wl by ring, Real.exp_add]; ring))
      (h₃ Wl w3 jl₀ k3) }

/-! ## The grid inputs -/

variable {I hd}
variable {Wf : I.G.Cmp → Submodule ℝ (Fin (I.G.V.dV - 1) → ℝ)} {p : ℕ} {P : PlaqueAtlas I.G Wf p}

/-- the Euclidean norm from the coordinates -/
lemma eucl_le_card {n : ℕ} {v : Fin n → ℝ} {t : ℝ} (h : ∀ k, |v k| ≤ t) : eucl v ≤ n * t := by
  have h1 : eucl v ≤ ∑ k, |v k| := by
    rw [eucl_eq_norm, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
    simp_rw [Real.norm_eq_abs]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  refine h1.trans ((Finset.sum_le_sum fun k _ => h k).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **All grid inputs of a discrete stage, proved** (tex 3063–3083, 3600–3610, 3778–3935): `C` is
the
constructed code `stdCode`; `S` the skeleton, `M` its messages at the retained visits `Ret`, `Sc`
the partners in the matching cell (same patch index, same ergodic label), `Good`, `GoodR ζ` the
candidates; `hR`: what is known at a retained visit, `hG` at a used label. -/
theorem std_all {q : Bool} {UseFr : Prop} {LC : GeomAtlas.LabelCode (unitAreaLocus A)}
    {lbl : ℕ × P.𝒜 → Measure (unitAreaLocus A)} {hlbl : Measurable lbl} {pix : ℕ × P.𝒜 → ℕ}
    {hpix : Measurable pix} {c cr δ : ℝ} {hc : 0 < c} {hcr : 0 < cr} {hδ : 0 < δ}
    {C : CodeIn P} (hC : C = stdCode I.G P hd q LC hlbl hpix hc hcr hδ)
    {𝒢 : Set (ℕ × P.𝒜)} {T : Measure (unitAreaLocus A) → Submodule ℝ (Fin I.G.V.dV → ℝ)}
    {pG : P.𝒜 → ℕ} {h jl₀ Np Kp Nt : ℕ} {cW Rb κ₂ ρ Wl γ : ℝ}
    (hN : GridNum I hd q UseFr p h jl₀ Np Kp Nt cW Rb κ₂ ρ Wl C.c C.cr C.δ γ)
    (hP : PixOK I.G P hd pG 𝒢 Rb ρ pix) (hNp : ∀ a, pix a < Np) (hNt : 0 < Nt)
    (hG : ∀ a ∈ 𝒢, LabOK I.G P C.lblR T a) (hRb : 0 ≤ Rb)
    {p₀ : ℝ} (S : Skeleton K p₀) (u : S.Msg → ℤ × (C.Cell × ℕ))
    (hu : ∀ N j ω, ω ∈ S.Ret N j → ∃ a, MsgForm C Kp Nt j a (u (S.msg N j ω)))
    {Ret : ℕ → ℕ → Set (unitAreaLocus A)} {Sc : ℕ → ℕ → unitAreaLocus A → Set (ℕ × P.𝒜)}
    {M : ℕ → ℕ → unitAreaLocus A → S.Msg}
    (hM : ∀ N j ω, ω ∈ Ret N j →
      MsgForm C Kp Nt j (PlaqueAtlasT.earlyPt P j ω).1 (u (M N j ω)))
    (hR : ∀ N j ω, ω ∈ Ret N j → SrcOK I.G P 𝒢 C.lblR T Rb κ₂ (PlaqueAtlasT.earlyPt P j ω).1)
    (hSc : ∀ N j ω, ω ∈ Ret N j → ∀ a ∈ Sc N j ω,
      C.pidx a = C.pidx (PlaqueAtlasT.earlyPt P j ω).1 ∧
      C.lblR a = C.lblR (PlaqueAtlasT.earlyPt P j ω).1)
    (k₂ : ℕ) {tc tcr : ℝ} (htc : tc = C.c) (htcr : tcr = κQ q * C.cr) {jl : ℕ} (hjl : jl₀ ≤ jl)
    {Good : ℕ → ℕ → unitAreaLocus A → Prop} {ι : Type}
    {GoodR : ι → ℕ → ℕ → unitAreaLocus A → Prop}
    (hGR : ∀ ζ N j ω, GoodR ζ N j ω → ω ∈ Ret N j) :
    ∃ (Gl : GridLow S h C Kp u) (Rn : ℝ), 0 ≤ Rn ∧
      (∃ Ab : Sat7DiscAbs.AbsLow I.G P Ret h Sc k₂,
        ∃ Li : IncLip I.G hd P h C Ret Sc Ab.κ₂ (κQ q),
        ∃ Pc : PlaneCode hd C q Ret (fun N j ω => (u (M N j ω)).1)
          (fun N j ω => Gl.z (u (M N j ω))),
          NearNum (I := I) (P := P) hd Ret Sc h q Ab.κ₂ Li.CL Rb (cW + 2)
            (tc * Real.exp (-Wl) + tcr * Real.exp (-(jl : ℝ))) (Ab.κ₂ * (tc * Real.exp (-Wl))) Rn ∧
          (UseFr → Nonempty (PlaneLowC (K := K) I.G P h Good C Wl jl Rb Pc.Lp (κQ q))) ∧
          Gl.Ck cW * (2 * Pc.Rg (cW + 2) + 2) ^ Gl.n *
            (2 ^ K.d * (2 * (K.C₀ + K.C * K.a₀) / K.a₀) ^ K.d * (K.C + 1) ^ K.d) ≤ K.Cgap) ∧
      (∀ N j ω, ω ∈ Ret N j → ∀ a, C.pidx a = C.pidx (PlaqueAtlasT.earlyPt P j ω).1 →
        IsUnit (annL I.G.V (labFrame I.G P (PlaqueAtlasT.earlyPt P j ω).1)
          (labFrame I.G P a)).det) ∧
      (¬ UseFr → ∀ ζ, Nonempty (RowNum I P hd h C γ Rb (GoodR ζ))) ∧
      4 * (Gl.n : ℝ) + 2 * K.d ≤ K.B ∧
      Gl.Ck cW * (2 * (Rn + 1) + 2) ^ Gl.n ≤ K.Crest := by
  subst hC
  have hκ0 := zero_le_one.trans hN.hκ
  have hCL := CLs_nonneg K I.G.V hκ0
  have hjl' : Real.exp (-(jl : ℝ)) ≤ Real.exp (-(jl₀ : ℝ)) :=
    Real.exp_le_exp.2 (neg_le_neg (Nat.cast_le.2 hjl))
  have hκcr : 0 ≤ κQ q * cr := mul_nonneg (κQ_nonneg q) hcr.le
  have htc' : tc = c := htc
  have htcr' : tcr = κQ q * cr := htcr
  refine ⟨std_gridLow S h hNt hNp u hu, rNext I hd q Rb κ₂ (cW + 2), le_max_left _ _,
    ⟨std_absLow hP hG hκ0 hR hSc k₂,
      std_incLip hP hG hN.hκ hN.hs hR (fun N j ω h a ha => (hSc N j ω h a ha).1),
      stdCode_planeCode (x := fun N j ω => u (M N j ω))
        (fun N j ω hω => ⟨(hM N j ω hω).2.1, (hM N j ω hω).2.2.1⟩), ?_, ?_, hN.hCgap⟩,
    fun N j ω hω a ha => std_htr hP hG hκ0 hN.hs (hR N j ω hω) ha.symm, ?_, hN.hB, hN.hCrest⟩
  · exact
    { hcP := fun N j ω h1 _ a ha =>
        (hG a (hP.hcl _ _ (hSc N j ω h1 a ha).1.symm (hR N j ω h1).mem (hR N j ω h1).row).1).1
      hlate₁ := by
        rw [htc', htcr']
        refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) hN.hl₁
        · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hjl' hκcr)
        · show 0 ≤ K.C ^ 2 * Real.exp (2 * h) * (CLs K I.G.V κ₂ * Real.exp 2)
          positivity
      hlate₂ := by
        rw [htc']
        exact hN.hl₂
      hRn₁ := (le_max_left _ _).trans (le_max_right _ _)
      hRn₂ := (le_max_right _ _).trans (le_max_right _ _) }
  · intro hU
    obtain ⟨hC₀, h1⟩ := hN.hh hU
    exact ⟨
    { cl := clS K Rb
      hcl0 := by unfold clS; positivity
      hnum := by
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (Ldd_nonneg K)) (hN.hl₃ hU)
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hjl' hcr.le) (κQ_nonneg q))
      hcl := by
        unfold clS
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      hh := h1 }⟩
  · intro hU ζ
    obtain ⟨h1, h2, h3⟩ := hN.hh' hU
    exact ⟨
    { ρy := I.G.V.dV * ρ
      hpatch := fun N j ω a hω ha => by
        have h4 := hR N j ω (hGR ζ N j ω hω)
        have h5 := (hP.hcl _ a (Eq.symm ha) h4.mem h4.row).2.2.2
        refine eucl_le_card fun k => ?_
        rw [Pi.sub_apply, abs_sub_comm]
        exact h5 k
      hρy := hN.hρ
      hrowC := h1
      hg := h2
      hJ := h3 }⟩

end Sat15Disc
end RationalBilliards
