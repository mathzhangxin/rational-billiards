/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.Coding
import RationalBilliards.Sec07_Leaves.CenteredOnStratum

/-!
# The section map of Lemma 9.2 and the coordinates of a plane

The section `Ω(·, y) = 1` of a plaque, transported by a matrix, in an orthonormal chart of the
image plane (`secMap`, tex 3624–3663); the entries of the orthogonal projection as smooth
coordinates of a plane (`projCoord`), used for the cells of the planes.
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups CompactlySupported Topology

namespace RationalBilliards
namespace StageIncV3

/-- the cone space `D ≅ ℝ^{p+1}` of a plaque (coordinates `(t, z)`, `t = Ω(·, y)`) -/
abbrev Ep (p : ℕ) := EuclideanSpace ℝ (Fin (p + 1))

/-- the row space `V` with its Euclidean structure -/
abbrev Vd (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Abstract

variable {p d : ℕ}

lemma finrank_range_eq {F : Ep p →ₗ[ℝ] Vd d} (hF : Function.Injective F) :
    Module.finrank ℝ (LinearMap.range F) = p + 1 := by
  rw [LinearMap.finrank_range_of_inj hF, finrank_euclideanSpace_fin]

open Classical in
/-- **The section map of Lemma 9.2 in a fixed orthonormal target chart.**  For an injective
linear map `F : ℝ^{p+1} → V` (the transport `T` on the plane `D` of a plaque, `D` parametrized by
its cone coordinates `(t, z)`), `secMap F` is `F` followed by the coordinates of an orthonormal
basis of its image `T D`: a linear automorphism of `ℝ^{p+1}` whose determinant is the Euclidean
Jacobian of `T|_D` in the plaque normalization ("the first-row Jacobian on the section into the
terminal section", tex 3651; the fixed target chart of dimension `p + 1` built from the image
plane).  Off injective maps: the identity (never used: `hinj`). -/
noncomputable def secMap (F : Ep p →ₗ[ℝ] Vd d) : Ep p ≃L[ℝ] Ep p :=
  if hF : Function.Injective F then
    ((LinearEquiv.ofInjective F hF).trans
      ((stdOrthonormalBasis ℝ (LinearMap.range F)).reindex
        (finCongr (finrank_range_eq hF))).repr.toLinearEquiv).toContinuousLinearEquiv
  else ContinuousLinearEquiv.refl ℝ _

lemma norm_secMap {F : Ep p →ₗ[ℝ] Vd d} (hF : Function.Injective F) (e : Ep p) :
    ‖secMap F e‖ = ‖F e‖ := by
  rw [secMap, dite_eq_left_of_eq_true (eq_true hF), LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.norm_map]
  rfl

/-- the Jacobian of the section map (`|det|`; `volume.map M = |det|⁻¹ volume`) -/
noncomputable def secJac (F : Ep p →ₗ[ℝ] Vd d) : ℝ :=
  |LinearMap.det ((secMap F : Ep p ≃L[ℝ] Ep p) : Ep p →ₗ[ℝ] Ep p)|

lemma det_secMap_ne (F : Ep p →ₗ[ℝ] Vd d) :
    LinearMap.det ((secMap F : Ep p ≃L[ℝ] Ep p) : Ep p →ₗ[ℝ] Ep p) ≠ 0 :=
  ((secMap F).toLinearEquiv.isUnit_det').ne_zero

lemma secJac_pos (F : Ep p →ₗ[ℝ] Vd d) : 0 < secJac F := abs_pos.2 (det_secMap_ne F)

lemma map_secMap (F : Ep p →ₗ[ℝ] Vd d) :
    (volume : Measure (Ep p)).map (secMap F) = ENNReal.ofReal (secJac F)⁻¹ • volume := by
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (Ep p))
    (det_secMap_ne F)
  rw [secJac, ← abs_inv]
  exact h

/-- the section point with coordinate `z`: `t = 1` -/
noncomputable def cone1 (z : Fin p → ℝ) : Ep p := WithLp.toLp 2 (Fin.cons 1 z)

/-- the section coordinate of a point of the cone -/
def tailE (e : Ep p) : Fin p → ℝ := fun i => e (Fin.succ i)

lemma cone1_tailE {e : Ep p} (he : e 0 = 1) : cone1 (tailE e) = e := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [cone1, he]
  · simp [cone1, tailE]

lemma tailE_cone1 (z : Fin p → ℝ) : tailE (cone1 z) = z := by
  funext i; simp [cone1, tailE]

lemma cone1_zero (z : Fin p → ℝ) : (cone1 z) 0 = 1 := by simp [cone1]

/-- the section functional `t` -/
noncomputable def lsec (p : ℕ) : Ep p →L[ℝ] ℝ := EuclideanSpace.proj 0

/-- the section `{t = 1}` -/
def SecE (p : ℕ) : Set (Ep p) := {e | lsec p e = 1}

lemma measurableSet_SecE : MeasurableSet (SecE p) :=
  measurableSet_eq_fun (lsec p).continuous.measurable measurable_const

/-- the section volume of a region in a ball is at most the volume of the ball (the cone over
it lies in the ball): the bound `V` of `IncInputs.hUV` -/
lemma sectionMeasure_closedBall_le (l : Ep p →L[ℝ] ℝ) (R : ℝ) :
    sectionMeasure (volume : Measure (Ep p)) l (closedBall 0 R) ≤
      volume (closedBall (0 : Ep p) R) := by
  rw [sectionMeasure_apply _ _ isClosed_closedBall.measurableSet]
  refine measure_mono fun v hv => ?_
  obtain ⟨h0, h1, h2⟩ := hv
  rw [mem_closedBall, dist_zero_right] at h2 ⊢
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos h0] at h2
  have : ‖v‖ ≤ l v * R := by rwa [inv_mul_le_iff₀ h0] at h2
  have hR : 0 ≤ R := le_trans (by positivity) h2
  nlinarith

/-! ## Generic form on a skeleton -/

section Generic

open ExperimentCore DiscreteAssembly StratumDisc

variable {K : DiscreteConstants} {p₀ : ℝ} (S : Skeleton K p₀) {𝒜 : Type} [MeasurableSpace 𝒜]

/-- the section points of the retained sources of `Fs` at time `-j` with plaque label `a` -/
def hitSec (N j : ℕ) (pl : ℕ → S.X → 𝒜 × (Fin p → ℝ)) (Fs : Set S.X) (a : 𝒜) : Set (Ep p) :=
  SecE p ∩ {e | ∃ ω ∈ S.Ret N j ∩ Fs, pl j ω = (a, tailE e)}

/-- **The inputs of Lemma 9.2 on actual objects** (generic form; on the stratum `pl :=` the actual
plaque data `PlaqueAtlasT.earlyPt P`, `F := Fstr`, the actual transport `T|_D` of the pinned return
matrix on the actual plaque plane, and `lam := I.Λ ℓ`). Compared with `IncInputs`, the section
spaces, the linear maps `M`, their Jacobians `κ`, the functionals `l'`, the regions `U` and the hit
sets `H` are **defined** (`toIncInputs`: `M a T := secMap (F a T)`, `H :=` the section points of
actual retained hits with label `a` and matrix `T`). Fields:
* `ε`, `hεγ`, `hrate` (D, order of choices): "`(D_* + Λ - ε)`" with `D_* = p + 1 = dim D` and
  `ε ≤ γ` ("By (9.sectionjac) the incidence rate is `I_0 = D_* + Λ`", tex 4078–4079);
* `hinj` (G): the transport is injective on the plane ("The map using that matrix is linear and
  injective", tex 3660); on the stratum a theorem;
* `C₁`, `hJac` (E Lemma 4.2 + G): "`Jac(d^{-1}T|_{D∩y^⊥}) ≍ e^{D_*j} Jac(T|_D) ≫ exp((D_*+Λ-ε)j)`
  on retained hits, by Lemma 4.2" (tex 3652–3656; Lemma 4.2 = `lem:growth`), at every **actual**
  retained hit, for the Jacobian `secJac` of the actual section map;
* `R`, `hterm` (G): "The terminal first row lies in a bounded region of its plane" (tex 3659–3660),
  for `X = d⁻¹ T x` (`term_row_eq`: this is the actual terminal first row on the good locus);
* `cn`, `c`, `hc`, `L`, `hL`, `hdens` (G/D): "integrate first over the earlier section at a fixed
  plaque label … the section bound on the retained domain is uniform at every admissible plaque
  label. Integrate it against the conditional outer-label subprobability measure given `η`. The
  mass of this subprobability measure is at most one" (tex 3658–3673): the conditional source mass
  of any measurable set of retained sources is at most the integral over plaque labels of the
  section volume of its plaque section points, with a bounded density;
* `hCinc` (D, order of choices). -/
structure IncPinned (N : ℕ) (Irt γ lam : ℝ) (pl : ℕ → S.X → 𝒜 × (Fin p → ℝ))
    (F : 𝒜 → S.𝒯 → (Ep p →ₗ[ℝ] Vd d)) where
  ε : ℝ
  hεγ : ε ≤ γ
  hrate : Irt ≤ ((p + 1 : ℕ) : ℝ) + lam
  hinj : ∀ j, ∀ ω ∈ S.Ret N j, Function.Injective (F (pl j ω).1 (S.retMat j ω))
  C₁ : ℝ
  hC₁ : 0 < C₁
  hJac : ∀ j, ∀ ω ∈ S.Ret N j,
    Real.exp ((lam - ε) * j) ≤ C₁ * secJac (F (pl j ω).1 (S.retMat j ω))
  R : ℝ
  hterm : ∀ j, ∀ ω ∈ S.Ret N j,
    ‖(Real.exp (-(j : ℝ)))⁻¹ • F (pl j ω).1 (S.retMat j ω) (cone1 (pl j ω).2)‖ ≤ R
  cn : 𝒜 → ℝ≥0∞
  c : ℝ≥0∞
  hc : ∀ a, cn a ≤ c
  L : S.Ξ → Measure 𝒜
  hL : ∀ᵐ ζ ∂S.P, L ζ univ ≤ 1
  hdens : ∀ j, ∀ᵐ ζ ∂S.P, ∀ Fs : Set S.X, MeasurableSet Fs →
    S.ρc ζ (S.Ret N j ∩ Fs) ≤
      ∫⁻ a, cn a * sectionMeasure volume (lsec p) (hitSec S N j pl Fs a) ∂(L ζ)
  hCinc : c * volume (closedBall (0 : Ep p) R) * ENNReal.ofReal C₁ ≤ ENNReal.ofReal K.Cinc

variable {S} {N : ℕ} {Irt γ lam : ℝ} {pl : ℕ → S.X → 𝒜 × (Fin p → ℝ)}
  {F : 𝒜 → S.𝒯 → (Ep p →ₗ[ℝ] Vd d)}

/-- the retained hits of Lemma 9.2 with label `a`, matrix `t`, time `j`, terminal row in `U` -/
def IncPinned.H (D : IncPinned S N Irt γ lam pl F) (a : 𝒜) (t : S.𝒯) (j : ℕ) : Set (Ep p) :=
  hitSec S N j pl (S.retMat j ⁻¹' {t}) a ∩
    {x | (Real.exp (-(j : ℝ)))⁻¹ • secMap (F a t) x ∈ closedBall 0 D.R}

lemma IncPinned.hitSec_subset_H (D : IncPinned S N Irt γ lam pl F) (a : 𝒜) (t : S.𝒯) (j : ℕ) :
    hitSec S N j pl (S.retMat j ⁻¹' {t}) a ⊆ D.H a t j := by
  intro e he
  refine ⟨he, ?_⟩
  obtain ⟨hs, ω, ⟨hωR, hωt⟩, hω⟩ := he
  have ht : S.retMat j ω = t := hωt
  have he1 : cone1 (pl j ω).2 = e := by rw [hω]; exact cone1_tailE hs
  have ha : (pl j ω).1 = a := by rw [hω]
  have h := D.hterm j ω hωR
  rw [ht, ha, he1, norm_smul] at h
  subst ht ha
  rw [mem_ofPred_eq, mem_closedBall, dist_zero_right, norm_smul,
    norm_secMap (D.hinj j ω hωR)]
  exact h

/-- **The incidence data of Lemma 9.2 from the inputs on actual objects**. -/
noncomputable def IncPinned.toIncInputs (D : IncPinned S N Irt γ lam pl F) :
    IncInputs S N Irt γ where
  E := Ep p
  E' := Ep p
  𝒜 := 𝒜
  μ := volume
  μ' := volume
  l _ := lsec p
  Sec _ := SecE p
  hSecm _ := measurableSet_SecE
  hSec _ _ hx := hx
  cn := D.cn
  c := D.c
  hc := D.hc
  M a t := secMap (F a t)
  κ a t := ENNReal.ofReal (secJac (F a t))⁻¹
  hκ a t := map_secMap (F a t)
  l' a t j := Real.exp (-(j : ℝ)) •
    (lsec p).comp ((secMap (F a t)).symm : Ep p →L[ℝ] Ep p)
  hll a t j x := by
    change Real.exp (-(j : ℝ)) • lsec p ((secMap (F a t)).symm (secMap (F a t) x)) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul]
  U _ _ _ := closedBall 0 D.R
  hUm _ _ _ := isClosed_closedBall.measurableSet
  V := volume (closedBall (0 : Ep p) D.R)
  hUV _ _ _ := sectionMeasure_closedBall_le _ _
  H := D.H
  hH a t j := fun x hx => ⟨hx.1.1, hx.2⟩
  C₁ := D.C₁
  Λ := lam
  ε := D.ε
  hC₁ := D.hC₁.le
  hgrowth a t j := by
    rintro ⟨e, ⟨-, ω, ⟨hωR, hωt⟩, hω⟩, -⟩
    have ht : S.retMat j ω = t := hωt
    have ha : (pl j ω).1 = a := by rw [hω]
    have h := D.hJac j ω hωR
    rw [ht, ha] at h
    have hpos := secJac_pos (F a t)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_le_iff_one_le_mul₀ hpos]
    calc (1 : ℝ) = Real.exp (-((lam - D.ε) * j)) * Real.exp ((lam - D.ε) * j) := by
          rw [← Real.exp_add]; simp
      _ ≤ Real.exp (-((lam - D.ε) * j)) * (D.C₁ * secJac (F a t)) := by gcongr
      _ = D.C₁ * Real.exp (-((lam - D.ε) * j)) * secJac (F a t) := by ring
  L := D.L
  hL := D.hL
  hrep T j := by
    filter_upwards [D.hdens j] with ζ hζ
    refine (hζ _ (S.hretm j (measurableSet_singleton T))).trans (lintegral_mono fun a => ?_)
    rw [smul_apply, Measure.restrict_apply' measurableSet_SecE, smul_eq_mul]
    gcongr
    exact fun e he => ⟨D.hitSec_subset_H a T j he, he.1⟩
  hI := by
    rw [finrank_euclideanSpace_fin]
    have := D.hrate
    have := D.hεγ
    push_cast at *
    linarith
  hCinc := D.hCinc

/-- **Lemma 9.2 on actual objects**: the field `hinc` of the experiment. -/
theorem IncPinned.hinc (D : IncPinned S N Irt γ lam pl F) :
    ∀ᵐ ζ ∂S.P, ∀ (T : S.𝒯) (j : ℕ),
      S.ρc ζ (S.Ret N j ∩ S.retMat j ⁻¹' {T}) ≤
        ENNReal.ofReal (K.Cinc * Real.exp (-((Irt - γ) * j))) :=
  D.toIncInputs.hinc

end Generic

end Abstract

/-! ## Lemma 9.6 and the chart grid on actual objects (generic form) -/

section GenericGrid

open ExperimentCore DiscreteAssembly StratumDisc

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The chart grid without the two fields that the pinned coding proves** (`hret_out`,
`hout_code`, `StageCodingV3`); all other fields, their quotes and classification as in
`ChartGrid` (G: chart norms tex 3721–3723, `J ≤ (Ce^l)^{dim V}` tex 3925, radius bound tex 3795,
Convention 7.1 tex 3767–3769, scale indices tex 3910/3929, projected planes tex 3933–3937,
initial cells tex 3943–3947, terminal box tex 2848; D: keys, coordinates, meshes, message and
initialization codes).  On the pinned skeleton every field is a statement about the actual flat
matrices `A = ρ(δ)`, the actual second rows `y` and the actual messages. -/
structure ChartGridPin (S : Skeleton K p₀) (h : ℕ) where
  n : ℕ
  α : Type
  [dα : DecidableEq α]
  key : S.Msg → α
  z : S.Msg → Fin n → ℝ
  r : α → ℝ
  hr : ∀ k, 0 < r k
  hmsg_code : ∀ μ μ', key μ = key μ' → bin (r (key μ)) (z μ) = bin (r (key μ')) (z μ') → μ = μ'
  hinv : ∀ N j l ω, h ≤ l → ω ∈ S.Ret N j ∩ S.Ret N (j + l) → ∀ v : Fin K.d → ℝ,
    nsq v ≤ K.C ^ 2 * nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ v)
  hup : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) → ∀ v : Fin K.d → ℝ,
    nsq ((Real.exp h • S.A (S.out N j (j + h) ω)) *ᵥ v) ≤ (K.C * Real.exp (2 * h)) ^ 2 * nsq v
  Cj : ℝ
  hCj : 0 < Cj
  hjac : ∀ N j l ω, h < l → ω ∈ S.Ret N j ∩ S.Ret N (j + l) →
    Real.sqrt (gramDet (Real.exp l • S.A (S.out N j (j + l) ω))) ≤ (Cj * Real.exp (2 * l)) ^ K.d
  hrad : ∀ N j ω ω', ω ∈ S.Ret N j → ω' ∈ S.Ret N j → S.msg N j ω = S.msg N j ω' →
    nsq (S.y N j ω - S.y N j ω') ≤ (K.C₀ * K.ρb) ^ 2
  hcont : ∀ N j l ω ω', h ≤ l → ω ∈ S.Ret N j ∩ S.Ret N (j + l) →
    ω' ∈ S.Ret N j ∩ S.Ret N (j + l) → S.msg N j ω = S.msg N j ω' → ∀ x : Fin K.d → ℝ,
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω)) *ᵥ (x - S.y N j ω)) ≤ (K.a₀ * K.ρb) ^ 2 →
    nsq ((Real.exp l • S.A (S.out N j (j + l) ω')) *ᵥ (x - S.y N j ω')) ≤ (K.a₀ * K.ρb) ^ 2 →
    Real.exp l • S.A (S.out N j (j + l) ω) = Real.exp l • S.A (S.out N j (j + l) ω')
  Cks : ℝ
  hkey_rest : ∀ N j (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + h)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + h) ω) = S.A (S.out N j (j + h) ω')) →
    ((T.image fun ω => key (S.msgOf (S.out N j (j + h) ω))).card : ℝ) ≤ Cks * (1 + h)
  Ckl : ℝ
  hkey_gap : ∀ N j l (T : Finset S.X), h < l →
    (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω')) →
    ((T.image fun ω => key (S.msgOf (S.out N j (j + l) ω))).card : ℝ) ≤ Ckl * (1 + l)
  Rg : ℝ
  hRg : 0 ≤ Rg
  hnear_gap : ∀ N j l (T : Finset S.X), h < l →
    (∀ ω ∈ T, ω ∈ S.Ret N j ∩ S.Ret N (j + l)) →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.msg N j ω = S.msg N j ω') →
    (∀ ω ∈ T, ∀ ω' ∈ T, S.A (S.out N j (j + l) ω) = S.A (S.out N j (j + l) ω')) →
    ∀ k, ∃ ctr : Fin n → ℝ, ∀ ω ∈ T, key (S.msgOf (S.out N j (j + l) ω)) = k →
      ∀ i, |z (S.msgOf (S.out N j (j + l) ω)) i - ctr i| ≤ Rg * Real.exp (4 * l) * r k
  β : Type
  [dβ : DecidableEq β]
  nI : ℕ
  keyI : S.O → β
  zt : S.O → Fin nI → ℝ
  cr : ℝ
  hcr : 0 < cr
  hinit_code : ∀ l : ℕ, ∀ o o', keyI o = keyI o' →
    bin (cr * Real.exp (-(2 * l))) (zt o) = bin (cr * Real.exp (-(2 * l))) (zt o') → o = o'
  Cst : ℝ
  Bk : ℝ
  hkeyI : ∀ N l (T : Finset S.X), (∀ ω ∈ T, ω ∈ S.Ret N l) →
    ((T.image fun ω => keyI (S.init N l ω)).card : ℝ) ≤ Cst * (1 + l) * Real.exp (Bk * l)
  ctrI : Fin nI → ℝ
  Rt : ℝ
  hRt : 0 ≤ Rt
  hbox : ∀ N l, ∀ ω ∈ S.Ret N l, ∀ i, |zt (S.init N l ω) i - ctrI i| ≤ Rt

attribute [instance] ChartGridPin.dα ChartGridPin.dβ

/-- **The chart grid from its metric fields and the two coding facts** -/
def ChartGridPin.toChartGrid {S : Skeleton K p₀} {h : ℕ} (Gp : ChartGridPin S h)
    (hret : ∀ N j j', ∀ ω ∈ S.Ret N j ∩ S.Ret N j',
      S.retMat j' ω = S.retMat j ω * S.mat (S.out N j j' ω))
    (hcode : ∀ o o', S.A o = S.A o' → S.msgOf o = S.msgOf o' → o = o') : ChartGrid S h where
  hret_out := hret
  n := Gp.n
  α := Gp.α
  key := Gp.key
  z := Gp.z
  r := Gp.r
  hr := Gp.hr
  hout_code := hcode
  hmsg_code := Gp.hmsg_code
  hinv := Gp.hinv
  hup := Gp.hup
  Cj := Gp.Cj
  hCj := Gp.hCj
  hjac := Gp.hjac
  hrad := Gp.hrad
  hcont := Gp.hcont
  Cks := Gp.Cks
  hkey_rest := Gp.hkey_rest
  Ckl := Gp.Ckl
  hkey_gap := Gp.hkey_gap
  Rg := Gp.Rg
  hRg := Gp.hRg
  hnear_gap := Gp.hnear_gap
  β := Gp.β
  nI := Gp.nI
  keyI := Gp.keyI
  zt := Gp.zt
  cr := Gp.cr
  hcr := Gp.hcr
  hinit_code := Gp.hinit_code
  Cst := Gp.Cst
  Bk := Gp.Bk
  hkeyI := Gp.hkeyI
  ctrI := Gp.ctrI
  Rt := Gp.Rt
  hRt := Gp.hRt
  hbox := Gp.hbox

/-- **The data of Lemma 9.6 on actual planes** (on the stratum `Epl := EplS` the actual plaque
plane `D` of the source at the visit, `Ppl := planeOf` the plane at the partner label,
`zc := projCoord` canonical projector coordinates, `Sc :=` the success set of the forecast). The
planes, coordinates and success set are parameters, not fields. Fields:
* `Lz` (G): the Lipschitz constant of the coordinates ("Smooth coordinates with bounded derivatives
  give boundedly many successor cells", tex 3910–3911);
* `hz` (G/D): the next message records the cell, at its mesh, of the coordinates of the next plane
  `A E_ω` ("Use dyadic plane cells by rounding the depths", tex 2877; Def 9.1(c)). An exact
  equality is not asked: a countable message cannot satisfy it for actual planes; it costs one mesh
  in `hnear` (`R = R_n + 1`);
* `h96` (E Lemma 8.8 through success + G): at partners in the **success set** `Sc` ("Its success
  set … consists of the partners for which the correction of Section 8.3 and all joint tests
  succeed", Def 9.1(d), tex 3610–3612), the hypotheses of Lemma 9.6 (`dist_transport_le`: G chart
  norms, symplectic transport, bounded next row, the graph map modulo `E_ω` from the correction
  (8.7)), the graph of the partner plane over `E_ω` (Section 8.3), the smoothness of the
  coordinates, and the scale relation (tex 3835–3916). -/
structure NearPinned (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) (Rn : ℝ)
    (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) (Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ))
    (zc : Submodule ℝ (Fin K.d → ℝ) → Fin G.n → ℝ) (Sc : ℕ → ℕ → S.X → Set S.Pt) where
  Lz : ℝ
  hz : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) → ∀ i,
    |G.z (S.msgOf (S.out N j (j + h) ω)) i -
      zc ((Epl N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin) i| ≤
        G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  h96 : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
    (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) → a ∈ Sc N j ω →
    ∃ (Hm J : Matrix (Fin K.d) (Fin K.d) ℝ) (y w : Fin K.d → ℝ) (aa bb c₁ δ : ℝ),
      0 ≤ aa ∧ 0 ≤ bb ∧ 0 ≤ c₁ ∧ 0 ≤ δ ∧
      (∀ v : Fin K.d → ℝ, eucl (S.A (S.out N j (j + h) ω) *ᵥ v) ≤ aa * eucl v) ∧
      (∀ v : Fin K.d → ℝ, eucl v ≤ bb * eucl (S.A (S.out N j (j + h) ω) *ᵥ v)) ∧
      (S.A (S.out N j (j + h) ω)).transpose * J * S.A (S.out N j (j + h) ω) = J ∧
      (∀ v₁ : Fin K.d → ℝ,
        |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (S.A (S.out N j (j + h) ω) *ᵥ y))| ≤ c₁ * eucl v₁) ∧
      (∀ v ∈ Epl N j ω, distTo (Epl N j ω) (Hm *ᵥ v - (v ⬝ᵥ J *ᵥ y) • w) ≤ δ * eucl v) ∧
      (∀ v ∈ Epl N j ω, eucl (S.A (S.out N j (j + h) ω) *ᵥ (Hm *ᵥ v)) ≤
        eucl (S.A (S.out N j (j + h) ω) *ᵥ v) / 2) ∧
      (∀ x ∈ Ppl a, ∃ v ∈ Epl N j ω, x = v + Hm *ᵥ v) ∧
      (∀ δ' : ℝ, (∀ x ∈ (Ppl a).map (S.A (S.out N j (j + h) ω)).mulVecLin,
          distTo ((Epl N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin) x ≤ δ' * eucl x) →
        ∀ i, |zc ((Epl N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin) i -
          zc ((Ppl a).map (S.A (S.out N j (j + h) ω)).mulVecLin) i| ≤ Lz * δ') ∧
      Lz * (2 * (Real.exp (-(h : ℝ)) * c₁ *
          distTo ((Epl N j ω).map (S.A (S.out N j (j + h) ω)).mulVecLin)
            (S.A (S.out N j (j + h) ω) *ᵥ w) + aa * bb * δ)) ≤
        Rn * G.r (G.key (S.msgOf (S.out N j (j + h) ω)))

/-- **The near tests from Lemma 9.6 on actual planes**: the common center is the coordinate of the
transported partner plane `B E'`; the message records the cell of the next plane (`hz`), which
costs one mesh (`R = R_n + 1`). -/
theorem NearPinned.hnear {S : Skeleton K p₀} {h : ℕ} {G : ChartGrid S h} {Rn : ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ)}
    {zc : Submodule ℝ (Fin K.d → ℝ) → Fin G.n → ℝ} {Sc : ℕ → ℕ → S.X → Set S.Pt}
    (Dn : NearPinned S G Rn Epl Ppl zc Sc) (hSc : ∀ N j ω, S.Suc N j ω ⊆ Sc N j ω) :
    ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ ctr : Fin G.n → ℝ, ∀ ω, (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        ∀ i, |G.z (S.msgOf (S.out N j (j + h) ω)) i - ctr i| ≤ (Rn + 1) * G.r k := by
  intro N ζ j m
  filter_upwards [Dn.h96 N ζ j m] with a ha
  intro B k
  refine ⟨zc ((Ppl a).map B.mulVecLin), fun ω hω hsuc hB hk i => ?_⟩
  obtain ⟨Hm, J, y, w, aa, bb, c₁, δ, haa, hbb, hc₁, hδ, hA, hAinv, hJ, hy₁, hH, hsmall, hgraph,
    hlip, hscale⟩ := ha ω hω (hSc N j ω hsuc)
  subst hB hk
  set A := S.A (S.out N j (j + h) ω) with hAdef
  have hclose : ∀ x ∈ (Ppl a).map A.mulVecLin,
      distTo ((Epl N j ω).map A.mulVecLin) x ≤
        2 * (Real.exp (-(h : ℝ)) * c₁ * distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w) +
          aa * bb * δ) * eucl x := by
    intro x hx
    obtain ⟨x0, hx0, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨v, hv, rfl⟩ := hgraph x0 hx0
    have := dist_transport_le A J (Epl N j ω) Hm y w haa hbb hc₁ hδ hA hAinv hJ hy₁ hH
      hsmall v hv
    simpa only [Matrix.mulVecLin_apply] using this
  have h1 := Dn.hz N j ω ⟨hω.1.1.2, hω.1.2⟩ i
  have h2 := (hlip _ hclose i).trans hscale
  calc |G.z (S.msgOf (S.out N j (j + h) ω)) i - zc ((Ppl a).map A.mulVecLin) i|
      ≤ |G.z (S.msgOf (S.out N j (j + h) ω)) i - zc ((Epl N j ω).map A.mulVecLin) i| +
        |zc ((Epl N j ω).map A.mulVecLin) i - zc ((Ppl a).map A.mulVecLin) i| :=
          abs_sub_le _ _ _
    _ ≤ G.r (G.key (S.msgOf (S.out N j (j + h) ω))) +
        Rn * G.r (G.key (S.msgOf (S.out N j (j + h) ω))) := add_le_add h1 h2
    _ = (Rn + 1) * G.r (G.key (S.msgOf (S.out N j (j + h) ω))) := by ring

end GenericGrid

/-! ## The plaque cone, the actual section map and the terminal rows on the stratum -/

section Stratum

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

section Cone

variable (G : Cover (g := g) (κ := κ) μ)

/-- the flat data `(x_b, y_b, ι_b)` of a complete component (Lemma 7.2, `Cover.dev_Φ`) -/
abbrev CmpData (G : Cover (g := g) (κ := κ) μ) : Type :=
  (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) × ((Fin (G.V.dV - 1) → ℝ) →ₗ[ℝ] (Fin G.V.dV → ℝ))

/-- the property of Lemma 7.2 ("whose developed rows are exactly `(x + w, y)`", tex 2207–2215) -/
def IsCmpData (b : G.Cmp) (t : CmpData G) : Prop :=
  Function.Injective t.2.2 ∧ G.V.Ωf t.1 t.2.1 = 1 ∧ (∀ w, G.V.Ωf (t.2.2 w) t.2.1 = 0) ∧
    ∀ w, G.dev (G.Φ b w) = (t.1 + t.2.2 w, t.2.1)

lemma exists_cmpData {b : G.Cmp} (hb : b ∈ G.completeC) : ∃ t, IsCmpData G b t := by
  obtain ⟨x, y, ι, h1, h2, h3, h4⟩ := G.dev_Φ b hb
  exact ⟨(x, y, ι), h1, h2, h3, h4⟩

open Classical in
/-- the chosen flat data of a component (zero for incomplete components) -/
noncomputable def cmpData (b : G.Cmp) : CmpData G :=
  if hb : b ∈ G.completeC then Classical.choose (exists_cmpData G hb) else 0

lemma cmpData_spec {b : G.Cmp} (hb : b ∈ G.completeC) : IsCmpData G b (cmpData G b) := by
  rw [cmpData, dite_eq_left_of_eq_true (eq_true hb)]
  exact Classical.choose_spec (exists_cmpData G hb)

/-- the section coordinate as a linear map -/
noncomputable def tailLin (p : ℕ) : Ep p →ₗ[ℝ] (Fin p → ℝ) where
  toFun := tailE
  map_add' _ _ := by funext i; simp [tailE]
  map_smul' _ _ := by funext i; simp [tailE]

variable {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)

/-- **The plane `D` of a plaque as a linear image of the cone `ℝ^{p+1}`**:
`(t, z) ↦ t (x_b + ι_b w₀(a)) + ι_b L_a z` ("The plane `D` records that section at fixed `y` by
`x ∈ D, Ω(x,y) = 1`", tex 2510–2512; the plaque is the section `t = 1`). -/
noncomputable def coneV (a : P.𝒜) : Ep p →ₗ[ℝ] (Fin G.V.dV → ℝ) :=
  (lsec p : Ep p →ₗ[ℝ] ℝ).smulRight
      ((cmpData G (P.cmp a)).1 + (cmpData G (P.cmp a)).2.2 (P.w₀ a)) +
    (cmpData G (P.cmp a)).2.2 ∘ₗ P.Lsec a ∘ₗ tailLin p

lemma coneV_apply (a : P.𝒜) (e : Ep p) :
    coneV G P a e = lsec p e • ((cmpData G (P.cmp a)).1 + (cmpData G (P.cmp a)).2.2 (P.w₀ a)) +
      (cmpData G (P.cmp a)).2.2 (P.Lsec a (tailE e)) := rfl

/-- the first row of the point of a plaque is the image of the section point -/
theorem dev_plaqueEv_fst {a : P.𝒜} (ha : P.cmp a ∈ G.completeC) (z : Fin p → ℝ) :
    (G.dev (P.plaqueEv (a, z))).1 = coneV G P a (cone1 z) := by
  obtain ⟨-, -, -, h4⟩ := cmpData_spec G ha
  rw [PlaqueAtlas.plaqueEv, h4, coneV_apply, tailE_cone1]
  simp only [lsec, cone1, map_add]
  have : (EuclideanSpace.proj (0 : Fin (p + 1)) : Ep p →L[ℝ] ℝ)
      (WithLp.toLp 2 (Fin.cons (1 : ℝ) z : Fin (p + 1) → ℝ)) = 1 := by simp
  rw [this, one_smul, add_assoc]

/-- **`D` has dimension `p + 1`**: the cone map is injective on complete components (pair with
`y_b`: `Ω(x_b, y_b) = 1`, `Ω(ι_b w, y_b) = 0`; `ι_b`, `L_a` injective). -/
theorem coneV_injective {a : P.𝒜} (ha : P.cmp a ∈ G.completeC) :
    Function.Injective (coneV G P a) := by
  obtain ⟨h1, h2, h3, -⟩ := cmpData_spec G ha
  rw [injective_iff_map_eq_zero]
  intro e he
  have hΩ := congrArg (fun v => G.V.Ωf v (cmpData G (P.cmp a)).2.1) he
  simp only [coneV_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h2, h3,
    smul_eq_mul, mul_one, add_zero, map_zero, LinearMap.zero_apply] at hΩ
  rw [coneV_apply, hΩ, zero_smul, zero_add] at he
  have ht : tailE e = 0 := P.hLinj a (by rw [map_zero]; exact h1 (by rw [map_zero]; exact he))
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [lsec] using hΩ
  · simpa [tailE] using congrFun ht i

/-- the coordinates of `V` as a Euclidean space -/
noncomputable abbrev toE (d : ℕ) : (Fin d → ℝ) ≃ₗ[ℝ] Vd d := (WithLp.linearEquiv 2 ℝ _).symm

/-- the matrix of a flat element acting on the Euclidean row space -/
noncomputable def matLin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : Vd d →ₗ[ℝ] Vd d :=
  (toE d).toLinearMap ∘ₗ M.mulVecLin ∘ₗ (toE d).symm.toLinearMap

/-- **The linear map of Lemma 9.2 at a plaque label `a` and a return matrix `T`**: the
transport `T` on the plane `D_a` of the plaque, `T|_D` (tex 3638–3651). -/
noncomputable def Fstr (a : ℕ × P.𝒜) (T : FlatT G) : Ep p →ₗ[ℝ] Vd G.V.dV :=
  matLin T.mat ∘ₗ (toE G.V.dV).toLinearMap ∘ₗ coneV G P a.2

lemma FlatT.exists_left_inv (T : FlatT G) : ∃ M, M * T.mat = 1 := by
  obtain ⟨M, γ, rfl⟩ := T
  exact ⟨flatHom G γ⁻¹, by
    show flatHom G γ⁻¹ * flatHom G γ = 1
    rw [← map_mul, inv_mul_cancel, map_one]⟩

/-- the actual section map is injective at labels of complete components -/
theorem Fstr_injective {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) (T : FlatT G) :
    Function.Injective (Fstr G P a T) := by
  obtain ⟨M, hM⟩ := FlatT.exists_left_inv G T
  intro e e' h
  refine coneV_injective G P ha ?_
  have h' := congrArg (fun v => M *ᵥ ((toE G.V.dV).symm v)) h
  simpa [Fstr, matLin, mulVec_mulVec, hM] using h'

end Cone

/-! ### Terminal rows -/

section Terminal

variable (G : Cover (g := g) (κ := κ) μ)

/-- **The first row at time zero is `X = T x / d`** (Convention 6.1, tex 1630–1636: "Thus
`X = Tx/d`"), on the good locus. -/
theorem retMat_transport_fst (j : ℕ) {ω : unitAreaLocus A} (hω : ω ∈ G.good) :
    (rows G 0 ω).1 =
      Real.exp (j : ℝ) • ((flatOf G (γret G j ω)⁻¹).mat *ᵥ (rows G j ω).1) := by
  rw [(rows_transport G 0 j hω).2, γint_zero, flatOf_mat, flatHom_mulVec, map_smul,
    smul_smul, ← Real.exp_add, Nat.cast_zero, sub_zero, add_neg_cancel, Real.exp_zero, one_smul,
    map_inv]
  exact ((G.ρ (γret G j ω)).symm_apply_apply _).symm

variable {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ} (P : PlaqueAtlas G Wf p)

/-- **The terminal first row of a good hit is the image of its section point under the actual
section map**: `X = d⁻¹ T x` with `x` the first row of the plaque point, `T` the return matrix
of the pinned coding. -/
theorem term_row_eq (j : ℕ) {ω : unitAreaLocus A} (hω : ω ∈ G.good)
    (hhit : PlaqueAtlasT.earlyPt P j ω ∈ PlaqueAtlasT.hitReg P j) :
    toE G.V.dV (rows G 0 ω).1 = (Real.exp (-(j : ℝ)))⁻¹ •
      Fstr G P (PlaqueAtlasT.earlyPt P j ω).1 (flatOf G (γret G j ω)⁻¹)
        (cone1 (PlaqueAtlasT.earlyPt P j ω).2) := by
  have hg : ω ∈ goodAt G j := (P.earlyPt_mem_iff j ω).1 hhit.2
  have hc : P.cmp (P.earlyPt j ω).1 ∈ G.completeC := hhit.2
  have hrow : (rows G j ω).1 = coneV G P (P.earlyPt j ω).1 (cone1 (P.earlyPt j ω).2) := by
    rw [rows, ← P.plaqueEv_earlyPt hg, ← dev_plaqueEv_fst G P hc]
  rw [retMat_transport_fst G j hω, hrow, Real.exp_neg, inv_inv]
  simp [Fstr, matLin, PlaqueAtlasT.earlyPt]

end Terminal

end Stratum

/-! ## The actual planes and their coordinates -/

section Planes

open Dynamics Moduli Thm18 StratumCharts StageChartsV2 StageCodingV3

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  (G : Cover (g := g) (κ := κ) μ) {Wf : G.Cmp → Submodule ℝ (Fin (G.V.dV - 1) → ℝ)} {p : ℕ}
  (P : PlaqueAtlas G Wf p) {dK : ℕ} (hd : dK = G.V.dV)

/-- the coordinates `Fin K.d` of `V` (`rowCast` of `StageCodingV3`, as a linear equivalence) -/
noncomputable def rowCastL : (Fin G.V.dV → ℝ) ≃ₗ[ℝ] (Fin dK → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (finCongr hd)

/-- **The plane `D` of a plaque label** (`E_ω` of Lemma 9.6 for the full space): the range of
the plaque cone, in the coordinates `Fin K.d`. -/
noncomputable def planeOf (a : ℕ × P.𝒜) : Submodule ℝ (Fin dK → ℝ) :=
  (LinearMap.range (coneV G P a.2)).map (rowCastL G hd).toLinearMap

/-- **`E_ω`**: the plane of the actual plaque datum of the source at the visit `j` -/
noncomputable def EplS (_N j : ℕ) (ω : unitAreaLocus A) : Submodule ℝ (Fin dK → ℝ) :=
  planeOf G P hd (PlaqueAtlasT.earlyPt P j ω).1

/-- the plane of a plaque label has dimension `p + 1` on complete components -/
theorem finrank_planeOf {a : ℕ × P.𝒜} (ha : P.cmp a.2 ∈ G.completeC) :
    Module.finrank ℝ (planeOf G P hd a) = p + 1 := by
  rw [planeOf, LinearEquiv.finrank_map_eq, LinearMap.finrank_range_of_inj
    (coneV_injective G P ha), finrank_euclideanSpace_fin]

/-- **Canonical smooth coordinates of a plane**: the entries of its orthogonal projector
(a smooth chart of the Grassmannian; "Smooth coordinates with bounded derivatives",
tex 3910–3911), indexed by `Fin n` with `n = K.d * K.d`. -/
noncomputable def projCoord {n : ℕ} (hn : n = dK * dK) (Pl : Submodule ℝ (Fin dK → ℝ)) :
    Fin n → ℝ := fun i =>
  let rc := finProdFinEquiv.symm (Fin.cast hn i)
  ((Pl.map (toE dK).toLinearMap).starProjection (EuclideanSpace.single rc.2 1)) rc.1

end Planes

end StageIncV3
end RationalBilliards
