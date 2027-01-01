/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec11_Relative.PencilParameters
import RationalBilliards.Sec07_Leaves.L76_Lists

/-!
# Lemma 11.6 in rank at least two: the last coefficient of (11.4) from the list of Lemma 7.6

The decomposition before (11.4) and the proof of Lemma 11.6 (tex 4762–4775, 4826–4896): for a row
assigned to the alternative `z_a` the pair `(-log Ω(x,y'), Γ_j(Hx/d))` is within `ζ` of `(0, z_a)`
(tex 4828–4833), which bounds the last coefficient of (11.4) (`RelPins.abs_coord_link_le`); the
time bound is `RelDisp76.eventually_timeBound`.
-/

open Matrix MeasureTheory
open scoped MatrixGroups

namespace RationalBilliards
namespace RelPins
section UdLink
open MeasureTheory ProbabilityTheory Set Filter Matrix Metric
open scoped ENNReal NNReal MatrixGroups Topology CompactlySupported
open StageChartsV2 StageForecastV3 StratumRel RelForecastTests MixedCase StageRelV6 StageRelV7
  StageMixRelV9 RelFlat RelCocyclePin CocyclePinS

/-- **The coordinates of `𝖡_i x` on a row assigned to the alternative `i`** (linear algebra;
the step of Lemma 11.6 through Lemma 7.6, tex 4828–4833, 4873–4875).  Inputs:
* `hlink`: at a retained row `x = x₀ + ∑ t_k w_k` with displacement `(·, ·, z)`, the covector
  `γ_t` of the row takes a value of size at most `e_l` on `H x - φ(x) ι_Q(z)`;
* `hφ`, `hγ`, `hιn`, `hCι`: bounds of `φ` on the rows, of the covectors and of the coordinates
  of `Q`;
* `CoverList.hclose` (Lemma 7.6): the displacement of a row assigned to an alternative is
  within `2ζ` of the center of the alternative.
Conclusion: `|γ_t(𝖡_i x)| ≤ e_l + C_φ C_γ C_ι 2ζ` for every row `x` assigned to the alternative
`i`, `𝖡_i = H - φ ⊗ ι_Q(z_i)`. -/
theorem abs_coord_link_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {p kq M₀ : ℕ}
    {ζ : ℝ} {Ret : Set (Fin (p + 1) → ℝ)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList Ret dsp M₀ ζ)
    (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ) (ιQ : (Fin kq → ℝ) →L[ℝ] V) {Cι Cφ Cγ el : ℝ}
    (hCι : 0 ≤ Cι) (hιn : ∀ q, ‖ιQ q‖ ≤ Cι * ‖q‖) (x₀ : V) (w : Fin (p + 1) → V)
    (hφ : ∀ t ∈ Ret, |φ (x₀ + ∑ k, t k • w k)| ≤ Cφ)
    (γ : (Fin (p + 1) → ℝ) → V →L[ℝ] ℝ) (hγ : ∀ t ∈ Ret, ‖γ t‖ ≤ Cγ)
    (hlink : ∀ t ∈ Ret, |γ t (Hd (x₀ + ∑ k, t k • w k) -
      φ (x₀ + ∑ k, t k • w k) • ιQ (dsp t).2.2)| ≤ el) :
    ∀ i ∈ CL.alts, ∀ t ∈ CL.As i,
      |γ t ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) (x₀ + ∑ k, t k • w k))| ≤
        el + Cφ * (Cγ * (Cι * (2 * ζ))) := by
  intro i hi t ht
  have htR : t ∈ Ret := CL.hAsR i hi ht
  set x := x₀ + ∑ k, t k • w k with hx
  have h1 := hlink t htR
  have h2 := hφ t htR
  have h4 := hγ t htR
  rw [← hx] at h1 h2
  have hCφ : 0 ≤ Cφ := (abs_nonneg _).trans h2
  have hCγ : 0 ≤ Cγ := (norm_nonneg _).trans h4
  have hd : ‖(dsp t).2.2 - (CL.ctr i).2.2‖ ≤ 2 * ζ :=
    ((dist_parts_le (dsp t) (CL.ctr i)).2.trans (CL.hclose i hi t ht).le)
  have hsplit : (Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) x =
      (Hd x - φ x • ιQ (dsp t).2.2) + φ x • ιQ ((dsp t).2.2 - (CL.ctr i).2.2) := by
    have h0 : (Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) x = Hd x - φ x • ιQ (CL.ctr i).2.2 := rfl
    rw [h0, map_sub, smul_sub]
    abel
  have h3 : |γ t (φ x • ιQ ((dsp t).2.2 - (CL.ctr i).2.2))| ≤ Cφ * (Cγ * (Cι * (2 * ζ))) := by
    rw [map_smul, smul_eq_mul, abs_mul]
    refine mul_le_mul h2 ?_ (abs_nonneg _) hCφ
    calc |γ t (ιQ ((dsp t).2.2 - (CL.ctr i).2.2))|
        ≤ ‖γ t‖ * ‖ιQ ((dsp t).2.2 - (CL.ctr i).2.2)‖ := by
          rw [← Real.norm_eq_abs]
          exact (γ t).le_opNorm _
      _ ≤ Cγ * (Cι * (2 * ζ)) :=
          mul_le_mul h4 ((hιn _).trans (mul_le_mul_of_nonneg_left hd hCι)) (norm_nonneg _) hCγ
  rw [hsplit, map_add]
  exact (abs_add_le _ _).trans (add_le_add h1 h3)

variable {V Wq : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Wq]
  [InnerProductSpace ℝ Wq]

/-- **The tie of the last coefficient of (11.4) with the displacement of the rows** (rank at
least two; the hypotheses that replace the field `hud` of `RelGraphDataUPR`).  The objects
`CL`, `Hd`, `φ`, `ιQ`, `Cι`, `x₀`, `w`, `hl`, `ud` are those of the graph data.  Fields:
* `hCι` (D): the bound of the coordinates of `Q` is nonnegative;
* `Cφ`, `hφ` (G, compactness; D): `φ = Ω(·, y)|_D` is bounded on the retained rows (for the
  paper's rows `Ω(x, y) = 1`, tex 4506);
* `γ` (D): `γ k t = ξ_k ∘ Γ_j` **at the row `t`, with the row's own `Γ_j`** ("Write `Γ_j` for
  the projection to `Q` along `D + C_j`", tex 4763; "an orthonormal basis `ξ_1, …, ξ_{dim Q}`
  of `Q^*`, extended by zero on `S`", tex 4850–4851; "Here the terminal points and `Γ_j` can
  vary", tex 4833–4834).  It is not the covector `cξ k` of the graph data, which is taken in
  one fixed complement of the pair of labels (tex 4861–4862) and differs from it on the
  varying `C_j`;
* `Cγ`, `hγ` (G): the covectors are bounded on the retained rows ("using compact lift
  slopes", tex 4862; the transversality of `C_j` "on compact earlier hits after a further
  fixed cutoff", tex 4748–4749);
* `el`, `hlink` (D + G): **the third component of the displacement of a row is the coordinate
  vector of `Γ_j(Hx/d)`**: `|ξ_k Γ_j(Hx - φ(x) ι_Q(z))| ≤ e_l` at a retained row `x` with
  displacement `(·, ·, z)` ("the possible pairs `(-log Ω(x,y'), Γ_j(Hx/d))`", tex 4828–4830;
  `Γ_j` is "the identity on `Q`", tex 4796–4797, so the value is `(1 - φ(x)) ξ_k(z)` up to the
  comparison error of the coordinates of the model, "once the comparison errors are small
  enough", tex 4832–4833).  No alternative of the list occurs in it: it is not the smallness
  of `𝖡_a x`;
* `Cu`, `hCu`, `hudγ` (D + G): **the last coefficient of (11.4) is the `ξ_k Γ_j` coordinate
  of the input**: "If `|ξ Γ_j w| ≤ v`, decompose `w_𝓑 = e + z + 𝒫 S^{[j]} θ + u z_*`, …,
  `|u| ≤ v`" (tex 4765–4769; "The kernel component agrees with `Γ_j w` modulo `S`", tex
  4773–4774), applied to `w = 𝖡_i(x + ty)` at the row `x + s e₀` of the chord, with that row's own
  `Γ_j` (tex 4873–4875); `Cu` is the constant of the chart at the center ("bounded in the
  chart along the interval", tex 4875–4876).  This field bounds `u` by a coordinate of
  `𝖡_i` at the row; it asserts no smallness;
* `hsmall` (C, order of choices): the tolerance `ζ` of the list and the level `e_l` of the
  comparison errors are chosen after the compact constants so that
  `C_u (e_l + 2 C_φ C_γ C_ι ζ) ≤ e^{-(D_loss+2)m}` ("`ζ = e^{-(D_loss+2)m}`", tex 4854, up to
  the compact constant; "First choose the compact bounds, then `m`, then sufficiently late
  visits", tex 4890–4891).
Derived, not asked: `RelUdLink.hud`. -/
structure RelUdLink {p kq M₀ : ℕ} {ζ : ℝ} {Ret : Set (Fin (p + 1) → ℝ)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList Ret dsp M₀ ζ)
    (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ) (ιQ : (Fin kq → ℝ) →L[ℝ] V) (Cι : ℝ) (x₀ : V)
    (w : Fin (p + 1) → V) (qk : ℕ) (hl : ℝ)
    (ud : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → ℝ) (Dl : ℝ) (m : ℕ) :
    Type where
  hCι : 0 ≤ Cι
  Cφ : ℝ
  hφ : ∀ t ∈ Ret, |φ (x₀ + ∑ k, t k • w k)| ≤ Cφ
  γ : Fin qk → (Fin (p + 1) → ℝ) → V →L[ℝ] ℝ
  Cγ : ℝ
  hγ : ∀ k, ∀ t ∈ Ret, ‖γ k t‖ ≤ Cγ
  el : ℝ
  hlink : ∀ t ∈ Ret, ∀ k, |γ k t (Hd (x₀ + ∑ j, t j • w j) -
    φ (x₀ + ∑ j, t j • w j) • ιQ (dsp t).2.2)| ≤ el
  Cu : ℝ
  hCu : 0 ≤ Cu
  hudγ : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    |ud i k x s| ≤ Cu * |γ k (x + s • Pi.single 0 1)
      ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2))
        (x₀ + ∑ j, (x + s • Pi.single 0 1 : Fin (p + 1) → ℝ) j • w j))|
  hsmall : Cu * (el + Cφ * (Cγ * (Cι * (2 * ζ)))) ≤ Real.exp (-(Dl + 2) * m)

/-- ****: the last coefficient of (11.4) at the rows of a chord assigned to one alternative is at
most `e^{-(D_loss+2)m}` ("All other rows of the slice assigned to this alternative satisfy
`|ξ_i Γ_j 𝖡_a(x+ty)| ≤ ζ`, with their own `Γ_j`", tex 4873–4875), from the tie `RelUdLink` and the
list of Lemma 7.6 (`CoverList.hclose`, `abs_coord_link_le`). -/
theorem RelUdLink.hud {p kq M₀ : ℕ} {ζ : ℝ} {Ret : Set (Fin (p + 1) → ℝ)}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {ιQ : (Fin kq → ℝ) →L[ℝ] V} {Cι : ℝ} {x₀ : V}
    {w : Fin (p + 1) → V} {qk : ℕ} {hl : ℝ}
    {ud : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → ℝ} {Dl : ℝ} {m : ℕ}
    (lk : RelUdLink CL Hd φ ιQ Cι x₀ w qk hl ud Dl m) (hιn : ∀ q, ‖ιQ q‖ ≤ Cι * ‖q‖) :
    ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
      x + s • Pi.single 0 1 ∈ CL.As i → |ud i k x s| ≤ Real.exp (-(Dl + 2) * m) := by
  intro i hi k x hx s hs hmem
  have h1 := lk.hudγ i hi k x hx s hs hmem
  have h2 := abs_coord_link_le CL Hd φ ιQ lk.hCι hιn x₀ w lk.hφ (lk.γ k) (lk.hγ k)
    (fun t ht => lk.hlink t ht k) i hi _ hmem
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 lk.hCu)).trans lk.hsmall

/-- **The graph data of Lemma 11.6 in rank at least two, with the smallness of
the last coefficient of (11.4) derived**: all fields of `RelGraphDataUPR` (same classification and
quotes there) **except** `hud`, which is replaced by the tie `lk : RelUdLink …` of that coefficient
with the displacement of the rows; `hud` follows from `lk` and the list of Lemma 7.6
(`RelGraphDataUPS.hud`), and `toUPR` rebuilds `RelGraphDataUPR`. -/
structure RelGraphDataUPS (dd nB r : ℕ) {nP : ℕ} (Λn lam ε Dl C₁ c₂ Ck : ℝ) (L m p : ℕ)
    (Ret : Set (Fin (p + 1) → ℝ))
    (sG : ℝ≥0∞) (Dsub : Submodule ℝ V) (πD : V →L[ℝ] Wq) (Hd : V →L[ℝ] V) (φ : V →L[ℝ] ℝ)
    (Q : Submodule ℝ V) (τ c Cz : ℝ) (qk : ℕ) {kq M₀ : ℕ} {ζ : ℝ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} (CL : CoverList Ret dsp M₀ ζ) (δ : ℝ)
    (E : Exc115 Λn Dl δ L m dd (iPpin nB r))
    (ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z)
    (act : SL(2, ℝ) → E.Z → E.Z) (Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ) {qS : ℕ}
    (Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ) (Cθ : ℝ)
    (eV : Fin dd ≃ Fin (nB + r + 2)) (Eh : E.Z → Matrix (Fin (nB + r)) (Fin nP) ℝ)
    (Kv : Submodule ℝ V) : Type 1
    where
  hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  ιQ : (Fin kq → ℝ) →L[ℝ] V
  Cι : ℝ
  hιn : ∀ q, ‖ιQ q‖ ≤ Cι * ‖q‖
  hιQ : ∀ q, ιQ q ∈ Q
  hdspz : ∀ t ∈ Ret, Cι * ‖(dsp t).2.2‖ ≤ Cz * c
  K₀ : Fin qk → Submodule ℝ V
  cξ : Fin qk → V →L[ℝ] ℝ
  e : Fin qk → V
  ab : V →L[ℝ] V
  hdec : ∀ w, w - (∑ i, cξ i w • e i + ab w) ∈ Dsub
  hcD : ∀ i, ∀ v ∈ Dsub, cξ i v = 0
  hcK : ∀ i, ∀ v ∈ K₀ i, cξ i v = 0
  habD : ∀ v ∈ Dsub, ab v = 0
  habK : ∀ i, ∀ v ∈ K₀ i, ab v = 0
  he : ∀ i, ‖e i‖ ≤ 1
  Cξ : ℝ
  hc : ∀ i, ‖cξ i‖ ≤ Cξ
  hab : ‖ab‖ ≤ Cξ
  hCk : ((qk : ℝ) + 1) * Cξ ≤ Ck
  hτc : 0 < τ * c
  x₀ : V
  w : Fin (p + 1) → V
  Cb : ℝ
  hCb : 0 < Cb
  /-- (G) **the section basis of the plane `D`**: the section origin and the direction frame form a
  basis of the plane `D = Dsub` with bounded inverse ("note that the section origin and the
  direction frame form a basis with bounded inverse", tex 3472–3473, for "a linear map `𝖡` on the
  plane", tex 3470; in Lemma 11.6 the maps `[𝖡_i]_{V/D}` and the rows `x` are on `D`, tex
  4838–4841).  Only vectors of `Dsub` are asked -/
  hbasis : ∀ v ∈ Dsub, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hl : ℝ
  hhl : 0 < hl
  M : ℕ
  hM : 1 ≤ M * hl
  pen : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iPpin nB r)
  hpen : ∀ i ∈ CL.alts, ∀ k, ∀ t ∈ CL.As i,
    c₂ * infDist ((Hd - φ.smulRight (ιQ (CL.ctr i).2.2)) (x₀ + ∑ k, t k • w k))
      ((Dsub ⊔ K₀ k : Submodule ℝ V) : Set V) ≤ ‖pen i k t‖
  /-- (D/G) **the wedge `p₀`** at the row's center, as a frame of `𝓑 = π⁻¹B` in the coordinates of
  the relative cocycle at the center ("At one retained center of a nonempty slice take a unit
  wedge `p₀` of `P₊ + ker ξ_i`", tex 4867–4868); it has `d₀ - 1 = n + r - 1` columns
  ("`P₊ = Ê_n`", "`K₀` … hyperplanes of `K`", tex 4694–4695).  The frame of the tests is
  **constructed** from it: `Mc = [x, y, p₀] = augM eV p₀` (the two tautological coordinates of
  the adapted frame `eV` adjoined), so the degree is `d₀ + 1` -/
  P0 : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → Matrix (Fin (nB + r)) (Fin (qP nB r)) ℝ
  /-- (D) "a **unit** wedge `p₀`" (tex 4868) -/
  hP0 : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, gramDet (P0 i k x) = 1
  /-- (D) `p₀` contains `P₊ = Ê_n` at the center ("At an earlier center put `P₊ = Ê_n`", tex
  4694; `Eh z` is the lifted frame of `E_n` at the base point of `z`), when `K ≠ 0` -/
  hP0E : 1 ≤ r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, colSpan (Eh (ctr i k x)) ≤ colSpan (P0 i k x)
  /-- (D) `p₀` lies in `P₊ + K` ("a volume wedge `p₀` of `P₊ + K₀`", `K₀ ⊂ K`, tex 4694–4695),
  when `K ≠ 0` -/
  hP0K : 1 ≤ r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i,
    colSpan (P0 i k x) ≤ colSpan (Eh (ctr i k x)) ⊔ Kspace nB r
  /-- (G) **the chart at the center**: the flat chart identifies the coordinates of `𝓑` at the
  center (in which `p₀` and the relative cocycle are written) with the section coordinates of
  `V` ("The wedge `p₀` is the same in flat coordinates and is bounded in the chart along the
  interval", tex 4875–4876); it is injective and carries `K` onto the relative directions `Kv`
  of `V` ("The kernel `K` is fixed in the labelled frames", tex 782) -/
  χ : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → (Fin (nB + r) → ℝ) →ₗ[ℝ] V
  hχ : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, Function.Injective (χ i k x) ∧
    (Kspace nB r).map (χ i k x) = Kv
  /-- (D) **the `K`-part of `p₀` is the hyperplane `ker ξ_k` of the row's graph data**: "take a
  unit wedge `p₀` of `P₊ + ker ξ_i`" (tex 4868), "Here the kernel is in `K`" (tex 4861),
  with `ker ξ_k = (D + K₀ k) ∩ K` (`ξ_k` extended by zero on `S = D ∩ K`, tex 4851–4852), read
  through the chart at the center; asked when `K ≠ 0` (`RelQ.relStab_eq_K_of_r_eq_zero`) -/
  hP0ξ : 1 ≤ r → ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i,
    (colSpan (P0 i k x) ⊓ Kspace nB r).map (χ i k x) = (Dsub ⊔ K₀ k) ⊓ Kv
  Tc : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Matrix (Fin dd) (Fin dd) ℝ
  hTc : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, E.T (ctr i k x) = Tc i k x
  B₁ : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → En (dd - iPpin nB r)
  /-- the decomposition (11.4) along the chords -/
  cd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin (iPpin nB r) → ℝ
  σd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  ud : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → ℝ
  zs : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin dd → ℝ
  hdecw : ∀ i (hi : i ∈ CL.alts) k x (hx : x ∈ CL.As i), ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    wedgeE (augM eV (P0 i k x)) ((gramDet_augM eV _).trans (hP0 i hi k x hx)) (Tc i k x)
        (pen i k x + (s / hl) • B₁ i k x) =
      augM eV (P0 i k x) *ᵥ cd i k x s + σd i k x s + ud i k x s • zs i k x s
  hTz : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    Tc i k x (s / hl) *ᵥ zs i k x s = zs i k x s
  hzs : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (zs i k x s) ≤ 1
  /-- (G) the chord is a horocycle arc read at the center (tex 4866–4867) -/
  hctrU : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    ctr i k (x + s • Pi.single 0 1) = act (SL2.uSL (s / hl)) (ctr i k x)
  /-- (D) the coefficients of the `𝒫 S^{[j]}` component (tex 4766–4773) -/
  θd : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → ℝ → Fin qS → ℝ
  /-- (D) "`‖θ‖ ≪ 1`" (tex 4769) -/
  hθd : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    eucl (θd i k x s) ≤ Cθ
  /-- (D/G) the `𝒫 S^{[j]}` component carried to the row's own point by the start shear is
  `Sc θ` there ("with their own `Γ_j`", tex 4872–4873) -/
  hσpin : ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-hl) hl,
    x + s • Pi.single 0 1 ∈ CL.As i →
    Tr (SL2.uSL (s / hl)) (ctr i k x) *ᵥ σd i k x s =
      Sc (ctr i k (x + s • Pi.single 0 1)) *ᵥ θd i k x s
  /-- (D + G + C; replaces the field `hud` of `RelGraphDataUPR`) **the tie of the last
  coefficient of (11.4) with the displacement of the rows**: see `RelUdLink`.  The bound
  `|ud| ≤ e^{-(D_loss+2)m}` ("`|ξ_i Γ_j 𝖡_a(x+ty)| ≤ ζ`", tex 4873–4875) is **derived**
  (`RelGraphDataUPS.hud`) from it and the list of Lemma 7.6 (`CoverList.hclose`) -/
  lk : RelUdLink CL Hd φ ιQ Cι x₀ w qk hl ud Dl m
  hC₁ : 0 ≤ C₁
  hsG : M₀ * (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * Real.exp (-(m : ℝ)) /
    (τ * c / Cb)) + qk * (M * ENNReal.ofReal (hl * δ))) ≤ sG

variable {dd nB r nP : ℕ} {Λn lam ε Dl C₁ c₂ Ck : ℝ} {L m p : ℕ}
    {Ret : Set (Fin (p + 1) → ℝ)} {sG : ℝ≥0∞} {Dsub : Submodule ℝ V} {πD : V →L[ℝ] Wq}
    {Hd : V →L[ℝ] V} {φ : V →L[ℝ] ℝ} {Q : Submodule ℝ V} {τ c Cz : ℝ} {qk : ℕ} {kq M₀ : ℕ}
    {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {CL : CoverList Ret dsp M₀ ζ}
    {δ : ℝ} {E : Exc115 Λn Dl δ L m dd (iPpin nB r)}
    {ctr : (ℝ × ℝ × (Fin kq → ℝ)) → Fin qk → (Fin (p + 1) → ℝ) → E.Z}
    {act : SL(2, ℝ) → E.Z → E.Z} {Tr : SL(2, ℝ) → E.Z → Matrix (Fin dd) (Fin dd) ℝ} {qS : ℕ}
    {Sc : E.Z → Matrix (Fin dd) (Fin qS) ℝ} {Cθ : ℝ} {eV : Fin dd ≃ Fin (nB + r + 2)}
    {Eh : E.Z → Matrix (Fin (nB + r)) (Fin nP) ℝ} {Kv : Submodule ℝ V}

/-- from the tie `lk` -/
theorem RelGraphDataUPS.hud
    (Gd : RelGraphDataUPS dd nB r Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ
      E ctr act Tr Sc Cθ eV Eh Kv) :
    ∀ i ∈ CL.alts, ∀ k, ∀ x ∈ CL.As i, ∀ s ∈ Icc (-Gd.hl) Gd.hl,
      x + s • Pi.single 0 1 ∈ CL.As i → |Gd.ud i k x s| ≤ Real.exp (-(Dl + 2) * m) :=
  Gd.lk.hud Gd.hιn

/-- **`RelGraphDataUPR` from the data with the tie**: the field `hud` is `RelGraphDataUPS.hud`;
every other field is copied. -/
def RelGraphDataUPS.toUPR
    (Gd : RelGraphDataUPS dd nB r Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ
      E ctr act Tr Sc Cθ eV Eh Kv) :
    RelGraphDataUPR dd nB r Λn lam ε Dl C₁ c₂ Ck L m p Ret sG Dsub πD Hd φ Q τ c Cz qk CL δ E
      ctr act Tr Sc Cθ eV Eh Kv :=
  { Gd with hud := Gd.hud }

end UdLink
end RelPins
end RationalBilliards

namespace RationalBilliards
namespace RelLists76
namespace RelDisp76
open MeasureTheory Filter Topology Set Metric StageMixRelV9

variable {Dat : Type} {pc k : ℕ}

/-- **the time bound of Lemma 7.6 at the tolerance `ζ` and the error level `e`**: every row
with a retained label and a parameter possible at the level `e` has the first component
`-log Ω(x, y')` of its displacement smaller than `ζ` in absolute value -/
def TimeBound (Md : RelDisp76 Dat pc k) (ζ : ℝ) (e : Md.E) : Prop :=
  ∀ (w : Dat) (t : Fin (pc + 1) → ℝ), Md.lbl w ∈ Md.C → Md.par w t ∈ Md.W e (Md.lbl w) →
    |(Md.dsp w t).1| < ζ

/-- **The time bound, derived from Lemma 7.6** ("all possible parameters are within `ζ` of a
list of at most `M₀` pairs `(0, z_i)`", tex 2325–2327; "are within `ζ` of at most `M₀` pairs
`(0, z_i)` with `z_i ∈ Q`, once the comparison errors are small enough", tex 4832–4833; "The
time bound implies `|β(x)| ≪ ζ` at the considered rows", tex 4847–4848): for every `ζ > 0`, at
all sufficiently small error levels the first component of every possible parameter at a
retained label is smaller than `ζ`, because every alternative of the list has first component
`0` (`finite_list_of_displacements`). -/
theorem eventually_timeBound (Md : RelDisp76 Dat pc k) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ e in Md.l, Md.TimeBound ζ e := by
  obtain ⟨M₀, hM₀⟩ := finite_list_of_displacements Md.hRm Md.hC Md.St Md.hSt Md.hRc Md.S Md.hS
    Md.hQ Md.l Md.W Md.hB Md.hWB Md.hWQ Md.hlim
  filter_upwards [hM₀ ζ hζ] with e he w t hl hp
  obtain ⟨L, -, -, hcov⟩ := he (Md.lbl w) hl
  obtain ⟨z, -, hd⟩ := hcov _ hp
  have h1 : |(Md.par w t).1| ≤ dist (Md.par w t) ((0 : ℝ), z) := by
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact le_max_left _ _
  exact lt_of_le_of_lt h1 hd

/-- forecast data that exist at arbitrarily small error levels exist at a level where the lists
of Lemma 7.6 exist and the time bound holds (as `exists_level`) -/
theorem exists_level_time (Md : RelDisp76 Dat pc k) {ζ : ℝ} (hζ : 0 < ζ) {p : Md.E → Prop}
    (hp : ∃ᶠ e in Md.l, p e) : ∃ e, p e ∧ Md.Lists ζ e ∧ Md.TimeBound ζ e :=
  (hp.and_eventually ((Md.eventually_lists hζ).and (Md.eventually_timeBound hζ))).exists

end RelDisp76
end RelLists76

namespace RelPins
section RowTime
open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal
open StageRelV6 StratumRel RelForecastTests MixedCase

/-- **The data of Lemma 11.6 (row forecast) at one pair of labels, with the time
bound derived**: all fields of `RelRowDataP` (same classification there) except the last part of
`hRet`, the time bound `|-log Ω(x, y')| ≤ ζ` of the retained rows ("The time bound implies
`|β(x)| ≪ ζ` at the considered rows", tex 4847–4848), which is replaced by
* `el`, `htime` (D): **the first component of the displacement of a row is `-log Ω(x, y')`**
  ("the possible pairs `(-log Ω(x,y'), Γ_j(Hx/d))`", tex 4828–4830), up to the comparison
  error `e_l` of the coordinates of the model; no smallness is asserted;
* `hζm` (C): the tolerance `ζ` of the strip estimate of the row test is chosen above the
  tolerance `ζ_m` of the list plus that error.
The time bound follows from `htime` and the time bound of the list model
(`RelLists76.RelDisp76.eventually_timeBound`, i.e. Lemma 7.6): `RelRowDataT.toP`. -/
structure RelRowDataT (d mR p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (sR : ℝ≥0∞) (y y' : Fin d → ℝ)
    (Rf : Matrix (Fin d) (Fin mR) ℝ) (τ : ℝ) {kq : ℕ}
    (dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)) (ζm : ℝ) : Type where
  Ω : En d →L[ℝ] En d →L[ℝ] ℝ
  Dsub : Submodule ℝ (En d)
  R : Submodule ℝ (En d)
  hR : ∀ v ∈ R, ∃ c : Fin mR → ℝ, WithLp.ofLp v = Rf *ᵥ c
  u : En d
  e : En d
  hu : u ∈ Dsub
  hy' : WithLp.toLp 2 y' - WithLp.toLp 2 y = u + e
  κ : ℝ
  δ : ℝ
  hκ : 0 ≤ κ
  he : ‖e‖ ≤ δ
  hnd : ∀ v ∈ Dsub, ∃ x ∈ Dsub, ‖x‖ ≤ 1 ∧ κ * infDist v (R : Set (En d)) ≤ |Ω x v|
  x₀ : En d
  w : Fin (p + 1) → En d
  Cb : ℝ
  hCb : 0 < Cb
  hbasis : ∀ x ∈ Dsub, ‖x‖ ≤ 1 → ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    x = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb
  hσ : 0 < κ * (τ - δ) - ‖Ω‖ * δ
  ζ : ℝ
  hζ0 : 0 ≤ ζ
  hζ1 : ζ ≤ 1
  hRet : ∀ t ∈ Ret, t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
    Ω (x₀ + ∑ i, t i • w i) (WithLp.toLp 2 y) = 1 ∧
    0 < Ω (x₀ + ∑ i, t i • w i) (WithLp.toLp 2 y')
  el : ℝ
  htime : ∀ t ∈ Ret,
    |-Real.log (Ω (x₀ + ∑ i, t i • w i) (WithLp.toLp 2 y')) - (dsp t).1| ≤ el
  hζm : ζm + el ≤ ζ
  hsR : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζ) / ((κ * (τ - δ) - ‖Ω‖ * δ) / Cb))
    ≤ sR

/-- **`RelRowDataP` from the data with the tie**, given the time bound of the list model on the
retained rows: `|-log Ω(x, y')| ≤ |-log Ω(x, y') - q| + |q| ≤ e_l + ζ_m ≤ ζ`, `q` the first
component of the displacement. -/
def RelRowDataT.toP {d mR p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)} {sR : ℝ≥0∞} {y y' : Fin d → ℝ}
    {Rf : Matrix (Fin d) (Fin mR) ℝ} {τ : ℝ} {kq : ℕ}
    {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin kq → ℝ)} {ζm : ℝ}
    (G : RelRowDataT d mR p Ret sR y y' Rf τ dsp ζm) (ht : ∀ t ∈ Ret, |(dsp t).1| < ζm) :
    RelRowDataP d mR p Ret sR y y' Rf τ :=
  { G with
    hRet := fun t htR => ⟨(G.hRet t htR).1, (G.hRet t htR).2.1, (G.hRet t htR).2.2, by
      rw [sub_zero]
      have h1 := G.htime t htR
      have h2 := (ht t htR).le
      have h3 := G.hζm
      calc |-Real.log (G.Ω (G.x₀ + ∑ i, t i • G.w i) (WithLp.toLp 2 y'))|
          = |(-Real.log (G.Ω (G.x₀ + ∑ i, t i • G.w i) (WithLp.toLp 2 y')) - (dsp t).1) +
              (dsp t).1| := by rw [sub_add_cancel]
        _ ≤ |-Real.log (G.Ω (G.x₀ + ∑ i, t i • G.w i) (WithLp.toLp 2 y')) - (dsp t).1| +
              |(dsp t).1| := abs_add_le _ _
        _ ≤ G.ζ := by linarith⟩ }

end RowTime
end RelPins
end RationalBilliards
