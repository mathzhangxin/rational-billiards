/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec10_Mixed.RowTest
import RationalBilliards.Sec10_Mixed.LemmasAtPair

/-!
# The rows of Lemma 10.2

For a pair of labels (tex 4100–4141, 4153–4161, 4279): "The radical of the form on `D̃` is then
`S + ℝ(α p̂ + z₀)`", "The graph comparison gives `dist(y', D̃) ≪ r_j + t_j`" (`dist_le_of_tests`,
tex 4349), and the row test (tex 4343–4354).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric Topology
open scoped ENNReal NNReal MatrixGroups InnerProductSpace

namespace RationalBilliards
namespace Sat14Mix

open StageMixRelV9 MixedForecast MixedCase StratumMixed StageMixedV6 Sat9Mix

/-- **The setting of a pair of labels** (D, tex 4100–4141, 4153–4161, 4279), `x₀, w` the section
cube of the source label.  A theorem at the stage (`Sat14Mix.pairFacts`), not an input:
* `hx, hα0`: `φ(x) = 1` for the reference row; `α ≠ 0`;
* `hmv`: `α p̂ + z₀ ∈ D̃`; `hz₀, hzQ, hK, hzS`: `|z₀| = 1`, `Q' ⟂ z₀`, `K = S ⊕ ℝ z₀ ⊕ Q'`,
  `z₀ ⟂ S`;
* `hx₀, hw, hx₀y, hwy`: the cube lies in the section `{v ∈ D̃ : Ω(v, y) = 1}`;
* `hip`: `p̂` is orthogonal to `D̃` ("the mixed vector is perpendicular to both rows" and the
  canonical flag is isotropic, tex 4096, 4218, 4351);
* `hw₀`: the first direction of the cube is not zero (the cube spans `D̃`, of dimension `p + 2`).
-/
structure PairFacts {n r p : ℕ} (G : PairGeo n r) (φ : En n →L[ℝ] ℝ) (x : En n) (x₀ : En n)
    (w : Fin (p + 1) → En n) (α : ℝ) : Prop where
  hx : φ x = 1
  hα0 : α ≠ 0
  hmv : α • G.pv + G.z₀ ∈ G.Dp
  hz₀ : ‖G.z₀‖ = 1
  hzQ : ∀ v ∈ G.Qp, ⟪G.z₀, v⟫_ℝ = 0
  hK : G.Sp ⊔ G.Qf = G.rad
  hzS : ∀ v ∈ G.Sp, ⟪G.z₀, v⟫_ℝ = 0
  hx₀ : x₀ ∈ G.Dp
  hw : ∀ k, w k ∈ G.Dp
  hx₀y : G.Ω x₀ G.y = 1
  hwy : ∀ k, G.Ω (w k) G.y = 0
  hip : ∀ v ∈ G.Dp, G.Ω G.pv v = 0
  hw₀ : w 0 ≠ 0

/-- **The facts of the source of a row** (D; theorems at the stage, `Sat14Mix.pairFacts_src`, not an
input): `rows`: the rows; `flag`: `Ê_ℓ ⟂ D̃`; `tr`: the flat transport exists; `mix`: `α p̂ + z₀`
is the
mixed vector of the source modulo `W`, and that vector is transported to the terminal one (tex 4137,
4408–4412) -/
structure RowSrc {Zs : Type} {n r p : ℕ} (RS : RowSpec Zs n r p) (jv : ℕ) (ω : Zs) (G : PairGeo n r)
    (xr : En n) (α : ℝ) : Prop where
  rows : RS.IsR jv ω xr G.y
  flag : ∀ Eh ≤ G.Dp, RS.IsE jv ω Eh → ∀ e ∈ Eh, ∀ v ∈ G.Dp, G.Ω e v = 0
  tr : ∃ T, RS.IsT jv ω T
  mix : RS.IsM jv ω (α • G.pv + G.z₀)

/-- an orthonormal frame of a subspace -/
theorem exists_onb {n : ℕ} (U : Submodule ℝ (En n)) :
    ∃ F : Matrix (Fin n) (Fin (Module.finrank ℝ U)) ℝ, F.transpose * F = 1 ∧
      ∀ v : En n, v ∈ U ↔ ∃ a, v = WithLp.toLp 2 (F *ᵥ a) := by
  set b := stdOrthonormalBasis ℝ U with hb
  have e : ∀ a : Fin (Module.finrank ℝ U) → ℝ,
      (WithLp.toLp 2 ((Matrix.of fun i k => (b k : En n) i) *ᵥ a) : En n) =
        ((∑ k, a k • b k : U) : En n) := fun a => by
    ext i
    simp [Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨Matrix.of fun i k => (b k : En n) i, ?_, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · ext k k'
    have h1 := b.inner_eq_ite k k'
    rw [Submodule.coe_inner, PiLp.inner_apply] at h1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  · refine ⟨fun k => b.repr ⟨v, hv⟩ k, ?_⟩
    rw [e, b.sum_repr]
  · rintro ⟨a, rfl⟩
    rw [e]; exact Submodule.coe_mem _

/-- **The constants of the growth bounds of a row** (derived at the stage, `Sat15Mix.growN`, not an
input): `CN` of the wedge, `Cf, Cv` of the terminal truncations, `Cd` of the depth, the rates `Λ_i`,
`λ_i`, `max(λ_{i+1}, 0)` and the slack, and the factor `β_j` of the backward estimate -/
structure GrowNum where
  CN : ℝ
  Cf : ℝ
  Cv : ℝ
  Cd : ℝ
  lam : ℝ
  Lam : ℝ
  μr : ℝ
  εr : ℝ
  β : ℕ → ℝ
  hCN : 0 ≤ CN
  hCf : 0 ≤ Cf
  hCd : 0 ≤ Cd
  hβ : ∀ j, 0 ≤ β j

/-- **The growth bounds at the source of a row** (tex 4140-4149, 4236-4256; a **theorem** at the
retained sources, `Sat15Mix.growRow`, not an input): the terminal truncations, the wedge bound and
the flag bound for every frame of the flag plane (`IsJ0`), the depth and the backward estimate -/
structure GrowRow {Zs : Type} {n r p : ℕ} (RS : RowSpec Zs n r p)
    (IsJ0 : ℕ → Zs → (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → Prop) (N : GrowNum) (jv : ℕ) (ω : Zs)
    (d : ℝ) : Prop where
  cut : RS.IsA ω N.Cf N.Cv
  gr : ∀ k F cJ, IsJ0 jv ω k F cJ → RS.IsW jv ω (k + 1) N.CN ((N.Lam + N.μr + N.εr) * jv) ∧
    RS.IsJ jv ω k F cJ ((N.Lam - N.εr) * jv)
  dep : RS.IsD jv ω N.Cd ((-N.lam + N.εr) * jv)
  back : RS.IsB jv ω d (N.β jv)

/-- **The data of Lemma 10.1 at one row** (classes: `hqp` (D), `hcJ` (C), `hfl`,
`hε₁` (C)): the fields of `Sat9Mix.PytRow` without the frame of `Ê_{ℓ+1} = Ê_ℓ + ℝ p̂` (an
orthonormal frame exists, `exists_onb`; `hfl` is asked for each) and without `e₀, he₀, hmx`
(proved: `α p̂ + z₀` is the mixed vector of the source modulo `W`, `RowSrc.mix`).  The wedge bound,
the depth and the truncations are proved (`GrowRow`). The flag bound is asked as `hfl`: the plane
`Ê_{ℓ+1}` has the
flag plane as its absolute part, with bounded slope (tex 4100, 4237–4241) -/
structure PytRow0 {n r : ℕ} (IsJ0 : (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → Prop)
    (N : GrowNum) (jr : ℝ) (P : En n →L[ℝ] En n)
    (G : PairGeo n r) (Eh : Submodule ℝ (En n)) (xr q : En n) (ε₁ : ℝ) where
  hqp : G.Ω G.pv q = 1
  cJ : ℝ
  hcJ : 0 < cJ
  hfl : ∀ F : Matrix (Fin n)
      (Fin (Module.finrank ℝ (Eh ⊔ Submodule.span ℝ {G.pv} : Submodule ℝ (En n)))) ℝ,
    F.transpose * F = 1 →
    (∀ v : En n, v ∈ Eh ⊔ Submodule.span ℝ {G.pv} ↔ ∃ a, v = WithLp.toLp 2 (F *ᵥ a)) →
      IsJ0 _ F cJ
  hε₁ : pytRate (N.Cd * N.Cv) ‖P‖ (‖G.Ω‖ * N.Cf) ‖G.z₀‖ N.CN (1 + 2 * ‖G.Ω‖ * ‖xr‖ * ‖G.y‖) cJ N.lam
    N.μr N.εr jr ≤ ε₁

/-- the data of Lemma 10.1 at one row -/
theorem PytRow0.toT {n r : ℕ} {IsW : ℕ → ℝ → ℝ → Prop}
    {IsJ : (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → ℝ → Prop} {IsM : En n → Prop}
    {IsA : ℝ → ℝ → Prop} {IsD : ℝ → ℝ → Prop} {T : En n ≃L[ℝ] En n} {P : En n →L[ℝ] En n}
    {G : PairGeo n r} {Eh : Submodule ℝ (En n)} {xr q : En n} {α ε₁ jr : ℝ}
    {IsJ0 : (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → Prop} {N : GrowNum}
    (R : PytRow0 IsJ0 N jr P G Eh xr q ε₁) (hm : IsM (α • G.pv + G.z₀)) (hcut : IsA N.Cf N.Cv)
    (hgr : ∀ k F cJ, IsJ0 k F cJ → IsW (k + 1) N.CN ((N.Lam + N.μr + N.εr) * jr) ∧
      IsJ k F cJ ((N.Lam - N.εr) * jr)) (hdep : IsD N.Cd ((-N.lam + N.εr) * jr)) :
    Nonempty (PytRow IsW IsJ IsM IsA IsD T P G Eh xr q α ε₁) := by
  obtain ⟨F, h1, h2⟩ := exists_onb (Eh ⊔ Submodule.span ℝ {G.pv} : Submodule ℝ (En n))
  obtain ⟨h3, h4⟩ := hgr _ F R.cJ (R.hfl F h1 h2)
  exact ⟨{ R with
    CN := N.CN
    Cf := N.Cf
    Cv := N.Cv
    Cd := N.Cd
    lam := N.lam
    Lam := N.Lam
    μr := N.μr
    εr := N.εr
    jr := jr
    hCN := N.hCN
    hCf := N.hCf
    hCd := N.hCd
    hcut := hcut
    hwedge := h3
    hdep := hdep
    iF := _
    F := F
    hF := h1
    hFr := h2
    e₀ := 0
    hmx := by rw [add_zero]; exact hm
    he₀ := Eh.zero_mem
    hjac := h4 }⟩

/-- **Data for the correction at one row** (classes: `pyt` as `PytRow0`, `hsmall` (C), `hε` (C),
`he₁` (C), `hcont` (G)): the fields of `Sat9Mix.RowCorrT` for the transport `T` of the source,
which is a parameter (it exists, `RowSrc.tr`).  the backward estimate `hback` is proved, with the
factor `β_j` of `GrowNum` -/
structure RowCorr0 {n r : ℕ} (IsJ0 : (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → Prop)
    (N : GrowNum) (jv : ℕ)
    (Cn : (En n ≃L[ℝ] En n) → En n → ℝ → Prop)
    (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n) (Eh : Submodule ℝ (En n))
    (α d : ℝ) (xr q : En n) (e₁ : ℝ) (T : En n ≃L[ℝ] En n) where
  ε₁ : ℝ
  pyt : PytRow0 IsJ0 N jv (G.PY T) G Eh xr q ε₁
  ε : ℝ
  hsmall : N.β jv * dispBound G.Ω q G.z₀ G.H₀ Δ₀ ε₁ * ‖projAlong G.Dp G.Npl‖ ≤ ε
  hε : ε < 1
  he₁ : (ε₁ * ‖G.H₀‖ + dispBound G.Ω q G.z₀ G.H₀ Δ₀ ε₁ * ‖projAlong G.Dp G.Npl‖ * (ε / (1 - ε))) *
    ‖xr‖ ≤ e₁
  hcont : ∀ v₀ : En n,
    v₀ = T.symm (G.PY T (T (graphMap G.H₀ Δ₀ α d (projAlong G.Dp G.Npl (xr + v₀))))) →
      Cn T v₀ (ε / (1 - ε) * ‖xr‖)

/-- the type of the data of a length test on the rows of one alternative (the arguments of
`Sat9Mix.RowSpec.Ln` without the visit) -/
abbrev LnT (Zs : Type) (n r p : ℕ) : Type :=
  PairGeo n r → Submodule ℝ (En n) → En n → (Fin (p + 1) → En n) → Set (Fin (p + 1) → ℝ) →
    ((Fin (p + 1) → ℝ) → Zs) → ℝ → ℝ → ℝ → ℝ → Prop

/-- **Data for the graph tests**, the source `src t` of each row being given: the fields of
`Sat9Mix.GraphRowsT` (classes there) without the setting `PairFacts` and without `hsrc, hrw`; `hiE`
(`Ê_ℓ ⟂ D̃`) is proved from `hEh, hEs` (`Sat14Mix.iE_src`); the transport of a row, the frame of
`Ê_{ℓ+1}` and the identity `hmx` are constructed (`RowCorr0`); `hcy, hCb` are proved from `hbasis`
and the dimension of the cube: the transversality `htr` of the pair (tex 4164–4168) is proved from
the equal cells of the two labels (`Sat15Mix.brBd_geoOf`).  Classes: `hRc` (C), `hEh` (D), `hw0`
(D), `hbasis` (G), `hιQ` (D), `hCE0` (G), `hCE` (G), `hEs` (D), `hqr` (D), `hqB`, `corr`, `hσ` (C),
`hg₀` (C), `hg₀g` (G), `hτc` (C), `hτcr` (C), `hCu` (C), `hCw` (C), `hκ` (C), `hακ` (C), `hlen`
(G), `hs` (C). `Ln0` are the data of the length test without the event of the source ("the source
is a good row", E), which is proved off the exceptional sets (`Sat15Mix.LenRows0`, `hLn` below). -/
structure GraphRows0 (p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (s : ℝ≥0∞) {n r : ℕ} {Zs : Type}
    (RS : RowSpec Zs n r p) (IsJ0 : ℕ → Zs → (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → Prop)
    (N : GrowNum) (Ln0 : LnT Zs n r p) (jv : ℕ) (src : (Fin (p + 1) → ℝ) → Zs)
    (IsPar : Zs → Zs → Prop)
    (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n) (φ : En n →L[ℝ] ℝ) (x : En n) (g : En r)
    (x₀ : En n) (w : Fin (p + 1) → En n)
    (d α c cr τ Cu Cw : ℝ) {k M₀ : ℕ} {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin k → ℝ)}
    (CL : CoverList Ret dsp M₀ ζ) where
  hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  Eh : Submodule ℝ (En n)
  hEh : Eh ≤ G.Dp
  cy : ℝ
  hw0 : w 0 = cy • G.y
  Cb : ℝ
  hbasis : ∀ v ∈ G.Dp, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  ιQ : (Fin k → ℝ) →L[ℝ] En n
  hιQ : ∀ ξ, ιQ ξ ∈ Submodule.span ℝ {G.z₀} ⊔ G.Qp
  CE : ℝ
  hCE0 : 0 ≤ CE
  hCE : ∀ e ∈ Eh, ∀ k ∈ G.rad, ‖e‖ ≤ CE * ‖e + k‖
  hEs : ∀ t ∈ Ret, RS.IsE jv (src t) Eh
  qr : (Fin (p + 1) → ℝ) → En n
  hqr : ∀ t ∈ Ret, RS.IsN jv (src t) G (qr t)
  Bq : ℝ
  hqB : ∀ t ∈ Ret, ‖qr t‖ ≤ Bq
  e₁ : ℝ
  ζ₀ : ℝ
  corr : ∀ t ∈ Ret, ∀ T, RS.IsT jv (src t) T → Nonempty (RowCorr0 (IsJ0 jv (src t)) N jv
    (fun T v₀ B₀ => Nonempty (ContRow RS jv IsPar G (src t) d (cubeRow x₀ w t) (ιQ (dsp t).2.2)
      (dsp t).1 e₁ ζ₀ (dispF G Δ₀ (cubeRow x₀ w t) (qr t)) T v₀ B₀)) G Δ₀ Eh α d
      (cubeRow x₀ w t) (qr t) e₁ T)
  σ : ℝ
  g₀ : ℝ
  hσ : 0 < σ
  hg₀ : 0 < g₀
  hg₀g : g₀ ≤ ‖g‖
  hτc : σ * (1 + ‖φ‖ * ‖x‖) ≤ τ * c
  hτcr : σ * (1 + ‖φ‖ * ‖x‖) ≤ τ * cr
  hCu : σ * ‖x‖ / g₀ + (‖G.Ω‖ * (‖G.H₀‖ * rowB x₀ w) * Bq + (e₁ + ζ₀)) ≤ Cu * c
  hCw : σ * ‖x‖ + (‖Δ₀‖ * rowB x₀ w + (e₁ + ζ₀)) ≤ Cw * cr
  κ : ℝ
  hκ : 0 < κ
  hακ : 2 * (|α| * (‖G.Br G.pv‖ * (angC G CE (rowB x₀ w) * (‖G.H₀‖ * rowB x₀ w +
    (‖G.Ω‖ * (‖G.H₀‖ * rowB x₀ w) * Bq + (e₁ + ζ₀)) * ‖G.pv‖)))) ≤ κ
  δ : ℝ
  hlen : ∀ i ∈ CL.alts, Ln0 G Eh x₀ w (CL.As i) src ⟪G.z₀, ιQ (CL.ctr i).2.2⟫_ℝ κ δ
    (e₁ + (ζ₀ + ‖ιQ‖ * (2 * ζ)))
  hs : (M₀ : ℝ≥0∞) * max (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) *
      (e₁ + (ζ₀ + ‖ιQ‖ * (2 * ζ))) / (σ / Cb)))
      (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * κ / (σ / Cb)) + ENNReal.ofReal δ) ≤ s

/-- **The data of the graph tests from the setting of the pair** -/
def GraphRows0.toT {p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)} {s : ℝ≥0∞} {n r : ℕ} {Zs : Type}
    {RS : RowSpec Zs n r p} {IsJ0 : ℕ → Zs → (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → Prop}
    {N : GrowNum} {Ln0 : LnT Zs n r p} {jv : ℕ} {src : (Fin (p + 1) → ℝ) → Zs}
    {IsPar : Zs → Zs → Prop} {G : PairGeo n r} {Δ₀ : En n →L[ℝ] En n} {φ : En n →L[ℝ] ℝ}
    {x : En n} {g : En r} {x₀ : En n} {w : Fin (p + 1) → En n}
    {d α c cr τ Cu Cw : ℝ} {k M₀ : ℕ} {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin k → ℝ)}
    {CL : CoverList Ret dsp M₀ ζ}
    (R : GraphRows0 p Ret s RS IsJ0 N Ln0 jv src IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (F : PairFacts G φ x x₀ w α) {IsSrc : (Fin (p + 1) → ℝ) → Zs → Prop}
    (hsrc : ∀ t ∈ Ret, IsSrc t (src t))
    (hsr : ∀ t ∈ Ret, RowSrc RS jv (src t) G (cubeRow x₀ w t) α) (hne : Ret.Nonempty)
    (htr : G.Tr) (hgw : ∀ t ∈ Ret, GrowRow RS IsJ0 N jv (src t) d)
    (hLn : ∀ A₀ ⊆ Ret, ∀ Eh a κ δ ζ', Ln0 G Eh x₀ w A₀ src a κ δ ζ' →
      RS.Ln jv G Eh x₀ w A₀ src a κ δ ζ') :
    GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL :=
  { R with
    htr := htr
    hlen := fun i hi => hLn _ (CL.hAsR i hi) _ _ _ _ _ (R.hlen i hi)
    hx := F.hx
    hα0 := F.hα0
    hmv := F.hmv
    hz₀ := F.hz₀
    hzQ := F.hzQ
    hK := F.hK
    hzS := F.hzS
    hx₀ := F.hx₀
    hw := F.hw
    hx₀y := F.hx₀y
    hwy := F.hwy
    hip := F.hip
    hcy := fun h => F.hw₀ (by rw [R.hw0, h, zero_smul])
    hCb := by
      obtain ⟨a₀, a, h1, h2⟩ := R.hbasis _ F.hx₀
      by_contra hn
      have h3 : |a₀| + ∑ i, |a i| ≤ 0 :=
        h2.trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) (norm_nonneg _))
      have h4 : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have h5 : a₀ = 0 := abs_nonpos_iff.1 (by linarith [abs_nonneg a₀])
      have h6 : ∀ i, a i = 0 := fun i => abs_nonpos_iff.1
        ((Finset.single_le_sum (f := fun i => |a i|) (fun i _ => abs_nonneg _)
          (Finset.mem_univ i)).trans (by linarith [abs_nonneg a₀]))
      have h7 : x₀ = 0 := by rw [h1]; simp [h5, h6]
      have h8 := F.hx₀y
      rw [h7] at h8; simp at h8
    hiE := (hsr _ hne.choose_spec).flag _ R.hEh (R.hEs _ hne.choose_spec)
    corr := fun t ht => by
      obtain ⟨T, hT⟩ := (hsr t ht).tr
      obtain ⟨C⟩ := R.corr t ht T hT
      have W := hgw t ht
      obtain ⟨P⟩ := C.pyt.toT (T := T) (hsr t ht).mix W.cut W.gr W.dep
      exact ⟨{ C with T := T, hT := hT, pyt := P, β := N.β jv, hβ := N.hβ jv, hback := W.back }⟩
    src := src
    hsrc := hsrc
    hrw := fun t ht => (hsr t ht).rows }

/-! ## The row test at `ℓ = 0` -/

/-- **The setting of the row test (10.5), `ℓ = 0`** (D, tex 4100–4124, 4349–4352), `x₀, w` the
section cube, `m` the vector `v̂ + z₀` in the representative orthogonal to `x₀`.  A theorem at the
stage (`Sat14Mix.rowFacts`), not an input:
* `S ⊂ K` (`hS`), `z₀` a unit vector (`hz`) orthogonal to `S` (`hzS`); `hSZ`: `SZ` spans
  `S + ℝ z₀`;
* the plane `D̃ = Dp` is `span(x₀, y) + S + ℝ m` (`hD`) and contains the cube (`hx₀, hw`), whose
  points pair to one with `y` (`hxy, hwy`), and `y` (`hy`);
* `m ⟂ x₀, y` (`hmx, hmy`). -/
structure RowFacts {d₀ sz p : ℕ} (Ω : En d₀ →L[ℝ] En d₀ →L[ℝ] ℝ) (Dp S : Submodule ℝ (En d₀))
    (y : Fin d₀ → ℝ) (z₀ m : En d₀) (SZ : Matrix (Fin d₀) (Fin sz) ℝ) (x₀ : En d₀)
    (w : Fin (p + 1) → En d₀) : Prop where
  hΩ : ∀ v, Ω v v = 0
  hS : ∀ s ∈ S, ∀ v, Ω s v = 0
  hz : ‖z₀‖ = 1
  hzS : ∀ s ∈ S, ⟪z₀, s⟫_ℝ = 0
  hSZ : ∀ v ∈ (S ⊔ Submodule.span ℝ {z₀} : Submodule ℝ (En d₀)),
    ∃ c : Fin sz → ℝ, WithLp.ofLp v = SZ *ᵥ c
  hD : ∀ v ∈ Dp, ∃ a b c : ℝ, ∃ s ∈ S, v = a • x₀ + b • WithLp.toLp 2 y + s + c • m
  hy : WithLp.toLp 2 y ∈ Dp
  hxy : Ω x₀ (WithLp.toLp 2 y) = 1
  hwy : ∀ k, Ω (w k) (WithLp.toLp 2 y) = 0
  hmx : Ω m x₀ = 0
  hmy : Ω m (WithLp.toLp 2 y) = 0

/-- **The objects of a source label used by the row test at `ℓ = 0`** (D): the form, the plane `D̃`,
the plane `S(η)`, the vectors `z₀` and `M = v̂ + z₀` -/
structure RowSet (n : ℕ) where
  Ω : En n →L[ℝ] En n →L[ℝ] ℝ
  Dp : Submodule ℝ (En n)
  S : Submodule ℝ (En n)
  z₀ : En n
  M : En n

/-- the representative of `v̂ + z₀` modulo `y` that is orthogonal to the row `x₀` ("the mixed vector
is perpendicular to both rows", tex 4351) -/
noncomputable def RowSet.mx {n : ℕ} (R : RowSet n) (y : Fin n → ℝ) (x₀ : En n) : En n :=
  R.M + R.Ω R.M x₀ • WithLp.toLp 2 y

/-- the constant of the splitting off of the two rows -/
noncomputable def rowC {d₀ : ℕ} (Ω : En d₀ →L[ℝ] En d₀ →L[ℝ] ℝ) (x₀ : En d₀) (y : Fin d₀ → ℝ) : ℝ :=
  1 + 2 * ‖Ω‖ * ‖x₀‖ * ‖(WithLp.toLp 2 y : En d₀)‖

/-- **Data for the row test** (tex 4343–4354), `m` as in `RowFacts`:
* `hy'` (D): `y' ∈ D̃'`. "The graph comparison gives `dist(y', D̃) ≪ r_j + t_j`" (tex 4349) is
  proved from the flat splitting and the graph tests (`dist_le_of_tests`); `η` is the relative
  error. the transversality of the pair and the bound `C_N` of the bracket on `𝒩_a` are proved from
  the equal cells (`Sat15Mix.brBd_geoOf`);
* `Cb, hbasis` (G, tex 3470–3471): `y` has bounded coordinates in the basis of the section;
* `hζ1` (C);
* `htime` (D, tex 4343–4348: "`dTy' = Ω(x,y')Y₂ + o(1)`"): the first parameter of a row is
  `-log Ω(x, y')`;
* `hm, hη, hsmall` (C, "once `|α| + r_j + t_j` is sufficiently small", tex 4353–4354): `v̂` is
  small against `τ` and the error of `y'` too;
* `hbound` (C): the loss `O_τ(ζ)`. -/
structure RowRows0 (p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (s : ℝ≥0∞) {d₀ : ℕ}
    (Dp : Submodule ℝ (En d₀)) (y y' : Fin d₀ → ℝ) (τ : ℝ) (x₀ : En d₀)
    (w : Fin (p + 1) → En d₀) (tm : (Fin (p + 1) → ℝ) → ℝ) (ζ : ℝ)
    (Ω : En d₀ →L[ℝ] En d₀ →L[ℝ] ℝ) (z₀ m : En d₀) (η : ℝ) (PY : Prop) where
  hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  hy' : PY
  Cb : ℝ
  hbasis : ∀ v ∈ Dp, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  hζ1 : ζ ≤ 1
  htime : ∀ t ∈ Ret, Ω (cubeRow x₀ w t) (WithLp.toLp 2 y') = Real.exp (-(tm t))
  hm : ‖m - z₀‖ ≤ 1 / 2
  hη : η ≤ 1 / 2
  hsmall : 2 * rowC Ω x₀ y * (‖(WithLp.toLp 2 y' : En d₀) - WithLp.toLp 2 y‖ +
    2 * η * ‖(WithLp.toLp 2 y' : En d₀)‖) * ‖m - z₀‖ +
      rowC Ω x₀ y * (2 * η * ‖(WithLp.toLp 2 y' : En d₀)‖) ≤ τ / 2
  hbound : ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * (2 * ζ) /
    ((τ / 2) / (‖x₀‖ * (Cb * ‖(WithLp.toLp 2 y : En d₀)‖) + ‖(WithLp.toLp 2 y : En d₀)‖ + 1))) ≤ s

/-- **the coefficient of the mixed vector is bounded**: `c` in `v = a x₀ + b y + s + c m` is at most
`2 C ‖v‖`, since `z₀ ⟂ S`, `‖m - z₀‖ ≤ 1/2` and the two rows split off with bound `C` -/
theorem RowFacts.coef {d₀ sz p : ℕ} {Ω : En d₀ →L[ℝ] En d₀ →L[ℝ] ℝ} {Dp S : Submodule ℝ (En d₀)}
    {y : Fin d₀ → ℝ} {z₀ m : En d₀} {SZ : Matrix (Fin d₀) (Fin sz) ℝ} {x₀ : En d₀}
    {w : Fin (p + 1) → En d₀} (F : RowFacts Ω Dp S y z₀ m SZ x₀ w) (hm : ‖m - z₀‖ ≤ 1 / 2)
    {a b c : ℝ} {s : En d₀} (hs : s ∈ S) :
    |c| ≤ 2 * (rowC Ω x₀ y * ‖a • x₀ + b • WithLp.toLp 2 y + s + c • m‖) := by
  set Y : En d₀ := WithLp.toLp 2 y with hY
  set v := a • x₀ + b • Y + s + c • m with hv
  have hxy : Ω x₀ Y = 1 := F.hxy
  have hmy : Ω m Y = 0 := F.hmy
  have hyx : Ω Y x₀ = -1 := by rw [antisymm F.hΩ, hxy]
  have ha : a = Ω v Y := by simp [hv, hxy, F.hΩ, F.hS s hs, hmy]
  have hb : b = -Ω v x₀ := by simp [hv, hyx, F.hΩ, F.hS s hs, F.hmx]
  have h1 : ‖s + c • m‖ ≤ rowC Ω x₀ y * ‖v‖ := by
    have h2 : s + c • m = v - Ω v Y • x₀ + Ω v x₀ • Y := by
      rw [← ha, show Ω v x₀ = -b by rw [hb]; ring, hv]; module
    have h3 := Ω.le_opNorm₂ v Y
    have h4 := Ω.le_opNorm₂ v x₀
    rw [h2]
    calc _ ≤ ‖v‖ + ‖Ω v Y • x₀‖ + ‖Ω v x₀ • Y‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖v‖ + ‖Ω‖ * ‖v‖ * ‖Y‖ * ‖x₀‖ + ‖Ω‖ * ‖v‖ * ‖x₀‖ * ‖Y‖ := by
          rw [norm_smul, norm_smul]; gcongr
      _ = _ := by rw [rowC]; ring
  have h5 : ⟪z₀, s + c • m⟫_ℝ = c + c * ⟪z₀, m - z₀⟫_ℝ := by
    have e : s + c • m = s + c • z₀ + c • (m - z₀) := by module
    rw [e, inner_add_right, inner_add_right, F.hzS s hs, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, F.hz]
    ring
  have h6 : |⟪z₀, s + c • m⟫_ℝ| ≤ ‖s + c • m‖ := by
    have := abs_real_inner_le_norm z₀ (s + c • m)
    rwa [F.hz, one_mul] at this
  have h7 : |⟪z₀, m - z₀⟫_ℝ| ≤ 1 / 2 := by
    have := abs_real_inner_le_norm z₀ (m - z₀)
    rw [F.hz, one_mul] at this
    exact this.trans hm
  have h8 : |c| ≤ |⟪z₀, s + c • m⟫_ℝ| + |c| * (1 / 2) := by
    have e : c = ⟪z₀, s + c • m⟫_ℝ - c * ⟪z₀, m - z₀⟫_ℝ := by rw [h5]; ring
    calc |c| = |⟪z₀, s + c • m⟫_ℝ - c * ⟪z₀, m - z₀⟫_ℝ| := by rw [← e]
      _ ≤ |⟪z₀, s + c • m⟫_ℝ| + |c * ⟪z₀, m - z₀⟫_ℝ| := abs_sub _ _
      _ ≤ _ := by
          rw [abs_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h7 (abs_nonneg _))
  linarith

lemma near_row {d₀ : ℕ} {Y' Y u : En d₀} {η : ℝ} (h : ‖Y' - u‖ ≤ η * ‖u‖) (hη : η ≤ 1 / 2) :
    ‖Y' - u‖ ≤ 2 * η * ‖Y'‖ ∧ ‖u - Y‖ ≤ ‖Y' - Y‖ + 2 * η * ‖Y'‖ := by
  have h1 : ‖Y' - u‖ ≤ 2 * η * ‖Y'‖ := by
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h
      have hu : u = 0 := norm_eq_zero.1 h0.symm
      have hY : Y' = 0 := by simpa [hu] using norm_le_zero_iff.1 h
      simp [hY, hu]
    · have hη0 : 0 ≤ η := by
        by_contra hn
        have := mul_neg_of_neg_of_pos (not_le.1 hn) h0
        exact absurd ((norm_nonneg _).trans h) (not_le.2 this)
      have h2 : ‖u‖ ≤ ‖Y'‖ + ‖Y' - u‖ := by
        have := norm_sub_le Y' (Y' - u)
        rwa [sub_sub_cancel] at this
      have h3 : ‖u‖ ≤ 2 * ‖Y'‖ := by
        have := mul_le_mul_of_nonneg_right hη h0.le
        linarith
      calc _ ≤ η * ‖u‖ := h
        _ ≤ η * (2 * ‖Y'‖) := mul_le_mul_of_nonneg_left h3 hη0
        _ = _ := by ring
  refine ⟨h1, ?_⟩
  have h2 : u - Y = (Y' - Y) - (Y' - u) := by abel
  rw [h2]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl h1)

/-- the size of the graph over the unit ball allowed by the tests (10.4) (tex 4305–4317, 4349):
`C_N (‖φ‖ C_u ‖g‖ + τ) r_j + (‖φ‖ C_w + τ) t_j`, `r_j = c d |α|`, `t_j = c_r d` -/
noncomputable def rowEta (φn gn d α : ℝ) (T : MixPar) (CN : ℝ) : ℝ :=
  CN * ((φn * T.Cu * gn + T.τ) * (T.c * d * |α|)) + (φn * T.Cw + T.τ) * (T.cr * d)

/-- the bound of the bracket on the values of `H₀` (G, tex 4158–4167) with the transversality -/
def BrBd {n r : ℕ} (G : PairGeo n r) (CN : ℝ) : Prop :=
  G.Tr ∧ 0 ≤ CN ∧ ∀ v ∈ G.Dp, ‖G.H₀ v‖ ≤ CN * ‖G.Br (G.H₀ v)‖

/-- **"The graph comparison gives `dist(y', D̃) ≪ r_j + t_j`"** (tex 4349): a vector `y' = u + h₀
u` of
the partner plane, `u ∈ D̃`, is near `u` when the graph tests (10.4) hold -/
theorem dist_le_of_tests {n r : ℕ} {G : PairGeo n r} {L₀ : En n →L[ℝ] En r} {Δ₀ : En n →L[ℝ] En n}
    {φ : En n →L[ℝ] ℝ} {x : En n} {g : En r} {d α : ℝ} (F : GeoFacts G L₀ Δ₀ φ x g d α)
    {T : MixPar} (hT : MixedForecast.MixedTests ((d * α) • L₀) (d • Δ₀) φ x g (T.c * d * |α|)
      (T.cr * d) T.τ T.Cu T.Cw) {CN : ℝ} (hN : BrBd G CN) {y' u : En n} (hu : u ∈ G.Dp)
    (hy : y' = u + graphMap G.H₀ Δ₀ α d u) :
    ‖y' - u‖ ≤ rowEta ‖φ‖ ‖g‖ d α T CN * ‖u‖ := by
  obtain ⟨-, hN0, hN1⟩ := hN
  obtain ⟨⟨u₀, hu₀, hT1⟩, hT2, hT3⟩ := hT
  have h1 : ‖(d * α) • L₀ u‖ ≤ (‖φ‖ * T.Cu * ‖g‖ + T.τ) * (T.c * d * |α|) * ‖u‖ := by
    have h2 : (d * α) • L₀ u = (((d * α) • L₀) u - φ u • (u₀ • g)) + φ u • (u₀ • g) := by
      rw [sub_add_cancel]; rfl
    have h3 : ‖φ u • (u₀ • g)‖ ≤ ‖φ‖ * ‖u‖ * (T.Cu * (T.c * d * |α|) * ‖g‖) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs u₀]
      exact mul_le_mul (φ.le_opNorm u) (mul_le_mul_of_nonneg_right hu₀ (norm_nonneg _))
        (by positivity) (by positivity)
    rw [h2]
    calc _ ≤ T.τ * (T.c * d * |α|) * ‖u‖ + ‖φ‖ * ‖u‖ * (T.Cu * (T.c * d * |α|) * ‖g‖) :=
          (norm_add_le _ _).trans (add_le_add (hT1 u) h3)
      _ = _ := by ring
  have h2 : ‖(d * α) • G.H₀ u‖ ≤
      CN * ((‖φ‖ * T.Cu * ‖g‖ + T.τ) * (T.c * d * |α|)) * ‖u‖ := by
    calc ‖(d * α) • G.H₀ u‖ = |d * α| * ‖G.H₀ u‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |d * α| * (CN * ‖G.Br (G.H₀ u)‖) := mul_le_mul_of_nonneg_left (hN1 u hu) (abs_nonneg _)
      _ = CN * ‖(d * α) • L₀ u‖ := by rw [norm_smul, Real.norm_eq_abs, F.hL₀]; ring
      _ ≤ CN * ((‖φ‖ * T.Cu * ‖g‖ + T.τ) * (T.c * d * |α|) * ‖u‖) :=
          mul_le_mul_of_nonneg_left h1 hN0
      _ = _ := by ring
  have h3 : ‖d • Δ₀ u‖ ≤ (‖φ‖ * T.Cw + T.τ) * (T.cr * d) * ‖u‖ := by
    have h4 : d • Δ₀ u = ((d • Δ₀) u - φ u • (d • Δ₀) x) + φ u • (d • Δ₀) x := by
      rw [sub_add_cancel]; rfl
    have h5 : ‖φ u • (d • Δ₀) x‖ ≤ ‖φ‖ * ‖u‖ * (T.Cw * (T.cr * d)) := by
      rw [norm_smul]
      exact mul_le_mul (φ.le_opNorm u) hT2 (norm_nonneg _) (by positivity)
    rw [h4]
    calc _ ≤ T.τ * (T.cr * d) * ‖u‖ + ‖φ‖ * ‖u‖ * (T.Cw * (T.cr * d)) :=
          (norm_add_le _ _).trans (add_le_add (hT3 u) h5)
      _ = _ := by ring
  have h4 : y' - u = (d * α) • G.H₀ u + d • Δ₀ u := by
    rw [hy, add_sub_cancel_left]; rfl
  rw [h4, rowEta, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h2 h3)

/-- **The row test of Lemma 10.2 at a failing pair** (tex 4347–4354) from the setting `RowFacts` and
the data `RowRows0` -/
theorem RowRows0.volume_le {p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)} {s : ℝ≥0∞} {d₀ sz : ℕ}
    {Dp S : Submodule ℝ (En d₀)} {y y' : Fin d₀ → ℝ} {SZ : Matrix (Fin d₀) (Fin sz) ℝ} {τ : ℝ}
    {x₀ : En d₀} {w : Fin (p + 1) → En d₀} {tm : (Fin (p + 1) → ℝ) → ℝ} {ζ : ℝ}
    {Ω : En d₀ →L[ℝ] En d₀ →L[ℝ] ℝ} {z₀ m : En d₀} {η : ℝ} {PY : Prop}
    (G : RowRows0 p Ret s Dp y y' τ x₀ w tm ζ Ω z₀ m η PY) (F : RowFacts Ω Dp S y z₀ m SZ x₀ w)
    (hτ : 0 < τ) (hgr : PY → ∃ u ∈ Dp, ‖(WithLp.toLp 2 y' : En d₀) - u‖ ≤ η * ‖u‖)
    (hζ : 0 ≤ ζ) (htb : ∀ t ∈ Ret, |tm t| < ζ)
    (hfail : ¬ ∃ c : Fin sz → ℝ, eucl (y' - y - SZ *ᵥ c) ≤ τ) : volume Ret ≤ s := by
  set Y : En d₀ := WithLp.toLp 2 y with hY
  have hrC : 0 ≤ rowC Ω x₀ y := by rw [rowC]; positivity
  have hxy : Ω x₀ Y = 1 := F.hxy
  have hwy : ∀ k, Ω (w k) Y = 0 := F.hwy
  -- the partner row is near the plane (tex 4349)
  obtain ⟨u, hu, hue⟩ := hgr G.hy'
  obtain ⟨hue', huy⟩ := near_row (Y := Y) hue G.hη
  have hsm : 2 * rowC Ω x₀ y * ‖u - Y‖ * ‖m - z₀‖ +
      rowC Ω x₀ y * (2 * η * ‖(WithLp.toLp 2 y' : En d₀)‖) ≤ τ / 2 := by
    refine le_trans (add_le_add ?_ le_rfl) G.hsmall
    gcongr
  -- the coordinates of `y` in the cube
  obtain ⟨a₀, cy, hcy, hCy⟩ := G.hbasis Y F.hy
  have ha₀ : a₀ = 0 := by
    have h1 := congrArg (fun v => Ω v Y) hcy
    simp only [map_add, map_smul, map_sum, FunLike.coe_add, FunLike.coe_smul,
      FunLike.coe_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hxy, hwy, F.hΩ, smul_eq_mul,
      mul_one, mul_zero, Finset.sum_const_zero, add_zero] at h1
    exact h1.symm
  rw [ha₀, zero_smul, zero_add] at hcy
  rw [ha₀, abs_zero, zero_add] at hCy
  -- the decomposition of `u - y`
  obtain ⟨a, b, c, sv, hsv, hdec⟩ := F.hD _ (Dp.sub_mem hu F.hy)
  have hc := F.coef G.hm (a := a) (b := b) (c := c) hsv
  rw [← hdec] at hc
  refine Sat8Mix.RowRows.volume_le (tm := tm) (y := y) (y' := y') (SZ := SZ)
    { Ω := Ω
      hΩ := F.hΩ
      S := S
      hS := F.hS
      z₀ := z₀
      ph := m - z₀
      α := 1
      hSZ := F.hSZ
      hxy := F.hxy
      hmx := by rw [one_smul, sub_add_cancel]; exact F.hmx
      hmy := by rw [one_smul, sub_add_cancel]; exact F.hmy
      cy := cy
      Cy := G.Cb * ‖Y‖
      hy := hcy
      hCy := hCy
      a := a
      b := b
      c := c
      sv := sv
      e := WithLp.toLp 2 y' - u
      hsv := hsv
      hτ := hτ
      hζ1 := G.hζ1
      hy' := by
        rw [one_smul, sub_add_cancel, ← hdec]; abel
      hsmall := by
        rw [abs_one, mul_one]
        refine le_trans (add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
          (mul_le_mul_of_nonneg_left (b := ‖(WithLp.toLp 2 y' : En d₀) - u‖) hue' hrC))
          (le_trans (le_of_eq ?_) hsm)
        rw [show 1 + 2 * ‖Ω‖ * ‖x₀‖ * ‖(WithLp.toLp 2 y : En d₀)‖ = rowC Ω x₀ y from rfl]
        ring
      hRet := fun t ht => ⟨G.hRc ht, ?_, by rw [G.htime t ht]; exact Real.exp_pos _⟩
      htime := fun t ht => by rw [G.htime t ht, Real.log_exp, neg_neg]
      hbound := G.hbound } hζ htb hfail
  have h2 : Ω (cubeRow x₀ w t) Y = Ω x₀ Y + ∑ k, t k * Ω (w k) Y := by
    simp [cubeRow, map_sum]
  rw [h2, hxy]
  simp [hwy]

end Sat14Mix
end RationalBilliards
