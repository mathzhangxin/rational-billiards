/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec10_Mixed.RowListCovers
import RationalBilliards.Sec10_Mixed.LargeCoefficient

/-!
# Lemmas 10.1 and 10.2 at one pair of labels

`PairGeo`: the objects of a pair of labels. "On rows assigned to the alternative,
`|Ω(H₀x + ap, q_j)| ≤ ζ`" and the other bounds of the rows (`GraphRowsT.row_bounds`), and the graph
tests of Lemma 10.2 at a failing pair of labels (`GraphRowsT.volume_le`, tex 4333–4404).
-/

open MeasureTheory ProbabilityTheory Set Filter Matrix Metric Topology
open scoped ENNReal NNReal MatrixGroups InnerProductSpace

namespace RationalBilliards
namespace Sat9Mix

open StageMixRelV9 MixedForecast MixedCase StratumMixed StageMixedV6

/-! ## 1. Operators and matrices -/

section Mat

variable {n : ℕ}

/-- the matrix of an operator of the Euclidean model -/
noncomputable def opM (L : En n →L[ℝ] En n) : Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ₗ L.toLinearMap ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap)

lemma opM_mulVec (L : En n →L[ℝ] En n) (v : En n) :
    WithLp.ofLp (L v) = opM L *ᵥ WithLp.ofLp v := by
  rw [opM, LinearMap.toMatrix'_mulVec]
  rfl

/-- the matrix of a bilinear form -/
noncomputable def biM (Ω : En n →L[ℝ] En n →L[ℝ] ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => Ω (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

lemma sum_single (v : En n) : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

lemma biM_form (Ω : En n →L[ℝ] En n →L[ℝ] ℝ) (u v : En n) :
    Ω u v = form (biM Ω) (WithLp.ofLp u) (WithLp.ofLp v) := by
  have h1 : ∀ w : En n, Ω w v = ∑ j, v j * Ω w (EuclideanSpace.single j 1) := fun w => by
    conv_lhs => rw [sum_single v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have h2 : ∀ w : En n, Ω u w = ∑ i, u i * Ω (EuclideanSpace.single i 1) w := fun w => by
    have h3 : ∀ L : En n →L[ℝ] ℝ, L u = ∑ i, u i * L (EuclideanSpace.single i 1) := fun L => by
      conv_lhs => rw [sum_single u]
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    exact h3 (Ω.flip w)
  rw [h2]
  simp only [form, dotProduct, mulVec, biM, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma biM_symp {Ω : En n →L[ℝ] En n →L[ℝ] ℝ} {T : En n →L[ℝ] En n}
    (h : ∀ u v, Ω (T u) (T v) = Ω u v) : (opM T).transpose * biM Ω * opM T = biM Ω := by
  have key : ∀ u v : Fin n → ℝ, u ⬝ᵥ ((opM T).transpose * biM Ω * opM T) *ᵥ v =
      u ⬝ᵥ biM Ω *ᵥ v := fun u v => by
    have h1 := h (WithLp.toLp 2 u) (WithLp.toLp 2 v)
    rw [biM_form, biM_form, opM_mulVec, opM_mulVec] at h1
    simp only [form] at h1
    rw [← h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose]
  ext i j
  have := key (Pi.single i 1) (Pi.single j 1)
  simpa using this

end Mat

/-! ## 2. The objects of a pair of labels -/

/-- **The objects of a pair of labels** (D; "Include in the data the original `η`, `S`, `z₀`, both
second rows, the source section and its frame, …, the chosen `p, p̂`, and the two scaled maps `H₀,
Δ₀`", tex 4281–4285): the form `Ω`, the second row `y` of the source, `pv = p̂`, `z₀`; `H₀ = H/(dα)`
with `H + Δ` the graph of the partner plane over `D̃` along `Npl = 𝒩_a ⊕ Q'` (tex 4157–4185); `Br`
the bracket `[·]_{D̄}`; `D₀ = D`, `Dp = D̃`, `Qp = Q'`; `Tr` the event that `Npl` is complementary
to both enlarged planes ("Then `𝒩_a ⊕ Q'` is complementary to `D̃` throughout a sufficiently small
neighborhood", tex 4164–4167). -/
structure PairGeo (n r : ℕ) where
  Ω : En n →L[ℝ] En n →L[ℝ] ℝ
  y : En n
  pv : En n
  z₀ : En n
  H₀ : En n →L[ℝ] En n
  Br : En n →L[ℝ] En r
  D₀ : Submodule ℝ (En n)
  Dp : Submodule ℝ (En n)
  Qp : Submodule ℝ (En n)
  Npl : Submodule ℝ (En n)
  Tr : Prop

/-- the radical `K` of the form (tex 782, 4103) -/
def PairGeo.rad {n r : ℕ} (G : PairGeo n r) : Submodule ℝ (En n) :=
  LinearMap.ker (G.Ω : En n →ₗ[ℝ] En n →L[ℝ] ℝ)

lemma PairGeo.mem_rad {n r : ℕ} {G : PairGeo n r} {v : En n} : v ∈ G.rad ↔ ∀ u, G.Ω v u = 0 :=
  LinearMap.mem_ker.trans ⟨fun h u => by
    have h' : G.Ω v = 0 := h
    rw [h']; rfl, fun h => ContinuousLinearMap.ext h⟩

/-- `S = D ∩ K` (tex 4102; `D = span(x, y, Ê_ℓ, S)`) -/
def PairGeo.Sp {n r : ℕ} (G : PairGeo n r) : Submodule ℝ (En n) := G.D₀ ⊓ G.rad

/-- **the plane `D(x) = span(x, y) + Ê_ℓ + S` of the row `x`** (D, tex 4100–4102, 4385),
`Eh = Ê_ℓ`. -/
def PairGeo.Dx {n r : ℕ} (G : PairGeo n r) (Eh : Submodule ℝ (En n)) (x : En n) :
    Submodule ℝ (En n) := (Submodule.span ℝ {x, G.y} ⊔ Eh) ⊔ G.Sp

/-- `D(x) + K = D(x) ⊕ ℝ z₀ ⊕ Q'`: the vectors whose absolute part lies in
`P_ℓ(x) = span(πx, πy, E_ℓ)` (tex 4385–4389); it depends on the row -/
def PairGeo.PK {n r : ℕ} (G : PairGeo n r) (Eh : Submodule ℝ (En n)) (x : En n) :
    Submodule ℝ (En n) := (G.Dx Eh x ⊔ G.Qp) ⊔ Submodule.span ℝ {G.z₀}

/-- the distance of `v` to `D(x) + K`, i.e. up to bounded factors the distance of `π v` to `P_ℓ(x)`
-/
noncomputable def PairGeo.dist' {n r : ℕ} (G : PairGeo n r) (Eh : Submodule ℝ (En n)) (x v : En n) :
    ℝ := ‖v - (G.PK Eh x).starProjection v‖

/-- **The relations between the objects of a pair and its test objects** `L₀, Δ₀, φ, x, g`.  Proved
for the objects of the stage (`Sat9Mix.mixGeo_facts`): not an input. -/
structure GeoFacts {n r : ℕ} (G : PairGeo n r) (L₀ : En n →L[ℝ] En r) (Δ₀ : En n →L[ℝ] En n)
    (φ : En n →L[ℝ] ℝ) (x : En n) (g : En r) (d α : ℝ) : Prop where
  hΩ : ∀ v, G.Ω v v = 0
  /-- `L₀ = [H₀]_{D̄}` -/
  hL₀ : ∀ v, L₀ v = G.Br (G.H₀ v)
  /-- `g = [p̂]_{D̄}` -/
  hg : g = G.Br G.pv
  hvan : ∀ v ∈ G.Dpᗮ, L₀ v = 0 ∧ Δ₀ v = 0 ∧ φ v = 0
  hφ : φ x = 1 → ∀ v ∈ G.Dp, φ v = G.Ω v G.y
  hBr : φ x = 1 → G.Tr → ∀ v ∈ G.Dp ⊔ G.Qp, G.Br v = 0
  hΔQ : ∀ u, Δ₀ u ∈ G.Qp
  hcompl : φ x = 1 → G.Tr → IsCompl G.Dp G.Npl
  hgr : φ x = 1 → G.Tr → 0 < d → α ≠ 0 → ∀ u ∈ G.Dp, graphMap G.H₀ Δ₀ α d u ∈ G.Npl
  hD₀ : G.D₀ ≤ G.Dp
  hQN : G.Qp ≤ G.Npl

open Classical in
/-- **The projection `π_D` onto `D̃` along the graph complement** (tex 4252–4253) -/
noncomputable def projAlong {n : ℕ} (Dp Npl : Submodule ℝ (En n)) : En n →L[ℝ] En n :=
  if h : IsCompl Dp Npl then LinearMap.toContinuousLinearMap (Dp.projection Npl h) else 0

lemma projAlong_mem {n : ℕ} {Dp Npl : Submodule ℝ (En n)} (h : IsCompl Dp Npl) (v : En n) :
    projAlong Dp Npl v ∈ Dp := by
  rw [projAlong, dite_eq_left h]
  exact Submodule.projection_apply_mem h v

lemma projAlong_add {n : ℕ} {Dp Npl : Submodule ℝ (En n)} (h : IsCompl Dp Npl) {x m : En n}
    (hx : x ∈ Dp) (hm : m ∈ Npl) : projAlong Dp Npl (x + m) = x := by
  rw [projAlong, dite_eq_left h, map_add]
  change Dp.projection Npl h x + Dp.projection Npl h m = x
  rw [Submodule.projection_apply_of_mem_left h hx, Submodule.projection_apply_of_mem_right h hm,
    add_zero]

/-! ## 2b. The projection `P_Y` -/

/-- `Q = ℝ z₀ ⊕ Q'` -/
noncomputable def PairGeo.Qf {n r : ℕ} (G : PairGeo n r) : Submodule ℝ (En n) :=
  Submodule.span ℝ {G.z₀} ⊔ G.Qp

/-- the plane `w^⊥ = {v : Ω(v, w) = 0}` -/
noncomputable def perpF {n : ℕ} (Ω : En n →L[ℝ] En n →L[ℝ] ℝ) (w : En n) : Submodule ℝ (En n) :=
  LinearMap.ker ((Ω.flip w : En n →L[ℝ] ℝ) : En n →ₗ[ℝ] ℝ)

lemma mem_perpF {n : ℕ} {Ω : En n →L[ℝ] En n →L[ℝ] ℝ} {w v : En n} : v ∈ perpF Ω w ↔ Ω v w = 0 :=
  Iff.rfl

/-- **The image of `P_Y`**: "Choose its image as `Q` plus the flat orthogonal complement of `Q + (T
D̃ ∩ Y₂^⊥)` inside `Y₂^⊥`" (tex 4192–4194); `M = T D̃` -/
noncomputable def imPY {n : ℕ} (Ω : En n →L[ℝ] En n →L[ℝ] ℝ) (Q M : Submodule ℝ (En n)) (w : En n) :
    Submodule ℝ (En n) :=
  Q ⊔ (perpF Ω w ⊓ (Q ⊔ M ⊓ perpF Ω w)ᗮ)

/-- **"Such a projection exists, since `T D̃` contains a row pairing to one with `Y₂`, and `Q`
intersects its kernel trivially"** (tex 4190–4192) -/
theorem isCompl_imPY {n : ℕ} {Ω : En n →L[ℝ] En n →L[ℝ] ℝ} {Q M : Submodule ℝ (En n)} {w : En n}
    (hQ : ∀ q ∈ Q, Ω q w = 0) (hM : ∃ x ∈ M, Ω x w = 1) (hQM : ∀ v ∈ Q, v ∈ M → v = 0) :
    IsCompl (imPY Ω Q M w) M := by
  set N := Q ⊔ M ⊓ perpF Ω w with hN
  have hNW : N ≤ perpF Ω w := sup_le (fun q hq => hQ q hq) inf_le_right
  constructor
  · refine Submodule.disjoint_def.2 fun v hv hvM => ?_
    obtain ⟨q, hq, c, hc, rfl⟩ := Submodule.mem_sup.1 hv
    have h1 : q + c ∈ perpF Ω w := Submodule.add_mem _ (hQ q hq) hc.1
    have h2 : q + c ∈ N := Submodule.mem_sup_right ⟨hvM, h1⟩
    have h3 : c ∈ N := by
      have := N.sub_mem h2 (Submodule.mem_sup_left hq)
      rwa [add_sub_cancel_left] at this
    have h4 : c = 0 := inner_self_eq_zero.1 ((Submodule.mem_orthogonal N c).1 hc.2 c h3)
    rw [h4, add_zero] at hvM ⊢
    exact hQM q hq hvM
  · rw [codisjoint_iff_le_sup]
    intro v _
    obtain ⟨x, hx, hx1⟩ := hM
    set v' := v - Ω v w • x with hv'
    have h1 : v' ∈ perpF Ω w := by
      rw [mem_perpF, hv']
      simp [hx1]
    have h2 : N.starProjection v' ∈ N := Submodule.starProjection_apply_mem _ _
    obtain ⟨q, hq, m, hm, h3⟩ := Submodule.mem_sup.1 h2
    refine Submodule.mem_sup.2 ⟨q + (v' - N.starProjection v'), Submodule.add_mem_sup hq
      ⟨Submodule.sub_mem _ h1 (hNW h2), Submodule.sub_starProjection_mem_orthogonal v'⟩,
      m + Ω v w • x, M.add_mem hm.1 (M.smul_mem _ hx), ?_⟩
    rw [← h3, hv']; abel

/-- **The projection `P_Y`** of a source row (D, tex 4189–4194): kernel `T D̃`, image `imPY`;
`T y` is a multiple of `Y₂`. -/
noncomputable def PairGeo.PY {n r : ℕ} (G : PairGeo n r) (T : En n ≃L[ℝ] En n) : En n →L[ℝ] En n :=
  projAlong (imPY G.Ω G.Qf (G.Dp.map (T : En n →ₗ[ℝ] En n)) (T G.y))
    (G.Dp.map (T : En n →ₗ[ℝ] En n))

/-- the properties of the projection `P_Y` used by Lemma 10.1 and by the correction (tex 4189–4190,
4252–4256); proved for `PairGeo.PY` (`PairGeo.pyFacts`) -/
structure PYFacts {n r : ℕ} (T : En n ≃L[ℝ] En n) (P : En n →L[ℝ] En n) (G : PairGeo n r) : Prop
  where
  hTQ : ∀ v ∈ G.Qf, T v = v
  hPQ : ∀ v ∈ G.Qf, P v = v
  hP2 : ∀ v, P (P v) = P v
  hPker : ∀ v, P v = 0 ↔ ∃ u ∈ G.Dp, T u = v
  hPy : ∀ v, G.Ω (P v) (T G.y) = 0

/-- a projection along a complement: value, fixed points, kernel -/
lemma projAlong_spec {n : ℕ} {Dp Npl : Submodule ℝ (En n)} (h : IsCompl Dp Npl) :
    (∀ v ∈ Dp, projAlong Dp Npl v = v) ∧ ∀ v, projAlong Dp Npl v = 0 ↔ v ∈ Npl := by
  refine ⟨fun v hv => by simpa using projAlong_add h hv Npl.zero_mem, fun v =>
    ⟨fun h0 => ?_, fun hv => ?_⟩⟩
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      (h.sup_eq_top ▸ Submodule.mem_top : v ∈ Dp ⊔ Npl)
    rw [projAlong_add h ha hb] at h0
    rwa [h0, zero_add]
  · simpa using projAlong_add h Dp.zero_mem hv

/-- **The projection `P_Y` exists and has its properties** (tex 4189–4194), from: `T` preserves the
form and fixes `Q ⊂ K`; a row `x ∈ D̃` with `Ω(x, y) = 1`; `Q ∩ D̃ = 0` -/
theorem PairGeo.pyFacts {n r : ℕ} (G : PairGeo n r) {T : En n ≃L[ℝ] En n}
    (hTΩ : ∀ u v, G.Ω (T u) (T v) = G.Ω u v)
    (hK : ∀ q ∈ G.Qf, ∀ v, G.Ω q v = 0) (hTK : ∀ q, (∀ v, G.Ω q v = 0) → T q = q)
    {x : En n} (hx : x ∈ G.Dp) (hxy : G.Ω x G.y = 1) (hQD : ∀ q ∈ G.Qf, q ∈ G.Dp → q = 0) :
    PYFacts T (G.PY T) G := by
  have hTQ : ∀ v ∈ G.Qf, T v = v := fun v hv => hTK v (hK v hv)
  have hc := isCompl_imPY (Ω := G.Ω) (Q := G.Qf) (M := G.Dp.map (T : En n →ₗ[ℝ] En n)) (w := T G.y)
    (fun q hq => hK q hq _) ⟨T x, ⟨x, hx, rfl⟩, by rw [hTΩ, hxy]⟩ (by
      rintro v hv ⟨u, hu, rfl⟩
      have h1 : T (T u) = T u := hTQ _ hv
      have h2 : T u = u := T.injective h1
      change T u = 0
      rw [h2]
      refine hQD u ?_ hu
      have h3 : T u ∈ G.Qf := hv
      rwa [h2] at h3)
  obtain ⟨h1, h2⟩ := projAlong_spec hc
  have h3 : ∀ v, G.PY T v ∈ imPY G.Ω G.Qf (G.Dp.map (T : En n →ₗ[ℝ] En n)) (T G.y) :=
    projAlong_mem hc
  refine ⟨hTQ, fun v hv => h1 v (Submodule.mem_sup_left hv), fun v => h1 _ (h3 v), fun v => h2 v,
    fun v => ?_⟩
  obtain ⟨q, hq, c, hc', h4⟩ := Submodule.mem_sup.1 (h3 v)
  rw [← h4, map_add]
  change G.Ω q _ + G.Ω c _ = 0
  rw [hK q hq, zero_add]
  exact hc'.1

/-! ## 3. What is read from the source of a row -/

/-- **What the row data read from the source of a row**. `Zs` the sources. For the visit `j` and
the source `ω`:
* `IsR j ω x y`: `x, y` are the two rows of `a_{-j} ω` (tex 3719–3720);
* `IsT j ω T`: `T` is the flat transport of `ω` from the visit `j` to the time zero ("Transport
  with the actual flat matrices", tex 4193–4197);
* `IsN j ω G q`: `q` is the representative `q_j` of `F/G` at `ω`, divided by `Ω(p̂, q_j)`, modulo
  the radical of the form (tex 4198–4221);
* `IsW j ω k C R`: the transport of `ω` expands `k`-volumes of vectors orthogonal to the two rows
  by at most `C e^R` (Lemma 5.5; tex 4236–4243);
* `IsJ j ω k F c R`: the transport of `ω` expands the volume of the frame `F` of `Ê_k` by at least
  `c e^R` (the absolute flag bound; tex 4240–4241);
* `IsB j ω d β`: `d ‖T⁻¹‖ ≤ β` on `Y₂^⊥` (Lemma 5.5 in degree one, (5.3); tex 4254–4256);
* `IsE j ω Eh`: `Eh` is the lift `Ê_ℓ` at the earlier end of `ω` of the flag plane `E_ℓ` of the
  source, with `E_ℓ = F^⊥` (tex 4096, 4285);
* `IsD j ω C_d R`: the inverse quotient length of the pulled-back representative at `ω` is at most
  `C_d e^R` ("`log|α| = -λ_{ℓ+1} j + o(j)`", tex 4144; E, Corollary 5.9);
* `IsM j ω V`: `V` is the mixed vector `v̂ + z₀` of the source at the visit `j`, modulo the plane
  `W = span(y, S, Ê_ℓ)` (D, tex 4137: "write the flat transport of `v̂_Y` as `α p̂` modulo `Ê_ℓ`");
* `IsA ω C_f C_v`: **the two truncations at the terminal label** ("At terminal hits truncate `v̂_Y`
  above, and its absolute quotient norm away from zero", tex 4140–4142; C): `|v̂_Y + z₀| ≤ C_v`,
  and the terminal representative `w` of `F_Y/G_Y` pairs with it away from zero,
  `‖w‖ ≤ C_f |Ω(v̂_Y, w)|`. No visit, no scalar `α` and no transport enters.
* `IsX j ω d X`: `X` is the first row of the terminal point `ω` and `d = e^{-j}` ("`X = T x / d`",
  tex 1630–1636);
* `IsC j ω ω' θ`: the setting of chart continuation at the source `ω` and the point `ω'` (C, tex
  4263–4273; `Sat16Mix.SrcCont`): the marked ends of `ω` in compact sets, the two earlier points in
  one sheet, `θ` small enough for these sets;
* `Ln j G Eh x₀ w A src a κ δ ζ'`: the data of the length test on the rows `A` of an alternative,
  `src t` the source of the row `t`, `a` the scalar of the alternative (tex 4377–4404). The stage
  uses one such record, `Sat10Mix.mixSpec`, whose relations are equations with the objects of the
  stratum. -/
structure RowSpec (Zs : Type) (n r p : ℕ) where
  IsR : ℕ → Zs → En n → En n → Prop
  IsT : ℕ → Zs → (En n ≃L[ℝ] En n) → Prop
  IsN : ℕ → Zs → PairGeo n r → En n → Prop
  IsW : ℕ → Zs → ℕ → ℝ → ℝ → Prop
  IsJ : ℕ → Zs → (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → ℝ → Prop
  IsB : ℕ → Zs → ℝ → ℝ → Prop
  IsM : ℕ → Zs → En n → Prop
  IsA : Zs → ℝ → ℝ → Prop
  IsD : ℕ → Zs → ℝ → ℝ → Prop
  IsE : ℕ → Zs → Submodule ℝ (En n) → Prop
  IsX : ℕ → Zs → ℝ → En n → Prop
  IsC : ℕ → Zs → Zs → ℝ → Prop
  Ln : ℕ → PairGeo n r → Submodule ℝ (En n) → En n → (Fin (p + 1) → En n) → Set (Fin (p + 1) → ℝ) →
    ((Fin (p + 1) → ℝ) → Zs) → ℝ → ℝ → ℝ → ℝ → Prop

/-- **The relations of a row with the plane `Ê_ℓ`** that give `F(x) = P_ℓ(x)^⊥` by a dimension count
(tex 4385–4391): the row pairs to one with `y`, `Ê_ℓ` is orthogonal to both rows and meets `K`
trivially, `K = S ⊕ ℝ z₀ ⊕ Q'`.  Proved from the data of the pair (`GraphRowsT.rowPl`), not an
input. -/
structure RowPl {n r : ℕ} (G : PairGeo n r) (Eh : Submodule ℝ (En n)) (x : En n) : Prop where
  xy : G.Ω x G.y = 1
  ex : ∀ e ∈ Eh, G.Ω e x = 0
  ey : ∀ e ∈ Eh, G.Ω e G.y = 0
  inj : ∀ e ∈ Eh, e ∈ G.rad → e = 0
  K : G.rad ≤ G.Sp ⊔ G.Qf

/-- **The consequences of `RowSpec` that the proof uses**; proved for the record of the stage
(`Sat10Mix.mixSpec_sound`): not an input.
* `form`: the transport preserves the form;
* `fix`: it fixes the radical `K` of the form ("The kernel `K` is fixed in the labelled frames",
  tex 782);
* `perp`: `q_j` is orthogonal to the two rows ("because `q_j ∈ B_Z`", tex 4221–4223);
* `wedge`, `jac`: the wedge bound and the lower bound of the denominator of Lemma 10.1;
* `back`: the compact backward estimate;
* `depth`: `‖Ω(·, T q_j)‖ ≪ |Ω(V, q_j)|`, `V` the mixed vector of the source:
  "`‖T_a q_j‖ ≪ b_j ≍ |α|`" (tex 4142–4144, 4222–4226), from the transport of `V` to the terminal
  mixed vector and the lower truncation there;
* `depthU`: `|Ω(V, q_j)| ≤ C_d C_v e^R`, the upper bound of `|α|`, from the upper truncation;
* `eperp`: `q_j` is orthogonal to `Ê_ℓ` ("both terms kill `Ê_ℓ`", tex 4218; `q_j ∈ F = E_ℓ^⊥`);
* `pair`: the two rows of a point pair to one;
* `cont`: chart continuation ("Chart continuation gives the common matrix", tex 4270–4271): the
  second point has the matrix of the source;
* `term`: `T x = d X` ("`X = T x / d`", tex 1630–1636);
* `len`: the length test (tex 4394–4404): a set of rows of one alternative with
  `dist(π(H₀ x + a p̂), P_ℓ(x)) ≫ κ` and `|Ω(H₀ x + a p̂, q)| ≤ ζ'` has volume at most `δ`. -/
structure RowSpec.Sound {Zs : Type} {n r p : ℕ} (RS : RowSpec Zs n r p) (j : ℕ)
    (G : PairGeo n r) : Prop where
  form : ∀ ω T, RS.IsT j ω T → ∀ u v, G.Ω (T u) (T v) = G.Ω u v
  fix : ∀ ω T, RS.IsT j ω T → ∀ q, (∀ v, G.Ω q v = 0) → T q = q
  perp : ∀ ω x q, RS.IsR j ω x G.y → RS.IsN j ω G q → G.Ω x q = 0 ∧ G.Ω G.y q = 0
  wedge : ∀ ω T x k C R, RS.IsT j ω T → RS.IsR j ω x G.y → RS.IsW j ω k C R →
    ∀ W : Matrix (Fin n) (Fin k) ℝ,
      (∀ a, G.Ω (WithLp.toLp 2 (W *ᵥ a)) x = 0 ∧ G.Ω (WithLp.toLp 2 (W *ᵥ a)) G.y = 0) →
        gramDet (opM (T : En n →L[ℝ] En n) * W) ≤ (C * Real.exp R) ^ 2 * gramDet W
  jac : ∀ ω T k (F : Matrix (Fin n) (Fin k) ℝ) c R, RS.IsT j ω T → RS.IsJ j ω k F c R →
    (c * Real.exp R) ^ 2 ≤ gramDet (opM (T : En n →L[ℝ] En n) * F)
  back : ∀ ω T x d β, RS.IsT j ω T → RS.IsR j ω x G.y → RS.IsB j ω d β →
    ∀ v, G.Ω v (T G.y) = 0 → d * ‖T.symm v‖ ≤ β * ‖v‖
  depth : ∀ ω T q V Cf Cv, RS.IsT j ω T → RS.IsN j ω G q → RS.IsM j ω V → RS.IsA ω Cf Cv →
    ∀ v, |G.Ω v (T q)| ≤ ‖G.Ω‖ * Cf * |G.Ω V q| * ‖v‖
  depthU : ∀ ω T q V Cf Cv Cd R, RS.IsT j ω T → RS.IsN j ω G q → RS.IsM j ω V → RS.IsA ω Cf Cv →
    RS.IsD j ω Cd R → |G.Ω V q| ≤ Cd * Real.exp R * Cv
  eperp : ∀ ω q Eh, RS.IsE j ω Eh → RS.IsN j ω G q → ∀ v ∈ Eh, G.Ω v q = 0
  pair : ∀ ω x y, RS.IsR j ω x y → G.Ω x y = 1
  cont : ∀ ω ω' T x y y' v c d X X' θ, RS.IsC j ω ω' θ → RS.IsT j ω T → RS.IsR j ω x y →
    RS.IsR j ω' (c⁻¹ • (x + v)) y' → RS.IsX j ω d X → RS.IsX j ω' d X' → |c - 1| ≤ θ →
    ‖y' - y‖ ≤ θ → ‖d⁻¹ • T v‖ ≤ θ → RS.IsT j ω' T
  term : ∀ ω T x y d X, RS.IsT j ω T → RS.IsR j ω x y → RS.IsX j ω d X → T x = d • X
  len : ∀ (Eh : Submodule ℝ (En n)) (x₀ : En n) (w : Fin (p + 1) → En n) (A : Set (Fin (p + 1) → ℝ))
    (src : (Fin (p + 1) → ℝ) → Zs) (a κ δ ζ' : ℝ) (qr : (Fin (p + 1) → ℝ) → En n),
    A ⊆ Icc (0 : Fin (p + 1) → ℝ) 1 → (∀ t ∈ A, RS.IsN j (src t) G (qr t)) →
    (∀ t ∈ A, RS.IsR j (src t) (cubeRow x₀ w t) G.y) → (∀ t ∈ A, RS.IsE j (src t) Eh) →
    (∀ t ∈ A, RowPl G Eh (cubeRow x₀ w t)) →
    RS.Ln j G Eh x₀ w A src a κ δ ζ' → ∀ Rem ⊆ A, MeasurableSet Rem →
    (∀ t ∈ Rem, κ < 2 * (‖G.Br‖ * G.dist' Eh (cubeRow x₀ w t)
        (G.H₀ (cubeRow x₀ w t) + a • G.pv)) ∧
      |G.Ω (G.H₀ (cubeRow x₀ w t) + a • G.pv) (qr t)| ≤ ζ') → volume Rem ≤ ENNReal.ofReal δ

/-! ## 3b. Lemma 10.1 at one row -/

/-- **The data of Lemma 10.1 at one row** `xr` with the normal `q` (tex 4193–4249). Parameters:
the transport `T`, the projection `P = P_Y`, the objects of the pair, `Eh = Ê_ℓ`. Fields:
* `T` preserves the form by `RowSpec.Sound.form`, and the properties of the projection `P_Y` are
  `PYFacts`;
* `hqp` (D): `q_j` is the pulled-back representative of `F/G` with `Ω(p̂, q_j) = 1` (tex
  4198–4221); its orthogonality to `Ê_ℓ` and to the two rows is `RowSpec.Sound.eperp, perp`;
* `F, hF, hFr` (D): an orthonormal frame of `Ê_{ℓ+1} = Ê_ℓ + ℝ p̂` ("an orthonormal basis of
  `Ê_i`", tex 4237);
* `hmx` (D, tex 4137): `α p̂ + z₀ + e₀`, `e₀ ∈ Ê_ℓ`, is the mixed vector of the source of the row
  modulo `W` (the relation `RowSpec.IsM`, parameter `IsM`): this **defines** `α p̂`;
* `hcut` (C, tex 4140–4142): the truncations of the terminal mixed vector at the terminal label
  (the relation `RowSpec.IsA`, parameter `IsA`; they cost little mass for the one law `ν`,
  `Sat13Mix.exists_termCut_mass`). Both consequences are proved, from the transport of the mixed
  vector (`Sat12Mix.TermVec`): `‖Ω(·, T q_j)‖ ≪ |α|` (tex 4222–4226, 2067; `RowSpec.Sound.depth`)
  in absolute cohomology, and `|α| ≪ e^{(-λ_i + ε) j}` (`RowSpec.Sound.depthU`). A bound of
  `‖T q_j‖` in `V` would bound the relative part of the transport, which is not in the paper;
* `hwedge` (Lemma 5.5; the relation `RowSpec.IsW` at the source of the row, parameter `IsW`),
  `hjac` (the absolute flag bound; the relation `RowSpec.IsJ` at the source, parameter `IsJ`): the
  growth bounds on the retained set (tex 4240–4249), with the rates `Lam = Λ_i`, `lam = λ_i`,
  `μr = max(λ_{i+1}, 0)`, the slack `εr`, the time `jr`;
* `Cd, hCd, hdep` (Corollary 5.9; the relation `RowSpec.IsD` at the source, parameter `IsD`): the
  inverse quotient length is at most `C_d e^{(-λ_i + ε) j}`. With the upper truncation `C_v` it
  gives `|α| ≤ C_d C_v e^{(-λ_i + ε) j}` (`PytRow.alpha_le`; tex 4143–4149: "By the nondegenerate
  pairing between `E_{ℓ+1}/E_ℓ` and `F/G`");
* `hε₁` (D): the error of Lemma 10.1 at these constants is at most `ε₁`. -/
structure PytRow {n r : ℕ} (IsW : ℕ → ℝ → ℝ → Prop)
  (IsJ : (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → ℝ → Prop) (IsM : En n → Prop)
  (IsA : ℝ → ℝ → Prop) (IsD : ℝ → ℝ → Prop) (T : En n ≃L[ℝ] En n) (P : En n →L[ℝ] En n)
  (G : PairGeo n r)
    (Eh : Submodule ℝ (En n)) (xr q : En n) (α ε₁ : ℝ) where
  hqp : G.Ω G.pv q = 1
  iF : ℕ
  F : Matrix (Fin n) (Fin iF) ℝ
  hF : F.transpose * F = 1
  hFr : ∀ v : En n, v ∈ Eh ⊔ Submodule.span ℝ {G.pv} ↔ ∃ a, v = WithLp.toLp 2 (F *ᵥ a)
  Cf : ℝ
  Cd : ℝ
  Cv : ℝ
  e₀ : En n
  CN : ℝ
  cJ : ℝ
  lam : ℝ
  Lam : ℝ
  μr : ℝ
  εr : ℝ
  jr : ℝ
  hCN : 0 ≤ CN
  hcJ : 0 < cJ
  hCf : 0 ≤ Cf
  hmx : IsM (α • G.pv + G.z₀ + e₀)
  hcut : IsA Cf Cv
  hwedge : IsW (iF + 1) CN ((Lam + μr + εr) * jr)
  hjac : IsJ iF F cJ ((Lam - εr) * jr)
  he₀ : e₀ ∈ Eh
  hCd : 0 ≤ Cd
  hdep : IsD Cd ((-lam + εr) * jr)
  hε₁ : pytRate (Cd * Cv) ‖P‖ (‖G.Ω‖ * Cf) ‖G.z₀‖ CN (1 + 2 * ‖G.Ω‖ * ‖xr‖ * ‖G.y‖) cJ lam μr εr jr
      ≤ ε₁

lemma antisymm {n : ℕ} {Ω : En n →L[ℝ] En n →L[ℝ] ℝ} (hΩ : ∀ v, Ω v v = 0) (u v : En n) :
    Ω u v = -Ω v u := by
  have h := hΩ (u + v)
  simp only [map_add, add_apply, hΩ, zero_add, add_zero] at h
  linarith

/-- **`α = Ω(α p̂ + z₀ + e₀, q_j)`** (tex 4142–4144) -/
theorem PytRow.pair {n r : ℕ} {IsW : ℕ → ℝ → ℝ → Prop}
    {IsJ : (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → ℝ → Prop} {IsM : En n → Prop}
    {IsA IsD : ℝ → ℝ → Prop} {T : En n ≃L[ℝ] En n} {P : En n →L[ℝ] En n} {G : PairGeo n r}
    {Eh : Submodule ℝ (En n)} {xr q : En n} {α ε₁ : ℝ}
    (H : PytRow IsW IsJ IsM IsA IsD T P G Eh xr q α ε₁)
    (hqE : ∀ v ∈ Eh, G.Ω v q = 0) (hz : ∀ v, G.Ω G.z₀ v = 0) :
    G.Ω (α • G.pv + G.z₀ + H.e₀) q = α := by
  rw [map_add, map_add, map_smul]
  simp [H.hqp, hz, hqE _ H.he₀]

/-- **"`|α| ≍ b_j`", the upper bound** (tex 4143–4149): `α = Ω(α p̂ + z₀ + e₀, q_j)` is the pairing
of the terminal mixed vector, bounded by the upper truncation, with `T q_j`, which is `≪ b_j` -/
theorem PytRow.alpha_le {n r : ℕ} {IsW : ℕ → ℝ → ℝ → Prop}
    {IsJ : (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → ℝ → Prop} {IsM : En n → Prop}
    {IsA IsD : ℝ → ℝ → Prop} {T : En n ≃L[ℝ] En n} {P : En n →L[ℝ] En n} {G : PairGeo n r}
    {Eh : Submodule ℝ (En n)} {xr q : En n} {α ε₁ : ℝ}
    (H : PytRow IsW IsJ IsM IsA IsD T P G Eh xr q α ε₁)
    (hDu : ∀ V Cf Cv Cd R, IsM V → IsA Cf Cv → IsD Cd R → |G.Ω V q| ≤ Cd * Real.exp R * Cv)
    (hqE : ∀ v ∈ Eh, G.Ω v q = 0) (hz : ∀ v, G.Ω G.z₀ v = 0) :
    |α| ≤ H.Cd * H.Cv * Real.exp ((-H.lam + H.εr) * H.jr) := by
  have h2 := hDu _ _ _ _ _ H.hmx H.hcut H.hdep
  rw [H.pair hqE hz] at h2
  exact h2.trans (le_of_eq (by ring))

/-- **Lemma 10.1** in operator form (tex 4212–4249) at one row.  Hypotheses besides `PytRow`: facts
of the pair: `Ê_ℓ ≤ D̃`, `α p̂ + z₀ ∈ D̃`, `Ê_{ℓ+1}` is orthogonal to `D̃` (isotropy, tex
4126–4128), the row and `y` are in `D̃` with `Ω(x, y) = 1`. -/
theorem PytRow.hPYT {n r : ℕ} {IsW : ℕ → ℝ → ℝ → Prop}
    {IsJ : (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → ℝ → Prop} {IsM : En n → Prop}
    {IsA IsD : ℝ → ℝ → Prop} {T : En n ≃L[ℝ] En n} {P : En n →L[ℝ] En n} {G : PairGeo n r}
    {Eh : Submodule ℝ (En n)} {xr q : En n} {α ε₁ : ℝ}
    (H : PytRow IsW IsJ IsM IsA IsD T P G Eh xr q α ε₁)
    (hDu : ∀ V Cf Cv Cd R, IsM V → IsA Cf Cv → IsD Cd R → |G.Ω V q| ≤ Cd * Real.exp R * Cv)
    (hqE : ∀ v ∈ Eh, G.Ω v q = 0) (hz : ∀ v, G.Ω G.z₀ v = 0)
    (hDp : ∀ V Cf Cv, IsM V → IsA Cf Cv → ∀ v, |G.Ω v (T q)| ≤ ‖G.Ω‖ * Cf * |G.Ω V q| * ‖v‖)
    (hJc : ∀ k F c R, IsJ k F c R → (c * Real.exp R) ^ 2 ≤ gramDet (opM (T : En n →L[ℝ] En n) * F))
    (hWd : ∀ k C R, IsW k C R → ∀ W : Matrix (Fin n) (Fin k) ℝ,
      (∀ a, G.Ω (WithLp.toLp 2 (W *ᵥ a)) xr = 0 ∧ G.Ω (WithLp.toLp 2 (W *ᵥ a)) G.y = 0) →
        gramDet (opM (T : En n →L[ℝ] En n) * W) ≤ (C * Real.exp R) ^ 2 * gramDet W)
    (hTΩ : ∀ u v, G.Ω (T u) (T v) = G.Ω u v) (hPY : PYFacts T P G)
    (hqxy : G.Ω xr q = 0 ∧ G.Ω G.y q = 0) (hΩ : ∀ v, G.Ω v v = 0) (hα0 : α ≠ 0) (hEh : Eh ≤ G.Dp)
      (hmv : α • G.pv + G.z₀ ∈ G.Dp)
    (hiE : ∀ e ∈ Eh, ∀ v ∈ G.Dp, G.Ω e v = 0) (hip : ∀ v ∈ G.Dp, G.Ω G.pv v = 0)
    (hx : xr ∈ G.Dp) (hy : G.y ∈ G.Dp) (hxy : G.Ω xr G.y = 1) :
    ∀ v, ‖α • P (T v) + G.Ω v q • G.z₀‖ ≤ ε₁ * ‖v‖ := by
  set e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ) with he
  have hzQ : G.z₀ ∈ G.Qf :=
    Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have hCf := H.hCf
  -- the complement `π⁻¹ B_Z` of the two rows
  let W : Submodule ℝ (Fin n → ℝ) :=
    { carrier := {v | G.Ω (WithLp.toLp 2 v) xr = 0 ∧ G.Ω (WithLp.toLp 2 v) G.y = 0}
      add_mem' := fun {u v} hu hv => by
        simp only [mem_ofPred_eq, WithLp.toLp_add, map_add, add_apply] at *
        exact ⟨by rw [hu.1, hv.1, add_zero], by rw [hu.2, hv.2, add_zero]⟩
      zero_mem' := by simp
      smul_mem' := fun c v hv => by
        simp only [mem_ofPred_eq, WithLp.toLp_smul, map_smul, smul_apply] at *
        exact ⟨by rw [hv.1, smul_zero], by rw [hv.2, smul_zero]⟩ }
  have hFmem : ∀ a, ∃ e' ∈ Eh, ∃ t : ℝ, WithLp.toLp 2 (H.F *ᵥ a) = e' + t • G.pv := fun a => by
    obtain ⟨e', he', z, hz, h1⟩ := Submodule.mem_sup.1 ((H.hFr _).2 ⟨a, rfl⟩)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨e', he', t, h1.symm⟩
  have key := pyt_of_mixed_PYT_rate (opM (T : En n →L[ℝ] En n)) (biM G.Ω) (opM P)
    (biM_symp hTΩ) (G.Dp.map e.toLinearMap) (Eh.map e.toLinearMap) W (WithLp.ofLp xr)
    (WithLp.ofLp G.y) (WithLp.ofLp G.z₀) (WithLp.ofLp q) (WithLp.ofLp G.pv) hα0
    (Submodule.map_mono hEh) ⟨xr, hx, rfl⟩ ⟨G.y, hy, rfl⟩ ⟨_, hmv, rfl⟩
    (by
      rintro _ ⟨v, hv, rfl⟩
      change opM P *ᵥ (opM (T : En n →L[ℝ] En n) *ᵥ WithLp.ofLp v) = 0
      rw [← opM_mulVec, ← opM_mulVec]
      have : P (T v) = 0 := (hPY.hPker _).2 ⟨v, hv, rfl⟩
      simp [this])
    (by rw [← opM_mulVec, hPY.hPQ _ hzQ])
    (by rw [← opM_mulVec]; exact congrArg _ (hPY.hTQ _ hzQ))
    (by rw [← biM_form]; exact H.hqp)
    (by
      rintro _ ⟨v, hv, rfl⟩
      change form _ (WithLp.ofLp v) _ = 0
      rw [← biM_form]; exact hqE v hv)
    (by rw [← biM_form]; exact hqxy.1) (by rw [← biM_form]; exact hqxy.2)
    H.F H.hF
    (fun a => by
      obtain ⟨e', he', t, h1⟩ := hFmem a
      exact ⟨WithLp.ofLp e', ⟨e', he', rfl⟩, t, congrArg WithLp.ofLp h1⟩)
    (fun a => by
      obtain ⟨e', he', t, h1⟩ := hFmem a
      change G.Ω (WithLp.toLp 2 (H.F *ᵥ a)) xr = 0 ∧ G.Ω (WithLp.toLp 2 (H.F *ᵥ a)) G.y = 0
      rw [h1]
      simp [hiE e' he' _ hx, hiE e' he' _ hy, hip _ hx, hip _ hy])
    (CP := ‖P‖) (Cf := ‖G.Ω‖ * H.Cf) (Cs := 1 + 2 * ‖G.Ω‖ * ‖xr‖ * ‖G.y‖) (Cα := H.Cd * H.Cv)
    (norm_nonneg _) (mul_nonneg (norm_nonneg G.Ω) hCf) (by positivity) H.hCN H.hcJ
    (fun v => by
      have h1 := P.le_opNorm (WithLp.toLp 2 v)
      rw [eucl_eq_norm, eucl_eq_norm]
      have h2 : WithLp.toLp 2 (opM P *ᵥ v) = P (WithLp.toLp 2 v) := by
        rw [← WithLp.toLp_ofLp 2 (P (WithLp.toLp 2 v)), opM_mulVec]
      rw [h2]; exact h1)
    (fun v => by
      have h1 : form (biM G.Ω) v (opM (T : En n →L[ℝ] En n) *ᵥ WithLp.ofLp q) =
          G.Ω (WithLp.toLp 2 v) (T q) := by
        rw [biM_form, ← opM_mulVec]; rfl
      rw [h1, eucl_eq_norm]
      have h2 := hDp _ _ _ H.hmx H.hcut (WithLp.toLp 2 v)
      rwa [H.pair hqE hz] at h2)
    (fun w => by
      set w' : En n := WithLp.toLp 2 w with hw'
      set b : En n := w' - G.Ω w' G.y • xr + G.Ω w' xr • G.y with hb
      have hyx : G.Ω G.y xr = -1 := by rw [antisymm hΩ, hxy]
      refine ⟨G.Ω w' G.y, -G.Ω w' xr, WithLp.ofLp b, ⟨?_, ?_⟩, ?_, ?_⟩
      · change G.Ω b xr = 0
        simp [hb, hΩ, hyx]
      · change G.Ω b G.y = 0
        simp [hb, hΩ, hxy]
      · have h1 : w' = G.Ω w' G.y • xr + -G.Ω w' xr • G.y + b := by
          rw [hb]; module
        exact congrArg WithLp.ofLp h1
      · rw [eucl_eq_norm, eucl_eq_norm]
        change ‖b‖ ≤ _ * ‖w'‖
        have h2 := G.Ω.le_opNorm₂ w' G.y
        have h3 := G.Ω.le_opNorm₂ w' xr
        calc ‖b‖ ≤ ‖w'‖ + ‖G.Ω w' G.y • xr‖ + ‖G.Ω w' xr • G.y‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
          _ ≤ ‖w'‖ + ‖G.Ω‖ * ‖w'‖ * ‖G.y‖ * ‖xr‖ + ‖G.Ω‖ * ‖w'‖ * ‖xr‖ * ‖G.y‖ := by
              rw [norm_smul, norm_smul]; gcongr
          _ = _ := by ring)
    (fun M hM => hWd _ _ _ H.hwedge M hM) (hJc _ _ _ _ H.hjac)
    (H.alpha_le hDu hqE hz) (T : En n →L[ℝ] En n) P G.Ω
    q G.z₀
    (fun v => opM_mulVec _ v) (fun v => opM_mulVec _ v) (fun u v => biM_form _ u v) rfl rfl
  intro v
  refine (key v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
  refine le_trans (le_of_eq ?_) H.hε₁
  rw [pytRate, eucl_eq_norm]

/-! ## 4. The correction of Section 10.3 at one row -/

/-- the vector `-z₀ Ω(H₀ x, q_j) + Δ₀ x` of (10.3) (tex 4263–4267) -/
noncomputable def dispF {n r : ℕ} (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n) (xr q : En n) : En n :=
  -(G.Ω (G.H₀ xr) q) • G.z₀ + Δ₀ xr

/-- **Chart continuation at one row, and the relative parameter of the row** (tex 4256–4259,
4269–4273, 4333–4344, 4829–4830).  `ω` the source of the row `xr`, `v₀` the solution of the
correction equation; `(qt, δt)` the parameter of the row in the list of Lemma 7.6; `IsPar ω ω'`:
the earlier point of `ω'` is the corrected partner of `ω`.  Fields:
* `ωp, hpar` (G): a point whose earlier point is the corrected partner;
* `hT` (Lemma 8.5; "Chart continuation gives the common matrix", tex 4270–4271): it has the flat
  transport `T` of the source.  a part of the conclusion of Lemma 8.5 at almost every pair of the
  kernel (`Sat16Com.mix_pair85`), which the rows contain (`Sat17Mix.prSet`), so that it is a
  definition here.5 has already used;
* `y', hR` (D): the rows of its earlier point are `x' = (x + v₀)/Ω(x + v₀, y')` and `y'` (the
  definition of the corrected partner, tex 4257–4258);
* `X, X', hX, hX'` (D): the first rows of the two terminal points;
* `hq, hδt` (D): the parameter of the row, `qt = -log Ω(x, y')`, and `δt` **is** the orthogonal
  projection to `Q = ℝ z₀ ⊕ Q'` of the displacement `e^{-qt} X' - X` from the terminal point of the
  source to that of the partner moved by `a_{-qt}` (tex 4339–4341: "the alternatives are vectors `a
  z₀ + z'`"; 4829–4830);
* `hζ₀` (C, order of choices, "since `v₀ = o(1)` and `y'` is close to `y`", tex 4268–4269): `B₀`
  bounds `‖v₀‖`, `e₁` is the error of (10.3) at the row. That `d⁻¹ T v₀` is within `ζ₀` of `δt` is
  proved (`ContRow.link`); that the displacement is near `Q` is proved too: the
  projection is at least as near as the vector of (10.3). -/
structure ContRow {Zs : Type} {n r p : ℕ} (RS : RowSpec Zs n r p) (jv : ℕ) (IsPar : Zs → Zs → Prop)
    (G : PairGeo n r) (ω : Zs) (d : ℝ) (xr δt : En n) (qt e₁ ζ₀ : ℝ) (f : En n)
    (T : En n ≃L[ℝ] En n) (v₀ : En n) (B₀ : ℝ) where
  ωp : Zs
  hpar : IsPar ω ωp
  hT : RS.IsT jv ωp T
  y' : En n
  hR : RS.IsR jv ωp ((G.Ω (xr + v₀) y')⁻¹ • (xr + v₀)) y'
  X : En n
  X' : En n
  hX : RS.IsX jv ω d X
  hX' : RS.IsX jv ωp d X'
  hq : G.Ω xr y' = Real.exp (-qt)
  hδt : δt = G.Qf.starProjection (Real.exp (-qt) • X' - X)
  hζ₀ : e₁ + 2 * (‖G.Ω‖ * B₀ * ‖y' - G.y‖ * ‖X'‖) ≤ ζ₀

/-- the orthogonal projection to `Q` is at least as near as any vector `f` of `Q` -/
lemma norm_sub_starProjection_le {n : ℕ} (Q : Submodule ℝ (En n)) (U : En n) {f : En n}
    (hf : f ∈ Q) : ‖U - Q.starProjection U‖ ≤ ‖U - f‖ := by
  have h : U - Q.starProjection U = (U - f) - Q.starProjection (U - f) := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.2 hf]; abel
  rw [h, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ _

/-- **The developed terminal displacement of a row is its relative parameter** (tex 4256–4271), from
chart continuation: `d⁻¹ T v₀ = Ω(x + v₀, y') X' - X` and `Ω(v₀, y') = Ω(v₀, y' - y)`; `hf` is the
approximation (10.3) of `d⁻¹ T v₀` by a vector of `Q`, proved in `RowCorrT.exists_disp`. -/
theorem ContRow.link {Zs : Type} {n r p : ℕ} {RS : RowSpec Zs n r p} {jv : ℕ}
    {IsPar : Zs → Zs → Prop} {G : PairGeo n r} {ω : Zs} {d : ℝ} {xr δt : En n}
    {qt e₁ ζ₀ : ℝ} {f : En n} {T : En n ≃L[ℝ] En n} {v₀ : En n} {B₀ : ℝ}
    (C : ContRow RS jv IsPar G ω d xr δt qt e₁ ζ₀ f T v₀ B₀) (hRS : RS.Sound jv G) (hd : 0 < d)
    (hT : RS.IsT jv ω T) (hR : RS.IsR jv ω xr G.y) (hv : G.Ω v₀ G.y = 0) (hB : ‖v₀‖ ≤ B₀)
    (hfQ : f ∈ G.Qf) (hf : ‖d⁻¹ • T v₀ - f‖ ≤ e₁) :
    ‖d⁻¹ • T v₀ - δt‖ ≤ ζ₀ := by
  have h1 := hRS.term _ _ _ _ _ _ hT hR C.hX
  have h2 := hRS.term _ _ _ _ _ _ C.hT C.hR C.hX'
  have h3 := hRS.pair _ _ _ C.hR
  set c := G.Ω (xr + v₀) C.y' with hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, _root_.inv_zero, zero_smul, map_zero] at h3
    exact zero_ne_one h3
  have h4 : T (xr + v₀) = (c * d) • C.X' := by
    rw [map_smul] at h2
    rw [mul_smul, ← h2, smul_smul, mul_inv_cancel₀ hc0, one_smul]
  have h5 : d⁻¹ • T v₀ = c • C.X' - C.X := by
    have : T v₀ = (c * d) • C.X' - d • C.X := by rw [← h4, ← h1, map_add, add_sub_cancel_left]
    rw [this, smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ hd.ne', one_smul]
    congr 2
    field_simp
  have h6 : c = Real.exp (-qt) + G.Ω v₀ (C.y' - G.y) := by
    rw [hc, map_add, add_apply, C.hq, map_sub, hv, sub_zero]
  set U := Real.exp (-qt) • C.X' - C.X with hU
  have h7 : d⁻¹ • T v₀ - U = G.Ω v₀ (C.y' - G.y) • C.X' := by
    rw [hU, h5, h6, add_smul]; abel
  have h8 : ‖d⁻¹ • T v₀ - U‖ ≤ ‖G.Ω‖ * B₀ * ‖C.y' - G.y‖ * ‖C.X'‖ := by
    rw [h7, norm_smul]
    exact mul_le_mul_of_nonneg_right ((G.Ω.le_opNorm₂ _ _).trans (by gcongr)) (norm_nonneg _)
  have h9 : ‖U - δt‖ ≤ ‖G.Ω‖ * B₀ * ‖C.y' - G.y‖ * ‖C.X'‖ + e₁ := by
    have h0 := norm_sub_starProjection_le _ U hfQ
    rw [← C.hδt] at h0
    refine h0.trans ?_
    have e : U - f = -(d⁻¹ • T v₀ - U) + (d⁻¹ • T v₀ - f) := by abel
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (by rwa [norm_neg]) hf)
  have e : d⁻¹ • T v₀ - δt = (d⁻¹ • T v₀ - U) + (U - δt) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h8 h9).trans (le_trans (le_of_eq ?_) C.hζ₀))
  ring

/-- **The correction of Section 10.3 at one row `xr`** of a pair of labels (tex 4252–4271).
`δt ∈ Q` is the relative parameter of the row; `e₁, ζ₀` the two errors. Fields:
* `T, hT` (D): `T` is the flat transport of the source of the row (parameter `IsT`, `RowSpec.IsT`):
* the projection is `P_Y = PairGeo.PY G T`, a function of the pair and of `T` ("At fixed
  `(T, D̃, y, η)` it is independent of `x`", tex 4195–4196);
* `ε₁, pyt` (Lemma 10.1);
* `β, hback` (Lemma 5.5; the relation `RowSpec.IsB` at the source, parameter `IsB`): the compact
  backward estimate (5.3) `d ‖T⁻¹|_{Y₂^⊥}‖ ≤ β` (tex 4254) follows, `RowSpec.Sound.back`;
* `hsmall`, `hε` (late visits): `‖R_T h₀ π_D‖ ≤ ε < 1` (tex 4255);
* `he₁` (D, order of choices): the error of (10.3) at this row;
* `hcont` (G + D): chart continuation at the row and the meaning of its relative parameter, for the
  solution `v₀` of the correction equation; `Cn` is the relation `ContRow` at the row. -/
structure RowCorrT {n r : ℕ} (IsT : (En n ≃L[ℝ] En n) → Prop) (IsW : ℕ → ℝ → ℝ → Prop)
    (IsJ : (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → ℝ → Prop)
    (IsB : ℝ → ℝ → Prop) (IsM : En n → Prop) (IsA IsD : ℝ → ℝ → Prop)
        (Cn : (En n ≃L[ℝ] En n) → En n → ℝ → Prop)
    (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n) (Eh : Submodule ℝ (En n))
    (α d : ℝ) (xr q : En n) (e₁ : ℝ) where
  T : En n ≃L[ℝ] En n
  hT : IsT T
  ε₁ : ℝ
  pyt : PytRow IsW IsJ IsM IsA IsD T (G.PY T) G Eh xr q α ε₁
  β : ℝ
  ε : ℝ
  hβ : 0 ≤ β
  hback : IsB d β
  hsmall : β * dispBound G.Ω q G.z₀ G.H₀ Δ₀ ε₁ * ‖projAlong G.Dp G.Npl‖ ≤ ε
  hε : ε < 1
  he₁ : (ε₁ * ‖G.H₀‖ + dispBound G.Ω q G.z₀ G.H₀ Δ₀ ε₁ * ‖projAlong G.Dp G.Npl‖ * (ε / (1 - ε))) *
    ‖xr‖ ≤ e₁
  hcont : ∀ v₀ : En n,
    v₀ = T.symm (G.PY T (T (graphMap G.H₀ Δ₀ α d (projAlong G.Dp G.Npl (xr + v₀))))) →
      Cn T v₀ (ε / (1 - ε) * ‖xr‖)

/-- **The developed displacement (10.3) of one row** (tex 4263–4271): it is within `e₁` of
`-z₀ Ω(H₀ x, q) + Δ₀ x` and within `ζ₀` of the relative parameter of the row. -/
theorem RowCorrT.exists_disp {n r : ℕ} {IsT : (En n ≃L[ℝ] En n) → Prop} {IsW : ℕ → ℝ → ℝ → Prop}
    {IsJ : (k : ℕ) → Matrix (Fin n) (Fin k) ℝ → ℝ → ℝ → Prop}
    {IsB : ℝ → ℝ → Prop} {IsM : En n → Prop} {IsA IsD : ℝ → ℝ → Prop}
        {Cn : (En n ≃L[ℝ] En n) → En n → ℝ → Prop}
    {G : PairGeo n r} {Δ₀ : En n →L[ℝ] En n}
    {Eh : Submodule ℝ (En n)} {α d : ℝ} {xr q δt : En n} {e₁ ζ₀ : ℝ}
    (C : RowCorrT IsT IsW IsJ IsB IsM IsA IsD Cn G Δ₀ Eh α d xr q e₁) (hd : 0 < d)
    (hIs : ∀ T, IsT T → ∀ u v, G.Ω (T u) (T v) = G.Ω u v)
    (hFix : ∀ T, IsT T → ∀ q, (∀ v, G.Ω q v = 0) → T q = q)
    (hJc : ∀ T, IsT T → ∀ k F c R, IsJ k F c R →
      (c * Real.exp R) ^ 2 ≤ gramDet (opM (T : En n →L[ℝ] En n) * F))
    (hWd : ∀ T, IsT T → ∀ k C R, IsW k C R → ∀ W : Matrix (Fin n) (Fin k) ℝ,
      (∀ a, G.Ω (WithLp.toLp 2 (W *ᵥ a)) xr = 0 ∧ G.Ω (WithLp.toLp 2 (W *ᵥ a)) G.y = 0) →
        gramDet (opM (T : En n →L[ℝ] En n) * W) ≤ (C * Real.exp R) ^ 2 * gramDet W)
    (hDp : ∀ T, IsT T → ∀ V Cf Cv, IsM V → IsA Cf Cv → ∀ v,
      |G.Ω v (T q)| ≤ ‖G.Ω‖ * Cf * |G.Ω V q| * ‖v‖)
    (hDu : ∀ T, IsT T → ∀ V Cf Cv Cd R, IsM V → IsA Cf Cv → IsD Cd R →
      |G.Ω V q| ≤ Cd * Real.exp R * Cv)
    (hqE : ∀ v ∈ Eh, G.Ω v q = 0)
    (hBk : ∀ T, IsT T → ∀ d β, IsB d β → ∀ v, G.Ω v (T G.y) = 0 → d * ‖T.symm v‖ ≤ β * ‖v‖)
    (hCn : ∀ T, IsT T → ∀ v₀ B₀, Cn T v₀ B₀ → G.Ω v₀ G.y = 0 → ‖v₀‖ ≤ B₀ →
      dispF G Δ₀ xr q ∈ G.Qf → ‖d⁻¹ • T v₀ - dispF G Δ₀ xr q‖ ≤ e₁ → ‖d⁻¹ • T v₀ - δt‖ ≤ ζ₀)
    (hqxy : G.Ω xr q = 0 ∧ G.Ω G.y q = 0)
    (hK : ∀ q ∈ G.Qf, ∀ v, G.Ω q v = 0) (hQD : ∀ q ∈ G.Qf, q ∈ G.Dp → q = 0)
    (hΩ : ∀ v, G.Ω v v = 0) (hα0 : α ≠ 0) (hEh : Eh ≤ G.Dp) (hmv : α • G.pv + G.z₀ ∈ G.Dp)
    (hiE : ∀ e ∈ Eh, ∀ v ∈ G.Dp, G.Ω e v = 0) (hip : ∀ v ∈ G.Dp, G.Ω G.pv v = 0)
    (hx : xr ∈ G.Dp) (hy : G.y ∈ G.Dp) (hxy : G.Ω xr G.y = 1) (hΔQ : ∀ u, Δ₀ u ∈ G.Qp)
    (hc : IsCompl G.Dp G.Npl) (hh : ∀ u ∈ G.Dp, graphMap G.H₀ Δ₀ α d u ∈ G.Npl) :
    ∃ δ : En n, ‖δ - (-(G.Ω (G.H₀ xr) q) • G.z₀ + Δ₀ xr)‖ ≤ e₁ ∧ ‖δ - δt‖ ≤ ζ₀ := by
  have hPY := G.pyFacts (hIs _ C.hT) hK (hFix _ C.hT) hx hxy hQD
  have hP := C.pyt.hPYT (hDu _ C.hT) hqE
    (hK _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))) (hDp _ C.hT) (hJc _ C.hT)
        (hWd _ C.hT) (hIs _ C.hT) hPY hqxy hΩ hα0 hEh hmv
    hiE hip hx hy hxy
  have hε₁ : 0 ≤ C.ε₁ := by
    by_contra hn
    have h1 := (norm_nonneg _).trans (hP xr)
    have h2 : xr ≠ 0 := fun h => by rw [h] at hxy; simp at hxy
    have h3 := mul_neg_of_neg_of_pos (not_le.1 hn) (norm_pos_iff.2 h2)
    linarith
  set Rc : En n →L[ℝ] En n :=
    (C.T.symm : En n →L[ℝ] En n) ∘L G.PY C.T ∘L (C.T : En n →L[ℝ] En n) with hRc
  have hRv : ∀ v, Rc v = C.T.symm (G.PY C.T (C.T v)) := fun v => rfl
  obtain ⟨M, hM1, -, -, hM4, hM5⟩ := mixed_correction (C.T : En n →L[ℝ] En n) (G.PY C.T) Rc
    (projAlong G.Dp G.Npl) G.H₀ Δ₀ G.Ω q G.z₀ G.Dp G.Npl hd hε₁ C.hβ hP
    (fun u => by
      have h1 : Δ₀ u ∈ G.Qf := Submodule.mem_sup_right (hΔQ u)
      change G.PY C.T (C.T (Δ₀ u)) = Δ₀ u
      rw [hPY.hTQ _ h1, hPY.hPQ _ h1])
    (fun v => by change C.T (Rc v) = _; rw [hRv, C.T.apply_symm_apply]; rfl)
    (fun x hx n hn => projAlong_add hc hx hn) (projAlong_mem hc) hh
    (fun v => by
      -- `R_T` is the identity modulo `D̃`: `P_Y T v - T v ∈ ker P_Y = T D̃`
      have h1 : G.PY C.T (G.PY C.T (C.T v) - C.T v) = 0 := by rw [map_sub, hPY.hP2, sub_self]
      obtain ⟨u, hu, hu'⟩ := (hPY.hPker _).1 h1
      have h2 : Rc v - v = u := by
        apply C.T.injective
        rw [map_sub, hRv, C.T.apply_symm_apply, hu']
      rw [h2]; exact hu)
    (fun v => by
      rw [hRv]
      exact hBk _ C.hT _ _ C.hback _ (hPY.hPy _)) C.hsmall C.hε
  refine ⟨d⁻¹ • C.T (M xr - xr), (hM5 xr hx).trans C.he₁,
    hCn _ C.hT _ _ (C.hcont _ (hM1 xr)) ?_ (hM4 xr) ?_ ((hM5 xr hx).trans C.he₁)⟩
  -- `v₀ ∈ y^⊥`, since `P_Y` maps into `Y₂^⊥`
  · rw [hM1 xr, hRv, ← hIs _ C.hT, C.T.apply_symm_apply]
    exact hPY.hPy _
  · exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (hΔQ _)

/-! ## 5. The bracket and the distance to `P_ℓ(x)` -/

/-- **"`‖[v]_{D̄}‖ ≪ dist(π v, P_ℓ(x)) + |α|`"** (tex 4383–4390): "subtract a bounded lift of the
projection to `P_ℓ(x)`, using `x, y, Ê_ℓ`.  The remaining kernel component modulo `Q'` is in `S + ℝ
z₀`, where `z₀` represents `-α p̂` modulo `D̄`."  `D₁ = D(x)` the plane of the row; `hCt`: `z₀` is
at a bounded angle to `D(x) ⊕ Q'` (`angle_le`). -/
theorem bracket_le {n r : ℕ} {G : PairGeo n r} {α Ct : ℝ} (D₁ : Submodule ℝ (En n))
    (hBr : ∀ v ∈ G.Dp ⊔ G.Qp, G.Br v = 0) (hD₁ : D₁ ≤ G.Dp) (hmv : α • G.pv + G.z₀ ∈ G.Dp)
    (hCt0 : 0 ≤ Ct) (hCt : ∀ u ∈ D₁ ⊔ G.Qp, ∀ t : ℝ, |t| ≤ Ct * ‖u + t • G.z₀‖) (v : En n) :
    ‖G.Br v‖ ≤ ‖G.Br‖ * ‖v - ((D₁ ⊔ G.Qp) ⊔ Submodule.span ℝ {G.z₀}).starProjection v‖ +
      |α| * (‖G.Br G.pv‖ * (Ct * ‖v‖)) := by
  set w := ((D₁ ⊔ G.Qp) ⊔ Submodule.span ℝ {G.z₀}).starProjection v with hw
  have hwm : w ∈ (D₁ ⊔ G.Qp) ⊔ Submodule.span ℝ {G.z₀} := Submodule.starProjection_apply_mem _ v
  obtain ⟨u, hu, z, hz, hwe⟩ := Submodule.mem_sup.1 hwm
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hu0 : G.Br u = 0 := hBr u (sup_le_sup_right hD₁ _ hu)
  have hz0 : G.Br G.z₀ = -(α • G.Br G.pv) := by
    have h1 := hBr _ (Submodule.mem_sup_left (T := G.Qp) hmv)
    rw [map_add, map_smul] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have ht : |t| ≤ Ct * ‖v‖ := by
    refine (hCt u hu t).trans (mul_le_mul_of_nonneg_left ?_ hCt0)
    rw [hwe]
    exact Submodule.norm_starProjection_apply_le _ v
  have hBw : ‖G.Br w‖ ≤ |α| * (‖G.Br G.pv‖ * (Ct * ‖v‖)) := by
    rw [← hwe, map_add, hu0, zero_add, map_smul, hz0, norm_smul, norm_neg, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc |t| * (|α| * ‖G.Br G.pv‖) ≤ (Ct * ‖v‖) * (|α| * ‖G.Br G.pv‖) := by gcongr
      _ = _ := by ring
  calc ‖G.Br v‖ = ‖G.Br (v - w) + G.Br w‖ := by rw [← map_add, sub_add_cancel]
    _ ≤ ‖G.Br‖ * ‖v - w‖ + _ := (norm_add_le _ _).trans (add_le_add (G.Br.le_opNorm _) hBw)

/-- the constant of `angle_le` -/
noncomputable def angC {n r : ℕ} (G : PairGeo n r) (CE B : ℝ) : ℝ :=
  (1 + CE) * (1 + 2 * ‖G.Ω‖ * B * ‖G.y‖)

/-- **"A fixed bounded splitting lifts the absolute remainder"** (tex 4390): `z₀` is at a bounded
angle to `D(x) ⊕ Q'`, uniformly for the rows `‖x‖ ≤ B`, if `z₀` is a unit vector orthogonal to `S`
and `Q'` and the lift `Ê_ℓ` has a bounded slope over the absolute space (`hCE`). -/
theorem angle_le {n r : ℕ} {G : PairGeo n r} (hΩ : ∀ v, G.Ω v v = 0) (hz₀ : ‖G.z₀‖ = 1)
    (hzS : ∀ v ∈ G.Sp, ⟪G.z₀, v⟫_ℝ = 0) (hzQ : ∀ v ∈ G.Qp, ⟪G.z₀, v⟫_ℝ = 0)
    (hQK : ∀ q ∈ G.Qf, ∀ v, G.Ω q v = 0) {Eh : Submodule ℝ (En n)} {CE : ℝ} (hCE0 : 0 ≤ CE)
    (hCE : ∀ e ∈ Eh, ∀ k ∈ G.rad, ‖e‖ ≤ CE * ‖e + k‖) {x : En n} (hxy : G.Ω x G.y = 1)
    (hex : ∀ e ∈ Eh, G.Ω e x = 0) (hey : ∀ e ∈ Eh, G.Ω e G.y = 0) {B : ℝ} (hB : ‖x‖ ≤ B) :
    ∀ u ∈ G.Dx Eh x ⊔ G.Qp, ∀ t : ℝ, |t| ≤ angC G CE B * ‖u + t • G.z₀‖ := by
  intro u hu t
  obtain ⟨u₁, hu₁, q, hq, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨u₂, hu₂, s, hs, rfl⟩ := Submodule.mem_sup.1 hu₁
  obtain ⟨c, hc, e, he, rfl⟩ := Submodule.mem_sup.1 hu₂
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hc
  set v := a • x + b • G.y + e + s + q + t • G.z₀ with hv
  have hsK : ∀ w, G.Ω s w = 0 := PairGeo.mem_rad.1 hs.2
  have hqK : ∀ w, G.Ω q w = 0 := hQK q (Submodule.mem_sup_right hq)
  have hzK : ∀ w, G.Ω G.z₀ w = 0 :=
    hQK _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
  have hyx : G.Ω G.y x = -1 := by rw [antisymm hΩ, hxy]
  have ha : a = G.Ω v G.y := by simp [hv, hxy, hΩ, hey e he, hsK, hqK, hzK]
  have hb : b = -G.Ω v x := by simp [hv, hyx, hΩ, hex e he, hsK, hqK, hzK]
  set k := s + q + t • G.z₀ with hk
  have hkK : k ∈ G.rad := PairGeo.mem_rad.2 fun w => by simp [hk, hsK, hqK, hzK]
  have hek : e + k = v - a • x - b • G.y := by rw [hk, hv]; abel
  have hn : ‖e + k‖ ≤ (1 + 2 * ‖G.Ω‖ * B * ‖G.y‖) * ‖v‖ := by
    have h1 : |a| ≤ ‖G.Ω‖ * ‖v‖ * ‖G.y‖ := by rw [ha]; exact G.Ω.le_opNorm₂ v G.y
    have h2 : |b| ≤ ‖G.Ω‖ * ‖v‖ * ‖x‖ := by rw [hb, abs_neg]; exact G.Ω.le_opNorm₂ v x
    rw [hek]
    calc ‖v - a • x - b • G.y‖ ≤ ‖v‖ + ‖a • x‖ + ‖b • G.y‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ ‖v‖ + ‖G.Ω‖ * ‖v‖ * ‖G.y‖ * B + ‖G.Ω‖ * ‖v‖ * B * ‖G.y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          have hB0 := (norm_nonneg x).trans hB
          gcongr
          exact h2.trans (by gcongr)
      _ = _ := by ring
  have ht : t = ⟪G.z₀, k⟫_ℝ := by
    rw [hk, inner_add_right, inner_add_right, inner_smul_right, hzS s hs, hzQ q hq,
      real_inner_self_eq_norm_sq, hz₀]
    ring
  have h3 : |t| ≤ ‖k‖ := by
    rw [ht]
    have := abs_real_inner_le_norm G.z₀ k
    rwa [hz₀, one_mul] at this
  have h4 : ‖k‖ ≤ (1 + CE) * ‖e + k‖ := by
    have h5 : k = (e + k) - e := by abel
    calc ‖k‖ = ‖(e + k) - e‖ := by rw [← h5]
      _ ≤ ‖e + k‖ + ‖e‖ := norm_sub_le _ _
      _ ≤ ‖e + k‖ + CE * ‖e + k‖ := by gcongr; exact hCE e he k hkK
      _ = _ := by ring
  have h6 : a • x + b • G.y + e + s + q + t • G.z₀ = v := rfl
  calc |t| ≤ (1 + CE) * ‖e + k‖ := h3.trans h4
    _ ≤ (1 + CE) * ((1 + 2 * ‖G.Ω‖ * B * ‖G.y‖) * ‖v‖) := by gcongr
    _ = _ := by rw [angC]; ring

/-! ## 6. The graph tests of Lemma 10.2 at a failing pair -/

/-- the vector `H₀ x + a p̂` of the first test (tex 4358–4364) -/
noncomputable def PairGeo.tv {n r : ℕ} (G : PairGeo n r) (x : En n) (a : ℝ) : En n :=
  G.H₀ x + a • G.pv

/-- the bound of the rows of a section cube -/
noncomputable def rowB {n p : ℕ} (x₀ : En n) (w : Fin (p + 1) → En n) : ℝ := ‖x₀‖ + ∑ k, ‖w k‖

lemma norm_row_le {n p : ℕ} (x₀ : En n) (w : Fin (p + 1) → En n) {t : Fin (p + 1) → ℝ}
    (ht : t ∈ Icc (0 : Fin (p + 1) → ℝ) 1) : ‖cubeRow x₀ w t‖ ≤ rowB x₀ w := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ => ?_)))
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ht.1 k)]
  exact mul_le_of_le_one_left (norm_nonneg _) (ht.2 k)

lemma rowB_nonneg {n p : ℕ} (x₀ : En n) (w : Fin (p + 1) → En n) : 0 ≤ rowB x₀ w :=
  add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- **The data of the graph tests of Lemma 10.2 at a failing pair of labels** (tex 4333–4404).
Parameters: the objects `G` of the pair, the test objects `Δ₀, φ, x, g`, the section cube `x₀, w`,
the scales and a cover list `CL` of the retained rows by the list of Lemma 7.6. Fields of the pair:
* `hRc, hx` (D); `htr` (G, tex 4158–4167); `hα0` (D: `α ≠ 0` at late hits, tex 4144–4148);
* `hmv` (D: `α p̂ + z₀ ∈ D̃`, tex 4120, 4137); `hz₀, hzQ` (D: `z₀` a unit vector, `Q' = Q ⊖ ℝ z₀`,
  tex 4111, 4155);
* `hK, hzS` (D: `K = S ⊕ Q`, `Q = K ⊖ S = ℝ z₀ ⊕ Q'`, `K` the radical of the form, `S = D ∩ K`, tex
  4103, 4108–4111, 4153–4155);
* `Eh = Ê_ℓ`, `hEh` (D), `CE, hCE` (G, "bounded lifts", "a fixed bounded splitting", tex 4240,
  4390: the lift `Ê_ℓ` has a bounded slope over the absolute space), `hEs` (D: it is the lift of
  the flag plane of the source of each row, `RowSpec.IsE`, tex 4123–4124, 4285), `hiE, hip` ("every
  displacement in the enlarged section annihilates the positive flag through `ℓ + 1`, by isotropy",
  tex 4294–4295);
* `hx₀, hw, hx₀y, hwy, cy, hcy, hw0` (D): the cube is a cube of the section `{v ∈ D̃ : Ω(v, y) = 1}`
  (tex 4131–4132, 4279), its first coordinate runs along `y` (tex 4394);
* `Cb, hCb, hbasis` (G): origin and directions form a basis of `D̃` with bounded inverse (tex
  3470–3471);
* `σ … hCw` (C, order of choices): a failure at tolerance `τ` gives the lower bound `σ` of one of
  the two operators (tex 4366–4376); the bounds of `a` and `z'` are the proved ones;
* `ιQ, hιQ` (D): the placement in `V` of the coordinates of `Q` used by the list, `Q = ℝ z₀ ⊕ Q'`;
  Fields of the rows: `qr, Bq, hqB` (E, Corollary 5.9: the normal `q_j` of each row and its bound,
  tex 4202–4203); `e₁, ζ₀, corr`: Section 10.3 at each retained row.
* `κ, hκ, hακ` (C): the level of the discarded strip, `|α| ≪ κ` (tex 4381–4383);
* `src, hsrc` (D): the source of each row (parameter `IsSrc`); `hrw` (D): the row of the cube and
  `y` are the two rows of the source (`RowSpec.IsR`); `hqr` (D): the normal of a row is that
  of its source (`RowSpec.IsN`); the transport of `corr` is that of the source (`RowSpec.IsT`);
* `δ`, `hlen`: the data of the length test of the rows of each alternative (`RowSpec.Ln`).
* `hs` (C): the loss `s`. -/
structure GraphRowsT (p : ℕ) (Ret : Set (Fin (p + 1) → ℝ)) (s : ℝ≥0∞) {n r : ℕ} {Zs : Type}
    (RS : RowSpec Zs n r p) (jv : ℕ) (IsSrc : (Fin (p + 1) → ℝ) → Zs → Prop)
    (IsPar : Zs → Zs → Prop)
    (G : PairGeo n r) (Δ₀ : En n →L[ℝ] En n) (φ : En n →L[ℝ] ℝ) (x : En n) (g : En r)
    (x₀ : En n) (w : Fin (p + 1) → En n)
    (d α c cr τ Cu Cw : ℝ) {k M₀ : ℕ} {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin k → ℝ)}
    (CL : CoverList Ret dsp M₀ ζ) where
  hRc : Ret ⊆ Icc (0 : Fin (p + 1) → ℝ) 1
  hx : φ x = 1
  htr : G.Tr
  hα0 : α ≠ 0
  hmv : α • G.pv + G.z₀ ∈ G.Dp
  hz₀ : ‖G.z₀‖ = 1
  hzQ : ∀ v ∈ G.Qp, ⟪G.z₀, v⟫_ℝ = 0
  hK : G.Sp ⊔ G.Qf = G.rad
  hzS : ∀ v ∈ G.Sp, ⟪G.z₀, v⟫_ℝ = 0
  Eh : Submodule ℝ (En n)
  hEh : Eh ≤ G.Dp
  hiE : ∀ e ∈ Eh, ∀ v ∈ G.Dp, G.Ω e v = 0
  hip : ∀ v ∈ G.Dp, G.Ω G.pv v = 0
  hx₀ : x₀ ∈ G.Dp
  hw : ∀ k, w k ∈ G.Dp
  hx₀y : G.Ω x₀ G.y = 1
  hwy : ∀ k, G.Ω (w k) G.y = 0
  cy : ℝ
  hcy : cy ≠ 0
  hw0 : w 0 = cy • G.y
  Cb : ℝ
  hCb : 0 < Cb
  hbasis : ∀ v ∈ G.Dp, ∃ (a₀ : ℝ) (a : Fin (p + 1) → ℝ),
    v = a₀ • x₀ + ∑ i, a i • w i ∧ |a₀| + ∑ i, |a i| ≤ Cb * ‖v‖
  ιQ : (Fin k → ℝ) →L[ℝ] En n
  hιQ : ∀ ξ, ιQ ξ ∈ Submodule.span ℝ {G.z₀} ⊔ G.Qp
  CE : ℝ
  hCE0 : 0 ≤ CE
  hCE : ∀ e ∈ Eh, ∀ k ∈ G.rad, ‖e‖ ≤ CE * ‖e + k‖
  src : (Fin (p + 1) → ℝ) → Zs
  hsrc : ∀ t ∈ Ret, IsSrc t (src t)
  hrw : ∀ t ∈ Ret, RS.IsR jv (src t) (cubeRow x₀ w t) G.y
  hEs : ∀ t ∈ Ret, RS.IsE jv (src t) Eh
  qr : (Fin (p + 1) → ℝ) → En n
  hqr : ∀ t ∈ Ret, RS.IsN jv (src t) G (qr t)
  Bq : ℝ
  hqB : ∀ t ∈ Ret, ‖qr t‖ ≤ Bq
  e₁ : ℝ
  ζ₀ : ℝ
  corr : ∀ t ∈ Ret, Nonempty (RowCorrT (RS.IsT jv (src t)) (RS.IsW jv (src t)) (RS.IsJ jv (src t))
    (RS.IsB jv (src t)) (RS.IsM jv (src t)) (RS.IsA (src t)) (RS.IsD jv (src t))
    (fun T v₀ B₀ => Nonempty (ContRow RS jv IsPar G (src t) d (cubeRow x₀ w t) (ιQ (dsp t).2.2)
      (dsp t).1 e₁ ζ₀ (dispF G Δ₀ (cubeRow x₀ w t) (qr t)) T v₀ B₀)) G Δ₀ Eh α d (cubeRow x₀ w t)
          (qr t) e₁)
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
  hlen : ∀ i ∈ CL.alts, RS.Ln jv G Eh x₀ w (CL.As i) src ⟪G.z₀, ιQ (CL.ctr i).2.2⟫_ℝ κ δ
    (e₁ + (ζ₀ + ‖ιQ‖ * (2 * ζ)))
  hs : (M₀ : ℝ≥0∞) * max (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) *
      (e₁ + (ζ₀ + ‖ιQ‖ * (2 * ζ))) / (σ / Cb)))
      (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * κ / (σ / Cb)) + ENNReal.ofReal δ) ≤ s

namespace GraphRowsT

variable {p : ℕ} {Ret : Set (Fin (p + 1) → ℝ)} {s : ℝ≥0∞} {n r : ℕ} {Zs : Type}
  {RS : RowSpec Zs n r p} {jv : ℕ} {IsSrc : (Fin (p + 1) → ℝ) → Zs → Prop}
  {IsPar : Zs → Zs → Prop} {G : PairGeo n r}
  {L₀ : En n →L[ℝ] En r} {Δ₀ : En n →L[ℝ] En n} {φ : En n →L[ℝ] ℝ} {x : En n} {g : En r}
  {x₀ : En n} {w : Fin (p + 1) → En n}
  {d α c cr τ Cu Cw : ℝ} {k M₀ : ℕ} {ζ : ℝ} {dsp : (Fin (p + 1) → ℝ) → ℝ × ℝ × (Fin k → ℝ)}
  {CL : CoverList Ret dsp M₀ ζ}

/-- the row of a coordinate lies in `D̃` -/
theorem row_mem (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (t : Fin (p + 1) → ℝ) : cubeRow x₀ w t ∈ G.Dp :=
  G.Dp.add_mem R.hx₀ (Submodule.sum_mem _ fun k _ => G.Dp.smul_mem _ (R.hw k))

/-- the row of a coordinate pairs to one with `y` -/
theorem row_y (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (t : Fin (p + 1) → ℝ) : G.Ω (cubeRow x₀ w t) G.y = 1 := by
  have h : ∀ L : En n →L[ℝ] ℝ, L (cubeRow x₀ w t) = L x₀ + ∑ k, t k * L (w k) := fun L => by
    simp [cubeRow, map_sum]
  have h1 := h (G.Ω.flip G.y)
  simp only [ContinuousLinearMap.flip_apply, R.hx₀y, R.hwy, mul_zero, Finset.sum_const_zero,
    add_zero] at h1
  exact h1

theorem y_mem (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL) : G.y ∈
    G.Dp
    := by
  have h1 := G.Dp.smul_mem R.cy⁻¹ (R.hw 0)
  rwa [R.hw0, smul_smul, inv_mul_cancel₀ R.hcy, one_smul] at h1

/-- `Q ⊂ K` -/
theorem hQK (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL) :
    ∀ q ∈ G.Qf, ∀ v, G.Ω q v = 0 := fun _ hq =>
  PairGeo.mem_rad.1 (R.hK ▸ Submodule.mem_sup_right hq)

/-- the relations of the rows with `Ê_ℓ` -/
theorem rowPl (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (t : Fin (p + 1) → ℝ) : RowPl G R.Eh (cubeRow x₀ w t) where
  xy := R.row_y t
  ex := fun e he => R.hiE e he _ (R.row_mem t)
  ey := fun e he => R.hiE e he _ R.y_mem
  inj := fun e he hK => by
    have h := R.hCE e he (-e) (Submodule.neg_mem _ hK)
    rw [add_neg_cancel, norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  K := R.hK.ge

/-- the plane `D(x)` of a row is in `D̃` -/
theorem Dx_le (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (hD₀ : G.D₀ ≤ G.Dp) (t : Fin (p + 1) → ℝ) : G.Dx R.Eh (cubeRow x₀ w t) ≤ G.Dp := by
  refine sup_le (sup_le (Submodule.span_le.2 ?_) R.hEh) (inf_le_left.trans hD₀)
  rintro v (rfl | rfl)
  · exact R.row_mem t
  · exact R.y_mem

/-- the coordinates of a vector of `Q = ℝ z₀ ⊕ Q'`: `v = ⟪z₀, v⟫ z₀ + π_{Q'} v` -/
theorem dec_Q (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    {v : En n}
    (hv : v ∈ Submodule.span ℝ {G.z₀} ⊔ G.Qp) :
    v = ⟪G.z₀, v⟫_ℝ • G.z₀ + G.Qp.starProjection v := by
  obtain ⟨z, hz, q, hq, rfl⟩ := Submodule.mem_sup.1 hv
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have h1 : G.Qp.starProjection G.z₀ = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
    exact R.hzQ
  rw [map_add, map_smul, h1, smul_zero, zero_add, inner_add_right, inner_smul_right, R.hzQ q hq,
    real_inner_self_eq_norm_sq, R.hz₀, Submodule.starProjection_eq_self_iff.2 hq]
  simp

/-- **`Q ∩ D̃ = 0`** ("`Q` intersects its kernel trivially", tex 4191–4192): `z₀` represents `-α p̂`
modulo `D̄` and `[p̂]_{D̄} ≠ 0` -/
theorem Q_inf_Dp (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (F : GeoFacts G L₀ Δ₀ φ x g d α) : ∀ q ∈ G.Qf, q ∈ G.Dp → q = 0 := by
  intro q hq hqD
  obtain ⟨z, hz, v, hv, rfl⟩ := Submodule.mem_sup.1 hq
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
  have hBr := F.hBr R.hx R.htr
  have h1 : G.Br (t • G.z₀ + v) = 0 := hBr _ (Submodule.mem_sup_left hqD)
  rw [map_add, map_smul, hBr v (Submodule.mem_sup_right hv), add_zero] at h1
  have h2 : G.Br G.z₀ = -(α • g) := by
    have h3 := hBr _ (Submodule.mem_sup_left (T := G.Qp) R.hmv)
    rw [map_add, map_smul, ← F.hg] at h3
    exact eq_neg_of_add_eq_zero_right h3
  have hg : g ≠ 0 := norm_pos_iff.1 (R.hg₀.trans_le R.hg₀g)
  have ht : t = 0 := by
    rw [h2, smul_neg, neg_eq_zero, smul_smul, smul_eq_zero] at h1
    rcases h1 with h | h
    · exact (mul_eq_zero.1 h).resolve_right R.hα0
    · exact absurd h hg
  rw [ht, zero_smul, zero_add] at hqD ⊢
  exact Submodule.disjoint_def.1 (F.hcompl R.hx R.htr).disjoint v hqD (F.hQN hv)

/-- **The displacement (10.3) of a retained row in terms of its relative parameter** -/
theorem disp (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (hRS : RS.Sound jv G)
    (F : GeoFacts G L₀ Δ₀ φ x g d α) (hd : 0 < d) {t : Fin (p + 1) → ℝ} (ht : t ∈ Ret) :
    ∃ δ' : En n, ‖δ' - (-(G.Ω (G.H₀ (cubeRow x₀ w t)) (R.qr t)) • G.z₀ + Δ₀ (cubeRow x₀ w t))‖ ≤
      R.e₁ ∧ ‖δ' - R.ιQ (dsp t).2.2‖ ≤ R.ζ₀ := by
  obtain ⟨C⟩ := R.corr t ht
  exact C.exists_disp hd (hRS.form _) (hRS.fix _) (fun T hT k F c R' h => hRS.jac _ T k F c R' hT h)
    (fun T hT k C' R' h => hRS.wedge _ T _ k C' R' hT (R.hrw t ht) h)
    (fun T hT V Cf Cv hV h => hRS.depth _ T _ V Cf Cv hT (R.hqr t ht) hV h)
    (fun T hT V Cf Cv Cd R' hV h h' => hRS.depthU _ T _ V Cf Cv Cd R' hT (R.hqr t ht) hV h h')
    (hRS.eperp _ _ _ (R.hEs t ht) (R.hqr t ht))
    (fun T hT d' β' h => hRS.back _ T _ d' β' hT (R.hrw t ht) h)
    (fun T hT v₀ B₀ ⟨C'⟩ hv hB hfQ hf => C'.link hRS hd hT (R.hrw t ht) hv hB hfQ hf)
    (hRS.perp _ _ _ (R.hrw t ht) (R.hqr t ht)) R.hQK (R.Q_inf_Dp F) F.hΩ R.hα0 R.hEh R.hmv R.hiE
      R.hip (R.row_mem t) R.y_mem (R.row_y t)
    F.hΔQ (F.hcompl R.hx R.htr) (F.hgr R.hx R.htr hd R.hα0)

/-- the projections to `ℝ z₀` and `Q'` do not increase the norm -/
theorem norm_inner_le (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (v : En n) :
    |⟪G.z₀, v⟫_ℝ| ≤ ‖v‖ := by
  have := abs_real_inner_le_norm G.z₀ v
  rwa [R.hz₀, one_mul] at this

/-- **`|a| ≪ ‖H₀‖ + O(ζ)`, `‖z'‖ ≪ ‖Δ₀‖ + O(ζ)`** (tex 4371–4372: "by choosing centers from actual
displacements") -/
theorem coef_bounds (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (hRS : RS.Sound jv G)
    (F : GeoFacts G L₀ Δ₀ φ x g d α) (hd : 0 < d) {t : Fin (p + 1) → ℝ} (ht : t ∈ Ret) :
    |⟪G.z₀, R.ιQ (dsp t).2.2⟫_ℝ| ≤
      ‖G.Ω‖ * (‖G.H₀‖ * rowB x₀ w) * R.Bq + (R.e₁ + R.ζ₀) ∧
    ‖G.Qp.starProjection (R.ιQ (dsp t).2.2)‖ ≤ ‖Δ₀‖ * rowB x₀ w + (R.e₁ + R.ζ₀) := by
  obtain ⟨δ', h1, h2⟩ := R.disp hRS F hd ht
  set xr := cubeRow x₀ w t with hxr
  set v := R.ιQ (dsp t).2.2 with hv
  set u := -(G.Ω (G.H₀ xr) (R.qr t)) • G.z₀ + Δ₀ xr with hu
  have hvu : ‖v - u‖ ≤ R.e₁ + R.ζ₀ := by
    have : v - u = (δ' - u) - (δ' - v) := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hxn : ‖xr‖ ≤ rowB x₀ w := norm_row_le x₀ w (R.hRc ht)
  have hB := rowB_nonneg x₀ w
  constructor
  · have e1 : ⟪G.z₀, v⟫_ℝ = -(G.Ω (G.H₀ xr) (R.qr t)) + ⟪G.z₀, v - u⟫_ℝ := by
      rw [inner_sub_right, hu, inner_add_right, inner_smul_right, R.hzQ _ (F.hΔQ _),
        real_inner_self_eq_norm_sq, R.hz₀]
      ring
    rw [e1]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((R.norm_inner_le _).trans hvu))
    rw [abs_neg, ← Real.norm_eq_abs]
    refine (G.Ω.le_opNorm₂ _ _).trans ?_
    have h3 : ‖G.H₀ xr‖ ≤ ‖G.H₀‖ * rowB x₀ w := (G.H₀.le_opNorm xr).trans (by gcongr)
    have h4 := R.hqB t ht
    gcongr
  · have hzp : G.Qp.starProjection G.z₀ = 0 := by
      rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
      exact R.hzQ
    have e2 : G.Qp.starProjection v = Δ₀ xr + G.Qp.starProjection (v - u) := by
      rw [map_sub, hu, map_add, map_smul, hzp, smul_zero, zero_add,
        Submodule.starProjection_eq_self_iff.2 (F.hΔQ _)]
      abel
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ((Δ₀.le_opNorm xr).trans (by gcongr))
      ((Submodule.norm_starProjection_apply_le _ _).trans hvu))

/-- **"On rows assigned to the alternative, `|Ω(H₀x + ap, q_j)| ≤ ζ`, `‖𝖡'_{z'} x‖ ≤ ζ`"** (tex
4362–4364), with the normal `q_j` and the matrix of the row. -/
theorem row_bounds (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (hRS : RS.Sound jv G)
    (F : GeoFacts G L₀ Δ₀ φ x g d α) (hd : 0 < d)
    {i : ℝ × ℝ × (Fin k → ℝ)} (hi : i ∈ CL.alts) {t : Fin (p + 1) → ℝ} (ht : t ∈ CL.As i) :
    |G.Ω (G.tv (cubeRow x₀ w t) ⟪G.z₀, R.ιQ (CL.ctr i).2.2⟫_ℝ) (R.qr t)| ≤
      R.e₁ + (R.ζ₀ + ‖R.ιQ‖ * (2 * ζ)) ∧
    ‖Δ₀ (cubeRow x₀ w t) - G.Qp.starProjection (R.ιQ (CL.ctr i).2.2)‖ ≤
      R.e₁ + (R.ζ₀ + ‖R.ιQ‖ * (2 * ζ)) := by
  have htR : t ∈ Ret := CL.hAsR i hi ht
  obtain ⟨δ', h1, h2⟩ := R.disp hRS F hd htR
  set v := R.ιQ (CL.ctr i).2.2 with hv
  have h3 : ‖δ' - (⟪G.z₀, v⟫_ℝ • G.z₀ + G.Qp.starProjection v)‖ ≤
      R.ζ₀ + ‖R.ιQ‖ * (2 * ζ) := by
    rw [← R.dec_Q (R.hιQ _)]
    have h4 : ‖R.ιQ (dsp t).2.2 - v‖ ≤ ‖R.ιQ‖ * (2 * ζ) := by
      rw [hv, ← map_sub]
      refine (R.ιQ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (dist_parts_le (dsp t) (CL.ctr i)).2.trans (CL.hclose i hi t ht).le
    calc ‖δ' - v‖ = ‖(δ' - R.ιQ (dsp t).2.2) + (R.ιQ (dsp t).2.2 - v)‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h2 h4)
  obtain ⟨C⟩ := R.corr t htR
  have hzp : G.Qp.starProjection G.z₀ = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal']
    exact R.hzQ
  obtain ⟨h5, h6⟩ := mixed_alternative_bounds G.Ω (innerSL ℝ G.z₀) G.Qp.starProjection G.z₀ G.Qp
    (by simp [R.hz₀]) (fun v hv => by simpa using R.hzQ v hv) hzp
    (fun v hv => Submodule.starProjection_eq_self_iff.2 hv)
    C.pyt.hqp (F.hΔQ (cubeRow x₀ w t)) (Submodule.starProjection_apply_mem _ v) h1 h3
  have hE := add_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h3)
  constructor
  · refine h5.trans ?_
    rw [innerSL_apply_norm, R.hz₀, one_mul]
  · refine h6.trans (mul_le_of_le_one_left hE ?_)
    exact Submodule.starProjection_norm_le _

/-- **The graph tests of Lemma 10.2 at a failing pair of labels** (tex 4333–4404): the volume of the
retained rows is at most `s`. -/
theorem volume_le (R : GraphRowsT p Ret s RS jv IsSrc IsPar G Δ₀ φ x g x₀ w d α c cr τ Cu Cw CL)
    (hRS : RS.Sound jv G)
    (F : GeoFacts G L₀ Δ₀ φ x g d α) (hd : 0 < d)
    (hfail : ¬ MixedTests ((d * α) • L₀) (d • Δ₀) φ x g (c * d * |α|) (cr * d) τ Cu Cw) :
    volume Ret ≤ s := by
  classical
  have hproj : ∀ v, ∃ u ∈ G.Dp, ‖u‖ ≤ ‖v‖ ∧ L₀ u = L₀ v ∧ Δ₀ u = Δ₀ v ∧ φ u = φ v := fun v => by
    refine ⟨G.Dp.starProjection v, G.Dp.starProjection_apply_mem v,
      Submodule.norm_starProjection_apply_le (K := G.Dp) v, ?_⟩
    obtain ⟨h1, h2, h3⟩ := F.hvan _ (Submodule.sub_starProjection_mem_orthogonal (K := G.Dp) v)
    rw [map_sub, sub_eq_zero] at h1 h2 h3
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  have hBr0 := F.hBr R.hx R.htr
  have hσCb : 0 < R.σ / R.Cb := div_pos R.hσ R.hCb
  have hgne : g ≠ 0 := norm_pos_iff.1 (R.hg₀.trans_le R.hg₀g)
  set M := max (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) *
      (R.e₁ + (R.ζ₀ + ‖R.ιQ‖ * (2 * ζ))) / (R.σ / R.Cb)))
      (ENNReal.ofReal ((4 * ((p + 1 : ℕ) : ℝ) + 4) * R.κ / (R.σ / R.Cb)) + ENNReal.ofReal R.δ)
    with hM
  have hφrow : ∀ t, φ (cubeRow x₀ w t) = 1 := fun t => by
    rw [F.hφ R.hx _ (R.row_mem t), R.row_y t]
  have hone : ∀ i ∈ CL.alts, volume (CL.As i) ≤ M := by
    intro i hi
    obtain ⟨t₁, ht₁, hct⟩ := CL.hctr i hi
    have hab := R.coef_bounds hRS F hd ht₁
    rw [← hct] at hab
    set a := ⟪G.z₀, R.ιQ (CL.ctr i).2.2⟫_ℝ with ha
    set z' := G.Qp.starProjection (R.ιQ (CL.ctr i).2.2) with hz'
    set Ba : En n →L[ℝ] En r := L₀ + φ.smulRight (a • g) with hBa
    set Bb : En n →L[ℝ] En n := Δ₀ - φ.smulRight z' with hBb
    have hBa' : ∀ v, Ba v = L₀ v + φ v • (a • g) := fun v => by
      simp [hBa, ContinuousLinearMap.smulRight_apply]
    have hBb' : ∀ v, Bb v = Δ₀ v - φ v • z' := fun v => by
      simp [hBb, ContinuousLinearMap.smulRight_apply]
    have hpa : ∀ v, ∃ u ∈ G.Dp, ‖u‖ ≤ ‖v‖ ∧ Ba u = Ba v := fun v => by
      obtain ⟨u, hu, hn, h1, -, h3⟩ := hproj v
      exact ⟨u, hu, hn, by rw [hBa', hBa', h1, h3]⟩
    have hpb : ∀ v, ∃ u ∈ G.Dp, ‖u‖ ≤ ‖v‖ ∧ Bb u = Bb v := fun v => by
      obtain ⟨u, hu, hn, -, h2, h3⟩ := hproj v
      exact ⟨u, hu, hn, by rw [hBb', hBb', h2, h3]⟩
    have hAsc : CL.As i ⊆ Icc (0 : Fin (p + 1) → ℝ) 1 := (CL.hAsR i hi).trans R.hRc
    rcases mixed_failure_norm_lower L₀ Δ₀ φ R.hx hgne hd R.hσ.le R.hg₀ R.hg₀g hab.1 hab.2
      R.hτc R.hτcr R.hCu R.hCw hfail with ⟨v, hv⟩ | ⟨v, hv⟩
    · -- the first operator is large: the strip, then the chords
      rw [← hBa'] at hv
      have hbig := big_coeff_of_lt_on Ba G.Dp x₀ w R.hCb R.hσ R.hbasis hpa hv
      refine le_trans ?_ (le_max_right _ _)
      -- the first operator at a row is the bracket of `H₀ x + a p̂`
      have hrow : ∀ t, Ba (cubeRow x₀ w t) = G.Br (G.tv (cubeRow x₀ w t) a) := fun t => by
        rw [hBa', hφrow, one_smul, F.hL₀, F.hg, PairGeo.tv, map_add, map_smul]
      have hcont : Continuous fun t => Ba (cubeRow x₀ w t) := by
        unfold cubeRow
        fun_prop
      set Rem := CL.As i ∩ {t | R.κ < ‖Ba (cubeRow x₀ w t)‖} with hRem
      have hRm : MeasurableSet Rem := (CL.hAs i hi).inter
        (isOpen_lt continuous_const (continuous_norm.comp hcont)).measurableSet
      have hstrip := strip_measure_le (Ba x₀) (fun k => Ba (w k)) hσCb R.hκ.le hbig
      have hAsub : CL.As i ⊆ {t : Fin (p + 1) → ℝ | t ∈ Icc (0 : Fin (p + 1) → ℝ) 1 ∧
          ‖Ba x₀ + ∑ k, t k • Ba (w k)‖ ≤ R.κ} ∪ Rem := by
        intro t ht
        by_cases hk : ‖Ba (cubeRow x₀ w t)‖ ≤ R.κ
        · refine Or.inl ⟨hAsc ht, ?_⟩
          rw [map_cubeRow] at hk
          exact hk
        · exact Or.inr ⟨ht, not_le.1 hk⟩
      -- at the remaining rows the distance to `P_ℓ(x)` is large
      have hdist : ∀ t ∈ Rem, R.κ < 2 * (‖G.Br‖ * G.dist' R.Eh (cubeRow x₀ w t)
          (G.tv (cubeRow x₀ w t) a)) := by
        rintro t ⟨htA, htk⟩
        have h1 : R.κ < ‖G.Br (G.tv (cubeRow x₀ w t) a)‖ := by rw [← hrow]; exact htk
        have hPl := R.rowPl t
        have hC0 : 0 ≤ angC G R.CE (rowB x₀ w) := by
          have h0 := rowB_nonneg x₀ w
          have h0' := R.hCE0
          rw [angC]; positivity
        have h2 := bracket_le (α := α) (G.Dx R.Eh (cubeRow x₀ w t)) hBr0 (R.Dx_le F.hD₀ t) R.hmv hC0
          (angle_le F.hΩ R.hz₀ R.hzS R.hzQ R.hQK R.hCE0 R.hCE hPl.xy hPl.ex hPl.ey
            (norm_row_le x₀ w (hAsc htA))) (G.tv (cubeRow x₀ w t) a)
        change _ ≤ ‖G.Br‖ * G.dist' R.Eh (cubeRow x₀ w t) _ + _ at h2
        have h3 : ‖G.tv (cubeRow x₀ w t) a‖ ≤ ‖G.H₀‖ * rowB x₀ w +
            (‖G.Ω‖ * (‖G.H₀‖ * rowB x₀ w) * R.Bq + (R.e₁ + R.ζ₀)) * ‖G.pv‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((G.H₀.le_opNorm _).trans ?_) ?_)
          · have := norm_row_le x₀ w (hAsc htA)
            gcongr
          · rw [norm_smul, Real.norm_eq_abs]
            have := hab.1
            gcongr
        have h4 := hC0
        have h5 : |α| * (‖G.Br G.pv‖ * (angC G R.CE (rowB x₀ w) * ‖G.tv (cubeRow x₀ w t) a‖)) ≤ R.κ
            / 2 := by
          have h6 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 h4) (norm_nonneg (G.Br G.pv))) (abs_nonneg α)
          linarith [R.hακ]
        linarith
      have hRemv : volume Rem ≤ ENNReal.ofReal R.δ :=
        hRS.len R.Eh x₀ w (CL.As i) R.src a R.κ R.δ _ R.qr hAsc
          (fun t ht => R.hqr t (CL.hAsR i hi ht)) (fun t ht => R.hrw t (CL.hAsR i hi ht))
          (fun t ht => R.hEs t (CL.hAsR i hi ht)) (fun t _ => R.rowPl t) (R.hlen i hi) Rem
              inter_subset_left hRm
          fun t ht => ⟨hdist t ht, (R.row_bounds hRS F hd hi ht.1).1⟩
      exact (measure_mono hAsub).trans ((measure_union_le _ _).trans (add_le_add hstrip hRemv))
    · -- the second operator is large: a linear strip
      rw [← hBb'] at hv
      have hbig := big_coeff_of_lt_on Bb G.Dp x₀ w R.hCb R.hσ R.hbasis hpb hv
      refine le_trans ?_ (le_max_left _ _)
      by_cases hne : (CL.As i).Nonempty
      · obtain ⟨t₀, ht₀⟩ := hne
        have hE := (norm_nonneg _).trans (R.row_bounds hRS F hd hi ht₀).2
        refine le_trans (measure_mono fun t ht => ?_) (strip_measure_le (Bb x₀)
          (fun k => Bb (w k)) hσCb hE hbig)
        refine ⟨hAsc ht, ?_⟩
        have h1 := (R.row_bounds hRS F hd hi ht).2
        have h2 : Bb (cubeRow x₀ w t) = Δ₀ (cubeRow x₀ w t) - z' := by
          rw [hBb', hφrow, one_smul]
        rw [← h2, map_cubeRow] at h1
        exact h1
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]
        exact zero_le
  calc volume Ret ≤ volume (⋃ i ∈ CL.alts, CL.As i) := measure_mono CL.hRet
    _ ≤ ∑ i ∈ CL.alts, volume (CL.As i) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ CL.alts, M := Finset.sum_le_sum hone
    _ = CL.alts.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ M₀ * M := by have := CL.hM₀; gcongr
    _ ≤ s := R.hs

end GraphRowsT

end Sat9Mix
end RationalBilliards
