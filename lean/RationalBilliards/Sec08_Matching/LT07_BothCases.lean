/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec08_Matching.LT06_CompactCharts

/-!
# The length test of Lemmas 8.8 and 10.2, VII: the discrete and the mixed case

`discrete_volTest`: the length test of the discrete case (tex 3494–3562); `mixed_ops`: the
operators on one chord of the mixed case (tex 4381–4404). The exceptional rows have mass
`C e^{-cu}`, uniformly in the visit `j ≥ L u`; the order of choices is the paper's: compact sets,
then `u`, then `ζ`, then the visit.
-/

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal MatrixGroups

namespace RationalBilliards
namespace Thm18.Sat9Len

open Sat9Orth MixedCase Dynamics Moduli FlatGr Cor59Alg Thm18.Cover Thm18.Cover.FlatBundle Sat8HH

/-- **The numbers of the strip count at `u`** (tex 3553–3562): strip `κ_g = e^{-u}`, threshold `θ_g
= c_θ e^{-D₁u}`, upper bound `η_g = κ_g θ_g / 2`; the others are free. -/
noncomputable abbrev lenPar (k : ℕ) (hk : 0 < k) (cθ D₁ : ℝ) (u : ℕ) (hcθ : 0 < cθ)
    (hθ : cθ * Real.exp (-(D₁ * u)) ≤ 1 / 4) (σ δv hg sR : ℝ) (mg N₀ : ℕ) (hσ : 0 < σ)
    (hδv : 0 ≤ δv) (hhg : 0 < hg) (hmg : 1 ≤ mg * hg) : VolPar where
  k' := k
  hk' := hk
  σ := σ
  κg := Real.exp (-(u : ℝ))
  θg := cθ * Real.exp (-(D₁ * u))
  δv := δv
  ηg := Real.exp (-(u : ℝ)) * (cθ * Real.exp (-(D₁ * u))) / 2
  hg := hg
  mg := mg
  hσ := hσ
  hκg := Real.exp_pos _
  hhg := hhg
  hmg := hmg
  hηg := by
    have : 0 < Real.exp (-(u : ℝ)) * (cθ * Real.exp (-(D₁ * u))) := by positivity
    linarith
  hη0 := by positivity
  hθ1 := hθ
  hδv := hδv
  sR := sR
  N₀ := N₀

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type*} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}
  {𝔐 : SurfaceModel g κ A} (SI : StratumInputs 𝔐 μ) (FI : FlatInputs SI.G)

/-- **`p` is a lift of the row `a_{-j} Y` (`Y = ω`) and the columns of `E` lie in its plane**
`a_{-j} F_k(Y)`, in the flat coordinates of `p` (D) -/
def IsRowLift {k : ℕ} (Fk : FlatBundle FI 0 → bSub FI k) (j : ℕ) (ω : FlatBundle FI 0)
    (p : SI.G.Mt) (E : Matrix (Fin SI.G.V.N) (Fin k) ℝ) : Prop :=
  toBase FI p = SL2.aSL (-(j : ℝ)) • ω ∧ ∃ P : Gr SI.G.V.N k, SI.G.planeInB (p, P) ∧
    Cover.FlatBundle.mk FI k (p, P) = SL2.aSL (-(j : ℝ)) • (Fk ω).1 ∧
    ∀ t, E *ᵥ t ∈ LinearMap.range P.1.mulVecLin

/-- **`q` is the coordinate vector of `q_j` in the flat frame `E` at the lift `p`** (D): the flat
vector `E q` at `p` is `q_j` (`qRep`, given in the Hodge frame at the section point over `[p]`) -/
def IsRepCoord {k r : ℕ} (Fg : FlatBundle FI 0 → bSub FI r)
    (w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ) (j : ℕ) (ω : FlatBundle FI 0)
    (p : SI.G.Mt) (E : Matrix (Fin SI.G.V.N) (Fin k) ℝ) (q : Fin k → ℝ) : Prop :=
  SI.G.ρabs (dkB FI p) *ᵥ (E *ᵥ q) = SI.G.bframe (secB FI (toBase FI p)) *ᵥ qRep SI FI Fg w j ω

lemma norm_le_eucl {n : ℕ} (v : Fin n → ℝ) : ‖v‖ ≤ eucl v := by
  refine (pi_norm_le_iff_of_nonneg (eucl_nonneg _)).2 fun i => ?_
  rw [Real.norm_eq_abs]
  refine abs_le_of_sq_le_sq ?_ (eucl_nonneg _)
  rw [eucl_sq, sq]
  exact Finset.single_le_sum (f := fun a => v a * v a) (fun a _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- **The length test of the cells of one section cube at the parameters `u`, `ζ` and the mesh
`ρ_m`** (tex 3526–3562): for every visit `j`, every cube with rows `Ψ (y t)`, flat frame `E` of `F`
and affine covector `t ↦ b₀ + ∑ t_i b_i` (the coordinates of `𝖡x` in `E`), and every set `Rem` of
remaining points:
* (G) if along the chords of `Rem` the rows are the horocycle, of length `sp ≤ 1` per piece `h_g`
  (`sp` depends on the label: the first side of the cube is `λ y`, and `λ` varies with `|y|`; the
  length `δ_r` of the good rows then gives `δ_v ≥ δ_r / sp`),
* and within `ρ_m` of each remaining row there is a witness: a good row `ω` (outside the
  exceptional set of `exists_goodRow`), lifted in `K` with the same flat frame `E`, where the
  covector `φ`, within `ρ_m` of the one at `t`, satisfies `|φ(q_j)| ≤ ζ`, then `Sat8HH.VolTest`
  holds at every remaining point. Here `q_j` has Hodge quotient length one (`qRep`); a
  representative normalized in the earlier chart differs by a factor bounded on compact patches,
  which goes into `ζ`. -/
def CellTest {𝒴 : Type*} [PseudoMetricSpace 𝒴] {l : ℕ} (K : Set 𝒴) (Ψ : 𝒴 → SI.G.Mt)
    (KE : Set (Fin SI.G.V.N → Fin (l + 2) → ℝ)) (Cc D₁ ε : ℝ) (L : ℕ) (cθ : ℝ) (hcθ : 0 < cθ)
    (u : ℕ) (hθ : cθ * Real.exp (-(D₁ * u)) ≤ 1 / 4) (ζ ρm : ℝ) : Prop :=
  ∀ (σ δv hg sR : ℝ) (mg N₀ : ℕ) (hσ : 0 < σ) (hδv : 0 ≤ δv) (hhg : 0 < hg)
    (hmg : 1 ≤ mg * hg) {sp δr : ℝ} (_ : 0 < sp) (_ : sp ≤ 1) (_ : δr / sp ≤ δv)
    {Fg : FlatBundle FI 0 → bSub FI (l + 1)}
    {Fk : FlatBundle FI 0 → bSub FI (l + 1 + 1)}
    {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ} {j : ℕ} {q : ℕ} [NeZero q]
    (E : Fin SI.G.V.N → Fin (l + 2) → ℝ) (_ : E ∈ KE) (y : (Fin q → ℝ) → 𝒴)
    (b₀ : EuclideanSpace ℝ (Fin (l + 2))) (bi : Fin q → EuclideanSpace ℝ (Fin (l + 2)))
    (Rem : Set (Fin q → ℝ)) (_ : ∀ t ∈ Rem, y t ∈ K)
    (_ : ∀ t ∈ Rem, eucl (affineCube b₀ bi t).ofLp ≤ Cc)
    (_ : ∀ x ∈ Rem, ∀ s ∈ Icc (-hg) hg, x + s • Pi.single 0 1 ∈ Rem →
      Ψ (y (x + s • Pi.single 0 1)) = SL2.uSL (sp * (s / hg)) • Ψ (y x))
    (_ : ∀ t ∈ Rem, ∃ ω, GoodRow SI FI Fg Fk w j ((L * u : ℕ) : ℝ) (D₁ * u) ε δr ω ∧
      ∃ x' ∈ K, dist (y t) x' < ρm ∧ IsRowLift SI FI Fk j ω (Ψ x') (Matrix.of E) ∧
      ∃ φ : Fin (l + 2) → ℝ, eucl φ ≤ Cc ∧ dist (affineCube b₀ bi t).ofLp φ < ρm ∧
        ∀ q', IsRepCoord SI FI Fg w j ω (Ψ x') (Matrix.of E) q' → |φ ⬝ᵥ q'| ≤ ζ),
    ∀ x ∈ Rem, VolTest (lenPar (l + 2) (Nat.succ_pos _) cθ D₁ u hcθ hθ σ δv hg sR mg N₀ hσ hδv
      hhg hmg) b₀ bi Rem x

/-- **The length test of the discrete case** (tex 3494–3562), in the form of the field
`Disc38Repair.TestsInRE.hH`. `k = l + 2`. Fixed first: the chart `Ψ` on the compact set `K`, the
compact set `KE` of independent flat frames, the bound `C_c` of the covectors; `D₁`, `L`, `ε` as in
tex 3495–3501. Then `c_θ`; then `u` large; then any `ζ ≤ e^{-(D₁+2)u}`; then the mesh `ρ_m > 0`,
for all visits at once (`CellTest`). -/
theorem discrete_volTest {𝒴 : Type*} [PseudoMetricSpace 𝒴] {l : ℕ} (hl : l + 2 ≤ SI.G.V.N - 2)
    {K : Set 𝒴} (hK : IsCompact K) {Ψ : 𝒴 → SI.G.Mt} (hΨ : ContinuousOn Ψ K)
    {KE : Set (Fin SI.G.V.N → Fin (l + 2) → ℝ)} (hKE : IsCompact KE)
    (hinj : ∀ E ∈ KE, Function.Injective (Matrix.of E).mulVec) {Cc : ℝ} (hCc : 0 ≤ Cc)
    {D₁ ε : ℝ} {L : ℕ} (hD : 0 < D₁)
    (hLg : D₁ + 2 < L * ((SI.Λ (l + 1) - SI.Λ l) - (SI.Λ (l + 2) - SI.Λ (l + 1))))
    (hεL : 2 * ε * L < 1 / 2) :
    ∃ (cθ : ℝ) (hcθ : 0 < cθ), ∀ᶠ u : ℕ in atTop, ∃ hθ : cθ * Real.exp (-(D₁ * u)) ≤ 1 / 4,
      ∀ ζ : ℝ, 0 ≤ ζ → ζ ≤ Real.exp (-((D₁ + 2) * u)) → ∃ ρm : ℝ, 0 < ρm ∧
      CellTest SI FI K Ψ KE Cc D₁ ε L cθ hcθ u hθ ζ ρm := by
  obtain ⟨cF, C₂, hcF, hC₂, hmark⟩ := GoodRow.mark SI FI hl hK hΨ hKE hinj hCc
  obtain ⟨cθ, hcθ, hnum⟩ := exists_numbers (D₁ := D₁) (L := (L : ℝ)) (ε := ε) (C₂ := C₂) (cF := cF)
    (cκ := 1) hD hLg hεL hC₂ hcF one_pos (k := l + 2) (Nat.succ_pos _)
  refine ⟨cθ, hcθ, ?_⟩
  filter_upwards [hnum] with u hu
  have hθ : cθ * Real.exp (-(D₁ * u)) ≤ 1 / 4 := by
    obtain ⟨e, -, -, -, h⟩ := hu 0 le_rfl (Real.exp_pos _).le 0
    exact h
  refine ⟨hθ, fun ζ hζ0 hζ => ?_⟩
  obtain ⟨e, he, hn1, hn2, -⟩ := hu ζ hζ0 hζ (SI.Λ (l + 1))
  have hRc : ((L * u : ℕ) : ℝ) = (L : ℝ) * u := by push_cast; ring
  obtain ⟨ρm, hρm, hmesh⟩ := exists_mesh SI.G hK hΨ hKE ((L * u : ℕ) : ℝ) (max Cc 1) he
  refine ⟨ρm, hρm, ?_⟩
  intro σ δv hg sR mg N₀ hσ hδv hhg hmg sp δr hsp hsp1 hδr Fg Fk w j q _ E hE y b₀ bi Rem hy hφ
    hchord hwit x hx
  have hζ1 : ζ ≤ 1 := hζ.trans (Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    nlinarith))
  -- the good centre of the cell of `x`
  obtain ⟨ω₀, hω₀, x₀, hx₀, hd₀, ⟨hb₀, P₀, hB₀, hmk₀, hP₀⟩, -⟩ := hwit x hx
  have hgood := (hmark hω₀ x₀ hx₀ E hE P₀ hB₀ hmk₀ hb₀ hP₀).1
  have hmesh' : MeshOK SI.G (l + 2) K Ψ KE ((L * u : ℕ) : ℝ) (max Cc 1) e ρm := hmesh
  clear hmesh hu hnum
  refine volTest_of_good SI.G (V := lenPar (l + 2) (Nat.succ_pos _) cθ D₁ u hcθ hθ σ δv hg sR mg N₀
      hσ hδv hhg hmg) (K := K) (Ψ := Ψ) (KE := KE) (R := ((L * u : ℕ) : ℝ))
    (β := max Cc 1) (ε := e) (ρ := ρm)
    (a := cF * Real.exp (2 * (SI.Λ (l + 1) * ((L * u : ℕ) : ℝ) - D₁ * u)))
    (b := (C₂ * Real.exp (SI.Λ (l + 1) * ((L * u : ℕ) : ℝ)) * (ζ *
      Real.exp (ε * ((L * u : ℕ) : ℝ)) +
      Real.exp (-(((SI.Λ (l + 1) - SI.Λ l) - (SI.Λ (l + 2) - SI.Λ (l + 1)) - 2 * ε) *
        ((L * u : ℕ) : ℝ))))) ^ 2)
    (c := Real.exp (-(SI.Λ (l + 1) * ((L * u : ℕ) : ℝ)))) hsp hsp1 hδr hmesh' (le_max_right _ _)
    hρm hE y b₀ bi Rem hy (fun t ht => (norm_le_eucl _).trans ((hφ t ht).trans (le_max_left _ _)))
      hx
    (fun s hs hsR => hchord x hx s hs hsR) hx₀ hd₀ hgood (fun t ht => ?_) (Real.exp_pos _) ?_ ?_
  · obtain ⟨ω, hω, x', hx', hd', ⟨hb', P', hB', hmk', hP'⟩, φ, hφc, hdφ, hres⟩ := hwit t ht
    obtain ⟨q', hq', hup⟩ := (hmark hω x' hx' E hE P' hB' hmk' hb' hP').2
    refine ⟨x', hx', hd', φ, (norm_le_eucl _).trans (hφc.trans (le_max_left _ _)), hdφ, ?_⟩
    have h1 := hup φ ζ hφc (hres q' hq') hζ1
    have h0 := hypVolSq_nonneg (fwd SI.G ((L * u : ℕ) : ℝ) (Matrix.of E) (Ψ x') 0) φ
    calc _ = Real.sqrt (hypVolSq (fwd SI.G ((L * u : ℕ) : ℝ) (Matrix.of E) (Ψ x') 0) φ) ^ 2 :=
          (Real.sq_sqrt h0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  · rw [hRc]; exact hn1
  · rw [hRc]; rw [one_mul] at hn2; exact hn2

/-- **The operators of the length test on one chord of the mixed case** (tex 4377–4404). Fixed
first: the compact chart data, the bound `C_c`, the comparison constant `c_κ` (`c_κ < c₂/C₁`); then
`u` large; then any `ζ ≤ e^{-(D₁+2)u}`. For a good row `ω₀` with a lift `Ψ x₀` in `K` and a flat
frame `E` of its plane (fixed along the chord, tex 4394), a pencil `v + σ v'` of covectors in this
frame, and a set `Pσ` of parameters of rows of the chord which are good and where the covector of
the row satisfies the residual bound with the normal `q_j` **of that row**: operators `T_σ`, tied
to `𝒯_R` at `Ψ x₀` by `‖T_σ x‖² = e^{-2Λ_{k-1}R} ‖𝒯_R(u_σ) x‖²`, with the simultaneous length test
at `θ = c_θ e^{-D₁u}` and the bound `c_κ e^{-u} θ / 2` along the chord. -/
theorem mixed_ops {𝒴 : Type*} [PseudoMetricSpace 𝒴] {l : ℕ} (hl : l + 2 ≤ SI.G.V.N - 2)
    {K : Set 𝒴} (hK : IsCompact K) {Ψ : 𝒴 → SI.G.Mt} (hΨ : ContinuousOn Ψ K)
    {KE : Set (Fin SI.G.V.N → Fin (l + 2) → ℝ)} (hKE : IsCompact KE)
    (hinj : ∀ E ∈ KE, Function.Injective (Matrix.of E).mulVec) {Cc cκ : ℝ} (hCc : 0 ≤ Cc)
    (hcκ : 0 < cκ) {D₁ ε : ℝ} {L : ℕ} (hD : 0 < D₁)
    (hLg : D₁ + 2 < L * ((SI.Λ (l + 1) - SI.Λ l) - (SI.Λ (l + 2) - SI.Λ (l + 1))))
    (hεL : 2 * ε * L < 1 / 2) :
    ∃ cθ : ℝ, 0 < cθ ∧ ∀ᶠ u : ℕ in atTop, ∀ ζ : ℝ, 0 ≤ ζ → ζ ≤ Real.exp (-((D₁ + 2) * u)) →
      ∀ {Fg : FlatBundle FI 0 → bSub FI (l + 1)} {Fk : FlatBundle FI 0 → bSub FI (l + 1 + 1)}
        {w : FlatBundle FI 0 → Fin (SI.G.V.N - 2) → ℝ} {j : ℕ} {δ : ℝ} (ω₀ : FlatBundle FI 0)
        (x₀ : 𝒴) (E : Fin SI.G.V.N → Fin (l + 2) → ℝ),
        GoodRow SI FI Fg Fk w j ((L * u : ℕ) : ℝ) (D₁ * u) ε δ ω₀ → x₀ ∈ K → E ∈ KE →
        IsRowLift SI FI Fk j ω₀ (Ψ x₀) (Matrix.of E) →
        ∀ (v v' : EuclideanSpace ℝ (Fin (l + 2))) (Pσ : ℝ → Prop),
        (∀ σ ∈ Icc (-1 : ℝ) 1, Pσ σ → eucl (v + σ • v').ofLp ≤ Cc ∧
          ∃ ω, GoodRow SI FI Fg Fk w j ((L * u : ℕ) : ℝ) (D₁ * u) ε δ ω ∧ ∃ x' ∈ K,
            Ψ x' = SL2.uSL σ • Ψ x₀ ∧ IsRowLift SI FI Fk j ω (Ψ x') (Matrix.of E) ∧
            ∀ q', IsRepCoord SI FI Fg w j ω (Ψ x') (Matrix.of E) q' →
              |(v + σ • v').ofLp ⬝ᵥ q'| ≤ ζ) →
        ∃ Tt : ℝ → EuclideanSpace ℝ (Fin (l + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (l + 2)),
          (∀ σ x, ‖Tt σ x‖ ^ 2 = Real.exp (-(SI.Λ (l + 1) * ((L * u : ℕ) : ℝ))) ^ 2 *
            hypVolSq (fwd SI.G ((L * u : ℕ) : ℝ) (Matrix.of E) (Ψ x₀) σ) x.ofLp) ∧
          (∀ a b : EuclideanSpace ℝ (Fin (l + 2)), ‖a‖ + ‖b‖ = 1 →
            volume {σ' : ℝ | σ' ∈ Icc (-1 : ℝ) 1 ∧
              ‖Tt σ' (a + σ' • b)‖ < cθ * Real.exp (-(D₁ * u))} ≤ ENNReal.ofReal δ) ∧
          ∀ σ ∈ Icc (-1 : ℝ) 1, Pσ σ → ‖Tt σ (v + σ • v')‖ ≤
            cκ * Real.exp (-(u : ℝ)) * (cθ * Real.exp (-(D₁ * u))) / 2 := by
  obtain ⟨cF, C₂, hcF, hC₂, hmark⟩ := GoodRow.mark SI FI hl hK hΨ hKE hinj hCc
  obtain ⟨cθ, hcθ, hnum⟩ := exists_numbers (D₁ := D₁) (L := (L : ℝ)) (ε := ε) (C₂ := C₂) (cF := cF)
    (cκ := cκ) hD hLg hεL hC₂ hcF hcκ (k := l + 2) (Nat.succ_pos _)
  refine ⟨cθ, hcθ, ?_⟩
  filter_upwards [hnum] with u hu ζ hζ0 hζ
  intro Fg Fk w j δ ω₀ x₀ E hω₀ hx₀ hE ⟨hb₀, P₀, hB₀, hmk₀, hP₀⟩ v v' Pσ hrow
  obtain ⟨e, he, hn1, hn2, -⟩ := hu ζ hζ0 hζ (SI.Λ (l + 1))
  have hRc : ((L * u : ℕ) : ℝ) = (L : ℝ) * u := by push_cast; ring
  have hζ1 : ζ ≤ 1 := hζ.trans (Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) ≤ u := Nat.cast_nonneg _
    nlinarith))
  have hgood := (hmark hω₀ x₀ hx₀ E hE P₀ hB₀ hmk₀ hb₀ hP₀).1
  have hc2 : 0 < Real.exp (-(SI.Λ (l + 1) * (L * (u : ℝ)))) ^ 2 := by positivity
  refine ops_of_good SI.G
    (a := cF * Real.exp (2 * (SI.Λ (l + 1) * ((L * u : ℕ) : ℝ) - D₁ * u)))
    (b := (C₂ * Real.exp (SI.Λ (l + 1) * ((L * u : ℕ) : ℝ)) * (ζ *
      Real.exp (ε * ((L * u : ℕ) : ℝ)) +
      Real.exp (-(((SI.Λ (l + 1) - SI.Λ l) - (SI.Λ (l + 2) - SI.Λ (l + 1)) - 2 * ε) *
        ((L * u : ℕ) : ℝ))))) ^ 2) hgood v v' Pσ (fun σ hσ hPσ => ?_) (Real.exp_pos _) ?_
    (by positivity) ?_
  · obtain ⟨hcb, ω, hω, x', hx', hΨx', ⟨hb', P', hB', hmk', hP'⟩, hres⟩ := hrow σ hσ hPσ
    obtain ⟨q', hq', hup⟩ := (hmark hω x' hx' E hE P' hB' hmk' hb' hP').2
    have h1 := hup _ ζ hcb (hres q' hq') hζ1
    rw [hΨx'] at h1
    have h0 := hypVolSq_nonneg (fwd SI.G ((L * u : ℕ) : ℝ) (Matrix.of E) (SL2.uSL σ • Ψ x₀) 0)
      (v + σ • v').ofLp
    calc _ = Real.sqrt (hypVolSq (fwd SI.G ((L * u : ℕ) : ℝ) (Matrix.of E)
          (SL2.uSL σ • Ψ x₀) 0) (v + σ • v').ofLp) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  · rw [hRc]
    refine le_trans ?_ (hn1.trans (mul_le_mul_of_nonneg_left (by linarith) hc2.le))
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ 2) (Nat.cast_nonneg _)
    have : 0 ≤ cθ * Real.exp (-(D₁ * u)) := by positivity
    linarith
  · rw [hRc]
    exact (mul_le_mul_of_nonneg_left (by linarith) hc2.le).trans hn2

end Thm18.Sat9Len
end RationalBilliards
