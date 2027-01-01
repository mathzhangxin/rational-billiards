/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Statements.Sec09_Lemma92
import RationalBilliards.Sec09_Counting.ReturnMatrixContinuation
import RationalBilliards.Sec11_Relative.PencilFamilies

/-!
# Lemma 9.4: packing of the second rows

* `deck_eq_of_close_chart`: Convention 7.1 for the points of one source chart and one target chart:
  two transports whose test sets have a common point are equal (tex 3761–3771);
* `Setting.retMat`: the exact flat matrix `A_i`;
* `Setting.lemma_9_4` (tex 3730–3743): the lemma for the marked cover of an orbit closure, with
  full row bins; `Setting.lemma_9_4_no_bins`: with the empty bin symbol.

No `sorry`, no axiom of its own.
-/

open MeasureTheory Filter Topology Set Matrix Metric
open scoped ENNReal NNReal MatrixGroups

namespace RationalBilliards
namespace Sat21

open Dynamics Moduli Sat19 Sec13 Thm18 Thm18.Cover Thm18.Cover.FlatBundle Top10

section Chart

open Sat11Com

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : Measure (unitAreaLocus A)}

variable (G : Cover (g := g) (κ := κ) μ)

/-- **The two transports are equal** (tex 3761–3771): `q, q'` are marked points of a compact set in
one source sheet, `γ a_{-l} q`, `γ' a_{-l} q'` are marked points of a compact subset of a target
chart `V` (an open set on which the projection to the base is injective), and one row `η` has images
within `a` of the next rows of both.  Then `γ = γ'`.  `Sat11Com.deck_eq_of_close` is the case in
which `V` is the interior of the fundamental domain of the Borel section. -/
theorem deck_eq_of_close_chart {K L V : Set G.Mt} (hK : IsCompact K) (hL : IsCompact L)
    (hV : IsOpen V) (hVi : InjOn G.pr V) (hLf : L ⊆ V) {ρ : ℝ} (hρ : 0 < ρ) {Ct : ℝ} (hCt : 1 ≤ Ct)
        :
    ∃ r > 0, ∃ a > 0, r ≤ ρ ∧ ∀ (l : ℝ) (q q' : G.Mt) (γ γ' : G.Γ), q ∈ K → q' ∈ K →
      SameSheet G ρ r q q' → γ • SL2.aSL (-l) • q ∈ L → γ' • SL2.aSL (-l) • q' ∈ L →
      (∀ v, Real.exp (-l) * ‖G.ρ γ v‖ ≤ Ct * ‖v‖) →
      (∀ v, Real.exp (-l) * ‖G.ρ γ' v‖ ≤ Ct * ‖v‖) →
      (∀ v, ‖v‖ ≤ Ct * (Real.exp l * ‖G.ρ γ v‖)) →
      (∀ v, ‖v‖ ≤ Ct * (Real.exp l * ‖G.ρ γ' v‖)) →
      ∀ η, Real.exp l * ‖G.ρ γ (η - (G.dev q).2)‖ ≤ a →
        Real.exp l * ‖G.ρ γ' (η - (G.dev q').2)‖ ≤ a → γ = γ' := by
  obtain ⟨B, hB, hΩ⟩ := exists_Ω_bound G.V
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn G.dev_cont.continuousOn
  obtain ⟨δ₀, hδ₀, hsh⟩ := exists_sheet G hL hV hLf
  set M := max 1 M₀ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hdev : ∀ q ∈ K, ‖(G.dev q).1‖ ≤ M ∧ ‖(G.dev q).2‖ ≤ M := fun q hq =>
    ⟨(norm_fst_le _).trans ((hM₀ q hq).trans (le_max_right _ _)),
      (norm_snd_le _).trans ((hM₀ q hq).trans (le_max_right _ _))⟩
  set δ := min δ₀ (ρ / 2) with hδ
  have hδ0 : 0 < δ := lt_min hδ₀ (half_pos hρ)
  set D := 2 + 2 * M * (B * (2 * M + 1)) with hD
  have hD0 : 0 < D := by positivity
  set θ := min 1 δ / (2 * (Ct * D)) with hθ
  have hCD : 0 < Ct * D := by positivity
  have hm : 0 < min 1 δ := lt_min one_pos hδ0
  have hθ0 : 0 < θ := by positivity
  have hθe : Ct * (D * θ) = min 1 δ / 2 := by rw [hθ]; field_simp
  have hθ1 : Ct * (D * θ) < 1 := by rw [hθe]; linarith [min_le_left 1 δ]
  have hθδ : Ct * (D * θ) < δ := by rw [hθe]; linarith [min_le_right 1 δ]
  have hθρ : θ ≤ ρ / 2 := by
    have h1 : θ ≤ D * θ := by
      have : 0 ≤ 2 * M * (B * (2 * M + 1)) := by positivity
      nlinarith
    have h2 : D * θ ≤ Ct * (D * θ) := le_mul_of_one_le_left (by positivity) hCt
    linarith [min_le_right δ₀ (ρ / 2)]
  refine ⟨θ, hθ0, θ / Ct, by positivity, hθρ.trans (by linarith), ?_⟩
  rintro l q q' γ γ' hq hq' ⟨hd, σ, hσ, hσd, hσq, hσq'⟩ hz hz' h1 h1' h2 h2' η hη hη'
  have ha : θ / Ct ≤ θ := div_le_self hθ0.le hCt
  have hCa : Ct * (θ / Ct) = θ := by field_simp
  have hηy : ‖η - (G.dev q).2‖ ≤ θ := (h2 _).trans (by rw [← hCa]; gcongr)
  have hηy' : ‖η - (G.dev q').2‖ ≤ θ := (h2' _).trans (by rw [← hCa]; gcongr)
  have hdx : ‖(G.dev q').1 - (G.dev q).1‖ ≤ θ := by
    rw [← dist_eq_norm, dist_comm]
    have h3 : dist (G.dev q) (G.dev q') < θ := hd
    rw [Prod.dist_eq] at h3
    exact (le_max_left _ _).trans h3.le
  have hsub : ∀ z : HH G.V, ball z δ ⊆ ball z δ₀ := fun z => ball_subset_ball (min_le_left _ _)
  obtain ⟨τ, t1, t2, t3, t4⟩ := hsh _ hz
  obtain ⟨τ', t1', t2', t3', t4'⟩ := hsh _ hz'
  obtain ⟨p, hp, hpV, hps⟩ := exists_pull hB hΩ hM1 hCt (hdev q hq).1 (hdev q hq).2 h1
    (t1.mono (hsub _)) (t2.mono_left (hsub _)) (fun u hu => t3 u (hsub _ hu)) t4 hθ0.le hθ1 hθδ
    (x₁ := (G.dev q').1) hdx hηy (hη.trans ha)
  obtain ⟨p', hp', hpV', hps'⟩ := exists_pull hB hΩ hM1 hCt (hdev q' hq').1 (hdev q' hq').2 h1'
    (t1'.mono (hsub _)) (t2'.mono_left (hsub _)) (fun u hu => t3' u (hsub _ hu)) t4' hθ0.le hθ1 hθδ
    (x₁ := (G.dev q').1) (by simpa using hθ0.le) hηy' (hη'.trans ha)
  have hb : ball (dH G q') (ρ / 2) ⊆ ball (dH G q) ρ := fun u hu => by
    have h3 : dist u (dH G q') < ρ / 2 := hu
    refine mem_ball.2 ?_
    linarith [dist_triangle_right u (dH G q) (dH G q'), dist_triangle u (dH G q') (dH G q),
      dist_comm (dH G q) (dH G q')]
  have e1 : σ (dH G p) = p := hps ρ σ ((min_le_right _ _).trans (by linarith)) hσ hσd hσq
  have e2 : σ (dH G p') = p' := hps' (ρ / 2) σ (min_le_right _ _) (hσ.mono hb)
    (fun u hu => hσd u (hb hu)) hσq'
  have e3 : dH G p = dH G p' := Subtype.ext (hp.trans hp'.symm)
  have e4 : p = p' := by rw [← e1, ← e2, e3]
  subst e4
  have f0 := hVi hpV hpV' (by rw [G.pr_deck, G.pr_deck])
  have f3 : (γ'⁻¹ * γ) • SL2.aSL (-l) • p = SL2.aSL (-l) • p := by
    rw [mul_smul, f0, inv_smul_smul]
  have := G.deck_free _ _ f3
  rw [inv_mul_eq_one] at this
  exact this.symm


end Chart

namespace Setting

variable {g m : ℕ} {κ : Fin m → ℕ}

/-- (D) **the exact flat matrix `A_i`** of the transport with deck element `γ`, in the marked
coordinates: the next rows are `(e^{-h} A_i x_i, e^h A_i y_i)` (`retMat_dev`) -/
noncomputable def retMat (S : Setting g κ) (γ : S.I.G.Γ) :
    Matrix (Fin S.I.G.V.dV) (Fin S.I.G.V.dV) ℝ :=
  LinearMap.toMatrix' (S.I.G.ρ γ : (Fin S.I.G.V.dV → ℝ) →ₗ[ℝ] (Fin S.I.G.V.dV → ℝ))

lemma retMat_mulVec (S : Setting g κ) (γ : S.I.G.Γ) (v : Fin S.I.G.V.dV → ℝ) :
    S.retMat γ *ᵥ v = S.I.G.ρ γ v := by
  rw [retMat, ← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']; rfl

/-- "their next rows are `(e^{-h} A_i x_i, e^h A_i y_i)`" (tex 3719–3720) -/
theorem retMat_dev (S : Setting g κ) (γ : S.I.G.Γ) (h : ℝ) (q : S.I.G.Mt) :
    S.I.G.dev (γ • SL2.aSL (-h) • q) = (Real.exp (-h) • S.retMat γ *ᵥ (S.I.G.dev q).1,
      Real.exp h • S.retMat γ *ᵥ (S.I.G.dev q).2) := by
  rw [S.I.G.dev_deck, S.I.G.dev_aSL, neg_neg, retMat_mulVec, retMat_mulVec, ← map_smul, ← map_smul]

/-- (D) **a candidate of a backward block of length `h`** (tex 3716–3722): the marked point `q` in
the current patch `Ks`, with rows `(x, y) = dev q`, whose point at the time `-h`, moved by the deck
element `γ`, is in the next patch `Kt` -/
structure Cand (S : Setting g κ) (Ks Kt : Set S.I.G.Mt) (h : ℝ) (q : S.I.G.Mt) (γ : S.I.G.Γ) :
    Prop where
  mem : q ∈ Ks
  mem_next : γ • SL2.aSL (-h) • q ∈ Kt

/-- the two norm bounds of a block between compact patches: "`‖e^{-h} A_i‖ + ‖L_i⁻¹‖ ≤ C`,
`‖L_i‖ ≤ C e^{2h}`" (tex 3722–3725) -/
theorem exists_retMat_bound (S : Setting g κ) {Ks Kt : Set S.I.G.Mt} (hKs : IsCompact Ks)
    (hKt : IsCompact Kt) : ∃ C : ℝ, 1 ≤ C ∧ ∀ h : ℝ, 0 ≤ h → ∀ q γ, S.Cand Ks Kt h q γ →
      ∀ v : Fin S.I.G.V.dV → ℝ, Real.exp (-h) * ‖S.I.G.ρ γ v‖ ≤ C * ‖v‖ ∧
        ‖v‖ ≤ C * (Real.exp h * ‖S.I.G.ρ γ v‖) := by
  have := S.isProb
  obtain ⟨C, hC, hT⟩ := Sat11Com.exists_transport
    (Sat11Com.sysLB S.hg S.hκ S.P.𝔐 S.hμ.affine S.hμ.ergodic) S.I.G S.I.shear (hKs.union hKt)
  refine ⟨C + 1, by linarith, fun h h0 q γ hc v => ?_⟩
  obtain ⟨h1, h2⟩ := hT h h0 q (Or.inl hc.mem) γ (Or.inr (Or.inr hc.mem_next)) v
  have hE : Real.exp (2 * h) = Real.exp h ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
  have key : ∀ {a b : ℝ}, 0 ≤ b → a ^ 2 ≤ C * Real.exp (2 * h) * b ^ 2 →
      a ≤ (C + 1) * (Real.exp h * b) := fun {a b} hb h => by
    refine le_of_sq_le_sq (h.trans ?_) (by positivity)
    rw [hE]
    have : C ≤ (C + 1) ^ 2 := by nlinarith
    calc C * Real.exp _ ^ 2 * b ^ 2 ≤ (C + 1) ^ 2 * Real.exp _ ^ 2 * b ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨?_, key (norm_nonneg _) h2⟩
  calc _ ≤ Real.exp (-h) * ((C + 1) * (Real.exp h * ‖v‖)) := by
        gcongr; exact key (norm_nonneg _) h1
    _ = (Real.exp (-h) * Real.exp h) * ((C + 1) * ‖v‖) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **Lemma 9.4 (Row packing)** (tex 3730–3743): "Fix the current message and, where needed, a
single partner label. Consider a finite list of candidates successful with this partner. Suppose
that an affine `m`-plane `b + R` in the second-row space, common to this list, satisfies
`‖y_i - b‖ ≤ C₀ ρ`, `dist(y_i, b + R) ≤ C₀ ρ e^{-4h}`, `Jac_m(A_i|_R) ≤ J`. Here `C₀` is fixed
before `h`. Then for all sufficiently large `h` the number of distinct pairs consisting of `A_i` and
the next row bin is at most `C₁ e^{mh} J`. The constant is uniform in `ρ`, the affine plane and the
orientations of its images."

The patches (tex 3716–3728): `Ks` is a compact subset of the source chart `Us` (open, the rows are
injective on it), `Kt` a compact subset of the target chart `Vt` (open, the projection to the base
is injective on it).  `r` is the size of "a fixed coarse first-row cell": the first rows of the list
are within `r` of each other.  The continuation of the matrices, the point of `b + R` near `y_i` and
the norm bounds of the matrices are conclusions of the proof, not hypotheses.

Differences.  `R` is the range of a matrix `P` with orthonormal columns, and `Jac_m(A|_R)` is
`√det((AP)ᵀ(AP))`.  `C₁` and `h₀` depend on the patches and on `C₀` only: one choice serves every
rank `m`, every `ρ`, every plane and every list.  The bins are those of the
standard coordinates of the second-row space.  That the list is "successful with this partner" is
not used, so it is not asked: the lemma is for every list with these bounds. -/
theorem lemma_9_4 (S : Setting g κ) {Ks Kt Us Vt : Set S.I.G.Mt} (hKs : IsCompact Ks)
    (hKt : IsCompact Kt) (hUs : IsOpen Us) (hUi : InjOn S.I.G.dev Us) (hKU : Ks ⊆ Us)
    (hVt : IsOpen Vt) (hVi : InjOn S.I.G.pr Vt) (hKV : Kt ⊆ Vt) :
    ∃ r > 0, ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C₁ h₀ : ℝ, 0 < C₁ ∧ 0 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
      ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ρ ≤ 1 → ∀ J : ℝ, 0 ≤ J →
      ∀ (b : Fin S.I.G.V.dV → ℝ) (P : Matrix (Fin S.I.G.V.dV) (Fin m) ℝ),
        P.transpose * P = 1 →
      ∀ {ι : Type*} (I : Finset ι) (q : ι → S.I.G.Mt) (γ : ι → S.I.G.Γ),
        (∀ i ∈ I, S.Cand Ks Kt h (q i) (γ i)) →
        (∀ i ∈ I, ∀ j ∈ I, ‖(S.I.G.dev (q i)).1 - (S.I.G.dev (q j)).1‖ < r) →
        (∀ i ∈ I, eucl ((S.I.G.dev (q i)).2 - b) ≤ C₀ * ρ) →
        (∀ i ∈ I, ∃ w, eucl (b + P *ᵥ w - (S.I.G.dev (q i)).2) ≤
          C₀ * ρ * Real.exp (-(4 * h))) →
        (∀ i ∈ I, Real.sqrt (gramDet (S.retMat (γ i) * P)) ≤ J) →
        ((I.image fun i => (S.retMat (γ i),
          bin ρ (Real.exp h • S.retMat (γ i) *ᵥ (S.I.G.dev (q i)).2))).card : ℝ) ≤
          C₁ * Real.exp (m * h) * J := by
  classical
  obtain ⟨Ct, hCt, hT⟩ := S.exists_retMat_bound hKs hKt
  obtain ⟨ρ₀, hρ₀, hsh⟩ := Sat11Com.exists_sheet S.I.G hKs hUs hKU
  obtain ⟨r, hr, a, ha, hrρ, hdk⟩ := deck_eq_of_close_chart S.I.G hKs hKt hVt hVi hKV hρ₀ hCt
  refine ⟨r, hr, fun C₀ hC₀ => ?_⟩
  set d := S.I.G.V.dV with hd
  have hCt0 : 0 < Ct := by linarith
  set a₀ : ℝ := min (min a (r / (4 * Ct))) (1 / 4) with ha₀
  have ha₀0 : 0 < a₀ := lt_min (lt_min ha (by positivity)) (by norm_num)
  have ha₀a : a₀ ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have ha₀r : Ct * a₀ ≤ r / 4 := by
    have : a₀ ≤ r / (4 * Ct) := (min_le_left _ _).trans (min_le_right _ _)
    calc Ct * a₀ ≤ Ct * (r / (4 * Ct)) := by gcongr
      _ = r / 4 := by field_simp
  have ha₀2 : 2 * a₀ < 1 := by linarith [min_le_right (min a (r / (4 * Ct))) (1 / 4)]
  set C : ℝ := Real.sqrt d * Ct with hC
  have hC0 : 0 ≤ C := by positivity
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg _)
  -- `e^{-2h}` is small
  obtain ⟨h₀, hh₀, hsm⟩ : ∃ h₀ : ℝ, 0 ≤ h₀ ∧ ∀ h, h₀ ≤ h →
      C * C₀ * Real.exp (-(2 * h)) ≤ a₀ / 2 := by
    have h1 : Tendsto (fun h : ℝ => C * C₀ * Real.exp (-(2 * h))) atTop (𝓝 (C * C₀ * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).const_mul _
    rw [mul_zero] at h1
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h1.eventually (Iic_mem_nhds (half_pos ha₀0)))
    exact ⟨max T 0, le_max_right _ _, fun h hh => hT h ((le_max_left _ _).trans hh)⟩
  set β : ℝ := 2 * (C₀ + C * a₀) / a₀ with hβ
  have hβ0 : 0 ≤ β := by positivity
  refine ⟨2 ^ d * (max 1 β) ^ d + 1, h₀, by positivity, hh₀, ?_⟩
  intro h hh m ρ hρ hρ1 J hJ b P hP ι I q γ hc hx hb hdist hJac
  -- the rank is at most `dim V`, so one constant serves every rank
  have hmd : m ≤ d := by
    have h1 : LinearIndependent ℝ P.col := Matrix.mulVec_injective_iff.1 fun w w' hw => by
      have h2 := congrArg (fun v => P.transpose *ᵥ v) hw
      simpa only [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec] using h2
    simpa using h1.fintype_card_le_finrank
  have hβm : β ^ m ≤ (max 1 β) ^ d :=
    (pow_le_pow_left₀ hβ0 (le_max_right _ _) m).trans
      (pow_le_pow_right₀ (le_max_left _ _) hmd)
  have h0 : 0 ≤ h := hh₀.trans hh
  set y : ι → Fin d → ℝ := fun i => (S.I.G.dev (q i)).2 with hy
  set L : ι → Matrix (Fin d) (Fin d) ℝ := fun i => Real.exp h • S.retMat (γ i) with hL
  have hLv : ∀ i v, L i *ᵥ v = Real.exp h • S.I.G.ρ (γ i) v := fun i v => by
    rw [hL]
    exact (Matrix.smul_mulVec _ _ _).trans (congrArg _ (S.retMat_mulVec _ _))
  have hLn : ∀ i v, ‖L i *ᵥ v‖ = Real.exp h * ‖S.I.G.ρ (γ i) v‖ := fun i v => by
    rw [hLv, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hns : ∀ {a : ℝ}, 0 ≤ a → ∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ a ^ 2 → ‖v‖ ≤ a := fun ha v h =>
    le_of_sq_le_sq ((Sat11Com.norm_sq_le_nsq v).trans h) ha
  rcases I.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.image_empty, Finset.card_empty, Nat.cast_zero]; positivity
  -- one candidate for each pair
  set f : ι → Matrix (Fin d) (Fin d) ℝ × (Fin d → ℤ) := fun i => (S.retMat (γ i),
    bin ρ (Real.exp h • S.retMat (γ i) *ᵥ (S.I.G.dev (q i)).2)) with hf
  obtain ⟨I', hI', hinj, himg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn (f := f)
    (s := (I : Set ι)) (I.image f) (by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
      exact ⟨i, hi, rfl⟩)
  have hI : ∀ i ∈ I', i ∈ I := fun i hi => hI' hi
  rw [← himg, Finset.card_image_of_injOn hinj]
  have hinv : ∀ i ∈ I', ∀ v : Fin d → ℝ, v ⬝ᵥ v ≤ C ^ 2 * ((L i *ᵥ v) ⬝ᵥ (L i *ᵥ v)) := by
    intro i hi v
    have h1 := (hT h h0 _ _ (hc i (hI i hi)) v).2
    rw [← hLn] at h1
    calc v ⬝ᵥ v ≤ d * ‖v‖ ^ 2 := Sat11Com.nsq_le_norm_sq v
      _ ≤ d * (Ct * ‖L i *ᵥ v‖) ^ 2 := by gcongr
      _ = C ^ 2 * ‖L i *ᵥ v‖ ^ 2 := by rw [hC, mul_pow, mul_pow, hsq]; ring
      _ ≤ _ := by gcongr; exact Sat11Com.norm_sq_le_nsq _
  -- the point of the plane near `y_i`
  have hp : ∀ i ∈ I', ∃ w : Fin m → ℝ, (L i *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ
      (L i *ᵥ (b + P *ᵥ w - y i)) ≤ (a₀ * ρ / 2) ^ 2 := by
    intro i hi
    obtain ⟨w, hw⟩ := hdist i (hI i hi)
    refine ⟨w, ?_⟩
    set u := b + P *ᵥ w - y i with hu
    have hw' : u ⬝ᵥ u ≤ (C₀ * ρ * Real.exp (-(4 * h))) ^ 2 :=
      (eucl_le_iff _ (by positivity)).1 hw
    have h2 := (hT h h0 _ _ (hc i (hI i hi)) u).1
    have h3 : ‖L i *ᵥ u‖ ≤ Ct * Real.exp (2 * h) * (C₀ * ρ * Real.exp (-(4 * h))) := by
      rw [hLn]
      calc Real.exp h * ‖S.I.G.ρ (γ i) u‖
          = Real.exp (2 * h) * (Real.exp (-h) * ‖S.I.G.ρ (γ i) u‖) := by
            rw [← mul_assoc, ← Real.exp_add]; ring_nf
        _ ≤ Real.exp (2 * h) * (Ct * (C₀ * ρ * Real.exp (-(4 * h)))) := by
            refine mul_le_mul_of_nonneg_left (h2.trans ?_) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (hns (by positivity) _ hw') hCt0.le
        _ = _ := by ring
    calc _ ≤ d * ‖L i *ᵥ u‖ ^ 2 := Sat11Com.nsq_le_norm_sq _
      _ ≤ d * (Ct * Real.exp (2 * h) * (C₀ * ρ * Real.exp (-(4 * h)))) ^ 2 := by gcongr
      _ = (C * C₀ * (Real.exp (2 * h) * Real.exp (-(4 * h))) * ρ) ^ 2 := by
          rw [← hsq, hC]; ring
      _ = (C * C₀ * Real.exp (-(2 * h)) * ρ) ^ 2 := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ (a₀ / 2 * ρ) ^ 2 := by gcongr; exact hsm h hh
      _ = _ := by ring
  -- the continuation
  have hcont : ∀ i ∈ I', ∀ j ∈ I', ∀ w : Fin m → ℝ,
      (L i *ᵥ (b + P *ᵥ w - y i)) ⬝ᵥ (L i *ᵥ (b + P *ᵥ w - y i)) ≤ (a₀ * ρ) ^ 2 →
      (L j *ᵥ (b + P *ᵥ w - y j)) ⬝ᵥ (L j *ᵥ (b + P *ᵥ w - y j)) ≤ (a₀ * ρ) ^ 2 →
        L i = L j := by
    intro i hi j hj w hwi hwj
    have ci := hc i (hI i hi)
    have cj := hc j (hI j hj)
    set η := b + P *ᵥ w with hη
    have hle : a₀ * ρ ≤ a₀ := mul_le_of_le_one_right ha₀0.le hρ1
    have e1 : Real.exp h * ‖S.I.G.ρ (γ i) (η - y i)‖ ≤ a₀ := by
      rw [← hLn]; exact (hns (by positivity) _ hwi).trans hle
    have e2 : Real.exp h * ‖S.I.G.ρ (γ j) (η - y j)‖ ≤ a₀ := by
      rw [← hLn]; exact (hns (by positivity) _ hwj).trans hle
    have hyy : ‖y i - y j‖ < r := by
      have k1 : ‖η - y i‖ ≤ r / 4 := ((hT h h0 _ _ ci _).2.trans (by gcongr)).trans ha₀r
      have k2 : ‖η - y j‖ ≤ r / 4 := ((hT h h0 _ _ cj _).2.trans (by gcongr)).trans ha₀r
      have k3 : y i - y j = (η - y j) - (η - y i) := by abel
      rw [k3]
      linarith [norm_sub_le (η - y j) (η - y i)]
    obtain ⟨σ, s1, s2, s3, s4⟩ := hsh _ ci.mem
    have hdd : dist (Sat11Com.dH S.I.G (q i)) (Sat11Com.dH S.I.G (q j)) < r := by
      show dist (S.I.G.dev (q i)) (S.I.G.dev (q j)) < r
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt (hx i (hI i hi) j (hI j hj)) hyy
    have hmem : Sat11Com.dH S.I.G (q j) ∈ ball (Sat11Com.dH S.I.G (q i)) ρ₀ :=
      mem_ball.2 (by rw [dist_comm]; exact hdd.trans_le hrρ)
    have s5 : σ (Sat11Com.dH S.I.G (q j)) = q j :=
      hUi (s2 hmem) (hKU cj.mem) (congrArg Subtype.val (s3 _ hmem))
    have e3 : γ i = γ j := hdk h (q i) (q j) (γ i) (γ j) ci.mem cj.mem
      ⟨hdd, σ, s1, s3, s4, s5⟩ ci.mem_next cj.mem_next
      (fun v => (hT h h0 _ _ ci v).1) (fun v => (hT h h0 _ _ cj v).1)
      (fun v => (hT h h0 _ _ ci v).2) (fun v => (hT h h0 _ _ cj v).2) η
      (e1.trans ha₀a) (e2.trans ha₀a)
    simp only [hL, e3]
  -- the Jacobian bound of the second-row maps
  have hgr : ∀ i, Real.sqrt (gramDet (L i * P)) =
      Real.exp (m * h) * Real.sqrt (gramDet (S.retMat (γ i) * P)) := by
    intro i
    have e : L i * P = Real.exp h • (S.retMat (γ i) * P) := by rw [hL, Matrix.smul_mul]
    rw [e, Pencils115.gramDet_smul, Real.sqrt_mul (by positivity), ← pow_mul, mul_comm 2 m,
      pow_mul, Real.sqrt_sq (by positivity), Real.exp_natCast_mul]
  have hpos : ∀ i ∈ I', 0 < Real.sqrt (gramDet (L i * P)) := by
    intro i hi
    refine Real.sqrt_pos.2 ((gramDet_pos_iff _).2 fun w w' hww' => ?_)
    have k0 : L i *ᵥ (P *ᵥ (w - w')) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_sub]
      exact sub_eq_zero.2 hww'
    have k1 := hinv i hi (P *ᵥ (w - w'))
    rw [k0, mulVec_dotProduct_mulVec_of_orthonormal hP] at k1
    simp only [dotProduct_zero, mul_zero] at k1
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 (le_antisymm k1 (dotProduct_self_nonneg' _)))
  have hJ' : ∀ i ∈ I', Real.sqrt (gramDet (L i * P)) ≤ Real.exp (m * h) * J := fun i hi => by
    rw [hgr]; gcongr; exact hJac i (hI i hi)
  rcases I'.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
  · rw [Finset.card_empty, Nat.cast_zero]; positivity
  have key := row_packing I' L y P hP b hρ ha₀0 ha₀2 hC0 hC₀
    ((hpos i₀ hi₀).trans_le (hJ' i₀ hi₀)) (fun i hi j hj hij e => hij (hinj hi hj (by
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      refine Prod.ext ?_ (by simpa only [hL, hy, Matrix.smul_mulVec] using e2)
      have := congrArg (fun M => (Real.exp h)⁻¹ • M) e1
      simpa only [hL, smul_smul, inv_mul_cancel₀ (Real.exp_pos h).ne', one_smul] using this)))
    hinv (fun i hi => (eucl_le_iff _ (by positivity)).1 (hb i (hI i hi))) hp hJ' hcont
  calc _ ≤ _ := key
    _ ≤ (2 ^ d * (max 1 β) ^ d + 1) * (Real.exp (m * h) * J) := by
        have h3 : (2 : ℝ) ^ d * β ^ m ≤ 2 ^ d * (max 1 β) ^ d := by gcongr
        gcongr; linarith
    _ = _ := by ring

/-- **Lemma 9.4 without row bins**: "When neither is used, set `ρ = 1` and regard the next bin as
the empty symbol" (tex 3727–3728): the number of distinct matrices `A_i` of the list is at most
`C₁ e^{mh} J`. -/
theorem lemma_9_4_no_bins (S : Setting g κ) {Ks Kt Us Vt : Set S.I.G.Mt} (hKs : IsCompact Ks)
    (hKt : IsCompact Kt) (hUs : IsOpen Us) (hUi : InjOn S.I.G.dev Us) (hKU : Ks ⊆ Us)
    (hVt : IsOpen Vt) (hVi : InjOn S.I.G.pr Vt) (hKV : Kt ⊆ Vt) :
    ∃ r > 0, ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C₁ h₀ : ℝ, 0 < C₁ ∧ 0 ≤ h₀ ∧ ∀ h : ℝ, h₀ ≤ h →
      ∀ (m : ℕ) (J : ℝ), 0 ≤ J →
      ∀ (b : Fin S.I.G.V.dV → ℝ) (P : Matrix (Fin S.I.G.V.dV) (Fin m) ℝ),
        P.transpose * P = 1 →
      ∀ {ι : Type*} (I : Finset ι) (q : ι → S.I.G.Mt) (γ : ι → S.I.G.Γ),
        (∀ i ∈ I, S.Cand Ks Kt h (q i) (γ i)) →
        (∀ i ∈ I, ∀ j ∈ I, ‖(S.I.G.dev (q i)).1 - (S.I.G.dev (q j)).1‖ < r) →
        (∀ i ∈ I, eucl ((S.I.G.dev (q i)).2 - b) ≤ C₀) →
        (∀ i ∈ I, ∃ w, eucl (b + P *ᵥ w - (S.I.G.dev (q i)).2) ≤ C₀ * Real.exp (-(4 * h))) →
        (∀ i ∈ I, Real.sqrt (gramDet (S.retMat (γ i) * P)) ≤ J) →
        ((I.image fun i => S.retMat (γ i)).card : ℝ) ≤ C₁ * Real.exp (m * h) * J := by
  classical
  obtain ⟨r, hr, H⟩ := S.lemma_9_4 hKs hKt hUs hUi hKU hVt hVi hKV
  refine ⟨r, hr, fun C₀ hC₀ => ?_⟩
  obtain ⟨C₁, h₀, hC₁, hh₀, H⟩ := H C₀ hC₀
  refine ⟨C₁, h₀, hC₁, hh₀, fun h hh m J hJ b P hP ι I q γ hc hx hb hd hJac => ?_⟩
  refine le_trans ?_ (H h hh m 1 one_pos le_rfl J hJ b P hP I q γ hc hx (by simpa using hb)
    (by simpa using hd) hJac)
  have e : (I.image fun i => S.retMat (γ i)) = (I.image fun i => (S.retMat (γ i),
      bin 1 (Real.exp h • S.retMat (γ i) *ᵥ (S.I.G.dev (q i)).2))).image Prod.fst := by
    rw [Finset.image_image]; rfl
  rw [e]
  exact_mod_cast Finset.card_image_le

end Setting

end Sat21
end RationalBilliards

