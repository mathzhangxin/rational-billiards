/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Lyapunov.ErgodicTheoremStatement
import RationalBilliards.Axioms.ExternalCited
import RationalBilliards.Sec11_Relative.Forecast

/-!
# The Kontsevich–Zorich spectrum from the multiplicative ergodic theorem

`Ruelle79.METStatement` is the statement of [Ru79, Theorems 1.6 and 3.1] for invertible cocycles,
proved in `Lyapunov/MultiplicativeErgodic.lean`. From it: the exponents read in period charts along
returns are those
of the cocycle (Poincaré recurrence, `ae_frequently_mem_nhds`); the spectrum on `𝒱_a` is symmetric
since the symplectic form is preserved (`KZ.symm_of_met`); Theorem 1.11 from the remaining data
(`KZ.kz_simple_of_met`). Paper: tex 813.
-/

open MeasureTheory Filter Topology Matrix

noncomputable section

namespace Ruelle79

variable {Ω : Type*} {m : ℕ}

/-- `c` has forward exponential rate `ρ` at `x`: `(1/n) log ‖T_x^n c‖ → ρ`. -/
def HasRate (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ) (x : Ω) (c : Fin m → ℝ) (ρ : ℝ) :
    Prop :=
  Tendsto (fun n : ℕ => Real.log (eucl (iter τ T n x *ᵥ c)) / n) atTop (𝓝 ρ)

lemma HasRate.unique {τ : Ω → Ω} {T : Ω → Matrix (Fin m) (Fin m) ℝ} {x : Ω} {c : Fin m → ℝ}
    {a b : ℝ} (ha : HasRate τ T x c a) (hb : HasRate τ T x c b) : a = b :=
  tendsto_nhds_unique ha hb

section LinAlg

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

lemma iSup_lt_succ (p : ℕ → Submodule ℝ E) (r : ℕ) :
    (⨆ (r' : ℕ) (_ : r' < r + 1), p r') = (⨆ (r' : ℕ) (_ : r' < r), p r') ⊔ p r := by
  apply le_antisymm
  · refine iSup₂_le fun r' hr' => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h | h
    · exact le_sup_of_le_left (le_iSup₂_of_le r' h le_rfl)
    · exact h ▸ le_sup_right
  · exact sup_le (iSup₂_mono' fun r' hr' => ⟨r', Nat.lt_succ_of_lt hr', le_rfl⟩)
      (le_iSup₂_of_le r (Nat.lt_succ_self r) le_rfl)

lemma iSup_le_eq_lt_succ (p : ℕ → Submodule ℝ E) (r : ℕ) :
    (⨆ (r' : ℕ) (_ : r' ≤ r), p r') = ⨆ (r' : ℕ) (_ : r' < r + 1), p r' := by
  simp_rw [Nat.lt_succ_iff]

lemma iSup_lt_mono (p : ℕ → Submodule ℝ E) {a b : ℕ} (h : a ≤ b) :
    (⨆ (r' : ℕ) (_ : r' < a), p r') ≤ ⨆ (r' : ℕ) (_ : r' < b), p r' :=
  iSup₂_mono' fun r' hr' => ⟨r', lt_of_lt_of_le hr' h, le_rfl⟩

lemma iSup_lt_zero (p : ℕ → Submodule ℝ E) : (⨆ (r' : ℕ) (_ : r' < 0), p r') = ⊥ := by
  simp

lemma finrank_iSup_lt [FiniteDimensional ℝ E] (p : ℕ → Submodule ℝ E) (N : ℕ)
    (hd : ∀ r < N, Disjoint (⨆ (r' : ℕ) (_ : r' < r), p r') (p r)) :
    Module.finrank ℝ ((⨆ (r' : ℕ) (_ : r' < N), p r' : Submodule ℝ E)) =
      ∑ r ∈ Finset.range N, Module.finrank ℝ (p r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [iSup_lt_succ, Finset.sum_range_succ, ← ih (fun r hr => hd r (Nat.lt_succ_of_lt hr)),
      ← Submodule.finrank_sup_add_finrank_inf_eq, (hd N (Nat.lt_succ_self N)).eq_bot,
      finrank_bot, add_zero]

/-- Rank count for `V ∩ π⁻¹ F` when `π` maps `V` onto the target with kernel `K` on `V`. -/
lemma finrank_inf_comap {d : ℕ} (V K : Submodule ℝ (Fin d → ℝ))
    (π : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ)) (hπV : V.map π = ⊤) (hπK : ∀ v ∈ V, π v = 0 ↔ v ∈ K)
    (hKV : K ≤ V) (F : Submodule ℝ (Fin m → ℝ)) :
    Module.finrank ℝ (V ⊓ F.comap π : Submodule ℝ (Fin d → ℝ)) =
      Module.finrank ℝ K + Module.finrank ℝ F := by
  set S : Submodule ℝ (Fin d → ℝ) := V ⊓ F.comap π with hS
  have hKS : K ≤ S := fun v hv => ⟨hKV hv, by
    show π v ∈ F
    rw [(hπK v (hKV hv)).2 hv]; exact F.zero_mem⟩
  have hrange : LinearMap.range (π.domRestrict S) = F := by
    rw [LinearMap.range_domRestrict]
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩; exact hv.2
    · intro c hc
      have hc' : c ∈ V.map π := by rw [hπV]; trivial
      obtain ⟨v, hv, rfl⟩ := hc'
      exact ⟨v, ⟨hv, hc⟩, rfl⟩
  have hker : LinearMap.ker (π.domRestrict S) = K.comap S.subtype := by
    rw [LinearMap.ker_domRestrict]
    ext ⟨v, hv⟩
    simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_ker]
    exact hπK v hv.1
  have h := LinearMap.finrank_range_add_finrank_ker (π.domRestrict S)
  rw [hrange, hker, (Submodule.comapSubtypeEquivOfLe hKS).finrank_eq] at h
  omega

end LinAlg

/-! ### Integrability from a uniform bound -/

lemma abs_entry_le {A : Matrix (Fin m) (Fin m) ℝ} {C : ℝ}
    (hC : ∀ c, eucl (A *ᵥ c) ≤ C * eucl c) (i j : Fin m) : |A i j| ≤ C := by
  classical
  have h1 := abs_le_eucl (A *ᵥ Pi.single j 1) i
  have h2 := hC (Pi.single j 1)
  have h3 : eucl (Pi.single j (1 : ℝ)) = 1 := by
    simp [eucl, dotProduct_single]
  rw [h3, mul_one] at h2
  rw [mulVec_single_one] at h1 h2
  calc |A i j| = |A.col j i| := rfl
    _ ≤ eucl (A.col j) := h1
    _ ≤ C := h2

lemma logPlusNorm_abs_le {A : Matrix (Fin m) (Fin m) ℝ} {C : ℝ}
    (hC : ∀ c, eucl (A *ᵥ c) ≤ C * eucl c) :
    |logPlusNorm A| ≤ Real.log (max 1 (m * m * C)) := by
  have hS : ∑ i, ∑ j, |A i j| ≤ m * m * C := by
    calc ∑ i, ∑ j, |A i j| ≤ ∑ _i : Fin m, ∑ _j : Fin m, C :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => abs_entry_le hC i j
      _ = m * m * C := by simp [Finset.sum_const, Finset.card_univ]; ring
  have h0 : 0 ≤ logPlusNorm A := Real.log_nonneg (le_max_left _ _)
  rw [abs_of_nonneg h0]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl hS)

lemma measurable_logPlusNorm_comp {β : Type*} [MeasurableSpace β]
    {M : β → Matrix (Fin m) (Fin m) ℝ} (hM : Measurable M) :
    Measurable fun x => logPlusNorm (M x) := by
  unfold logPlusNorm
  refine Real.measurable_log.comp (measurable_const.max ?_)
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact continuous_abs.measurable.comp hM.eval_matrix

lemma measurable_inv_comp {β : Type*} [MeasurableSpace β]
    {M : β → Matrix (Fin m) (Fin m) ℝ} (hM : Measurable M) : Measurable fun x => (M x)⁻¹ := by
  have : BorelSpace (Matrix (Fin m) (Fin m) ℝ) := inferInstanceAs (BorelSpace (Fin m → Fin m → ℝ))
  have hdet : Measurable fun x => (M x).det := (continuous_id.matrix_det).measurable.comp hM
  have hadj : Measurable fun x => (M x).adjugate :=
    (continuous_id.matrix_adjugate).measurable.comp hM
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact (measurable_inv.comp hdet).mul hadj.eval_matrix

lemma integrable_logPlusNorm {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]
    {M : β → Matrix (Fin m) (Fin m) ℝ} (hM : Measurable M) {C : ℝ}
    (hC : ∀ x c, eucl (M x *ᵥ c) ≤ C * eucl c) : Integrable (fun x => logPlusNorm (M x)) ν :=
  Integrable.of_bound (measurable_logPlusNorm_comp hM).aestronglyMeasurable _
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact logPlusNorm_abs_le (hC x))

lemma isUnit_det_iter (τ : Ω → Ω) {T : Ω → Matrix (Fin m) (Fin m) ℝ}
    (hdet : ∀ x, IsUnit (T x).det) : ∀ n x, IsUnit (iter τ T n x).det
  | 0, x => by simp [iter]
  | n + 1, x => by
    simp only [iter, det_mul]
    exact (hdet _).mul (isUnit_det_iter τ hdet n x)

/-- **Poincaré recurrence near a point**: for a measure-preserving map of a finite measure space
with a second countable topology, almost every point returns to each of its neighbourhoods at
arbitrarily large times.  (Proved here from `MeasurePreserving.exists_mem_iterate_mem`, since
`Mathlib.Dynamics.Ergodic.Conservative` is not built in this project.) -/
lemma ae_frequently_mem_nhds {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [SecondCountableTopology α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → α} (hf : MeasurePreserving f μ μ) :
    ∀ᵐ x ∂μ, ∀ s ∈ 𝓝 x, ∃ᶠ n in atTop, f^[n] x ∈ s := by
  have one : ∀ s, MeasurableSet s → ∀ N : ℕ, ∀ᵐ x ∂μ, x ∈ s → ∃ n, N ≤ n ∧ f^[n] x ∈ s := by
    intro s hs N
    set B := {x | x ∈ s ∧ ∀ n, N + 1 ≤ n → f^[n] x ∉ s} with hBdef
    have hBm : MeasurableSet B := by
      have : B = s ∩ ⋂ n, ⋂ (_ : N + 1 ≤ n), f^[n] ⁻¹' sᶜ := by
        ext y; simp [hBdef]
      rw [this]
      exact hs.inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun _ =>
        (hf.iterate n).measurable hs.compl)
    have hB0 : μ B = 0 := by
      by_contra h
      obtain ⟨y, hy, k, hk, hky⟩ :=
        (hf.iterate (N + 1)).exists_mem_iterate_mem hBm.nullMeasurableSet h
      rw [← Function.iterate_mul] at hky
      exact hy.2 ((N + 1) * k) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hk)) hky.1
    rw [ae_iff]
    refine measure_mono_null (fun y hy => ?_) hB0
    have hy' : ¬(y ∈ s → ∃ n, N ≤ n ∧ f^[n] y ∈ s) := hy
    have h1 := not_imp.1 hy'
    exact ⟨h1.1, fun n hn hn' => h1.2 ⟨n, by omega, hn'⟩⟩
  have hall : ∀ᵐ x ∂μ, ∀ b ∈ TopologicalSpace.countableBasis α, ∀ N : ℕ,
      x ∈ b → ∃ n, N ≤ n ∧ f^[n] x ∈ b := by
    rw [ae_ball_iff (TopologicalSpace.countable_countableBasis α)]
    intro b hb
    rw [ae_all_iff]
    intro N
    exact one b (TopologicalSpace.isOpen_of_mem_countableBasis hb).measurableSet N
  filter_upwards [hall] with x hx s hs
  obtain ⟨b, hb, hxb, hbs⟩ := (TopologicalSpace.isBasis_countableBasis α).mem_nhds_iff.1 hs
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hfn⟩ := hx b hb N hxb
  exact ⟨n, hn, hbs hfn⟩

/-! ### Varying invariant form -/

lemma form_iter_eq (τ : Ω → Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ)
    (J : Ω → Matrix (Fin m) (Fin m) ℝ) (hJ : ∀ y, (T y)ᵀ * J (τ y) * T y = J y)
    (u v : Fin m → ℝ) : ∀ n x,
    form (J (τ^[n] x)) (iter τ T n x *ᵥ u) (iter τ T n x *ᵥ v) = form (J x) u v
  | 0, x => by simp [iter]
  | n + 1, x => by
    simp only [iter]
    rw [← mulVec_mulVec, ← mulVec_mulVec, form_mulVec, Function.iterate_succ_apply', hJ,
      form_iter_eq τ T J hJ u v n x]

lemma inv_symp_var (A J J' : Matrix (Fin m) (Fin m) ℝ) (hA : IsUnit A.det)
    (h : Aᵀ * J' * A = J) : (A⁻¹)ᵀ * J * A⁻¹ = J' := by
  calc (A⁻¹)ᵀ * J * A⁻¹ = (A⁻¹)ᵀ * (Aᵀ * J' * A) * A⁻¹ := by rw [h]
    _ = (A * A⁻¹)ᵀ * J' * (A * A⁻¹) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = J' := by rw [mul_nonsing_inv _ hA]; simp

lemma form_iterInv_eq (τ : Ω ≃ Ω) (T : Ω → Matrix (Fin m) (Fin m) ℝ)
    (hdet : ∀ x, IsUnit (T x).det)
    (J : Ω → Matrix (Fin m) (Fin m) ℝ) (hJ : ∀ y, (T y)ᵀ * J (τ y) * T y = J y)
    (u v : Fin m → ℝ) : ∀ n x,
    form (J (τ.symm^[n] x)) (iterInv τ T n x *ᵥ u) (iterInv τ T n x *ᵥ v) = form (J x) u v
  | 0, x => by simp [iterInv]
  | n + 1, x => by
    simp only [iterInv]
    have hy : τ (τ.symm^[n + 1] x) = τ.symm^[n] x := by
      rw [Function.iterate_succ_apply', Equiv.apply_symm_apply]
    rw [← mulVec_mulVec, ← mulVec_mulVec, form_mulVec,
      inv_symp_var _ _ _ (hdet _) (hJ (τ.symm^[n + 1] x)), hy,
      form_iterInv_eq τ T hdet J hJ u v n x]

private lemma tendsto_div_succ' (c : ℝ) :
    Tendsto (fun n : ℕ => c / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c
  rw [mul_zero] at h
  exact h.congr fun n => mul_one_div _ _

/-- If `|c| ≤ C a_n b_n` and `a_n`, `b_n` grow at exponential rates with negative sum, `c = 0`
(the same argument as in `Lyapunov/ErgodicTheoremStatement.lean`). -/
private lemma eq_zero_of_rates' {C c α β : ℝ} {a b : ℕ → ℝ} (hbd : ∀ n, |c| ≤ C * a n * b n)
    (hα : Tendsto (fun n : ℕ => Real.log (a n) / ((n : ℝ) + 1)) atTop (𝓝 α))
    (hβ : Tendsto (fun n : ℕ => Real.log (b n) / ((n : ℝ) + 1)) atTop (𝓝 β))
    (hneg : α + β < 0) : c = 0 := by
  by_contra hc
  have hcpos : 0 < |c| := abs_pos.2 hc
  have key : ∀ n : ℕ, Real.log |c| / ((n : ℝ) + 1) ≤ Real.log C / ((n : ℝ) + 1) +
      Real.log (a n) / ((n : ℝ) + 1) + Real.log (b n) / ((n : ℝ) + 1) := by
    intro n
    have hp : 0 < C * a n * b n := hcpos.trans_le (hbd n)
    have hC0 : C ≠ 0 := by rintro rfl; simp at hp
    have ha0 : a n ≠ 0 := by intro h; rw [h] at hp; simp at hp
    have hb0 : b n ≠ 0 := by intro h; rw [h] at hp; simp at hp
    have hl : Real.log |c| ≤ Real.log C + Real.log (a n) + Real.log (b n) := by
      rw [← Real.log_mul hC0 ha0, ← Real.log_mul (mul_ne_zero hC0 ha0) hb0]
      exact Real.log_le_log hcpos (hbd n)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hl hn.le
  have hsum := ((tendsto_div_succ' (Real.log C)).add hα).add hβ
  have h := le_of_tendsto_of_tendsto' (tendsto_div_succ' (Real.log |c|)) hsum key
  linarith

variable [MeasurableSpace Ω] {ρ : Measure Ω} {τ : Ω ≃ᵐ Ω} {T : Ω → Matrix (Fin m) (Fin m) ℝ}

namespace METData

/-- The eigenspace `U_x^{(r)}` of `Λ_x` for `exp λ_x^{(r)}` ([Ru79], Thm 1.6 b)). -/
abbrev eig (D : METData ρ τ T) (x : Ω) (r : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  Module.End.eigenspace (Matrix.toLin' (D.Λ x)) (Real.exp (D.lam x r))

/-- The forward filtration: `fwd D x r = U_x^{(0)} + ⋯ + U_x^{(r-1)}` (Ruelle's `V_x^{(r)}`, indices
shifted by one). -/
def fwd (D : METData ρ τ T) (x : Ω) (r : ℕ) : Submodule ℝ (Fin m → ℝ) :=
  ⨆ (r' : ℕ) (_ : r' < r), D.eig x r'

lemma lam_lt_iff (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r r' : ℕ} (hr : r < D.s x)
    (hr' : r' < D.s x) : D.lam x r < D.lam x r' ↔ r < r' := by
  refine ⟨fun h => ?_, fun h => D.lam_strictMono x hx r r' h hr'⟩
  rcases lt_trichotomy r r' with h' | h' | h'
  · exact h'
  · subst h'; exact absurd h (lt_irrefl _)
  · exact absurd (D.lam_strictMono x hx r' r h' hr) (not_lt.2 h.le)

lemma lam_le_iff (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r r' : ℕ} (hr : r < D.s x)
    (hr' : r' < D.s x) : D.lam x r ≤ D.lam x r' ↔ r ≤ r' := by
  rw [← not_lt, D.lam_lt_iff hx hr' hr, not_lt]

lemma eig_ne_bot (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} (hr : r < D.s x) :
    D.eig x r ≠ ⊥ :=
  Module.End.hasEigenvalue_iff.1 ((D.hasEigenvalue_iff x hx _).2 ⟨r, hr, rfl⟩)

lemma disjoint_fwd_eig (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} (hr : r < D.s x) :
    Disjoint (D.fwd x r) (D.eig x r) := by
  have hind := Module.End.eigenspaces_iSupIndep (Matrix.toLin' (D.Λ x)) (Real.exp (D.lam x r))
  refine hind.symm.mono_left (iSup₂_le fun r' hr' => ?_)
  refine le_iSup₂_of_le (f := fun μ (_ : μ ≠ Real.exp (D.lam x r)) =>
    Module.End.eigenspace (Matrix.toLin' (D.Λ x)) μ) (Real.exp (D.lam x r')) ?_ le_rfl
  exact (Real.exp_lt_exp.2 (D.lam_strictMono x hx r' r hr' hr)).ne

lemma sum_finrank_W (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) :
    ∑ r ∈ Finset.range (D.s x), Module.finrank ℝ (D.W x r) = m := by
  rw [← finrank_iSup_lt (D.W x) (D.s x) fun r _ => ?_]
  · have htop : (⨆ (r' : ℕ) (_ : r' < D.s x), D.W x r') = ⊤ := by
      rw [eq_top_iff, ← D.iSup_eq_top x hx]
      refine iSup_le fun r => ?_
      by_cases hr : r < D.s x
      · exact le_iSup₂_of_le r hr le_rfl
      · rw [D.W_eq_bot x hx r (not_lt.1 hr)]; exact bot_le
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · refine (D.indep x hx r).symm.mono_left (iSup₂_le fun r' hr' => ?_)
    exact le_iSup₂_of_le (f := fun j (_ : j ≠ r) => D.W x j) r' hr'.ne le_rfl

lemma finrank_fwd (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} (hr : r ≤ D.s x) :
    Module.finrank ℝ (D.fwd x r) = ∑ r' ∈ Finset.range r, Module.finrank ℝ (D.W x r') := by
  rw [fwd, finrank_iSup_lt (D.eig x) r fun r' hr' => D.disjoint_fwd_eig hx (by omega)]
  refine Finset.sum_congr rfl fun r' hr' => ?_
  exact D.finrank_eigenspace x hx r' (by rw [Finset.mem_range] at hr'; omega)

lemma fwd_top (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) : D.fwd x (D.s x) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [D.finrank_fwd hx le_rfl, D.sum_finrank_W hx, Module.finrank_fin_fun]

lemma finrank_fwd_succ (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} (hr : r < D.s x) :
    Module.finrank ℝ (D.fwd x (r + 1)) = Module.finrank ℝ (D.fwd x r) +
      Module.finrank ℝ (D.W x r) := by
  rw [D.finrank_fwd hx hr, D.finrank_fwd hx hr.le, Finset.sum_range_succ]

lemma fwd_zero (D : METData ρ τ T) (x : Ω) : D.fwd x 0 = ⊥ := iSup_lt_zero _

lemma fwd_mono (D : METData ρ τ T) (x : Ω) {a b : ℕ} (h : a ≤ b) : D.fwd x a ≤ D.fwd x b :=
  iSup_lt_mono _ h

/-- Every nonzero vector lies in exactly one step `fwd (r+1) \ fwd r` and has the forward rate
`λ_x^{(r)}` there ([Ru79] Thm 1.6 b)). -/
lemma exists_rate (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {c : Fin m → ℝ} (hc : c ≠ 0) :
    ∃ r < D.s x, c ∈ D.fwd x (r + 1) ∧ c ∉ D.fwd x r ∧ HasRate τ T x c (D.lam x r) := by
  classical
  have hex : ∃ r, r < D.s x ∧ c ∈ D.fwd x (r + 1) := by
    have hs : D.s x ≠ 0 := by
      intro h0
      have := D.fwd_top hx
      rw [h0, fwd_zero] at this
      exact hc ((Submodule.mem_bot ℝ).1 (this ▸ Submodule.mem_top))
    refine ⟨D.s x - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hs), D.fwd_top hx]
    trivial
  set r0 := Nat.find hex with hr0def
  have hr0 := Nat.find_spec hex
  have hnot : c ∉ D.fwd x r0 := by
    rcases Nat.eq_zero_or_eq_succ_pred r0 with h | h
    · rw [h, fwd_zero]; exact fun h' => hc ((Submodule.mem_bot ℝ).1 h')
    · have hmin := Nat.find_min hex (m := r0 - 1) (by omega)
      rw [h]
      intro hmem
      exact hmin ⟨by omega, hmem⟩
  refine ⟨r0, hr0.1, hr0.2, hnot, ?_⟩
  have h1 : c ∈ ⨆ (r' : ℕ) (_ : r' ≤ r0), D.eig x r' := by
    rw [iSup_le_eq_lt_succ]; exact hr0.2
  exact D.fwd_rate x hx r0 hr0.1 c h1 hnot

lemma mem_fwd_succ_iff (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} (hr : r < D.s x)
    (c : Fin m → ℝ) :
    c ∈ D.fwd x (r + 1) ↔ c = 0 ∨ ∃ a, a ≤ D.lam x r ∧ HasRate τ T x c a := by
  constructor
  · intro h
    by_cases hc : c = 0
    · exact Or.inl hc
    obtain ⟨r0, hr0, -, hn, hrate⟩ := D.exists_rate hx hc
    refine Or.inr ⟨D.lam x r0, (D.lam_le_iff hx hr0 hr).2 ?_, hrate⟩
    by_contra h'
    exact hn (D.fwd_mono x (by omega) h)
  · rintro (h | ⟨a, ha, hrate⟩)
    · rw [h]; exact Submodule.zero_mem _
    by_cases hc : c = 0
    · rw [hc]; exact Submodule.zero_mem _
    obtain ⟨r0, hr0, hm, -, hrate'⟩ := D.exists_rate hx hc
    have := hrate.unique hrate'
    have hle : r0 ≤ r := (D.lam_le_iff hx hr0 hr).1 (this ▸ ha)
    exact D.fwd_mono x (by omega) hm

lemma mem_fwd_iff (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} (hr : r < D.s x)
    (c : Fin m → ℝ) :
    c ∈ D.fwd x r ↔ c = 0 ∨ ∃ a, a < D.lam x r ∧ HasRate τ T x c a := by
  constructor
  · intro h
    by_cases hc : c = 0
    · exact Or.inl hc
    obtain ⟨r0, hr0, -, hn, hrate⟩ := D.exists_rate hx hc
    refine Or.inr ⟨D.lam x r0, (D.lam_lt_iff hx hr0 hr).2 ?_, hrate⟩
    by_contra h'
    exact hn (D.fwd_mono x (by omega) h)
  · rintro (h | ⟨a, ha, hrate⟩)
    · rw [h]; exact Submodule.zero_mem _
    by_cases hc : c = 0
    · rw [hc]; exact Submodule.zero_mem _
    obtain ⟨r0, hr0, hm, -, hrate'⟩ := D.exists_rate hx hc
    have := hrate.unique hrate'
    have hlt : r0 < r := (D.lam_lt_iff hx hr0 hr).1 (this ▸ ha)
    exact D.fwd_mono x (by omega) hm

/-- **Isotropy for a varying invariant form**: if `T(y)ᵀ J(τy) T(y) = J(y)` and
`|uᵀ J(y) v| ≤ C ‖u‖ ‖v‖` for all `y`, summands `W_x^{(r)}`, `W_x^{(r')}` with
`λ^{(r)} + λ^{(r')} ≠ 0` are `J(x)`-orthogonal (the argument of `METData.form_eq_zero`). -/
theorem form_eq_zero_var (D : METData ρ τ T) (hdet : ∀ x, IsUnit (T x).det)
    (J : Ω → Matrix (Fin m) (Fin m) ℝ) (hJ : ∀ y, (T y)ᵀ * J (τ y) * T y = J y) (CJ : ℝ)
    (hCJ : ∀ y u v, |form (J y) u v| ≤ CJ * eucl u * eucl v) {x : Ω} (hx : x ∈ D.Δ)
    {r r' : ℕ} {u v : Fin m → ℝ} (hu : u ∈ D.W x r) (hv : v ∈ D.W x r')
    (hne : D.lam x r + D.lam x r' ≠ 0) : form (J x) u v = 0 := by
  by_cases hu0 : u = 0
  · rw [hu0, form_zero_left]
  by_cases hv0 : v = 0
  · rw [hv0, form_zero_right]
  have hJ' : ∀ y, (T y)ᵀ * J (τ.toEquiv y) * T y = J y := hJ
  have hpos : ∀ n : ℕ, |form (J x) u v| ≤ CJ *
      eucl (iterZ τ.toEquiv T ((n : ℤ) + 1) x *ᵥ u) *
      eucl (iterZ τ.toEquiv T ((n : ℤ) + 1) x *ᵥ v) := fun n => by
    rw [← form_iter_eq (⇑τ.toEquiv) T J hJ' u v (n + 1) x]
    exact hCJ _ _ _
  have hneg : ∀ n : ℕ, |form (J x) u v| ≤ CJ *
      eucl (iterZ τ.toEquiv T (-((n : ℤ) + 1)) x *ᵥ u) *
      eucl (iterZ τ.toEquiv T (-((n : ℤ) + 1)) x *ᵥ v) := fun n => by
    rw [← form_iterInv_eq τ.toEquiv T hdet J hJ' u v (n + 1) x]
    exact hCJ _ _ _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact eq_zero_of_rates' hpos (D.rate_succ hx hu hu0) (D.rate_succ hx hv hv0) hlt
  · exact eq_zero_of_rates' hneg (D.rate_neg_succ hx hu hu0) (D.rate_neg_succ hx hv hv0)
      (by linarith)

private lemma eq_zero_of_form' {J : Matrix (Fin m) (Fin m) ℝ} (hJ : IsUnit J.det)
    {u : Fin m → ℝ} (h : ∀ w, form J u w = 0) : u = 0 := by
  have := h (J⁻¹ *ᵥ u)
  rw [form, mulVec_mulVec, mul_nonsing_inv _ hJ, one_mulVec] at this
  exact dotProduct_self_eq_zero.1 this

private lemma eq_zero_of_forall_W' (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ)
    {J : Matrix (Fin m) (Fin m) ℝ} (hJ : IsUnit J.det) (u : Fin m → ℝ)
    (h : ∀ j, ∀ w ∈ D.W x j, form J u w = 0) : u = 0 := by
  refine eq_zero_of_form' hJ fun w => ?_
  have hw : w ∈ ⨆ j, D.W x j := by rw [D.iSup_eq_top x hx]; trivial
  exact Submodule.iSup_induction _ (motive := fun w => form J u w = 0) hw h (form_zero_right J u)
    fun a b ha hb => by rw [form_add_right, ha, hb, add_zero]

lemma W_ne_bot (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} (hr : r < D.s x) :
    D.W x r ≠ ⊥ := by
  intro hbot
  have h1 := D.finrank_eigenspace x hx r hr
  rw [hbot, finrank_bot] at h1
  exact D.eig_ne_bot hx hr (Submodule.finrank_eq_zero.1 h1)

/-- **Partner exponents for a varying invariant form** (as `METData.exists_partner`, with the form
`J(x)` at the point, nondegenerate there). -/
theorem exists_partner_var (D : METData ρ τ T) (hdet : ∀ x, IsUnit (T x).det)
    (J : Ω → Matrix (Fin m) (Fin m) ℝ) (hJ : ∀ y, (T y)ᵀ * J (τ y) * T y = J y) (CJ : ℝ)
    (hCJ : ∀ y u v, |form (J y) u v| ≤ CJ * eucl u * eucl v) {x : Ω} (hx : x ∈ D.Δ)
    (hJdet : IsUnit (J x).det) {r : ℕ} (hr : r < D.s x) :
    ∃ r' < D.s x, D.lam x r' = -D.lam x r ∧
      Module.finrank ℝ (D.W x r) ≤ Module.finrank ℝ (D.W x r') := by
  have hvan : ∀ u ∈ D.W x r, ∀ j, (j < D.s x → D.lam x j ≠ -D.lam x r) →
      ∀ w ∈ D.W x j, form (J x) u w = 0 := by
    intro u hu j hj w hw
    by_cases hjs : j < D.s x
    · exact D.form_eq_zero_var hdet J hJ CJ hCJ hx hu hw fun h => hj hjs (by linarith)
    · rw [D.W_eq_bot x hx j (not_lt.1 hjs)] at hw
      rw [(Submodule.mem_bot ℝ).1 hw, form_zero_right]
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (D.W_ne_bot hx hr)
  have hex : ∃ r' < D.s x, D.lam x r' = -D.lam x r := by
    by_contra hno
    exact hu0 (eq_zero_of_forall_W' D hx hJdet u fun j => hvan u hu j fun hj h => hno ⟨j, hj, h⟩)
  obtain ⟨r', hr', hlam⟩ := hex
  refine ⟨r', hr', hlam, ?_⟩
  let φ : D.W x r →ₗ[ℝ] Module.Dual ℝ (D.W x r') :=
    LinearMap.mk₂ ℝ (fun u v => form (J x) u v) (fun a b c => form_add_left (J x) a b c)
      (fun c a b => form_smul_left (J x) c a b) (fun a b c => form_add_right (J x) a b c)
      (fun c a b => form_smul_right (J x) c a b)
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun u hu => ?_
    refine Subtype.ext (eq_zero_of_forall_W' D hx hJdet u fun j w hw => ?_)
    by_cases hj : j = r'
    · subst hj
      have := LinearMap.congr_fun hu ⟨w, hw⟩
      rw [LinearMap.zero_apply] at this
      exact this
    · refine hvan u u.2 j (fun hjs h => hj ?_) w hw
      exact D.lam_injOn hx hjs hr' (by rw [h, hlam])
  have := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Subspace.dual_finrank_eq] at this

/-- **Matching an abstract forward filtration with the Oseledets spectrum.**  Let `π : ℝ^d → ℝ^m`
map a subspace `V` onto `ℝ^m` with kernel `K` on `V`, and let `K = E₀ ⊆ E₁ ⊆ ⋯ ⊆ E_p = V` be a
filtration with `dim E_{j+1} = dim E_j + k_j`, `k_j ≥ 1`, and strictly increasing numbers `ψ_j`
such that `π v` has forward rate `ψ_j` under the cocycle for every `v ∈ E_{j+1} \ E_j`.  Then the
`ψ_j` are exactly the exponents `λ_x^{(r)}` and `k_j = dim W_x^{(r)}` for `ψ_j = λ_x^{(r)}`. -/
theorem match_filtration (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {d : ℕ}
    (V K : Submodule ℝ (Fin d → ℝ)) (π : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (hπV : V.map π = ⊤) (hπK : ∀ v ∈ V, π v = 0 ↔ v ∈ K) (hKV : K ≤ V)
    (p : ℕ) (Ee : ℕ → Submodule ℝ (Fin d → ℝ)) (ψ : ℕ → ℝ) (kk : ℕ → ℕ)
    (h0 : Ee 0 = K) (hp : Ee p = V) (hmono : ∀ a b, a ≤ b → b ≤ p → Ee a ≤ Ee b)
    (hdim : ∀ j < p, Module.finrank ℝ (Ee (j + 1)) = Module.finrank ℝ (Ee j) + kk j)
    (hkk : ∀ j < p, 1 ≤ kk j) (hψ : ∀ a b, a < b → b < p → ψ a < ψ b)
    (hrate : ∀ j < p, ∀ v ∈ Ee (j + 1), v ∉ Ee j → HasRate τ T x (π v) (ψ j)) :
    (∀ j < p, ∃ r < D.s x, D.lam x r = ψ j ∧ Module.finrank ℝ (D.W x r) = kk j) ∧
      ∀ r < D.s x, ∃ j < p, ψ j = D.lam x r := by
  classical
  have hψle : ∀ a b, a < p → b < p → (ψ a ≤ ψ b ↔ a ≤ b) := fun a b ha hb => by
    constructor
    · intro h; by_contra h'; exact absurd (hψ b a (by omega) ha) (not_lt.2 h)
    · intro h
      rcases h.lt_or_eq with h | h
      · exact (hψ a b h hb).le
      · rw [h]
  have hψlt : ∀ a b, a < p → b < p → (ψ a < ψ b ↔ a < b) := fun a b ha hb => by
    rw [← not_le, hψle b a hb ha, not_le]
  have hEV : ∀ j ≤ p, Ee j ≤ V := fun j hj => hp ▸ hmono j p hj le_rfl
  -- the step of a vector of `V \ K`
  have step : ∀ v ∈ V, v ∉ K → ∃ j < p, v ∈ Ee (j + 1) ∧ v ∉ Ee j := by
    intro v hv hvK
    have hex : ∃ j, j < p ∧ v ∈ Ee (j + 1) := by
      have hp0 : p ≠ 0 := by
        rintro rfl
        exact hvK (h0 ▸ hp ▸ hv)
      exact ⟨p - 1, by omega, by rw [Nat.sub_add_cancel (by omega), hp]; exact hv⟩
    have hj := Nat.find_spec hex
    refine ⟨Nat.find hex, hj.1, hj.2, ?_⟩
    rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
    · rw [h, h0]; exact hvK
    · have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [h]
      intro hmem
      exact hmin ⟨by omega, hmem⟩
  -- membership in the filtration through rates
  have memE : ∀ v ∈ V, ∀ j < p, (v ∈ Ee (j + 1) ↔ π v = 0 ∨
      ∃ a, a ≤ ψ j ∧ HasRate τ T x (π v) a) ∧
      (v ∈ Ee j ↔ π v = 0 ∨ ∃ a, a < ψ j ∧ HasRate τ T x (π v) a) := by
    intro v hv j hj
    by_cases hvK : v ∈ K
    · have hπ : π v = 0 := (hπK v hv).2 hvK
      refine ⟨⟨fun _ => Or.inl hπ, fun _ => ?_⟩, ⟨fun _ => Or.inl hπ, fun _ => ?_⟩⟩
      · exact hmono 0 (j + 1) (by omega) (by omega) (h0 ▸ hvK)
      · exact hmono 0 j (by omega) (by omega) (h0 ▸ hvK)
    · have hπ : π v ≠ 0 := fun h => hvK ((hπK v hv).1 h)
      obtain ⟨j0, hj0, hin, hout⟩ := step v hv hvK
      have hr0 := hrate j0 hj0 v hin hout
      refine ⟨⟨fun h => Or.inr ⟨ψ j0, ?_, hr0⟩, fun h => ?_⟩,
        ⟨fun h => Or.inr ⟨ψ j0, ?_, hr0⟩, fun h => ?_⟩⟩
      · refine (hψle j0 j hj0 hj).2 ?_
        by_contra h'
        exact hout (hmono (j + 1) j0 (by omega) hj0.le h)
      · rcases h with h | ⟨a, ha, hra⟩
        · exact absurd h hπ
        · have := hra.unique hr0
          exact hmono (j0 + 1) (j + 1) (by have := (hψle j0 j hj0 hj).1 (this ▸ ha); omega)
            (by omega) hin
      · refine (hψlt j0 j hj0 hj).2 ?_
        by_contra h'
        exact hout (hmono j j0 (by omega) hj0.le h)
      · rcases h with h | ⟨a, ha, hra⟩
        · exact absurd h hπ
        · have := hra.unique hr0
          exact hmono (j0 + 1) j (by have := (hψlt j0 j hj0 hj).1 (this ▸ ha); omega)
            (by omega) hin
  -- if `ψ j = λ^{(r)}`, the steps are pullbacks of the forward filtration
  have hkk_eq : ∀ j < p, ∀ r < D.s x, D.lam x r = ψ j →
      Module.finrank ℝ (D.W x r) = kk j := by
    intro j hj r hr hψr
    have e1 : Ee (j + 1) = V ⊓ (D.fwd x (r + 1)).comap π := by
      ext v
      constructor
      · intro h
        have hv := hEV (j + 1) (by omega) h
        refine ⟨hv, ?_⟩
        show π v ∈ D.fwd x (r + 1)
        rw [D.mem_fwd_succ_iff hx hr, hψr]
        exact ((memE v hv j hj).1).1 h
      · rintro ⟨hv, h⟩
        have h' : π v ∈ D.fwd x (r + 1) := h
        rw [D.mem_fwd_succ_iff hx hr, hψr] at h'
        exact ((memE v hv j hj).1).2 h'
    have e2 : Ee j = V ⊓ (D.fwd x r).comap π := by
      ext v
      constructor
      · intro h
        have hv := hEV j (by omega) h
        refine ⟨hv, ?_⟩
        show π v ∈ D.fwd x r
        rw [D.mem_fwd_iff hx hr, hψr]
        exact ((memE v hv j hj).2).1 h
      · rintro ⟨hv, h⟩
        have h' : π v ∈ D.fwd x r := h
        rw [D.mem_fwd_iff hx hr, hψr] at h'
        exact ((memE v hv j hj).2).2 h'
    have h1 := hdim j hj
    rw [e1, e2, finrank_inf_comap V K π hπV hπK hKV, finrank_inf_comap V K π hπV hπK hKV,
      D.finrank_fwd_succ hx hr] at h1
    omega
  refine ⟨fun j hj => ?_, fun r hr => ?_⟩
  · -- a vector of `E_{j+1} \ E_j`
    have hlt : Ee j < Ee (j + 1) := by
      refine lt_of_le_of_ne (hmono j (j + 1) (by omega) (by omega)) fun h => ?_
      have := hdim j hj
      rw [h] at this
      have := hkk j hj
      omega
    obtain ⟨v, hv1, hv0⟩ := exists_mem_notMem_of_lt hlt
    have hv : v ∈ V := hEV (j + 1) (by omega) hv1
    have hvK : v ∉ K := fun h => hv0 (hmono 0 j (by omega) (by omega) (h0 ▸ h))
    have hπ : π v ≠ 0 := fun h => hvK ((hπK v hv).1 h)
    obtain ⟨r, hr, -, -, hra⟩ := D.exists_rate hx hπ
    have heq := hra.unique (hrate j hj v hv1 hv0)
    exact ⟨r, hr, heq, hkk_eq j hj r hr heq⟩
  · obtain ⟨c, hc, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (D.eig_ne_bot hx hr)
    have hc1 : c ∈ ⨆ (r' : ℕ) (_ : r' ≤ r), D.eig x r' :=
      (le_iSup₂_of_le (f := fun r' (_ : r' ≤ r) => D.eig x r') r le_rfl le_rfl) hc
    have hc2 : c ∉ D.fwd x r := fun h =>
      hc0 ((Submodule.disjoint_def.1 (D.disjoint_fwd_eig hx hr)) c h hc)
    have hcr := D.fwd_rate x hx r hr c hc1 hc2
    have hcV : c ∈ V.map π := by rw [hπV]; trivial
    obtain ⟨v, hv, rfl⟩ := hcV
    have hvK : v ∉ K := fun h => hc0 ((hπK v hv).2 h)
    obtain ⟨j, hj, hin, hout⟩ := step v hv hvK
    exact ⟨j, hj, (hrate j hj v hin hout).unique hcr⟩

end METData

end Ruelle79

/-! ### Volume growth of a sum of Oseledets summands -/

namespace Ruelle79

open RationalBilliards

variable {Ω : Type*} {m : ℕ}

private lemma dot_self_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma eucl_pos {d : ℕ} {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < eucl v :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (dot_self_nonneg v)
    (Ne.symm fun h => hv (dotProduct_self_eq_zero.1 h)))

lemma eucl_sq {d : ℕ} (v : Fin d → ℝ) : eucl v ^ 2 = v ⬝ᵥ v :=
  Real.sq_sqrt (dot_self_nonneg v)

/-- **Hadamard's inequality**: `vol(Q)² ≤ ∏ |q_i|²` for the columns `q_i` of `Q`. -/
lemma gramDet_le_prod_col {d : ℕ} : ∀ {l : ℕ} (Q : Matrix (Fin d) (Fin l) ℝ),
    gramDet Q ≤ ∏ i, (fun a => Q a i) ⬝ᵥ (fun a => Q a i)
  | 0, Q => by simp [gramDet]
  | l + 1, Q => by
    have e : Q = MixedCase.snocCol (Q.submatrix id Fin.castSucc) (fun a => Q a (Fin.last l)) := by
      ext a j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp [MixedCase.snocCol]
      · simp [MixedCase.snocCol]
    calc gramDet Q = gramDet (MixedCase.snocCol (Q.submatrix id Fin.castSucc)
          (fun a => Q a (Fin.last l))) := congrArg gramDet e
      _ ≤ gramDet (Q.submatrix id Fin.castSucc) *
          ((fun a => Q a (Fin.last l)) ⬝ᵥ (fun a => Q a (Fin.last l))) :=
          RelDirections.gramDet_snocCol_le _ _
      _ ≤ (∏ i : Fin l, (fun a => Q a i.castSucc) ⬝ᵥ (fun a => Q a i.castSucc)) *
          ((fun a => Q a (Fin.last l)) ⬝ᵥ (fun a => Q a (Fin.last l))) :=
          mul_le_mul_of_nonneg_right (gramDet_le_prod_col _) (dot_self_nonneg _)
      _ = ∏ i, (fun a => Q a i) ⬝ᵥ (fun a => Q a i) := by rw [Fin.prod_univ_castSucc]

variable [MeasurableSpace Ω] {ρ : Measure Ω} {τ : Ω ≃ᵐ Ω} {T : Ω → Matrix (Fin m) (Fin m) ℝ}

namespace METData

/-- Forward rate along `n ∈ ℕ` of a vector of a summand ([Ru79] Thm 3.1, `k → +∞`). -/
lemma rate_nat (D : METData ρ τ T) {x : Ω} (hx : x ∈ D.Δ) {r : ℕ} {u : Fin m → ℝ}
    (hu : u ∈ D.W x r) (hu0 : u ≠ 0) :
    Tendsto (fun n : ℕ => Real.log (eucl (iter τ T n x *ᵥ u)) / n) atTop (𝓝 (D.lam x r)) := by
  refine ((D.rate_atTop x hx r u hu hu0).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Int.cast_natCast]
  rfl

end METData

end Ruelle79

namespace RationalBilliards

open Dynamics Moduli Ruelle79
open scoped MatrixGroups Manifold

namespace KZ

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A]

/-- **The Kontsevich–Zorich cocycle on `𝒱_a` over `a_1` in Hodge-orthonormal measurable frames,
and its comparison with the chart formulation of `KZ.Spectrum`.**  See the docstring of each
field for the sentence of the paper it encodes and its classification. -/
structure HodgeFrames (A : X → ℝ) [hS : IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A))
    (Sp : Spectrum (g := g) (m := m) (κ := κ) A μ) where
  /-- (D) the rank `2n + 2` of `𝒱_a` (tex 495–497). -/
  n : ℕ
  /-- (D) the induced map `A_a(a_1, x)` on `𝒱_a` (tex 786–787) written in a Hodge-orthonormal
  frame of `𝒱_a` at `x` and at `a_1 x` (on the null set where `𝒱_a` is not defined: any choice
  respecting the other fields, e.g. `1` and the standard symplectic matrix). -/
  T : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ
  /-- (G) the frames are chosen measurably ("a measurable bounded comparison with Hodge norms",
  tex 1952). -/
  measurable_T : Measurable T
  /-- (D) parallel transport is invertible. -/
  det_T : ∀ x, IsUnit (T x).det
  /-- (G) the Hodge bound (tex 810–811: "`‖A_a(a_t,Z)|_B‖ ≤ e^{|t|}` and
  `‖A_a(a_t,Z)|_B^{-1}‖ ≤ e^{|t|}`"; on the Hodge-orthogonal tautological plane, tex 800, `a_t`
  acts by `diag(e^t, e^{-t})` in the orthonormal frame `(π x, π y)`, tex 807).  Only some
  uniform constant is used. -/
  C : ℝ
  bound : ∀ x c, eucl (T x *ᵥ c) ≤ C * eucl c
  bound_inv : ∀ x c, eucl ((T x)⁻¹ *ᵥ c) ≤ C * eucl c
  /-- (D) the intersection form `Ω` on `𝒱_a` in the same frames. -/
  J : unitAreaLocus A → Matrix (Fin n) (Fin n) ℝ
  /-- (D) "These maps preserve `Ω`" (tex 787). -/
  symp : ∀ x, (T x)ᵀ * J (SL2.aSL 1 • x) * T x = J x
  /-- (G) the Hodge norm dominates the intersection form, `|Ω(u, v)| ≤ C ‖u‖_H ‖v‖_H`
  (`Ω(u, v) = ⟨u, ⋆v⟩_H` up to sign, the Hodge star being a Hodge isometry; tex 800–807). -/
  CJ : ℝ
  form_le : ∀ x u v, |form (J x) u v| ≤ CJ * eucl u * eucl v
  /-- (G) "The intersection form `Ω` is symplectic on `𝒱_a` [AEM17]" (tex 774–775). -/
  det_J : ∀ᵐ (x : unitAreaLocus A) ∂μ, IsUnit (J x).det
  /-- (G)+(D) **chart comparison.**  At almost every `x`, in every period chart `e` at `x`:
  `π` reads the class in `𝒱_a = π(V)` (tex 771–773) of a vector of the tangent space `V` in the
  Hodge-orthonormal frame at `x` (so `π` maps `V` onto `ℝ^n` with kernel the relative directions
  on `V`); the flat transport along `a_k` exists in the chart when `a_k x` returns to a
  neighbourhood `U` of `x`; and there the chart distance to the relative directions of the
  transported vector is comparable to the norm of `T_x^k π v` — the Hodge norm at `a_k x` of the
  transported class ("On compact sets all comparisons between flat and Hodge norms are uniform",
  tex 813; `T_x^k` is the cocycle product, (D)). -/
  chart : ∀ᵐ (x : unitAreaLocus A) ∂μ, ∀ e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X,
    (x : X) ∈ e.source →
    ∃ (π : (Fin (abelianPeriodDim g m) → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (U : Set X) (Cc : ℝ),
      IsOpen U ∧ (x : X) ∈ U ∧ (Sp.V x e).map π = ⊤ ∧
      (∀ v ∈ Sp.V x e, π v = 0 ↔ v ∈ relDirections A e (x : X)) ∧
      ∀ k : ℕ, SL2.aSL (k : ℝ) • (x : X) ∈ U →
        (∃ M, IsCocycleMatrix e e (SL2.aSL (k : ℝ)) (x : X) M) ∧
        ∀ M, IsCocycleMatrix e e (SL2.aSL (k : ℝ)) (x : X) M → ∀ v ∈ Sp.V x e, π v ≠ 0 →
          eucl (iter (fun y => SL2.aSL 1 • y) T k x *ᵥ π v) ≤
            Cc * Metric.infDist (M.mulVec v) (relDirections A e (x : X) : Set _) ∧
          Metric.infDist (M.mulVec v) (relDirections A e (x : X) : Set _) ≤
            Cc * eucl (iter (fun y => SL2.aSL 1 • y) T k x *ᵥ π v)

lemma iterate_aSL_one (y : unitAreaLocus A) :
    ∀ n : ℕ, (fun z : unitAreaLocus A => SL2.aSL 1 • z)^[n] y = SL2.aSL (n : ℝ) • y
  | 0 => by simp [SL2.aSL_zero]
  | n + 1 => by
    rw [Function.iterate_succ_apply', iterate_aSL_one y n, smul_smul, SL2.aSL_mul]
    push_cast; ring_nf

private lemma tendsto_div_of_bounded {f t : ℕ → ℝ} {B : ℝ} (hf : ∀ᶠ k in atTop, |f k| ≤ B)
    (ht : Tendsto t atTop atTop) : Tendsto (fun k => f k / t k) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k => B / t k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [hf, ht.eventually_gt_atTop 0] with k hk htk
  rw [Real.norm_eq_abs, abs_div, abs_of_pos htk]
  exact div_le_div_of_nonneg_right hk htk.le

/-- Two nonnegative quantities comparable up to `Cc` have logarithms within `|log Cc|`. -/
private lemma abs_log_sub_le {a b Cc : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : b ≤ Cc * a)
    (h2 : a ≤ Cc * b) : |Real.log b - Real.log a| ≤ |Real.log Cc| := by
  rcases ha.lt_or_eq with ha | ha
  · rcases hb.lt_or_eq with hb | hb
    · have hC : 0 < Cc := by
        by_contra hC; push Not at hC; nlinarith
      have l1 : Real.log b ≤ Real.log Cc + Real.log a := by
        rw [← Real.log_mul hC.ne' ha.ne']; exact Real.log_le_log hb h1
      have l2 : Real.log a ≤ Real.log Cc + Real.log b := by
        rw [← Real.log_mul hC.ne' hb.ne']; exact Real.log_le_log ha h2
      rw [abs_le]
      constructor <;> linarith [le_abs_self (Real.log Cc), neg_abs_le (Real.log Cc)]
    · rw [← hb] at h2; simp at h2; linarith
  · rw [← ha] at h1; simp at h1
    have : b = 0 := le_antisymm h1 hb
    rw [this, ← ha]; simp

/-- **Symmetry of the Kontsevich–Zorich spectrum on `𝒱_a` from the multiplicative ergodic theorem**
(the field `symm` of `KZ.Inputs`): from `Ruelle79.METStatement` ([Ru79] Thm 1.6, 3.1, §2, §3.2)
and the frame data `HodgeFrames`, the exponents and multiplicities of `KZ.Spectrum` are symmetric.

Proof: at a point `x` which is Oseledets regular for the frame cocycle `T` over `a_1`
(`Ruelle79.METData`; `log⁺‖T^{±1}‖` is bounded), `Sp`-regular, recurrent (Poincaré) and where the
chart comparison holds, a return-time sequence turns the chart exponents of `Sp` into forward
rates of `T` (`HasRate`), so the filtration of `Sp` is the pullback of the forward Oseledets
filtration and its exponents and multiplicities are those of `T` at `x`
(`METData.match_filtration`).  These are symmetric because `T` preserves the nondegenerate
intersection form, bounded by the Hodge norm (`METData.exists_partner_var`). -/
theorem symm_of_met (hMET : METStatement) {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (Sp : Spectrum (g := g) (m := m) (κ := κ) A μ) (H : HodgeFrames A μ Sp) :
    ∀ i, Sp.χ (Fin.rev i) = -Sp.χ i ∧ Sp.k (Fin.rev i) = Sp.k i := by
  classical
  have hprob : IsProbabilityMeasure μ := hμ.2.1
  set τ : unitAreaLocus A ≃ᵐ unitAreaLocus A := MeasurableEquiv.smul (SL2.aSL 1) with hτdef
  have hτfun : (⇑τ : unitAreaLocus A → unitAreaLocus A) = fun y => SL2.aSL 1 • y := rfl
  have hτ : MeasurePreserving τ μ μ :=
    ⟨τ.measurable, Thm18.hinvR_of_affine (g := g) (κ := κ) μ hμ _⟩
  obtain ⟨D⟩ := hMET (unitAreaLocus A) μ τ hτ H.n H.T H.measurable_T H.det_T
    (integrable_logPlusNorm H.measurable_T H.bound)
    (integrable_logPlusNorm (measurable_inv_comp H.measurable_T) H.bound_inv)
  have hrec := ae_frequently_mem_nhds hτ
  have hΔ : ∀ᵐ x ∂μ, x ∈ D.Δ := by rw [ae_iff]; exact D.null_compl
  have hne : (ae μ).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero μ)
  obtain ⟨x, hxΔ, hfil, hch, hJx, hrx⟩ :=
    (hΔ.and (Sp.filtration.and (H.chart.and (H.det_J.and hrec)))).exists
  set e := chartAt (PeriodSpace (abelianPeriodDim g m)) (x : X) with he_def
  have he : e ∈ atlas (PeriodSpace (abelianPeriodDim g m)) X := chart_mem_atlas _ _
  have hxe : (x : X) ∈ e.source := mem_chart_source _ _
  obtain ⟨-, hE0, hElast, hEmono, hEdim, hErate⟩ := hfil e he hxe
  obtain ⟨π, U, Cc, hU, hxU, hπV, hπK, hcmp⟩ := hch e he hxe
  -- a return-time sequence
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  have hret : ∀ k : ℕ, ∃ n, k ≤ n ∧ τ^[n] x ∈ B k := fun k =>
    Filter.frequently_atTop.1 (hrx (B k) (hB.mem k)) k
  choose nseq hnge hnmem using hret
  have htend : Tendsto (fun k => τ^[nseq k] x) atTop (𝓝 x) := hB.tendsto hnmem
  have hnat : Tendsto nseq atTop atTop := tendsto_atTop_mono hnge tendsto_id
  have htR : Tendsto (fun k => (nseq k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hnat
  have htendX : Tendsto (fun k => SL2.aSL (nseq k : ℝ) • (x : X)) atTop (𝓝 (x : X)) := by
    have h := (continuous_subtypeVal.tendsto x).comp htend
    refine h.congr fun k => ?_
    simp only [Function.comp_apply, hτfun, iterate_aSL_one, coe_smul]
  have hevU : ∀ᶠ k in atTop, SL2.aSL (nseq k : ℝ) • (x : X) ∈ U :=
    htendX.eventually (hU.mem_nhds hxU)
  let Mk : ℕ → Matrix (Fin (abelianPeriodDim g m)) (Fin (abelianPeriodDim g m)) ℝ := fun k =>
    if h : SL2.aSL (nseq k : ℝ) • (x : X) ∈ U then Classical.choose ((hcmp _ h).1) else 0
  have hMk : ∀ᶠ k in atTop, SL2.aSL (nseq k : ℝ) • (x : X) ∈ U ∧
      IsCocycleMatrix e e (SL2.aSL (nseq k : ℝ)) (x : X) (Mk k) := by
    filter_upwards [hevU] with k hk
    refine ⟨hk, ?_⟩
    simp only [Mk, hk, ↓reduceDIte]
    exact Classical.choose_spec ((hcmp _ hk).1)
  -- the chart exponents are forward rates of the frame cocycle
  have hrate_of : ∀ (v : Fin (abelianPeriodDim g m) → ℝ) (χ' : ℝ), v ∈ Sp.V x e → π v ≠ 0 →
      HasForwardExponent A e (x : X) v χ' → HasRate τ H.T x (π v) χ' := by
    intro v χ' hv hπv hfe
    obtain ⟨r0, -, -, -, hr0⟩ := D.exists_rate hxΔ hπv
    have h1 := hfe (fun k => (nseq k : ℝ)) Mk htR htendX (hMk.mono fun k hk => hk.2)
    have hsub : Tendsto (fun k => Real.log (eucl (iter τ H.T (nseq k) x *ᵥ π v)) /
        (nseq k : ℝ)) atTop (𝓝 (D.lam x r0)) := hr0.comp hnat
    have hdiff : Tendsto (fun k => (Real.log (eucl (iter τ H.T (nseq k) x *ᵥ π v)) -
        Real.log (Metric.infDist ((Mk k).mulVec v) (relDirections A e (x : X) : Set _))) /
        (nseq k : ℝ)) atTop (𝓝 0) := by
      refine tendsto_div_of_bounded (B := |Real.log Cc|) ?_ htR
      filter_upwards [hMk] with k hk
      obtain ⟨c1, c2⟩ := (hcmp (nseq k) hk.1).2 (Mk k) hk.2 v hv hπv
      exact abs_log_sub_le Metric.infDist_nonneg (eucl_nonneg _) c1 c2
    have h2 := h1.add hdiff
    simp only [add_zero] at h2
    have h3 : χ' = D.lam x r0 := by
      refine tendsto_nhds_unique (h2.congr fun k => ?_) hsub
      rw [← add_div]; ring_nf
    rw [h3]; exact hr0
  -- `ℕ`-indexed filtration
  set p := Sp.p
  let Ee : ℕ → Submodule ℝ (Fin (abelianPeriodDim g m) → ℝ) := fun j =>
    if h : j ≤ p then Sp.E x e ⟨j, Nat.lt_succ_of_le h⟩ else Sp.V x e
  let ψ : ℕ → ℝ := fun j => if h : j < p then Sp.χ (Fin.rev ⟨j, h⟩) else 0
  let kk : ℕ → ℕ := fun j => if h : j < p then Sp.k (Fin.rev ⟨j, h⟩) else 1
  have hEe : ∀ j (h : j ≤ p), Ee j = Sp.E x e ⟨j, Nat.lt_succ_of_le h⟩ := fun j h => by
    simp only [Ee, h, ↓reduceDIte]
  have hψ' : ∀ j (h : j < p), ψ j = Sp.χ (Fin.rev ⟨j, h⟩) := fun j h => by
    simp only [ψ, h, ↓reduceDIte]
  have hkk' : ∀ j (h : j < p), kk j = Sp.k (Fin.rev ⟨j, h⟩) := fun j h => by
    simp only [kk, h, ↓reduceDIte]
  set K := Sp.V x e ⊓ relDirections A e (x : X)
  have hπK' : ∀ v ∈ Sp.V x e, π v = 0 ↔ v ∈ K := fun v hv =>
    ⟨fun h => ⟨hv, (hπK v hv).1 h⟩, fun h => (hπK v hv).2 h.2⟩
  have h0 : Ee 0 = K := by rw [hEe 0 (Nat.zero_le _)]; exact hE0
  have hp : Ee p = Sp.V x e := by rw [hEe p le_rfl]; exact hElast
  have hmono : ∀ a b, a ≤ b → b ≤ p → Ee a ≤ Ee b := fun a b hab hb => by
    rw [hEe a (hab.trans hb), hEe b hb]; exact hEmono (Fin.mk_le_mk.2 hab)
  have hEV : ∀ j ≤ p, Ee j ≤ Sp.V x e := fun j hj => hp ▸ hmono j p hj le_rfl
  have hdim : ∀ j < p, Module.finrank ℝ (Ee (j + 1)) = Module.finrank ℝ (Ee j) + kk j :=
    fun j hj => by
      rw [hEe (j + 1) hj, hEe j hj.le, hkk' j hj]
      exact hEdim ⟨j, hj⟩
  have hkkpos : ∀ j < p, 1 ≤ kk j := fun j hj => by rw [hkk' j hj]; exact Sp.k_pos _
  have hψmono : ∀ a b, a < b → b < p → ψ a < ψ b := fun a b hab hb => by
    rw [hψ' a (hab.trans hb), hψ' b hb]
    exact Sp.χ_anti (Fin.rev_lt_rev.2 (Fin.mk_lt_mk.2 hab))
  have hrate : ∀ j < p, ∀ v ∈ Ee (j + 1), v ∉ Ee j → HasRate τ H.T x (π v) (ψ j) := by
    intro j hj v hv1 hv0
    have hv : v ∈ Sp.V x e := hEV (j + 1) hj hv1
    have hπv : π v ≠ 0 := fun h => hv0 (hmono 0 j (Nat.zero_le _) hj.le (h0 ▸ (hπK' v hv).1 h))
    rw [hψ' j hj]
    refine hrate_of v _ hv hπv (hErate ⟨j, hj⟩ v ?_ ?_)
    · rw [hEe (j + 1) hj] at hv1; exact hv1
    · rw [hEe j hj.le] at hv0; exact hv0
  obtain ⟨hmatch1, hmatch2⟩ := D.match_filtration hxΔ (Sp.V x e) K π hπV hπK' inf_le_left p Ee ψ
    kk h0 hp hmono hdim hkkpos hψmono hrate
  -- partners
  have hsymp : ∀ y, (H.T y)ᵀ * H.J (τ y) * H.T y = H.J y := H.symp
  have partner : ∀ i : Fin p, ∃ i' : Fin p, Sp.χ i' = -Sp.χ i ∧ Sp.k i ≤ Sp.k i' := by
    intro i
    obtain ⟨r, hr, hlr, hkr⟩ := hmatch1 (Fin.rev i) (Fin.rev i).2
    obtain ⟨r', hr', hl', hk'⟩ :=
      D.exists_partner_var H.det_T H.J hsymp H.CJ H.form_le hxΔ hJx hr
    obtain ⟨j', hj', hψj'⟩ := hmatch2 r' hr'
    obtain ⟨r'', hr'', hl'', hk''⟩ := hmatch1 j' hj'
    have hrr : r'' = r' := D.lam_injOn hxΔ hr'' hr' (by rw [hl'', hψj'])
    rw [hψ' _ (Fin.rev i).2] at hlr
    simp only [Fin.eta, Fin.rev_rev] at hlr
    refine ⟨Fin.rev ⟨j', hj'⟩, ?_, ?_⟩
    · rw [← hψ' j' hj', hψj', hl', hlr]
    · have e1 : Sp.k i = Module.finrank ℝ (D.W x r) := by
        rw [hkr, hkk' _ (Fin.rev i).2]; simp only [Fin.eta, Fin.rev_rev]
      have e2 : Sp.k (Fin.rev ⟨j', hj'⟩) = Module.finrank ℝ (D.W x r') := by
        rw [← hkk' j' hj', ← hk'', hrr]
      rw [e1, e2]; exact hk'
  -- the symmetric spectrum
  have hneg : StrictMono fun i => -Sp.χ i := fun a b hab => neg_lt_neg (Sp.χ_anti hab)
  have hg : StrictMono fun i : Fin p => Sp.χ (Fin.rev i) :=
    fun a b hab => Sp.χ_anti (Fin.rev_lt_rev.2 hab)
  have hrange : Set.range (fun i => -Sp.χ i) = Set.range (fun i : Fin p => Sp.χ (Fin.rev i)) := by
    ext t
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨i', h1, -⟩ := partner i
      exact ⟨Fin.rev i', by simp only [Fin.rev_rev, h1]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨i', h1, -⟩ := partner (Fin.rev i)
      exact ⟨i', by simp only [h1, neg_neg]⟩
  have heq := (StrictMono.range_inj_of_wellFoundedLT hneg hg).1 hrange
  have hsymm : ∀ i, Sp.χ (Fin.rev i) = -Sp.χ i := fun i => (congr_fun heq i).symm
  have hkle : ∀ i, Sp.k i ≤ Sp.k (Fin.rev i) := fun i => by
    obtain ⟨i', h1, h2⟩ := partner i
    have : i' = Fin.rev i := Sp.χ_anti.injective (by rw [h1, hsymm])
    exact this ▸ h2
  refine fun i => ⟨hsymm i, le_antisymm ?_ (hkle i)⟩
  have := hkle (Fin.rev i)
  rwa [Fin.rev_rev] at this

/-- **`KZ.InputsX` without the field `symm`**: the inputs of Theorem 1.11 when the multiplicative
ergodic theorem is taken in the form `Ruelle79.METStatement`.  `symm` is derived
(`symm_of_met`); in its place come the frame data `hodge : HodgeFrames` ((G)/(D) fields, see
there).  `spec`, `top`, `block` are as in `KZ.InputsX`. -/
structure InputsR (A : X → ℝ) [hS : IsAbelianStratum g κ A] (μ : Measure (unitAreaLocus A))
    where
  /-- the multiplicative ergodic theorem in the chart formulation -/
  spec : Spectrum (g := g) (m := m) (κ := κ) A μ
  /-- the largest exponent is `1`, with multiplicity one -/
  top : ∃ h : 0 < spec.p, spec.χ ⟨0, h⟩ = 1 ∧ spec.k ⟨0, h⟩ = 1
  /-- the data of Sections 3.2–3.4 for every exponent on the balanced space -/
  block : ∀ i, 0 < spec.χ i → spec.χ i < 1 →
    ∃ N m' : ℕ, Nonempty (SimplicityData (unitAreaLocus A) N m' (spec.k i))
  /-- the Kontsevich–Zorich cocycle in Hodge-orthonormal frames (`HodgeFrames`) -/
  hodge : HodgeFrames A μ spec

/-- `KZ.InputsR` gives `KZ.InputsX`, with `symm` from `Ruelle79.METStatement`. -/
def InputsR.toInputsX (hMET : METStatement) {μ : Measure (unitAreaLocus A)}
    (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (H : InputsR (g := g) (m := m) (κ := κ) A μ) : InputsX (g := g) (m := m) (κ := κ) A μ where
  spec := H.spec
  top := H.top
  symm := symm_of_met hMET hμ H.spec H.hodge
  block := H.block

/-- `KZ.InputsR` gives `KZ.Inputs` (`symm` from `METStatement`, `nonzero` from [Fi17]). -/
def InputsR.toInputs (hMET : METStatement) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    {μ : Measure (unitAreaLocus A)} (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (H : InputsR (g := g) (m := m) (κ := κ) A μ) : Inputs (g := g) (m := m) (κ := κ) A μ :=
  (H.toInputsX hMET hμ).toInputs hg hκ hμ herg

/-- **Theorem 1.11 from `KZ.InputsR`** and the multiplicative ergodic theorem of [Ru79]. -/
theorem kz_simple_of_met (hMET : METStatement) (hg : 2 ≤ g) (hκ : ∀ i, 1 ≤ κ i)
    {μ : Measure (unitAreaLocus A)} (hμ : IsAffineInvariantMeasure (abelianPeriodDim g m) A μ)
    (herg : ErgodicSMul SL(2, ℝ) (unitAreaLocus A) μ)
    (H : InputsR (g := g) (m := m) (κ := κ) A μ) :
    SimpleSpectrum (g := g) (m := m) (κ := κ) A μ :=
  kz_simple μ (H.toInputs hMET hg hκ hμ herg)

end KZ

end RationalBilliards
