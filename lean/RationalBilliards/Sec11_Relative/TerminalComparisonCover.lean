/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec07_Leaves.ComponentConsequences

/-!
# The terminal comparison on the marked cover

Paper: "The computed terminal points belong to a common enlarged chart, by interpolation, using
`dTy' = Ω(x,y')Y₂ + o(1)` from subunit balanced growth with its relative shears" (tex 4806–4808);
"in any limit where the parameters converge, the terminal points are related by the limit of
`a_{-log Ω(x,y')} R_{Γ_j(Hx/d)}`" (tex 4813–4815).

Closeness of the developed rows of two points says nothing about the points.  The argument proved
here: the two *earlier* points lie in one conical period box (`ConeBox`), so they are joined there
by the path that interpolates their rows; `a_t` and a deck transformation carry this path to a path
that starts in a compact set and along which the developed rows stay close to their first value;
the developing map is a local homeomorphism, so such a path stays near its first point.

* `uniform_continuation`: for a local homeomorphism `f` and a compact `Q`, a path that starts in `Q`
  and along which `f` moves by less than `δ(Q, N)` stays `N`-close to its first point;
* `ConeBox`: a conical period box at a point of the cover;
* `ConeBox.path`: the path from `a_q R_w p₀` to a point `σ(u', y')` of the box, with its rows;
* `terminal_near`: **the terminal comparison**: if `γ a_t p₀` is in a compact set of complete
  points, `(q, z)` is in a compact set, and the terminal errors `e^t ρ_γ(u' - x - e^{-t}z)`,
  `e^{-t} ρ_γ(y' - e^{-q} y)` are at most `δ`, then `a_q R_z (γ a_t p₀)` and `γ a_t p₀'` are
  `N`-close.
-/

open Set Filter Topology Metric
open scoped MatrixGroups

namespace RationalBilliards
namespace Sat10Rel

/-- **Uniform continuation**: over a compact set of first points, a path whose image under a local
homeomorphism moves little stays close to its first point -/
theorem uniform_continuation {E F : Type*} [TopologicalSpace E] [T2Space E] [PseudoMetricSpace F]
    {f : E → F} (hf : IsLocalHomeomorph f) {Q : Set E} (hQ : IsCompact Q) {N : Set (E × E)}
    (hN : IsOpen N) (hNd : ∀ q ∈ Q, (q, q) ∈ N) :
    ∃ δ > 0, ∀ c : unitInterval → E, Continuous c → c 0 ∈ Q →
      (∀ s, dist (f (c s)) (f (c 0)) < δ) → ∀ s, (c 0, c s) ∈ N := by
  have key : ∀ q ∈ Q, ∃ r > 0, ∃ V : Set E, IsOpen V ∧ q ∈ V ∧ ∀ c : unitInterval → E,
      Continuous c → c 0 ∈ V → (∀ s, dist (f (c s)) (f (c 0)) < r) → ∀ s, (c 0, c s) ∈ N := by
    intro q hq
    obtain ⟨e, hqe, he⟩ := hf q
    have h1 : N ∈ 𝓝 (q, q) := hN.mem_nhds (hNd q hq)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at h1
    obtain ⟨t1, ht1, t2, ht2, h12⟩ := h1
    obtain ⟨O, hOs, hOo, hqO⟩ := mem_nhds_iff.1
      (Filter.inter_mem (Filter.inter_mem ht1 ht2) (e.open_source.mem_nhds hqe))
    have hOe : O ⊆ e.source := fun x hx => (hOs hx).2
    have himo : IsOpen (e '' O) := e.isOpen_image_of_subset_source hOo hOe
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 himo (e q) ⟨q, hqO, rfl⟩
    refine ⟨r / 2, by positivity, O ∩ f ⁻¹' ball (f q) (r / 2),
      hOo.inter (isOpen_ball.preimage hf.continuous), ⟨hqO, by simp [hr]⟩, ?_⟩
    intro c hc h0 hs
    have hin : ∀ s, f (c s) ∈ e '' O := fun s => hball <| by
      rw [mem_ball, ← he]
      calc dist (f (c s)) (f q) ≤ dist (f (c s)) (f (c 0)) + dist (f (c 0)) (f q) :=
            dist_triangle _ _ _
        _ < r / 2 + r / 2 := add_lt_add (hs s) h0.2
        _ = r := by ring
    have hsec : ∀ y ∈ e '' O, e.symm y ∈ O ∧ f (e.symm y) = y := by
      rintro _ ⟨x, hx, rfl⟩
      rw [e.left_inv (hOe hx)]
      exact ⟨hx, by rw [he]⟩
    have hsub : e '' O ⊆ e.target := by
      rintro _ ⟨x, hx, rfl⟩
      exact e.map_source (hOe hx)
    have hg : Continuous fun s => e.symm (f (c s)) :=
      e.continuousOn_symm.comp_continuous (hf.continuous.comp hc) fun s => hsub (hin s)
    have heq := (T2Space.isSeparatedMap f).eq_of_comp_eq hf.isLocallyInjective hc hg
      (funext fun s => (hsec _ (hin s)).2.symm) 0
      (by simp only [he]; exact (e.left_inv (hOe h0.1)).symm)
    intro s
    have hsO : c s ∈ O := by
      rw [heq]
      exact (hsec _ (hin s)).1
    exact h12 ⟨(hOs h0.1).1.1, (hOs hsO).1.2⟩
  choose! r hr V hVo hqV hV using key
  obtain ⟨T, hT⟩ := hQ.elim_nhds_subcover' (fun q _ => V q)
    fun q hq => (hVo q hq).mem_nhds (hqV q hq)
  rcases T.eq_empty_or_nonempty with rfl | hne
  · refine ⟨1, one_pos, fun c _ h0 _ => ?_⟩
    have := hT h0
    simp at this
  · refine ⟨T.inf' hne fun q => r q, (Finset.lt_inf'_iff _).2 fun q _ => hr q q.2,
      fun c hc h0 hs => ?_⟩
    obtain ⟨q, hqT, hq⟩ := mem_iUnion₂.1 (hT h0)
    exact hV q q.2 c hc hq fun s => (hs s).trans_le (Finset.inf'_le _ hqT)

section Cover

open Dynamics Moduli Thm18

variable {g : ℕ} {m : ℕ} {κ : Fin m → ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
  [LocallyCompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [ChartedSpace (PeriodSpace (abelianPeriodDim g m)) X]
  [MulAction SL(2, ℝ) X] [MulAction {r : ℝ // 0 < r} X] {A : X → ℝ}
  [hS : IsAbelianStratum g κ A] {μ : MeasureTheory.Measure (unitAreaLocus A)}
  {G : Cover (g := g) (κ := κ) μ}

/-- **A conical period box at a point `p` of the cover** (G; "Local charts below are restrictions of
conical period charts", tex 2187–2188): near the rows of `p`, a continuous map `σ` that assigns to a
pair `(u, v)` of rows the point with rows `(u / Ω(u, v), v)` ("divide by the pairing with `y'`", tex
4787)

Classes: `cont, pos, dev, base` (G). -/
structure ConeBox (G : Cover (g := g) (κ := κ) μ) (p : G.Mt) (r : ℝ)
    (σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt) : Prop where
  cont : ContinuousOn σ (ball (G.dev p).1 r ×ˢ ball (G.dev p).2 r)
  pos : ∀ w ∈ ball (G.dev p).1 r ×ˢ ball (G.dev p).2 r, 0 < G.V.Ωf w.1 w.2
  dev : ∀ w ∈ ball (G.dev p).1 r ×ˢ ball (G.dev p).2 r,
    G.dev (σ w) = ((G.V.Ωf w.1 w.2)⁻¹ • w.1, w.2)
  base : σ (G.dev p) = p

lemma seg_mem_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x a b : E} {r : ℝ}
    (ha : a ∈ ball x r) (hb : b ∈ ball x r) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    a + s • (b - a) ∈ ball x r :=
  (convex_ball x r).add_smul_sub_mem ha hb ⟨h0, h1⟩

/-- **the point `a_q R_w p` is in the box**, at the rows `(x + w, e^{-q} y)` -/
theorem ConeBox.trans {p : G.Mt} {r : ℝ} {σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt}
    (h : ConeBox G p r σ) (hp : G.comp p ∈ G.completeC) {q : ℝ} {w : Fin G.V.dV → ℝ}
    (hw : w ∈ G.V.K) (hwr : ‖w‖ < r) (hqr : |Real.exp (-q) - 1| * ‖(G.dev p).2‖ < r) :
    σ ((G.dev p).1 + w, Real.exp (-q) • (G.dev p).2) = SL2.aSL q • G.Rw w p := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hwr
  -- the path `s ↦ a_{q(s)} R_{sw} p`, `e^{-q(s)} = 1 + s (e^{-q} - 1)`
  have hl : ∀ s : unitInterval, 0 < 1 + (s : ℝ) * (Real.exp (-q) - 1) := fun s => by
    have h0 := s.2.1
    have h1 := s.2.2
    have h2 := Real.exp_pos (-q)
    rcases h1.eq_or_lt with h | h
    · rw [h]; linarith
    · nlinarith [mul_nonneg h0 h2.le]
  let c₁ : unitInterval → G.Mt := fun s =>
    SL2.aSL (-Real.log (1 + (s : ℝ) * (Real.exp (-q) - 1))) • G.Rw ((s : ℝ) • w) p
  let W : unitInterval → (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) := fun s =>
    ((G.dev p).1 + (s : ℝ) • w, (1 + (s : ℝ) * (Real.exp (-q) - 1)) • (G.dev p).2)
  have hW : ∀ s, W s ∈ ball (G.dev p).1 r ×ˢ ball (G.dev p).2 r := fun s => by
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt hwr
    · have h1 : (1 + (s : ℝ) * (Real.exp (-q) - 1)) • (G.dev p).2 - (G.dev p).2 =
          ((s : ℝ) * (Real.exp (-q) - 1)) • (G.dev p).2 := by
        rw [add_smul, one_smul, add_sub_cancel_left]
      rw [mem_ball, dist_eq_norm]
      change ‖(1 + (s : ℝ) * (Real.exp (-q) - 1)) • (G.dev p).2 - (G.dev p).2‖ < r
      rw [h1, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg s.2.1, mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) s.2.2).trans_lt hqr
  have hc₁ : Continuous c₁ := by
    have h1 : Continuous fun s : unitInterval => G.Rw ((s : ℝ) • w) p :=
      (Sat8.R_cont G).comp_continuous (f := fun s : unitInterval => ((s : ℝ) • w, p))
        (by fun_prop) fun s => ⟨G.V.K.smul_mem _ hw, hp⟩
    have h2 : Continuous fun s : unitInterval =>
        SL2.aSL (-Real.log (1 + (s : ℝ) * (Real.exp (-q) - 1))) :=
      SL2.continuous_aSL.comp ((Continuous.log (by fun_prop) fun s => (hl s).ne').neg)
    exact G.act_cont.comp (h2.prodMk h1)
  have hc₂ : Continuous fun s => σ (W s) :=
    h.cont.comp_continuous (by fun_prop) hW
  let D : G.Mt → {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1} :=
    fun p => ⟨G.dev p, G.dev_area p⟩
  have hD : IsLocalHomeomorph D := G.dev_local
  have hdev : ∀ s, G.dev (c₁ s) = G.dev (σ (W s)) := fun s => by
    have hΩ : G.V.Ωf (W s).1 (W s).2 = 1 + (s : ℝ) * (Real.exp (-q) - 1) := by
      change G.V.Ωf ((G.dev p).1 + (s : ℝ) • w)
        ((1 + (s : ℝ) * (Real.exp (-q) - 1)) • (G.dev p).2) = _
      rw [map_add, LinearMap.add_apply, (G.V.mem_K_iff _).1 (G.V.K.smul_mem _ hw), add_zero,
        map_smul, G.dev_area, smul_eq_mul, mul_one]
    rw [h.dev _ (hW s), hΩ, G.dev_aSL, (G.Rw_spec hp (G.V.K.smul_mem _ hw)).2, Real.exp_neg,
      Real.exp_log (hl s), neg_neg, Real.exp_log (hl s)]
  have h0 : c₁ 0 = σ (W 0) := by
    have h1 : W 0 = G.dev p := by
      simp [W]
    rw [h1, h.base]
    have h2 : G.Rw ((0 : ℝ) • w) p = p := by
      refine G.eq_of_dev_fst_eq hp (G.Rw_spec hp (G.V.K.smul_mem _ hw)).1 ?_
      rw [(G.Rw_spec hp (G.V.K.smul_mem _ hw)).2, zero_smul, add_zero]
    change SL2.aSL (-Real.log (1 + (0 : ℝ) * (Real.exp (-q) - 1))) • G.Rw ((0 : ℝ) • w) p = p
    rw [h2, zero_mul, add_zero, Real.log_one, neg_zero, SL2.aSL_zero, one_smul]
  have heq := (T2Space.isSeparatedMap D).eq_of_comp_eq hD.isLocallyInjective hc₁ hc₂
    (funext fun s => Subtype.ext (hdev s)) 0 h0
  have h1 := congrFun heq 1
  have h2 : W 1 = ((G.dev p).1 + w, Real.exp (-q) • (G.dev p).2) := by
    simp [W]
  rw [h2] at h1
  rw [← h1]
  change SL2.aSL (-Real.log (1 + (1 : ℝ) * (Real.exp (-q) - 1))) • G.Rw ((1 : ℝ) • w) p = _
  rw [one_smul, one_mul, add_sub_cancel, Real.log_exp, neg_neg]

/-- the rows along the terminal path: `F((q, z), p, s, (a, b)) = (X_s / Ω(X_s, Y_s), Y_s)` with
`X_s = X + z + s a`, `Y_s = e^{-q} Y + s b`, `(X, Y)` the rows of `p` -/
noncomputable def pathRows (G : Cover (g := g) (κ := κ) μ)
    (k : ((ℝ × (Fin G.V.dV → ℝ)) × G.Mt) × unitInterval)
    (e : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)) : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) :=
  ((G.V.Ωf ((G.dev k.1.2).1 + k.1.1.2 + (k.2 : ℝ) • e.1)
      (Real.exp (-k.1.1.1) • (G.dev k.1.2).2 + (k.2 : ℝ) • e.2))⁻¹ •
      ((G.dev k.1.2).1 + k.1.1.2 + (k.2 : ℝ) • e.1),
    Real.exp (-k.1.1.1) • (G.dev k.1.2).2 + (k.2 : ℝ) • e.2)

/-- **the rows along the terminal path are uniformly close to the first ones** when the two errors
are small, over compact sets -/
theorem pathRows_close (G : Cover (g := g) (κ := κ) μ) {Q₀ : Set G.Mt} (hQ₀ : IsCompact Q₀)
    {B : Set (ℝ × (Fin G.V.dV → ℝ))} (hB : IsCompact B) (hBK : ∀ b ∈ B, b.2 ∈ G.V.K) {δ₁ : ℝ}
    (hδ₁ : 0 < δ₁) :
    ∃ δ > 0, ∀ e : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ), ‖e.1‖ ≤ δ → ‖e.2‖ ≤ δ →
      ∀ b ∈ B, ∀ p ∈ Q₀, ∀ s : unitInterval,
        dist (pathRows G ((b, p), s) e) (pathRows G ((b, p), 0) e) < δ₁ := by
  have hcΩ := Sat7.continuous_Ωf G.V
  have hK : IsCompact ((B ×ˢ Q₀) ×ˢ (univ : Set unitInterval)) := (hB.prod hQ₀).prod isCompact_univ
  have hcd := G.dev_cont
  have key : ∀ᶠ e : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) in 𝓝 0,
      ∀ k ∈ (B ×ˢ Q₀) ×ˢ (univ : Set unitInterval),
        dist (pathRows G k e) (pathRows G (k.1, 0) e) < δ₁ := by
    refine hK.eventually_forall_of_forall_eventually fun k hk => ?_
    have h1 : ∀ s : unitInterval, G.V.Ωf ((G.dev k.1.2).1 + k.1.1.2 + (s : ℝ) •
        (0 : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)).1)
        (Real.exp (-k.1.1.1) • (G.dev k.1.2).2 + (s : ℝ) •
          (0 : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)).2) = Real.exp (-k.1.1.1) := fun s => by
      rw [Prod.fst_zero, Prod.snd_zero, smul_zero, add_zero, add_zero, map_add,
        LinearMap.add_apply, (G.V.mem_K_iff _).1 (hBK _ hk.1.1), add_zero, map_smul, G.dev_area,
        smul_eq_mul, mul_one]
    have hct : ∀ f : ((Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)) ×
        (((ℝ × (Fin G.V.dV → ℝ)) × G.Mt) × unitInterval) → unitInterval, Continuous f →
        ContinuousAt (fun q : ((Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)) ×
          (((ℝ × (Fin G.V.dV → ℝ)) × G.Mt) × unitInterval) =>
            pathRows G (q.2.1, f q) q.1) (0, k) := fun f hf => by
      have ha : Continuous fun q : ((Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)) ×
          (((ℝ × (Fin G.V.dV → ℝ)) × G.Mt) × unitInterval) =>
          (G.dev q.2.1.2).1 + q.2.1.1.2 + (f q : ℝ) • q.1.1 := by fun_prop
      have hb : Continuous fun q : ((Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ)) ×
          (((ℝ × (Fin G.V.dV → ℝ)) × G.Mt) × unitInterval) =>
          Real.exp (-q.2.1.1.1) • (G.dev q.2.1.2).2 + (f q : ℝ) • q.1.2 := by fun_prop
      have hΩ := hcΩ.comp (ha.prodMk hb)
      refine ContinuousAt.prodMk (ContinuousAt.smul (ContinuousAt.inv₀ hΩ.continuousAt ?_)
        ha.continuousAt) hb.continuousAt
      change G.V.Ωf _ _ ≠ 0
      rw [h1]
      exact (Real.exp_pos _).ne'
    have hc := (hct (fun q => q.2.2) (by fun_prop)).dist (hct (fun _ => 0) continuous_const)
    refine hc.eventually_lt continuousAt_const ?_
    have h2 : pathRows G (k.1, k.2) 0 = pathRows G (k.1, 0) 0 := by
      simp only [pathRows, h1]
      simp
    change dist (pathRows G (k.1, k.2) 0) (pathRows G (k.1, 0) 0) < δ₁
    rw [h2, dist_self]
    exact hδ₁
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 key
  refine ⟨δ / 2, by positivity, fun e h1 h2 b hb' p hp s => ?_⟩
  refine hb e ?_ ((b, p), s) ⟨⟨hb', hp⟩, mem_univ _⟩
  rw [mem_ball_zero_iff, Prod.norm_def]
  exact (max_le h1 h2).trans_lt (by linarith)

/-- **The terminal comparison** (tex 4785–4815), see the module docstring.  `p₀` is the earlier
source with rows `(x, y)`, `p₀' = σ(u', y')` the earlier partner in the same conical box, `u'` its
first row before the division by the pairing (`u' = x + v_C + v_Q`, tex 4787); `γ a_t p₀` is the
terminal source in the compact set `Q₀`, `(q, z)` the parameter `(-log Ω(x, y'), Γ_j(Hx/d))` -/
theorem terminal_near (G : Cover (g := g) (κ := κ) μ) {Q₀ : Set G.Mt} (hQ₀ : IsCompact Q₀)
    (hQc : ∀ p ∈ Q₀, G.comp p ∈ G.completeC)
    {B : Set (ℝ × (Fin G.V.dV → ℝ))} (hB : IsCompact B) (hBK : ∀ b ∈ B, b.2 ∈ G.V.K)
    {N : Set (G.Mt × G.Mt)} (hN : IsOpen N) (hNd : ∀ p, (p, p) ∈ N) :
    ∃ δ > 0, ∀ (t : ℝ) (p₀ : G.Mt) (r : ℝ) (σ : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) → G.Mt)
      (γ : G.Γ) (q : ℝ) (z u' y' : Fin G.V.dV → ℝ), ConeBox G p₀ r σ →
      G.comp p₀ ∈ G.completeC → γ • SL2.aSL t • p₀ ∈ Q₀ → (q, z) ∈ B →
      ‖Real.exp (-t) • z‖ < r → |Real.exp (-q) - 1| * ‖(G.dev p₀).2‖ < r →
      u' ∈ ball (G.dev p₀).1 r → y' ∈ ball (G.dev p₀).2 r →
      ‖Real.exp t • G.ρ γ (u' - ((G.dev p₀).1 + Real.exp (-t) • z))‖ ≤ δ →
      ‖Real.exp (-t) • G.ρ γ (y' - Real.exp (-q) • (G.dev p₀).2)‖ ≤ δ →
      (SL2.aSL q • G.Rw z (γ • SL2.aSL t • p₀), γ • SL2.aSL t • σ (u', y')) ∈ N := by
  let D : G.Mt → {q : (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) // G.V.Ωf q.1 q.2 = 1} :=
    fun p => ⟨G.dev p, G.dev_area p⟩
  have hD : IsLocalHomeomorph D := G.dev_local
  have hK₁ : IsCompact ((fun k : (ℝ × (Fin G.V.dV → ℝ)) × G.Mt =>
      SL2.aSL k.1.1 • G.Rw k.1.2 k.2) '' (B ×ˢ Q₀)) := by
    refine (hB.prod hQ₀).image_of_continuousOn ?_
    have h1 : ContinuousOn (fun k : (ℝ × (Fin G.V.dV → ℝ)) × G.Mt => G.Rw k.1.2 k.2)
        (B ×ˢ Q₀) :=
      (Sat8.R_cont G).comp (f := fun k : (ℝ × (Fin G.V.dV → ℝ)) × G.Mt => (k.1.2, k.2))
        (by fun_prop) fun k hk => ⟨hBK _ hk.1, hQc _ hk.2⟩
    exact G.act_cont.comp_continuousOn
      ((SL2.continuous_aSL.comp (by fun_prop)).continuousOn.prodMk h1)
  obtain ⟨δ₁, hδ₁, hcont⟩ := uniform_continuation hD hK₁ hN fun q _ => hNd q
  obtain ⟨δ, hδ, hcl⟩ := pathRows_close G hQ₀ hB hBK hδ₁
  refine ⟨δ, hδ, ?_⟩
  intro t p₀ r σ γ q z u' y' hbox hp hγQ hqz hzr hqr hu hy h1 h2
  have hzK : z ∈ G.V.K := hBK _ hqz
  set w : Fin G.V.dV → ℝ := Real.exp (-t) • z with hw
  have hwK : w ∈ G.V.K := G.V.K.smul_mem _ hzK
  have htw : Real.exp t • w = z := by
    rw [hw, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hst := hbox.trans hp hwK hzr hqr
  have hx0 : (G.dev p₀).1 + w ∈ ball (G.dev p₀).1 r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hzr
  have hy0 : Real.exp (-q) • (G.dev p₀).2 ∈ ball (G.dev p₀).2 r := by
    have h3 : Real.exp (-q) • (G.dev p₀).2 - (G.dev p₀).2 =
        (Real.exp (-q) - 1) • (G.dev p₀).2 := by rw [sub_smul, one_smul]
    rw [mem_ball, dist_eq_norm, h3, norm_smul, Real.norm_eq_abs]
    exact hqr
  let W : unitInterval → (Fin G.V.dV → ℝ) × (Fin G.V.dV → ℝ) := fun s =>
    ((G.dev p₀).1 + w + (s : ℝ) • (u' - ((G.dev p₀).1 + w)),
      Real.exp (-q) • (G.dev p₀).2 + (s : ℝ) • (y' - Real.exp (-q) • (G.dev p₀).2))
  have hW : ∀ s, W s ∈ ball (G.dev p₀).1 r ×ˢ ball (G.dev p₀).2 r := fun s =>
    ⟨seg_mem_ball hx0 hu s.2.1 s.2.2, seg_mem_ball hy0 hy s.2.1 s.2.2⟩
  let c : unitInterval → G.Mt := fun s => γ • SL2.aSL t • σ (W s)
  have hc : Continuous c := (G.deck_cont γ).comp ((G.continuous_smul_const _).comp
    (hbox.cont.comp_continuous (by fun_prop) hW))
  have hpt : G.comp (SL2.aSL t • p₀) ∈ G.completeC := by
    rw [G.comp_a]; exact G.complete_τa t _ hp
  have hc0 : c 0 = SL2.aSL q • G.Rw z (γ • SL2.aSL t • p₀) := by
    have h3 : W 0 = ((G.dev p₀).1 + w, Real.exp (-q) • (G.dev p₀).2) := by simp [W]
    change γ • SL2.aSL t • σ (W 0) = _
    rw [h3, hst, G.Rw_deck (Sat8.deckPermutes G) hpt (hQc _ hγQ) hzK, ← htw, G.Rw_aSL hp hwK,
      ← G.deck_comm, smul_smul, smul_smul (SL2.aSL q), SL2.aSL_mul, SL2.aSL_mul, add_comm]
  have hc1 : c 1 = γ • SL2.aSL t • σ (u', y') := by
    have h3 : W 1 = (u', y') := by simp [W]
    change γ • SL2.aSL t • σ (W 1) = _
    rw [h3]
  have hdev : ∀ s, G.dev (c s) = pathRows G (((q, z), γ • SL2.aSL t • p₀), s)
      (Real.exp t • G.ρ γ (u' - ((G.dev p₀).1 + w)),
        Real.exp (-t) • G.ρ γ (y' - Real.exp (-q) • (G.dev p₀).2)) := fun s => by
    have hz' : z = Real.exp t • G.ρ γ w := by rw [G.ρ_K γ w hwK, htw]
    have e1 : (G.dev (γ • SL2.aSL t • p₀)).1 + z +
        (s : ℝ) • Real.exp t • G.ρ γ (u' - ((G.dev p₀).1 + w)) =
          Real.exp t • G.ρ γ (W s).1 := by
      rw [G.dev_deck, G.dev_aSL, hz']
      change G.ρ γ (Real.exp t • (G.dev p₀).1) + _ + _ = Real.exp t • G.ρ γ
        ((G.dev p₀).1 + w + (s : ℝ) • (u' - ((G.dev p₀).1 + w)))
      rw [map_smul, map_add (G.ρ γ) _ ((s : ℝ) • _), map_add, map_smul (G.ρ γ) (s : ℝ),
        smul_add, smul_add, smul_comm (s : ℝ)]
    have e2 : Real.exp (-q) • (G.dev (γ • SL2.aSL t • p₀)).2 +
        (s : ℝ) • Real.exp (-t) • G.ρ γ (y' - Real.exp (-q) • (G.dev p₀).2) =
          Real.exp (-t) • G.ρ γ (W s).2 := by
      rw [G.dev_deck, G.dev_aSL]
      change Real.exp (-q) • G.ρ γ (Real.exp (-t) • (G.dev p₀).2) + _ = Real.exp (-t) • G.ρ γ
        (Real.exp (-q) • (G.dev p₀).2 + (s : ℝ) • (y' - Real.exp (-q) • (G.dev p₀).2))
      rw [map_smul, map_add, map_smul, map_smul (G.ρ γ) (s : ℝ), smul_add, smul_comm (s : ℝ),
        smul_comm (Real.exp (-q))]
    have e3 : G.V.Ωf (Real.exp t • G.ρ γ (W s).1) (Real.exp (-t) • G.ρ γ (W s).2) =
        G.V.Ωf (W s).1 (W s).2 := by
      rw [map_smul, map_smul, LinearMap.smul_apply, G.ρ_symp, smul_smul, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_smul]
    change G.dev (γ • SL2.aSL t • σ (W s)) = _
    simp only [pathRows]
    rw [e1, e2, e3, G.dev_deck, G.dev_aSL, hbox.dev _ (hW s)]
    refine Prod.ext ?_ ?_
    · change G.ρ γ (Real.exp t • (G.V.Ωf (W s).1 (W s).2)⁻¹ • (W s).1) = _
      rw [map_smul, map_smul, smul_comm]
    · change G.ρ γ (Real.exp (-t) • (W s).2) = _
      rw [map_smul]
  rw [← hc0, ← hc1]
  refine hcont c hc ?_ ?_ 1
  · rw [hc0]
    exact ⟨((q, z), γ • SL2.aSL t • p₀), ⟨hqz, hγQ⟩, rfl⟩
  · intro s
    rw [Subtype.dist_eq]
    change dist (G.dev (c s)) (G.dev (c 0)) < δ₁
    rw [hdev, hdev]
    exact hcl (Real.exp t • G.ρ γ (u' - ((G.dev p₀).1 + w)),
      Real.exp (-t) • G.ρ γ (y' - Real.exp (-q) • (G.dev p₀).2)) h1 h2 (q, z) hqz
      (γ • SL2.aSL t • p₀) hγQ s

end Cover

end Sat10Rel
end RationalBilliards
