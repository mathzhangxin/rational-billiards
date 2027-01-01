/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Sec13_MarkedPoints.ClosedRelation
import RationalBilliards.Sec14_Billiards.SaddlesDegenerating

/-!
# Saddle connections of bounded length converge, different ones to different ones

For the step "Continuity" of the count of saddle connections (the analogue of tex 5394–5405, with
cylinders replaced by saddle connections).  Structures `a n → a₀` on one surface.

* `Close`: a saddle connection of `a n` whose arc and holonomy are close to those of a saddle
  connection of `a₀`;
* `exists_unique_nhds`: for large `n` at most one saddle connection of `a n` is close to a given one
  of `a₀`;
* `exists_limit_saddle`: a sequence of saddle connections of bounded length that does not degenerate
  is close to one saddle connection of `a₀`;
* `finite_saddles`: a marked translation surface has finitely many saddle connections of bounded
  length, if their lengths are bounded below;
* `saddles_upper`: the conclusion, along an ultrafilter without degenerating sequences.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt
namespace SaddleLimits

open Moduli Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

set_option linter.unusedSectionVars false

/-- (D) the time change -/
local notation "θ" => Real.smoothTransition

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}
  {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}
  {α β : TranslationStructure S₀ p₀ κ}

/-- (D) a parametrization of `D` with holonomy `D.vec` -/
noncomputable def par (D : Saddle α) : ℝ → S₀ := (exists_param D).choose

lemma par_spec (D : Saddle α) : Parametrizes D (par D) D.vec := (exists_param D).choose_spec

/-- (D) its arc -/
noncomputable def arcMap (D : Saddle α) : C(ℝ, S₀) :=
  ⟨fun τ => par D (θ τ), (isArc_of_saddle (par_spec D).saddle).1.smooth.continuous⟩

/-- (D) the saddle connection `c` has its holonomy within `ε` of that of `D` and its arc in the
neighbourhood `W` of the arc of `D`, for one of its two directions -/
def Close (D : Saddle α) (W : Set C(ℝ, S₀)) (ε : ℝ) (c : Saddle β) : Prop :=
  ∃ (γ : ℝ → S₀) (v : ℂ), Parametrizes c γ v ∧ ‖v - D.vec‖ < ε ∧ ∃ G ∈ W, ∀ τ, G τ = γ (θ τ)

lemma Close.near {D : Saddle α} {W : Set C(ℝ, S₀)} {ε : ℝ} {c : Saddle β} (h : Close D W ε c) :
    Near c.vec D.vec ε := by
  obtain ⟨γ, v, h1, h2, -⟩ := h
  rcases h1.vec with e | e
  · exact Or.inl (by rw [e]; exact h2)
  · refine Or.inr ?_
    rw [e, ← norm_neg]; convert h2 using 2; ring

/-- **for large `n` at most one saddle connection of `a n` is close to `D`** -/
theorem exists_unique_nhds (h : Conv a a₀) (D : Saddle a₀) : ∃ W ∈ 𝓝 (arcMap D), ∃ ε > 0,
    ∀ᶠ n in atTop, ∀ c c' : Saddle (a n), Close D W ε c → Close D W ε c' → c = c' := by
  have : SecondCountableTopology S₀ := ChartedSpace.secondCountable_of_sigmaCompact ℂ S₀
  have : SecondCountableTopology C(ℝ, S₀) := cmap_secondCountable
  by_contra hcon
  push Not at hcon
  obtain ⟨W, hW⟩ := (𝓝 (arcMap D)).exists_antitone_basis
  obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently fun k : ℕ =>
    hcon (W k) (hW.1.mem_of_mem trivial) (1 / ((k : ℝ) + 1)) (by positivity)
  choose c c' hc hc' hne using hbad
  choose γ v h1 h2 G h3 h4 using hc
  choose γ' v' h1' h2' G' h3' h4' using hc'
  have key : ∀ {γ : ℕ → ℝ → S₀} {v : ℕ → ℂ} {G : ℕ → C(ℝ, S₀)},
      (∀ k, IsSaddleConnection (a (φ k)) (γ k) (v k)) →
      (∀ k : ℕ, ‖v k - D.vec‖ < 1 / ((k : ℝ) + 1)) → (∀ k, G k ∈ W k) →
      (∀ k τ, G k τ = γ k (θ τ)) →
        ArcLimit (fun k => a (φ k)) atTop γ v (fun τ => arcMap D τ) D.vec := by
    intro γ v G k1 k2 k3 k4
    refine ⟨Eventually.of_forall k1, ?_, D.vec_ne, ?_⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => (k2 k).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · have h5 := cconv_of_tendsto (hW.tendsto k3)
      exact fun x => (h5 x).congr fun z => k4 z.1 z.2
  have H := key (fun k => (h1 k).saddle) h2 h3 h4
  have H' := key (fun k => (h1' k).saddle) h2' h3' h4'
  have hreg : (fun τ => arcMap D τ) (1 / 2) ∉ range p₀ := by
    show par D (θ (1 / 2)) ∉ _
    rw [theta_half]
    exact (par_spec D).saddle.interior _ ⟨by norm_num, by norm_num⟩
  obtain ⟨k, k1, k2⟩ := (eventually_unique le_rfl (h.subseq hφ.tendsto_atTop) H H' hreg).exists
  have h5 := h1' k
  rw [← k1] at h5
  exact hne k ((h1 k).eq_of_meet h5 (t := 1 / 2) (t' := 1 / 2) ⟨by norm_num, by norm_num⟩
    ⟨by norm_num, by norm_num⟩ k2)

/-- (D) the arcs of `𝒟` detect a degeneration of the structures `a n` along `l` -/
def Degenerates (𝒟 : Set (ℝ → S₀)) (a : ℕ → TranslationStructure S₀ p₀ κ) (l : Filter ℕ) : Prop :=
  ∃ δ ∈ 𝒟, ∃ δ' ∈ 𝒟, (∀ᶠ n in l, cross ((a n).pathPeriod δ') ((a n).pathPeriod δ) ≠ 0) ∧
    Tendsto (fun n => cross ((a n).pathPeriod δ') ((a n).pathPeriod δ)) l (𝓝 0)

/-- **a sequence of saddle connections of bounded length is close to one saddle connection of the
limit**, if it does not degenerate -/
theorem exists_limit_saddle (h : Conv a a₀) {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop)
    {η : ℝ} (hη : 0 < η) (hth : ∀ᶠ n in atTop, Thick (a n) η) {𝒟 : Set (ℝ → S₀)}
    (h𝒟 : Represents (p₀ := p₀) κ 𝒟) (hnd : ¬ Degenerates 𝒟 a l) {B : ℝ}
    {γ : ℕ → ℝ → S₀} {v : ℕ → ℂ}
    (hγ : ∀ᶠ n in l, IsSaddleConnection (a n) (γ n) (v n) ∧ ‖v n‖ ≤ B) :
    ∃ D : Saddle a₀, ‖D.vec‖ ≤ B ∧ ∀ W ∈ 𝓝 (arcMap D), ∀ ε > 0, ∀ᶠ n in l, ∀ c : Saddle (a n),
      Parametrizes c (γ n) (v n) → Close D W ε c := by
  obtain ⟨γ₀, v₀, H, hB⟩ := exists_arcLimit h l hl hη hth hγ
  obtain ⟨σ, hσ, hσγ⟩ := H.exists_saddle hl h fun τ hτ hm => hnd (H.degenerate hl h hη hth h𝒟 hτ hm)
  obtain ⟨D, hD⟩ := exists_saddle hσ
  -- the statement for one direction
  have key : ∀ {γ : ℕ → ℝ → S₀} {v : ℕ → ℂ} {γ₀ : ℝ → S₀} {v₀ : ℂ} {σ : ℝ → S₀},
      ArcLimit a l γ v γ₀ v₀ → Parametrizes D σ v₀ → (∀ τ, σ (θ τ) = γ₀ τ) → D.vec = v₀ →
      ∀ W ∈ 𝓝 (arcMap D), ∀ ε > 0, ∀ᶠ n in l, ∀ c : Saddle (a n),
        Parametrizes c (γ n) (v n) → Close D W ε c := by
    intro γ v γ₀ v₀ σ H hD hσγ hv W hW ε hε
    have e1 : ∀ τ, arcMap D τ = γ₀ τ := fun τ => by
      rw [← hσγ]
      have h1 := par_spec D
      rw [hv] at h1
      exact h1.eqOn hD (theta_mem τ)
    classical
    let G : ℕ → C(ℝ, S₀) := fun n => if hn : IsSaddleConnection (a n) (γ n) (v n) then
      ⟨fun τ => γ n (θ τ), (isArc_of_saddle hn).1.smooth.continuous⟩ else arcMap D
    have hG : ∀ᶠ n in (l : Filter ℕ), ∀ τ, G n τ = γ n (θ τ) := by
      filter_upwards [H.saddle] with n hn τ
      simp only [G, hn, ↓reduceDIte, ContinuousMap.coe_mk]
    have hGt : Tendsto G l (𝓝 (arcMap D)) := by
      refine tendsto_of_cconv fun x => ?_
      show Tendsto _ _ (𝓝 (arcMap D x))
      rw [e1]
      refine (H.lim x).congr' ?_
      filter_upwards [hG.prod_inl (𝓝 x)] with q hq using (hq q.2).symm
    have h2 := H.vec.eventually (ball_mem_nhds _ hε)
    filter_upwards [hG, hGt hW, h2] with n n1 n2 n3 c hc
    exact ⟨γ n, v n, hc, by rw [hv, ← dist_eq_norm]; exact n3, G n, n2, n1⟩
  refine ⟨D, hD.norm.trans_le hB, ?_⟩
  rcases hD.vec with hv | hv
  · exact key H hD hσγ hv
  · -- the reversed segments
    have H' : ArcLimit a l (fun n t => γ n (1 - t)) (fun n => -v n) (fun τ => γ₀ (1 - τ)) (-v₀) :=
      by
      refine ⟨H.saddle.mono fun n hn => reverse_saddle hn, H.vec.neg, neg_ne_zero.2 H.ne, ?_⟩
      have h1 := H.lim.comp (G := fun _ τ => 1 - τ) (g := fun τ : ℝ => 1 - τ) fun t₀ => by
        have : Continuous fun t : ℝ => 1 - t := by fun_prop
        exact (this.tendsto t₀).comp tendsto_snd
      refine fun x => (h1 x).congr fun z => ?_
      show γ z.1 (θ (1 - z.2)) = γ z.1 (1 - θ z.2)
      rw [theta_one_sub]
    have h2 := key H' hD.reverse (fun τ => by
      show σ (1 - θ τ) = γ₀ (1 - τ)
      rw [theta_one_sub, hσγ]) hv
    intro W hW ε hε
    exact (h2 W hW ε hε).mono fun n hn c hc => hn c hc.reverse

lemma conv_const (b : TranslationStructure S₀ p₀ κ) : Conv (fun _ : ℕ => b) b :=
  fun c _ K _ _ ε hε => Eventually.of_forall fun n z _ v => by
    rw [sub_self, norm_zero]; positivity

/-- **finitely many saddle connections of bounded length**, on every marked translation surface
whose saddle connections are not arbitrarily short -/
theorem finite_saddles (b : TranslationStructure S₀ p₀ κ) {η : ℝ} (hη : 0 < η) (hth : Thick b η)
    (B : ℝ) : {c : Saddle b | ‖c.vec‖ ≤ B}.Finite := by
  by_contra hinf
  obtain ⟨𝒟, -, -, h𝒟⟩ := exists_countable_arcs (p₀ := p₀) (κ := κ)
  let f := Set.Infinite.natEmbedding _ hinf
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hnd : ¬ Degenerates 𝒟 (fun _ : ℕ => b) (l : Filter ℕ) := by
    rintro ⟨δ, -, δ', -, h1, h2⟩
    exact h1.exists.choose_spec (tendsto_nhds_unique tendsto_const_nhds h2)
  obtain ⟨D, -, hD⟩ := exists_limit_saddle (conv_const b) hl hη (Eventually.of_forall fun _ => hth)
    h𝒟 hnd (B := B) (γ := fun n => par (f n).1) (v := fun n => (f n).1.vec)
    (Eventually.of_forall fun n => ⟨(par_spec _).saddle, (f n).2⟩)
  obtain ⟨W, hW, ε, hε, hun⟩ := exists_unique_nhds (conv_const b) D
  obtain ⟨-, hun⟩ := hun.exists
  have h1 : ∀ᶠ n in (l : Filter ℕ), Close D W ε (f n).1 :=
    (hD W hW ε hε).mono fun n hn => hn _ (par_spec _)
  obtain ⟨n, hn⟩ := h1.exists
  obtain ⟨k, hk, hnk⟩ := (h1.and (hl (eventually_gt_atTop n))).exists
  exact hnk.ne (f.injective (Subtype.ext (hun _ _ hn hk)))

/-- **saddle connections of bounded length converge, different ones to different ones**, along an
ultrafilter without degeneration -/
theorem saddles_upper [Nonempty (Saddle a₀)] (h : Conv a a₀) {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) {η : ℝ} (hη : 0 < η) (hth : ∀ᶠ n in atTop, Thick (a n) η)
    (hth₀ : Thick a₀ η) {𝒟 : Set (ℝ → S₀)} (h𝒟 : Represents (p₀ := p₀) κ 𝒟)
    (hnd : ¬ Degenerates 𝒟 a l) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, ∃ j : Saddle (a n) → Saddle a₀, InjOn j {c | ‖c.vec‖ ≤ B} ∧
      ∀ c, ‖c.vec‖ ≤ B → Near c.vec (j c).vec ε := by
  choose W hW e he hun using fun D : Saddle a₀ => exists_unique_nhds h D
  have hfin := finite_saddles a₀ hη hth₀ B
  have key : ∀ᶠ n in (l : Filter ℕ), ∀ c : Saddle (a n), ‖c.vec‖ ≤ B →
      ∃ D, ‖D.vec‖ ≤ B ∧ Close D (W D) (min (e D) ε) c := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    have hch : ∀ n, ∃ q : (ℝ → S₀) × ℂ, (¬ ∀ c : Saddle (a n), ‖c.vec‖ ≤ B →
        ∃ D, ‖D.vec‖ ≤ B ∧ Close D (W D) (min (e D) ε) c) → ‖q.2‖ ≤ B ∧
        ∃ c : Saddle (a n), Parametrizes c q.1 q.2 ∧
          ¬ ∃ D, ‖D.vec‖ ≤ B ∧ Close D (W D) (min (e D) ε) c := by
      intro n
      by_cases hn : ∀ c : Saddle (a n), ‖c.vec‖ ≤ B →
        ∃ D, ‖D.vec‖ ≤ B ∧ Close D (W D) (min (e D) ε) c
      · exact ⟨(par (Classical.arbitrary (Saddle a₀)), 0), fun h => absurd hn h⟩
      · have hn' := hn
        push Not at hn'
        obtain ⟨c, hc, hcD⟩ := hn'
        exact ⟨(par c, c.vec), fun _ => ⟨hc, c, par_spec c, fun ⟨D, h1, h2⟩ => hcD D h1 h2⟩⟩
    choose q hq using hch
    have hq' := hcon.mono fun n hn => hq n hn
    obtain ⟨D, hDB, hD⟩ := exists_limit_saddle h hl hη hth h𝒟 hnd (B := B)
      (γ := fun n => (q n).1) (v := fun n => (q n).2)
      (hq'.mono fun n ⟨h1, c, h2, _⟩ => ⟨h2.saddle, h1⟩)
    obtain ⟨n, h1, -, c, h2, h3⟩ :=
      ((hD (W D) (hW D) (min (e D) ε) (lt_min (he D) hε)).and hq').exists
    exact h3 ⟨D, hDB, h1 c h2⟩
  have hun' : ∀ᶠ n in atTop, ∀ D ∈ hfin.toFinset, ∀ c c' : Saddle (a n),
      Close D (W D) (e D) c → Close D (W D) (e D) c' → c = c' :=
    (Finset.eventually_all _).2 fun D _ => hun D
  filter_upwards [key, hl hun'] with n h1 h2
  choose! j hj1 hj2 using h1
  have hmono : ∀ {D : Saddle a₀} {c : Saddle (a n)}, Close D (W D) (min (e D) ε) c →
      Close D (W D) (e D) c := fun ⟨γ, v, k1, k2, k3⟩ =>
    ⟨γ, v, k1, k2.trans_le (min_le_left _ _), k3⟩
  refine ⟨j, fun c hc c' hc' hcc => ?_, fun c hc => (hj2 c hc).near.mono (min_le_right _ _)⟩
  refine h2 (j c) (hfin.mem_toFinset.2 (hj1 c hc)) c c' (hmono (hj2 c hc)) ?_
  rw [hcc]; exact hmono (hj2 c' hc')

end SaddleLimits
end Sat18Cnt
end RationalBilliards
