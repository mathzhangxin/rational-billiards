/- Copyright (c) 2026 Xin Zhang. All rights reserved. -/
import RationalBilliards.Basic.ContinuousMapSecondCountable

/-!
# The classes of the arcs of collapsing cylinders

Paper, Proposition 14.1, step "Continuity" (tex 5354–5373): "Suppose that cylinders of bounded
circumference on surfaces converging in a chart have heights tending to zero.  Take the core class
`γ` and a transverse arc `β` between obstacles on the two boundary circles …  Both lengths are
bounded …  There are only finitely many possibilities for the two integral relative homology
classes under the local identifications …  On a subsequence the classes are fixed.  The absolute
value of `det(hol_Y(γ), hol_Y(β))` is the cylinder area along this subsequence.  The determinant
vanishes at the limit but is nonzero at the approximating points on the same local branch."

The finiteness of the classes is replaced by compactness of paths: arcs of bounded length on the
surfaces `a n → a₀` have a locally uniform limit (`Conv.short`, `Conv.exists_limit`), and `C¹` arcs
near one continuous path have the same period for all translation structures (`period_close₂`).
Instead of `(γ, β)` we use the two arcs `β' = β + γ` and `β`; `det(hol β', hol β) =
det(hol γ, hol β)`.

* `IsArc`: a `C¹` path between marked points;
* `exists_countable_arcs`: countably many arcs represent all limits;
* `Conv.collapse`: the determinant of the collapsing cylinders.
-/

open Set Filter Topology Metric Dynamics
open scoped Manifold MatrixGroups ENNReal

namespace RationalBilliards
namespace Sat18Cnt

open Sat11Top Sat12Com Sat13 Sec13 TauCeti.RiemannSurface

section Surface

set_option linter.unusedSectionVars false

variable {S₀ : Type} [TopologicalSpace S₀] [T2Space S₀] [CompactSpace S₀] [ConnectedSpace S₀]
  [bc : ChartedSpace ℂ S₀] [IsManifold 𝓘(ℝ, ℂ) ((⊤ : ℕ∞) : WithTop ℕ∞) S₀] {m : ℕ}
  {p₀ : Fin m → S₀} {κ : Fin m → ℕ}

/-- (D) a `C¹` arc between marked points: a representative of a relative class -/
structure IsArc (p₀ : Fin m → S₀) (δ : ℝ → S₀) : Prop where
  smooth : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 δ
  left : δ 0 ∈ range p₀
  right : δ 1 ∈ range p₀

/-- **arcs with the same ends close to one path have the same period**, for all structures at
once -/
theorem period_close₂ {l : Filter ℕ} {a : ℕ → TranslationStructure S₀ p₀ κ} {δ δ' : ℕ → ℝ → S₀}
    {δ₀ : ℝ → S₀} (hδ : ∀ n, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (δ n))
    (hδ' : ∀ n, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (δ' n)) (hlim : CConv l δ δ₀) (hlim' : CConv l δ' δ₀)
    (h0 : ∀ᶠ n in l, δ n 0 = δ' n 0) (h1 : ∀ᶠ n in l, δ n 1 = δ' n 1) :
    ∀ᶠ n in l, (a n).pathPeriod (δ n) = (a n).pathPeriod (δ' n) := by
  choose O hOo hxO hO using exists_prims (p₀ := p₀) (κ := κ)
  choose P hP using hO
  rcases l.eq_or_neBot with rfl | hne
  · exact eventually_bot
  have hcont := hlim.continuous
  have hI : ∀ s : Icc (0 : ℝ) 1, ∃ I : Set ℝ, IsOpen I ∧ (s : ℝ) ∈ I ∧ (∀ t ∈ I, δ₀ t ∈ O (δ₀ s)) ∧
      ∀ᶠ n in l, ∀ t ∈ I, δ n t ∈ O (δ₀ s) ∧ δ' n t ∈ O (δ₀ s) := fun s => by
    obtain ⟨V, hV, hn⟩ := hlim.near (s : ℝ) ((hOo (δ₀ s)).mem_nhds (hxO _))
    obtain ⟨V', hV', hn'⟩ := hlim'.near (s : ℝ) ((hOo (δ₀ s)).mem_nhds (hxO _))
    have hV'' : δ₀ ⁻¹' O (δ₀ s) ∈ 𝓝 (s : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds ((hOo (δ₀ s)).mem_nhds (hxO _))
    obtain ⟨I, hIs, hIo, hsI⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem hV hV') hV'')
    exact ⟨I, hIo, hsI, fun t ht => (hIs ht).2, (hn.and hn').mono fun n hn t ht =>
      ⟨hn.1 t (hIs ht).1.1, hn.2 t (hIs ht).1.2⟩⟩
  choose I hIo hsI hIO hIn using hI
  obtain ⟨t, ht0, htm, ⟨M, hM⟩, hts⟩ := exists_monotone_Icc_subset_open_cover_Icc zero_le_one
    (c := fun s : Icc (0 : ℝ) 1 => (Subtype.val ⁻¹' I s : Set (Icc (0 : ℝ) 1)))
    (fun s => (hIo s).preimage continuous_subtypeVal)
    (fun s _ => mem_iUnion.2 ⟨s, hsI s⟩)
  choose i hi using hts
  have hpiece : ∀ k, ∀ u ∈ Icc (t k : ℝ) (t (k + 1)), u ∈ I (i k) := fun k u hu => by
    have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨(t k).2.1.trans hu.1, hu.2.trans (t (k + 1)).2.2⟩
    exact hi k (a := ⟨u, hu'⟩) ⟨hu.1, hu.2⟩
  have hle : ∀ k, (t k : ℝ) ≤ t (k + 1) := fun k => htm (Nat.le_succ k)
  -- the joints: on a neighbourhood of the limit point the primitives differ by a constant
  have hjoint : ∀ k, ∀ᶠ n in l,
      P (δ₀ (i k)) (a n) (δ n (t (k + 1))) - P (δ₀ (i k)) (a n) (δ' n (t (k + 1))) =
      P (δ₀ (i (k + 1))) (a n) (δ n (t (k + 1))) -
        P (δ₀ (i (k + 1))) (a n) (δ' n (t (k + 1))) := fun k => by
    obtain ⟨W, hW, hWc⟩ := exists_diff_const (p₀ := p₀) (κ := κ) (hOo (δ₀ (i k)))
      (hOo (δ₀ (i (k + 1)))) (hIO _ _ (hpiece k _ (right_mem_Icc.2 (hle k))))
      (hIO _ _ (hpiece (k + 1) _ (left_mem_Icc.2 (hle (k + 1)))))
    filter_upwards [(hlim.pointwise (t (k + 1) : ℝ)).eventually hW,
      (hlim'.pointwise (t (k + 1) : ℝ)).eventually hW] with n e1 e2
    have c1 := hWc (a n) _ _ (hP (δ₀ (i k)) (a n)) (hP (δ₀ (i (k + 1))) (a n)) _ e1
    have c2 := hWc (a n) _ _ (hP (δ₀ (i k)) (a n)) (hP (δ₀ (i (k + 1))) (a n)) _ e2
    linear_combination c1 - c2
  filter_upwards [(Filter.eventually_all_finset (Finset.range (M + 1))).2 fun k _ => hjoint k,
    (Filter.eventually_all_finset (Finset.range (M + 1))).2 fun k _ => hIn (i k), h0, h1]
    with n e1 e2 h0 h1
  have key : ∀ k ≤ M, (∫ u in (0 : ℝ)..t k, pathVelocity (a n) (δ n) u) -
      ∫ u in (0 : ℝ)..t k, pathVelocity (a n) (δ' n) u =
        P (δ₀ (i k)) (a n) (δ n (t k)) - P (δ₀ (i k)) (a n) (δ' n (t k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h2 : ((t 0 : Icc (0 : ℝ) 1) : ℝ) = 0 := by rw [ht0]
      rw [h2, h0]; simp
    | succ k ih =>
      intro hk
      have hkM : k ∈ Finset.range (M + 1) := Finset.mem_range.2 (by omega)
      have j1 := integral_velocity (α := a n) (hδ n) (P := P (δ₀ (i k)) (a n)) (hle k)
        fun u hu => hP _ _ _ (e2 k hkM u (hpiece k u hu)).1
      have j2 := integral_velocity (α := a n) (hδ' n) (P := P (δ₀ (i k)) (a n)) (hle k)
        fun u hu => hP _ _ _ (e2 k hkM u (hpiece k u hu)).2
      have c1 := continuous_pathVelocity (a n) (hδ n)
      have c2 := continuous_pathVelocity (a n) (hδ' n)
      rw [← intervalIntegral.integral_add_adjacent_intervals (c1.intervalIntegrable 0 (t k))
        (c1.intervalIntegrable (t k) (t (k + 1))),
        ← intervalIntegral.integral_add_adjacent_intervals (c2.intervalIntegrable 0 (t k))
        (c2.intervalIntegrable (t k) (t (k + 1))), j1, j2]
      linear_combination ih (by omega) + e1 k hkM
  have h2 := key M le_rfl
  have h3 : ((t M : Icc (0 : ℝ) 1) : ℝ) = 1 := by rw [hM M le_rfl]
  rw [h3, h1, sub_self] at h2
  exact sub_eq_zero.1 h2

/-- continuous convergence is convergence in the compact-open topology -/
lemma tendsto_of_cconv {l : Filter ℕ} {G : ℕ → C(ℝ, S₀)} {G₀ : C(ℝ, S₀)}
    (h : CConv l (fun n t => G n t) (fun t => G₀ t)) : Tendsto G l (𝓝 G₀) := by
  rw [ContinuousMap.tendsto_nhds_compactOpen]
  intro K hK U hU hKU
  refine hK.induction_on (p := fun s => ∀ᶠ n in l, MapsTo (G n) s U)
    (Eventually.of_forall fun n => mapsTo_empty _ _) (fun s t hst ht => ht.mono fun n hn =>
        hn.mono_left hst)
    (fun s t hs ht => (hs.and ht).mono fun n hn => hn.1.union hn.2) fun x hx => ?_
  obtain ⟨V, hV, hn⟩ := h.near x (hU.mem_nhds (hKU hx))
  exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, hn⟩

lemma cconv_of_tendsto {l : Filter ℕ} {G : ℕ → C(ℝ, S₀)} {G₀ : C(ℝ, S₀)}
    (h : Tendsto G l (𝓝 G₀)) : CConv l (fun n t => G n t) (fun t => G₀ t) := fun x => by
  have h1 : Continuous fun q : C(ℝ, S₀) × ℝ => q.1 q.2 := continuous_eval
  have h2 : Tendsto (fun q : ℕ × ℝ => (G q.1, q.2)) (l ×ˢ 𝓝 x) (𝓝 (G₀, x)) := by
    rw [nhds_prod_eq]; exact h.prodMap tendsto_id
  exact (h1.tendsto (G₀, x)).comp h2

/-- arcs that converge pointwise have eventually the ends of the limit -/
lemma eventually_end {l : Filter ℕ} {x : ℕ → S₀} {x₀ : S₀} (h : Tendsto x l (𝓝 x₀))
    (hx : ∀ n, x n ∈ range p₀) : ∀ᶠ n in l, x n = x₀ := by
  have h1 : (range p₀ \ {x₀})ᶜ ∈ 𝓝 x₀ :=
    ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [h.eventually h1] with n hn
  by_contra hne
  exact hn ⟨hx n, hne⟩

/-- **near one path all arcs have the same period**, for all structures at once -/
lemma exists_nhds_period (G₀ : C(ℝ, S₀)) : ∃ W ∈ 𝓝 G₀, ∀ δ ∈ W, ∀ δ' ∈ W, IsArc p₀ δ → IsArc p₀ δ' →
    ∀ α : TranslationStructure S₀ p₀ κ, α.pathPeriod δ = α.pathPeriod δ' := by
  have : SecondCountableTopology S₀ := ChartedSpace.secondCountable_of_sigmaCompact ℂ S₀
  have : SecondCountableTopology C(ℝ, S₀) := cmap_secondCountable
  by_contra hcon
  push Not at hcon
  obtain ⟨U, hU⟩ := (𝓝 G₀).exists_antitone_basis
  choose δ h1 δ' h2 h3 h4 a h5 using fun n => hcon (U n) (hU.1.mem_of_mem trivial)
  have t1 : Tendsto δ atTop (𝓝 G₀) := hU.tendsto h1
  have t2 : Tendsto δ' atTop (𝓝 G₀) := hU.tendsto h2
  have c1 := cconv_of_tendsto t1
  have c2 := cconv_of_tendsto t2
  have e : ∀ᶠ n in atTop, (a n).pathPeriod (δ n) = (a n).pathPeriod (δ' n) := by
    refine period_close₂ (fun n => (h3 n).smooth) (fun n => (h4 n).smooth) c1 c2 ?_ ?_
    · filter_upwards [eventually_end (c1.pointwise 0) fun n => (h3 n).left,
        eventually_end (c2.pointwise 0) fun n => (h4 n).left] with n e1 e2
      rw [e1, e2]
    · filter_upwards [eventually_end (c1.pointwise 1) fun n => (h3 n).right,
        eventually_end (c2.pointwise 1) fun n => (h4 n).right] with n e1 e2
      rw [e1, e2]
  obtain ⟨n, hn⟩ := e.exists
  exact h5 n hn

/-- (D) the arcs of `𝒟` represent the classes of all converging sequences of arcs -/
def Represents (κ : Fin m → ℕ) (𝒟 : Set (ℝ → S₀)) : Prop :=
  ∀ (l : Ultrafilter ℕ) (a : ℕ → TranslationStructure S₀ p₀ κ) (γ : ℕ → ℝ → S₀) (γ₀ : ℝ → S₀),
    (∀ᶠ n in l, IsArc p₀ (γ n)) → CConv l γ γ₀ →
      ∃ δ ∈ 𝒟, ∀ᶠ n in l, (a n).pathPeriod (γ n) = (a n).pathPeriod δ

/-- **countably many classes suffice** (tex 5372–5373) -/
theorem exists_countable_arcs : ∃ 𝒟 : Set (ℝ → S₀), 𝒟.Countable ∧ (∀ δ ∈ 𝒟, IsArc p₀ δ) ∧
    Represents (p₀ := p₀) κ 𝒟 := by
  classical
  have : SecondCountableTopology S₀ := ChartedSpace.secondCountable_of_sigmaCompact ℂ S₀
  have : SecondCountableTopology C(ℝ, S₀) := cmap_secondCountable
  let 𝒜 : Set C(ℝ, S₀) := {δ | IsArc p₀ δ}
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense 𝒜
  refine ⟨(fun δ : 𝒜 => ((δ : C(ℝ, S₀)) : ℝ → S₀)) '' s, hs.image _, ?_, fun l a γ γ₀ hγ hlim => ?_⟩
  · rintro _ ⟨δ, -, rfl⟩; exact δ.2
  have hc : Continuous γ₀ := hlim.continuous
  let G₀ : C(ℝ, S₀) := ⟨γ₀, hc⟩
  let G : ℕ → C(ℝ, S₀) := fun n => if h : IsArc p₀ (γ n) then ⟨γ n, h.smooth.continuous⟩ else G₀
  have hG : ∀ᶠ n in l, (G n : ℝ → S₀) = γ n := by
    filter_upwards [hγ] with n hn
    simp only [G, hn, ↓reduceDIte, ContinuousMap.coe_mk]
  have hGt : Tendsto G l (𝓝 G₀) := by
    refine tendsto_of_cconv fun x => ?_
    refine (hlim x).congr' ?_
    filter_upwards [hG.prod_inl (𝓝 x)] with q hq
    exact (congrFun hq q.2).symm
  obtain ⟨W, hW, hWp⟩ := exists_nhds_period (p₀ := p₀) (κ := κ) G₀
  obtain ⟨O, hOW, hO, hGO⟩ := _root_.mem_nhds_iff.1 hW
  have hev : ∀ᶠ n in l, G n ∈ O := hGt.eventually (hO.mem_nhds hGO)
  obtain ⟨n, h1, h2, h3⟩ := (hev.and (hG.and hγ)).exists
  have h4 : G n ∈ 𝒜 := by show IsArc p₀ (G n); rw [h2]; exact h3
  obtain ⟨δ, hδs, hδO⟩ := hsd.exists_mem_open (hO.preimage continuous_subtypeVal) ⟨⟨G n, h4⟩, h1⟩
  refine ⟨_, ⟨δ, hδs, rfl⟩, ?_⟩
  filter_upwards [hev, hG, hγ] with k k1 k2 k3
  rw [← k2]
  exact hWp _ (hOW k1) _ (hOW hδO) (by rw [k2]; exact k3) δ.2 (a k)

variable {a : ℕ → TranslationStructure S₀ p₀ κ} {a₀ : TranslationStructure S₀ p₀ κ}

/-- **paths of bounded speed do not move far in a short time, uniformly in `n`**: to leave a disk
around a point (a marked point or not) they have to cross an annulus without marked points -/
theorem _root_.RationalBilliards.Sec13.Conv.short (h : Conv a a₀) {V : ℝ} (hV : 0 ≤ V) (x : S₀)
    {U : Set S₀} (hU : U ∈ 𝓝 x) : ∃ O ∈ 𝓝 x, ∃ τ > 0, ∀ᶠ n in atTop, ∀ γ : ℝ → S₀,
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ → (∀ t, ‖pathVelocity (a n) γ t‖ ≤ V) →
        ∀ s₀ s, γ s₀ ∈ O → s₀ ≤ s → s - s₀ < τ → γ s ∈ U := by
  set c := chartAt ℂ x with hcd
  have hc : c ∈ atlas ℂ S₀ := chart_mem_atlas ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  set z₀ := c x with hz₀
  have hsy : Tendsto c.symm (𝓝 z₀) (𝓝 x) := by
    have := (c.continuousAt_symm (c.map_source hx)).tendsto
    rwa [c.left_inv hx] at this
  have e1 : ∀ᶠ y in 𝓝 x, y ∉ range p₀ \ {x} :=
    ((finite_range p₀).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun hh => hh.2 rfl
  obtain ⟨R, hR, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((c.open_target.eventually_mem (c.map_source hx)).and ((hsy.eventually e1).and
      (hsy.eventually hU)))
  have hbt : closedBall z₀ R ⊆ c.target := fun z hz => (hb hz).1
  set K := closedBall z₀ R \ ball z₀ (R / 2) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).diff isOpen_ball
  obtain ⟨b, hb0, hbl⟩ := exists_lower a₀ hc hKc (fun z hz => hbt hz.1) fun z hz hzp => by
    have h1 : c.symm z = x := by
      by_contra hne; exact (hb hz.1).2.1 ⟨hzp, hne⟩
    refine hz.2 ?_
    rw [← c.right_inv (hbt hz.1), h1]
    exact mem_ball_self (half_pos hR)
  set τ := R / 2 * (b / 2) / (V + 1) with hτ
  have hτ0 : 0 < τ := by positivity
  refine ⟨c.source ∩ c ⁻¹' ball z₀ (R / 2), inter_mem (c.open_source.mem_nhds hx)
    ((c.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ (half_pos hR))), τ, hτ0, ?_⟩
  filter_upwards [h c hc K (fun z hz => hbt hz.1) hKc (b / 2)
      (half_pos hb0)] with n hn γ hγ hv s₀ s hs₀
    hs hsτ
  have hlb : ∀ z ∈ K, ∀ v, b / 2 * ‖v‖ ≤ ‖cvL (a n) c z v‖ := fun z hz v => by
    have h1 := hbl z hz v
    have h2 := hn z hz v
    have h3 := norm_le_norm_add_norm_sub (cvL (a n) c z v) (cvL a₀ c z v)
    linarith
  -- the disk and its closure
  let V₁ : Set S₀ := c.source ∩ c ⁻¹' ball z₀ R
  have hV₁o : IsOpen V₁ := c.isOpen_inter_preimage isOpen_ball
  let W : Set S₀ := c.symm '' closedBall z₀ R
  have hWc : IsClosed W := ((isCompact_closedBall z₀ R).image_of_continuousOn
    (c.continuousOn_symm.mono hbt)).isClosed
  have hVW : V₁ ⊆ W := fun x hx => ⟨c x, ball_subset_closedBall hx.2, c.left_inv hx.1⟩
  have hWU : W ⊆ U := by rintro _ ⟨z, hz, rfl⟩; exact (hb hz).2.2
  have hWs : ∀ x ∈ W, x ∈ c.source ∧ c x ∈ closedBall z₀ R := by
    rintro x ⟨z, hz, rfl⟩
    exact ⟨c.map_target (hbt hz), by rw [c.right_inv (hbt hz)]; exact hz⟩
  refine hWU (hVW ?_)
  by_contra hcon
  -- the first exit time
  let E : Set ℝ := Icc s₀ s ∩ γ ⁻¹' V₁ᶜ
  have hEc : IsCompact E := isCompact_Icc.inter_right (hV₁o.isClosed_compl.preimage hγ.continuous)
  obtain ⟨s₁, ⟨hs₁, hs₁V⟩, hleast⟩ := hEc.exists_isLeast ⟨s, ⟨hs, le_rfl⟩, hcon⟩
  have h0V : γ s₀ ∈ V₁ := ⟨hs₀.1,
    ball_subset_ball (half_le_self hR.le) (show c (γ s₀) ∈ ball z₀ (R / 2) from hs₀.2)⟩
  have hs0 : s₀ < s₁ := hs₁.1.lt_of_ne fun h => hs₁V (h ▸ h0V)
  have hbef : ∀ r ∈ Ico s₀ s₁, γ r ∈ V₁ := fun r hr => by
    by_contra hc'
    exact absurd (hleast ⟨⟨hr.1, hr.2.le.trans hs₁.2⟩, hc'⟩) (not_le.2 hr.2)
  have hs₁W : γ s₁ ∈ W := by
    have hcl : s₁ ∈ closure (Ico s₀ s₁) := by
      rw [closure_Ico hs0.ne]; exact ⟨hs0.le, le_rfl⟩
    exact hWc.closure_subset (hγ.continuous.continuousWithinAt.mem_closure hcl
      fun r hr => hVW (hbef r hr))
  have hWW : ∀ r ∈ Icc s₀ s₁, γ r ∈ W := fun r hr => by
    rcases hr.2.eq_or_lt with h | h
    · rw [h]; exact hs₁W
    · exact hVW (hbef r ⟨hr.1, h⟩)
  have hfar : R ≤ dist (c (γ s₁)) z₀ := by
    by_contra hc'
    exact hs₁V ⟨(hWs _ hs₁W).1, not_le.1 hc'⟩
  have hζc : ContinuousOn (fun r => c (γ r)) (Icc s₀ s₁) :=
    c.continuousOn.comp hγ.continuous.continuousOn fun r hr => (hWs _ (hWW r hr)).1
  -- the last time in the inner disk
  let D : Set ℝ := Icc s₀ s₁ ∩ (fun r => c (γ r)) ⁻¹' closedBall z₀ (R / 2)
  have hDc : IsCompact D := isCompact_Icc.of_isClosed_subset
    (hζc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closedBall) inter_subset_left
  obtain ⟨s₂, ⟨hs₂, hs₂D⟩, hgr⟩ := hDc.exists_isGreatest
    ⟨s₀, ⟨le_rfl, hs0.le⟩, ball_subset_closedBall hs₀.2⟩
  have hs₂D' : dist (c (γ s₂)) z₀ ≤ R / 2 := hs₂D
  have hlt : s₂ < s₁ := hs₂.2.lt_of_ne fun h => by rw [h] at hs₂D'; linarith
  have h5 := Sat10Top.norm_sub_le_segment (f := fun r => c (γ r)) (C := V / (b / 2)) hlt
    (hζc.mono (Icc_subset_Icc hs₂.1 le_rfl)) (fun r hr => by
      have hrW := hWs _ (hWW r ⟨hs₂.1.trans hr.1.le, hr.2.le⟩)
      obtain ⟨w, hw, hwv⟩ := velocity_chart (a n) hc (hγ.mdifferentiable one_ne_zero r) hrW.1
      refine ⟨w, hw, ?_⟩
      rw [le_div_iff₀ (half_pos hb0), mul_comm]
      refine (hlb _ ⟨hrW.2, fun hc' => ?_⟩ w).trans (hwv ▸ hv r)
      exact absurd (hgr ⟨⟨hs₂.1.trans hr.1.le, hr.2.le⟩, ball_subset_closedBall hc'⟩)
        (not_le.2 hr.1))
  have h6 : R / 2 ≤ ‖c (γ s₁) - c (γ s₂)‖ := by
    rw [← dist_eq_norm]
    linarith [dist_triangle (c (γ s₁)) (c (γ s₂)) z₀]
  have h7 : s₁ - s₂ < τ := by linarith [hs₁.2, hs₂.1]
  have h8 : V / (b / 2) * (s₁ - s₂) ≤ V / (b / 2) * τ :=
    mul_le_mul_of_nonneg_left h7.le (by positivity)
  have h9 : V / (b / 2) * τ = R / 2 * (V / (V + 1)) := by rw [hτ]; field_simp
  have h10 : V / (V + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  nlinarith [h6.trans (h5.trans h8)]

/-- the reversed path -/
lemma reverse_arc {α : TranslationStructure S₀ p₀ κ} {γ : ℝ → S₀} {V : ℝ}
    (hγ : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 γ) (hv : ∀ t, ‖pathVelocity α γ t‖ ≤ V) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (fun t => γ (-t)) ∧ ∀ t, ‖pathVelocity α (fun t => γ (-t)) t‖ ≤ V := by
  have h1 : ContMDiff 𝓘(ℝ) 𝓘(ℝ) 1 fun t : ℝ => -t := contDiff_neg.contMDiff
  refine ⟨hγ.comp h1, fun t => ?_⟩
  have h2 : pathVelocity α (γ ∘ fun t => -t) t = _ :=
    velocity_comp α (hγ.mdifferentiable one_ne_zero (-t)) (hasDerivAt_id t).neg
  show ‖pathVelocity α (γ ∘ fun t => -t) t‖ ≤ V
  rw [h2, neg_smul, one_smul, norm_neg]
  exact hv (-t)

/-- **paths of bounded length on `a n → a₀` converge along an ultrafilter** -/
theorem _root_.RationalBilliards.Sec13.Conv.exists_limit (h : Conv a a₀) (l : Ultrafilter ℕ)
    (hl : (l : Filter ℕ) ≤ atTop) {V : ℝ} (hV : 0 ≤ V) {γ : ℕ → ℝ → S₀}
    (hγ : ∀ᶠ n in l, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 (γ n) ∧ ∀ t, ‖pathVelocity (a n) (γ n) t‖ ≤ V) :
    ∃ γ₀, CConv l γ γ₀ := by
  have hex : ∀ t : ℝ, ∃ x, Tendsto (fun n => γ n t) l (𝓝 x) := fun t => by
    obtain ⟨x, -, hx⟩ := isCompact_univ.ultrafilter_le_nhds (l.map fun n => γ n t) (by simp)
    exact ⟨x, hx⟩
  choose γ₀ hγ₀ using hex
  refine ⟨γ₀, fun t => fun U hU => ?_⟩
  obtain ⟨O, hO, τ, hτ, hn⟩ := h.short hV (γ₀ t) hU
  have h1 : ∀ᶠ n in l, ∀ s ∈ ball t τ, γ n s ∈ U := by
    filter_upwards [hl hn, hγ, (hγ₀ t).eventually hO] with n h1 ⟨h2, h3⟩ h4 s hs
    rw [mem_ball, Real.dist_eq, abs_lt] at hs
    rcases le_total t s with h5 | h5
    · exact h1 _ h2 h3 t s h4 h5 (by linarith)
    · obtain ⟨h6, h7⟩ := reverse_arc h2 h3
      have := h1 _ h6 h7 (-t) (-s) (by simpa using h4) (by linarith) (by linarith)
      simpa using this
  exact mem_map.2 (mem_of_superset (prod_mem_prod h1 (ball_mem_nhds t hτ))
    fun q hq => hq.1 q.2 hq.2)

/-- the time change has bounded speed -/
lemma exists_theta_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, |deriv Real.smoothTransition τ| ≤ C := by
  have hθc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hθc.continuous_deriv le_rfl).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun τ => ?_⟩
  rcases lt_or_ge τ 0 with h0 | h0
  · have e2 : Real.smoothTransition =ᶠ[𝓝 τ] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h0] with s hs using
        Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
    rw [e2.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  rcases lt_or_ge 1 τ with h1 | h1
  · have e2 : Real.smoothTransition =ᶠ[𝓝 τ] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h1] with s hs using
        Real.smoothTransition.one_of_one_le (le_of_lt hs)
    rw [e2.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
  · exact (hC τ ⟨h0, h1⟩).trans (le_max_left _ _)

/-- (D) the determinant of two vectors -/
def cross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

lemma cross_mul (v z w : ℂ) : cross (v * z) (v * w) = ‖v‖ ^ 2 * cross z w := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [cross, Complex.mul_re, Complex.mul_im]; ring

/-- **the determinant of collapsing cylinders** (tex 5354–5373): it is not zero at the approximating
surfaces, for two fixed classes, and it tends to zero -/
theorem _root_.RationalBilliards.Sec13.Conv.collapse (h : Conv a a₀) {𝓛 : ℕ → FlatLoc S₀ (range p₀)}
    (h𝓛 : ∀ n, IsNatural (a n) (𝓛 n)) (l : Ultrafilter ℕ) (hl : (l : Filter ℕ) ≤ atTop)
    {𝒟 : Set (ℝ → S₀)} (h𝒟 : Represents (p₀ := p₀) κ 𝒟) {B : ℝ} {v : ℕ → ℂ} {G : ℕ → ℂ → S₀}
    {A A' : ℕ → ℝ} (hG : ∀ᶠ n in l, v n ≠ 0 ∧ ‖v n‖ ≤ B ∧ A n < A' n ∧
        Str (𝓛 n) (v n) (G n) (A n) (A' n) ∧
      (∃ t y C ρ, BadTop (𝓛 n) (v n) (G n) (A' n) t y C ρ) ∧
      ∃ t y C ρ, BadTop (𝓛 n) (-v n) (fun z => G n (-z)) (-A n) t y C ρ)
    (ht : Tendsto (fun n => A' n - A n) l (𝓝 0)) :
    ∃ δ ∈ 𝒟, ∃ δ' ∈ 𝒟, (∀ᶠ n in l, cross ((a n).pathPeriod δ') ((a n).pathPeriod δ) ≠ 0) ∧
      Tendsto (fun n => cross ((a n).pathPeriod δ') ((a n).pathPeriod δ)) l (𝓝 0) := by
  -- the two arcs
  have hch : ∀ n, ∃ q : (ℝ → S₀) × (ℝ → S₀) × ℝ, (v n ≠ 0 ∧ ‖v n‖ ≤ B ∧ A n < A' n ∧
      Str (𝓛 n) (v n) (G n) (A n) (A' n) ∧
      (∃ t y C ρ, BadTop (𝓛 n) (v n) (G n) (A' n) t y C ρ) ∧
      ∃ t y C ρ, BadTop (𝓛 n) (-v n) (fun z => G n (-z)) (-A n) t y C ρ) →
      IsArc p₀ q.1 ∧ IsArc p₀ q.2.1 ∧ q.2.2 ∈ Icc (0 : ℝ) 1 ∧
      (∀ τ, pathVelocity (a n) q.1 τ = deriv Real.smoothTransition τ •
        (v n * ⟨q.2.2, A' n - A n⟩)) ∧
      ∀ τ, pathVelocity (a n) q.2.1 τ = deriv Real.smoothTransition τ •
        (v n * ⟨q.2.2 + 1, A' n - A n⟩) := by
    intro n
    by_cases hn : v n ≠ 0 ∧ ‖v n‖ ≤ B ∧ A n < A' n ∧ Str (𝓛 n) (v n) (G n) (A n) (A' n) ∧
      (∃ t y C ρ, BadTop (𝓛 n) (v n) (G n) (A' n) t y C ρ) ∧
      ∃ t y C ρ, BadTop (𝓛 n) (-v n) (fun z => G n (-z)) (-A n) t y C ρ
    · obtain ⟨-, -, h3, h4, ⟨t, y, C, ρ, h5⟩, ⟨t', y', C', ρ', h6⟩⟩ := hn
      obtain ⟨γ, g1, g2, g3, g4⟩ := exists_arc (h𝓛 n) h4 h3 (h5.add_int h4 h3 (-⌊t + t'⌋)) h6
      obtain ⟨γ', g1', g2', g3', g4'⟩ := exists_arc (h𝓛 n) h4 h3
        (h5.add_int h4 h3 (-⌊t + t'⌋ + 1)) h6
      have e1 : t + ((-⌊t + t'⌋ : ℤ) : ℝ) + t' = Int.fract (t + t') := by
        rw [Int.fract]; push_cast; ring
      have e2 : t + ((-⌊t + t'⌋ + 1 : ℤ) : ℝ) + t' = Int.fract (t + t') + 1 := by
        rw [Int.fract]; push_cast; ring
      rw [e1] at g4
      rw [e2] at g4'
      exact ⟨(γ, γ', Int.fract (t + t')), fun _ => ⟨⟨g1, g2, g3⟩, ⟨g1', g2', g3'⟩,
        ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, g4, g4'⟩⟩
    · exact ⟨(G n ∘ (fun t : ℝ => (t : ℂ)), G n ∘ (fun t : ℝ => (t : ℂ)), 0), fun h => absurd h hn⟩
  choose q hq using hch
  have hq' := hG.mono fun n hn => hq n hn
  have hh1 : ∀ᶠ n in l, A' n - A n < 1 := ht.eventually (gt_mem_nhds one_pos)
  obtain ⟨C, hC0, hC⟩ := exists_theta_bound
  have hB : 0 ≤ B := by
    obtain ⟨n, hn⟩ := hG.exists
    exact (norm_nonneg _).trans hn.2.1
  have hspeed : ∀ n, v n ≠ 0 ∧ ‖v n‖ ≤ B ∧ A n < A' n → A' n - A n < 1 → ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      ∀ τ, ‖deriv Real.smoothTransition τ • (v n * (⟨x, A' n - A n⟩ : ℂ))‖ ≤ C * (B * 3) := by
    intro n hn hn1 x hx0 hx2 τ
    rw [norm_smul, norm_mul, Real.norm_eq_abs]
    have h1 : ‖(⟨x, A' n - A n⟩ : ℂ)‖ ≤ 3 := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      show |x| + |A' n - A n| ≤ 3
      rw [abs_of_nonneg hx0, abs_of_pos (by linarith [hn.2.2])]; linarith
    exact mul_le_mul (hC τ) (mul_le_mul hn.2.1 h1 (norm_nonneg _) hB) (by positivity) hC0
  obtain ⟨γ₀, hγ₀⟩ := h.exists_limit l hl (V := C * (B * 3)) (by positivity) (γ := fun n => (q n).1)
    (by
      filter_upwards [hG, hq', hh1] with n ⟨n1, n2, n3, _⟩ ⟨n4, _, n6, n7, _⟩ n9
      refine ⟨n4.smooth, fun τ => ?_⟩
      rw [n7]; exact hspeed n ⟨n1, n2, n3⟩ n9 _ n6.1 (by linarith [n6.2]) τ)
  obtain ⟨γ₀', hγ₀'⟩ := h.exists_limit l hl (V := C * (B * 3)) (by positivity)
    (γ := fun n => (q n).2.1) (by
      filter_upwards [hG, hq', hh1] with n ⟨n1, n2, n3, _⟩ ⟨_, n5, n6, _, n8⟩ n9
      refine ⟨n5.smooth, fun τ => ?_⟩
      rw [n8]; exact hspeed n ⟨n1, n2, n3⟩ n9 _ (by linarith [n6.1]) (by linarith [n6.2]) τ)
  obtain ⟨δ, hδ, e1⟩ := h𝒟 l a _ _ (hq'.mono fun n hn => hn.1) hγ₀
  obtain ⟨δ', hδ', e2⟩ := h𝒟 l a _ _ (hq'.mono fun n hn => hn.2.1) hγ₀'
  have e3 : ∀ᶠ n in l, cross ((a n).pathPeriod δ') ((a n).pathPeriod δ) =
      ‖v n‖ ^ 2 * (A' n - A n) := by
    filter_upwards [e1, e2, hq'] with n n1 n2 ⟨_, _, _, n7, n8⟩
    rw [← n1, ← n2, arc_period n7, arc_period n8, cross_mul]
    simp only [cross]; ring
  refine ⟨δ, hδ, δ', hδ', ?_, ?_⟩
  · filter_upwards [e3, hG] with n n1 ⟨n2, _, n4, _⟩
    rw [n1]
    exact (mul_pos (pow_pos (norm_pos_iff.2 n2) 2) (sub_pos.2 n4)).ne'
  · have h1 : Tendsto (fun n => B ^ 2 * (A' n - A n)) l (𝓝 0) := by
      simpa using ht.const_mul (B ^ 2)
    refine squeeze_zero' ?_ ?_ h1
    · filter_upwards [e3, hG] with n n1 ⟨_, _, n4, _⟩
      rw [n1]; exact mul_nonneg (sq_nonneg _) (sub_pos.2 n4).le
    · filter_upwards [e3, hG] with n n1 ⟨_, n3, n4, _⟩
      rw [n1]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) n3 2) (sub_pos.2 n4).le

end Surface

end Sat18Cnt
end RationalBilliards
