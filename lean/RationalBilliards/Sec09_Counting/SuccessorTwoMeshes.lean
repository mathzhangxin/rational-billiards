/-
Copyright (c) 2026 Xin Zhang. All rights reserved.
-/
import RationalBilliards.Sec09_Counting.GoodVisits

/-!
# Lemma 9.6 with a mesh for each group of coordinates

The paper applies Lemma 9.6 (tex 3835–3860) twice: to the absolute plane `E = P` with mesh
`r_* = c D_j` (tex 3871–3883) and to the full plane `E = D` with mesh `t_* = c_r d` (tex
3885–3894). `NearGroup.hnear` is the lemma for one group of coordinates, `NearTwo.hnear` the
statement for both together that the successor count uses.
-/

open MeasureTheory Set Filter Matrix Metric
open scoped ENNReal NNReal Topology

namespace RationalBilliards
namespace NearTwoMesh

open ExperimentCore DiscreteAssembly StratumDisc StageIncV3 StageDiscV7

variable {K : DiscreteConstants} {p₀ : ℝ}

/-- **The data of Lemma 9.6 for one group of coordinates** (generic; `NearPinned` in a space of
its own and with a mesh of its own).  Parameters: the map `Am B` induced by a block matrix `B`
on the space of the group (D; "Write `A` also for the induced map in that space", tex 3840),
the source planes `Epl` and partner planes `Ppl` in that space, the smooth coordinates `zc` of
its planes, the grid coordinates `emb` belonging to the group, the mesh `ms j k` of the group
at the visit after `j` for the next key `k` (D; `c D_{j+h}` for the absolute plane, fixed by the
scale index of the key, `c_r e^{-(j+h)}` for the full plane; tex 2886–2892, 3873, 3887), and
the success sets `Sc`.  Fields:
* `Lz` (G): the Lipschitz constant of the coordinates (tex 3866–3867);
* `hms` (D): the meshes are positive;
* `hz` (G/D): the grid coordinates of the group in the next message, times the mesh, are within
  `r(key)` meshes of the coordinates of the next plane (the message records the cell of side
  `ms` of the next plane, Definition 9.1(c));
* `h96` (E Lemma 8.8 through success + G): as `NearPinned.h96`, in the space of the group, with
  the scale relation in units of the mesh of the group (tex 3835–3903). -/
structure NearGroup (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) (Rn : ℝ) {d' : ℕ}
    (Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d') (Fin d') ℝ)
    (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin d' → ℝ)) (Ppl : S.Pt → Submodule ℝ (Fin d' → ℝ))
    {n' : ℕ} (zc : Submodule ℝ (Fin d' → ℝ) → Fin n' → ℝ) (emb : Fin n' → Fin G.n)
    (ms : ℕ → G.α → ℝ) (Sc : ℕ → ℕ → S.X → Set S.Pt) where
  Lz : ℝ
  hms : ∀ j k, 0 < ms j k
  hz : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) → ∀ i,
    |G.z (S.msgOf (S.out N j (j + h) ω)) (emb i) *
        ms j (G.key (S.msgOf (S.out N j (j + h) ω))) -
      zc ((Epl N j ω).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin) i| ≤
        ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
          G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  h96 : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
    (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) → a ∈ Sc N j ω →
    ∃ (Hm J : Matrix (Fin d') (Fin d') ℝ) (y w : Fin d' → ℝ) (aa bb c₁ δ : ℝ),
      0 ≤ aa ∧ 0 ≤ bb ∧ 0 ≤ c₁ ∧ 0 ≤ δ ∧
      (∀ v : Fin d' → ℝ, eucl (Am (S.A (S.out N j (j + h) ω)) *ᵥ v) ≤ aa * eucl v) ∧
      (∀ v : Fin d' → ℝ, eucl v ≤ bb * eucl (Am (S.A (S.out N j (j + h) ω)) *ᵥ v)) ∧
      (Am (S.A (S.out N j (j + h) ω))).transpose * J * Am (S.A (S.out N j (j + h) ω)) = J ∧
      (∀ v₁ : Fin d' → ℝ,
        |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (Am (S.A (S.out N j (j + h) ω)) *ᵥ y))| ≤ c₁ * eucl v₁) ∧
      (∀ v ∈ Epl N j ω, distTo (Epl N j ω) (Hm *ᵥ v - (v ⬝ᵥ J *ᵥ y) • w) ≤ δ * eucl v) ∧
      (∀ v ∈ Epl N j ω, eucl (Am (S.A (S.out N j (j + h) ω)) *ᵥ (Hm *ᵥ v)) ≤
        eucl (Am (S.A (S.out N j (j + h) ω)) *ᵥ v) / 2) ∧
      (∀ x ∈ Ppl a, ∃ v ∈ Epl N j ω, x = v + Hm *ᵥ v) ∧
      (∀ δ' : ℝ, (∀ x ∈ (Ppl a).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin,
          distTo ((Epl N j ω).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin) x ≤ δ' * eucl x) →
        ∀ i, |zc ((Epl N j ω).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin) i -
          zc ((Ppl a).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin) i| ≤ Lz * δ') ∧
      Lz * (2 * (Real.exp (-(h : ℝ)) * c₁ *
          distTo ((Epl N j ω).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin)
            (Am (S.A (S.out N j (j + h) ω)) *ᵥ w) + aa * bb * δ)) ≤
        Rn * (ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
          G.r (G.key (S.msgOf (S.out N j (j + h) ω))))

/-- **Lemma 9.6 for one group of coordinates**: for one partner, one block matrix and one next key,
the grid coordinates of the group are within `(R_n + 1) r(k)` of a common centre, the coordinates
of the transported partner plane in units of the mesh ("For a fixed partner label and a fixed block
matrix, `AE'` is a single linear image … all occupied successor planes are within twice that bound
of one another, for a given next patch and scale bin", tex 3862–3865). `hSc`: for the kernel of a
message, almost every partner that succeeds for a candidate with this message lies in `Sc` of the
candidate. -/
theorem NearGroup.hnear {S : Skeleton K p₀} {h : ℕ} {G : ChartGrid S h} {Rn : ℝ} {d' : ℕ}
    {Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d') (Fin d') ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin d' → ℝ)} {Ppl : S.Pt → Submodule ℝ (Fin d' → ℝ)}
    {n' : ℕ} {zc : Submodule ℝ (Fin d' → ℝ) → Fin n' → ℝ} {emb : Fin n' → Fin G.n}
    {ms : ℕ → G.α → ℝ} {Sc : ℕ → ℕ → S.X → Set S.Pt}
    (Dn : NearGroup S G Rn Am Epl Ppl zc emb ms Sc)
    (hSc : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
      (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → a ∈ Sc N j ω) :
    ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ ctr : Fin n' → ℝ, ∀ ω, (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        ∀ i, |G.z (S.msgOf (S.out N j (j + h) ω)) (emb i) - ctr i| ≤ (Rn + 1) * G.r k := by
  intro N ζ j m
  filter_upwards [Dn.h96 N ζ j m, hSc N ζ j m] with a ha haS
  intro B k
  refine ⟨fun i => zc ((Ppl a).map (Am B).mulVecLin) i / ms j k, fun ω hω hsuc hB hk i => ?_⟩
  obtain ⟨Hm, J, y, w, aa, bb, c₁, δ, haa, hbb, hc₁, hδ, hA, hAinv, hJ, hy₁, hH, hsmall, hgraph,
    hlip, hscale⟩ := ha ω hω (haS ω hω hsuc)
  subst hB hk
  set A := Am (S.A (S.out N j (j + h) ω)) with hAdef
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
  have hm0 := Dn.hms j (G.key (S.msgOf (S.out N j (j + h) ω)))
  have h3 : |G.z (S.msgOf (S.out N j (j + h) ω)) (emb i) *
        ms j (G.key (S.msgOf (S.out N j (j + h) ω))) -
      zc ((Ppl a).map A.mulVecLin) i| ≤
      (Rn + 1) * G.r (G.key (S.msgOf (S.out N j (j + h) ω))) *
        ms j (G.key (S.msgOf (S.out N j (j + h) ω))) := by
    calc |G.z (S.msgOf (S.out N j (j + h) ω)) (emb i) *
            ms j (G.key (S.msgOf (S.out N j (j + h) ω))) - zc ((Ppl a).map A.mulVecLin) i|
        ≤ |G.z (S.msgOf (S.out N j (j + h) ω)) (emb i) *
            ms j (G.key (S.msgOf (S.out N j (j + h) ω))) -
              zc ((Epl N j ω).map A.mulVecLin) i| +
          |zc ((Epl N j ω).map A.mulVecLin) i - zc ((Ppl a).map A.mulVecLin) i| :=
            abs_sub_le _ _ _
      _ ≤ ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
            G.r (G.key (S.msgOf (S.out N j (j + h) ω))) +
          Rn * (ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
            G.r (G.key (S.msgOf (S.out N j (j + h) ω)))) := add_le_add h1 h2
      _ = (Rn + 1) * G.r (G.key (S.msgOf (S.out N j (j + h) ω))) *
            ms j (G.key (S.msgOf (S.out N j (j + h) ω))) := by ring
  have e : G.z (S.msgOf (S.out N j (j + h) ω)) (emb i) -
      zc ((Ppl a).map A.mulVecLin) i / ms j (G.key (S.msgOf (S.out N j (j + h) ω))) =
      (G.z (S.msgOf (S.out N j (j + h) ω)) (emb i) *
        ms j (G.key (S.msgOf (S.out N j (j + h) ω))) - zc ((Ppl a).map A.mulVecLin) i) /
        ms j (G.key (S.msgOf (S.out N j (j + h) ω))) := by
    rw [sub_div, mul_div_assoc, div_self hm0.ne', mul_one]
  rw [e, abs_div, abs_of_pos hm0, div_le_iff₀ hm0]
  exact h3

/-- **The hypothesis `hnear` of the ordinary successor count from two groups of coordinates**
(the absolute plane and the full plane, "separately in each space", tex 3902–3903): if every
grid coordinate belongs to one of the two groups and each group has a common centre, so has the
grid. -/
theorem hnear_of_two {S : Skeleton K p₀} {h : ℕ} (G : ChartGrid S h) {R : ℝ} {n₁ n₂ : ℕ}
    (e₁ : Fin n₁ → Fin G.n) (e₂ : Fin n₂ → Fin G.n)
    (hcov : ∀ i : Fin G.n, (∃ i₁, e₁ i₁ = i) ∨ ∃ i₂, e₂ i₂ = i)
    (h₁ : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ ctr : Fin n₁ → ℝ, ∀ ω, (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        ∀ i, |G.z (S.msgOf (S.out N j (j + h) ω)) (e₁ i) - ctr i| ≤ R * G.r k)
    (h₂ : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ ctr : Fin n₂ → ℝ, ∀ ω, (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        ∀ i, |G.z (S.msgOf (S.out N j (j + h) ω)) (e₂ i) - ctr i| ≤ R * G.r k) :
    ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ ctr : Fin G.n → ℝ, ∀ ω, (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        ∀ i, |G.z (S.msgOf (S.out N j (j + h) ω)) i - ctr i| ≤ R * G.r k := by
  classical
  intro N ζ j m
  filter_upwards [h₁ N ζ j m, h₂ N ζ j m] with a ha₁ ha₂
  intro B k
  obtain ⟨c₁, hc₁⟩ := ha₁ B k
  obtain ⟨c₂, hc₂⟩ := ha₂ B k
  refine ⟨fun i => if hi : ∃ i₁, e₁ i₁ = i then c₁ hi.choose
    else if hi₂ : ∃ i₂, e₂ i₂ = i then c₂ hi₂.choose else 0, fun ω hω hsuc hB hk i => ?_⟩
  dsimp only
  split_ifs with hi hi₂
  · have := hc₁ ω hω hsuc hB hk hi.choose
    rwa [hi.choose_spec] at this
  · have := hc₂ ω hω hsuc hB hk hi₂.choose
    rwa [hi₂.choose_spec] at this
  · rcases hcov i with h' | h'
    · exact (hi h').elim
    · exact (hi₂ h').elim

/-- **The inputs of Lemma 9.6 for one group through the graph tests** (generic; the fields of
`StageDiscV7.NearTestsG` in the space of the group).  Further parameters: the frame `Fr` of the
source plane, the graph increment `Gi` of a partner plane over it, the coordinates `cx` of the
source first row, the pairing matrix `J`, the second row `yv` in the space of the group and the
test scale `ρs` of the group (`c D_j` for the absolute plane, tex 3873; `c_r e^{-j}` plus the
absolute increment `c D_j` for the full plane, tex 3887–3891).  Fields besides those of
`NearGroup`:
* `Ca, hA, hAi` (G): "Let the forward and inverse norms of the backward block matrix `A` be
  `O(e^h)`" (tex 3836–3837), for the induced map;
* `hJ` (G): "the symplectic pairing preserved on the absolute projection" (tex 3837; "The form
  descends through all kernel quotients here", tex 3845);
* `c₁, hnext` (G): "the next row bounded" (tex 3838);
* `Cx, hx` (G): the source first row is bounded (tex 3795);
* `CH, hH` (G): "suppose that `‖H_*‖ ≪ r_*`" (tex 3841);
* `Cm, hmain` (G): the main term in units of the next mesh of the group: "Thus the main term is
  `O(cD_{j+h})`" (tex 3881), "As `A` fixes `K`, the full gap is `O(e^{-h} t_*)`" (tex 3894);
* `Cnx, hnx` (G for the absolute plane: "the next width is at least a compact constant times
  `e^{-2h}` times the old one", tex 3882–3883; for the full plane the next width is
  `e^{-h} t_*` and the inequality contains the smallness of the absolute increment, class E:
  "Take the ratio of fine to coarse width below `e^{-10h}`, by using late hits at fixed `h`",
  tex 3887–3888);
* `hlate` (D): "Take `e^{2h} r_*` sufficiently small, by using late visits" (tex 3845–3846);
* `hRn` (D): the radius of the successor cells. -/
structure NearTestsGrp (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) (Rn : ℝ) {d' : ℕ}
    (Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d') (Fin d') ℝ)
    (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin d' → ℝ)) (Ppl : S.Pt → Submodule ℝ (Fin d' → ℝ))
    {n' : ℕ} (zc : Submodule ℝ (Fin d' → ℝ) → Fin n' → ℝ) (emb : Fin n' → Fin G.n)
    (ms : ℕ → G.α → ℝ) (Sc : ℕ → ℕ → S.X → Set S.Pt) {k : ℕ}
    (Fr : ℕ → ℕ → S.X → Matrix (Fin d') (Fin k) ℝ)
    (Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin d') (Fin k) ℝ)
    (cx : ℕ → ℕ → S.X → Fin k → ℝ) (J : Matrix (Fin d') (Fin d') ℝ)
    (yv : ℕ → ℕ → S.X → Fin d' → ℝ) (ρs : ℕ → ℕ → S.X → ℝ) where
  Lz : ℝ
  hLz : 0 ≤ Lz
  hms : ∀ j k, 0 < ms j k
  hz : ∀ N j ω, ω ∈ S.Ret N j ∩ S.Ret N (j + h) → ∀ i,
    |G.z (S.msgOf (S.out N j (j + h) ω)) (emb i) *
        ms j (G.key (S.msgOf (S.out N j (j + h) ω))) -
      zc ((Epl N j ω).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin) i| ≤
        ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
          G.r (G.key (S.msgOf (S.out N j (j + h) ω)))
  Ca : ℝ
  hCa : 0 ≤ Ca
  hA : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ v : Fin d' → ℝ,
    eucl (Am (S.A (S.out N j (j + h) ω)) *ᵥ v) ≤ Ca * Real.exp h * eucl v
  hAi : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ v : Fin d' → ℝ,
    eucl v ≤ Ca * Real.exp h * eucl (Am (S.A (S.out N j (j + h) ω)) *ᵥ v)
  hJ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    (Am (S.A (S.out N j (j + h) ω))).transpose * J * Am (S.A (S.out N j (j + h) ω)) = J
  c₁ : ℝ
  hc₁ : 0 ≤ c₁
  hnext : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ v₁ : Fin d' → ℝ,
    |v₁ ⬝ᵥ J *ᵥ (Real.exp h • (Am (S.A (S.out N j (j + h) ω)) *ᵥ yv N j ω))| ≤ c₁ * eucl v₁
  Cx : ℝ
  hCx : 0 ≤ Cx
  hx : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → eucl (Fr N j ω *ᵥ cx N j ω) ≤ Cx
  CH : ℝ
  hCH : 0 ≤ CH
  hH : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω, ∀ c,
    eucl (Gi N j ω a *ᵥ c) ≤ CH * ρs N j ω * eucl (Fr N j ω *ᵥ c)
  Cm : ℝ
  hmain : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
    Real.exp (-(h : ℝ)) * c₁ *
      distTo ((Epl N j ω).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin)
        (Am (S.A (S.out N j (j + h) ω)) *ᵥ (Gi N j ω a *ᵥ cx N j ω)) ≤
      Cm * (ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
        G.r (G.key (S.msgOf (S.out N j (j + h) ω))))
  Cnx : ℝ
  hCnx : 0 ≤ Cnx
  hnx : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    ρs N j ω ≤ Cnx * Real.exp (2 * h) *
      (ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
        G.r (G.key (S.msgOf (S.out N j (j + h) ω))))
  hlip : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω, ∀ δ' : ℝ,
    (∀ x ∈ (Ppl a).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin,
      distTo ((Epl N j ω).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin) x ≤ δ' * eucl x) →
    ∀ i, |zc ((Epl N j ω).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin) i -
      zc ((Ppl a).map (Am (S.A (S.out N j (j + h) ω))).mulVecLin) i| ≤ Lz * δ'
  hlate : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    Ca ^ 2 * Real.exp (2 * h) * CH * ρs N j ω ≤ 1 / 2
  hRn : Lz * (2 * (Cm + c₁ * Ca * Cx * Cnx + Ca ^ 2 * Cnx)) ≤ Rn

/-- **Lemma 9.6 through success for one group, derived** (as `NearTestsG.toNearPinned`, same proof
in the space of the group): at a retained candidate `ω` and a partner `a` of the success set, the
test conclusion `htest` (the increment is within `τ ρ_s` of the rank-one map `v ↦ Ω(v, y) w`) and
the source identity `Ω(x, y) = 1` (`hsec`) give the hypotheses of `dist_transport_le`, with the
chart norms `C_a e^h` and the scale relation from the tolerance `τ ≤ e^{-10h}` ("`η_* ≪ e^{-10h}`",
tex 3874). Hypotheses of the conversion, for each group: `hE`, `hFi`, `hP`, `htest`, `hsec`, `hτ`,
`hρ`. -/
noncomputable def NearTestsGrp.toNearGroup {S : Skeleton K p₀} {h : ℕ} {G : ChartGrid S h}
    {Rn : ℝ} {d' : ℕ} {Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d') (Fin d') ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin d' → ℝ)} {Ppl : S.Pt → Submodule ℝ (Fin d' → ℝ)}
    {n' : ℕ} {zc : Submodule ℝ (Fin d' → ℝ) → Fin n' → ℝ} {emb : Fin n' → Fin G.n}
    {ms : ℕ → G.α → ℝ} {Sc : ℕ → ℕ → S.X → Set S.Pt} {k : ℕ}
    {Fr : ℕ → ℕ → S.X → Matrix (Fin d') (Fin k) ℝ}
    {Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin d') (Fin k) ℝ}
    {cx : ℕ → ℕ → S.X → Fin k → ℝ} {J : Matrix (Fin d') (Fin d') ℝ}
    {yv : ℕ → ℕ → S.X → Fin d' → ℝ} {ρs : ℕ → ℕ → S.X → ℝ}
    (Nt : NearTestsGrp S G Rn Am Epl Ppl zc emb ms Sc Fr Gi cx J yv ρs) {τ : ℝ}
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ Real.exp (-(10 * (h : ℝ))))
    (hρ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → 0 ≤ ρs N j ω)
    (hE : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      ∀ v, v ∈ Epl N j ω ↔ ∃ c, v = Fr N j ω *ᵥ c)
    (hFi : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      IsUnit ((Fr N j ω).transpose * Fr N j ω).det)
    (hP : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
      ∀ x ∈ Ppl a, ∃ c, x = Fr N j ω *ᵥ c + Gi N j ω a *ᵥ c)
    (htest : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
      ∃ w : Fin d' → ℝ, ∀ c, eucl (Gi N j ω a *ᵥ c -
        ((Fr N j ω *ᵥ c) ⬝ᵥ J *ᵥ yv N j ω) • w) ≤ τ * ρs N j ω * eucl (Fr N j ω *ᵥ c))
    (hsec : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      (Fr N j ω *ᵥ cx N j ω) ⬝ᵥ J *ᵥ yv N j ω = 1) :
    NearGroup S G Rn Am Epl Ppl zc emb ms Sc where
  Lz := Nt.Lz
  hms := Nt.hms
  hz := Nt.hz
  h96 := by
    intro N ζ j m
    refine Filter.Eventually.of_forall fun a ω hω ha => ?_
    have h1 : ω ∈ S.Ret N j := hω.1.1.2
    have h2 : ω ∈ S.Ret N (j + h) := hω.1.2
    obtain ⟨w, hw⟩ := htest N j ω h1 h2 a ha
    set A := Am (S.A (S.out N j (j + h) ω)) with hAdef
    set F := Fr N j ω with hFdef
    set Gm := Gi N j ω a with hGdef
    set ρ := ρs N j ω with hρdef
    set r := ms j (G.key (S.msgOf (S.out N j (j + h) ω))) *
      G.r (G.key (S.msgOf (S.out N j (j + h) ω))) with hrdef
    have hr : 0 < r := mul_pos (Nt.hms _ _) (G.hr _)
    have hρ0 : 0 ≤ ρ := hρ N j ω h1 h2
    have hC := Nt.hCa
    have he : 0 < Real.exp (h : ℝ) := Real.exp_pos _
    set aa := Nt.Ca * Real.exp (h : ℝ) with haa
    have haa0 : 0 ≤ aa := mul_nonneg hC he.le
    have hA : ∀ v : Fin d' → ℝ, eucl (A *ᵥ v) ≤ aa * eucl v := fun v => Nt.hA N j ω h1 h2 v
    have hAi : ∀ v : Fin d' → ℝ, eucl v ≤ aa * eucl (A *ᵥ v) := fun v => Nt.hAi N j ω h1 h2 v
    have haa2 : aa * aa = Nt.Ca ^ 2 * Real.exp (2 * h) := by
      rw [haa, show (2 : ℝ) * h = h + h by ring, Real.exp_add]; ring
    have hFi' := hFi N j ω h1 h2
    have hδ0 : 0 ≤ τ * ρ := mul_nonneg hτ0 hρ0
    refine ⟨graphMat F Gm, J, yv N j ω, w, aa, aa, Nt.c₁, τ * ρ, haa0, haa0, Nt.hc₁, hδ0,
      hA, hAi, Nt.hJ N j ω h1 h2, Nt.hnext N j ω h1 h2, ?_, ?_, ?_, Nt.hlip N j ω h1 h2 a ha,
      ?_⟩
    · -- the graph map modulo the source plane
      intro v hv
      obtain ⟨c, rfl⟩ := (hE N j ω h1 h2 v).1 hv
      rw [graphMat_mulVec Gm hFi' c]
      exact (distTo_le_eucl _ _).trans (hw c)
    · -- the perturbation is small
      intro v hv
      obtain ⟨c, rfl⟩ := (hE N j ω h1 h2 v).1 hv
      rw [graphMat_mulVec Gm hFi' c]
      have hH := Nt.hH N j ω h1 h2 a ha c
      have hl := Nt.hlate N j ω h1 h2
      have hCHρ : 0 ≤ Nt.CH * ρ := mul_nonneg Nt.hCH hρ0
      calc eucl (A *ᵥ (Gm *ᵥ c)) ≤ aa * eucl (Gm *ᵥ c) := hA _
        _ ≤ aa * (Nt.CH * ρ * eucl (F *ᵥ c)) := mul_le_mul_of_nonneg_left hH haa0
        _ ≤ aa * (Nt.CH * ρ * (aa * eucl (A *ᵥ (F *ᵥ c)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAi _) hCHρ) haa0
        _ = (Nt.Ca ^ 2 * Real.exp (2 * h) * Nt.CH * ρ) * eucl (A *ᵥ (F *ᵥ c)) := by
            rw [← haa2]; ring
        _ ≤ 1 / 2 * eucl (A *ᵥ (F *ᵥ c)) :=
            mul_le_mul_of_nonneg_right hl (eucl_nonneg _)
        _ = eucl (A *ᵥ (F *ᵥ c)) / 2 := by ring
    · -- the partner plane is the graph over the source plane
      intro x hx
      obtain ⟨c, rfl⟩ := hP N j ω h1 h2 a ha x hx
      exact ⟨F *ᵥ c, (hE N j ω h1 h2 _).2 ⟨c, rfl⟩, by rw [graphMat_mulVec Gm hFi' c]⟩
    · -- the scale relation
      set Dm := distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ (Gm *ᵥ cx N j ω)) with hDm
      have hw0 : eucl (w - Gm *ᵥ cx N j ω) ≤ τ * ρ * Nt.Cx := by
        have := hw (cx N j ω)
        rw [hsec N j ω h1 h2, one_smul] at this
        rw [← eucl_neg, neg_sub]
        exact this.trans (mul_le_mul_of_nonneg_left (Nt.hx N j ω h1 h2) hδ0)
      have hdw : distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w) ≤ Dm + aa * (τ * ρ * Nt.Cx) := by
        have e : A *ᵥ w = A *ᵥ (Gm *ᵥ cx N j ω) + A *ᵥ (w - Gm *ᵥ cx N j ω) := by
          rw [← Matrix.mulVec_add, add_sub_cancel]
        rw [e]
        refine (distTo_add_le _ _ _).trans (add_le_add le_rfl ?_)
        exact (distTo_le_eucl _ _).trans ((hA _).trans (mul_le_mul_of_nonneg_left hw0 haa0))
      have hmain := Nt.hmain N j ω h1 h2 a ha
      have hnx := Nt.hnx N j ω h1 h2
      -- the pinned tolerance
      have hδ1 : τ * ρ * Real.exp (2 * h) ≤ Nt.Cnx * r := by
        have hk : Real.exp (-(10 * (h : ℝ))) * Real.exp (2 * h) * Real.exp (2 * h) ≤ 1 := by
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
          have : (0 : ℝ) ≤ h := Nat.cast_nonneg h
          linarith
        have hCr : 0 ≤ Nt.Cnx * r := mul_nonneg Nt.hCnx hr.le
        calc τ * ρ * Real.exp (2 * h) ≤ Real.exp (-(10 * (h : ℝ))) * ρ * Real.exp (2 * h) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ hρ0) (Real.exp_pos _).le
          _ ≤ Real.exp (-(10 * (h : ℝ))) * (Nt.Cnx * Real.exp (2 * h) * r) *
                Real.exp (2 * h) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnx (Real.exp_pos _).le)
                (Real.exp_pos _).le
          _ = (Real.exp (-(10 * (h : ℝ))) * Real.exp (2 * h) * Real.exp (2 * h)) *
                (Nt.Cnx * r) := by ring
          _ ≤ 1 * (Nt.Cnx * r) := mul_le_mul_of_nonneg_right hk hCr
          _ = Nt.Cnx * r := one_mul _
      have hδ2 : τ * ρ ≤ Nt.Cnx * r := by
        have h1e : 1 ≤ Real.exp (2 * h) := Real.one_le_exp (by positivity)
        nlinarith
      have hehaa : Real.exp (-(h : ℝ)) * aa = Nt.Ca := by
        rw [haa, ← mul_assoc, mul_comm (Real.exp _) Nt.Ca, mul_assoc, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, mul_one]
      have hc₁ := Nt.hc₁
      have hCx := Nt.hCx
      have hterm1 : Real.exp (-(h : ℝ)) * Nt.c₁ *
          distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w) ≤
          Nt.Cm * r + Nt.c₁ * Nt.Ca * Nt.Cx * (Nt.Cnx * r) := by
        have hec : 0 ≤ Real.exp (-(h : ℝ)) * Nt.c₁ := mul_nonneg (Real.exp_pos _).le hc₁
        calc Real.exp (-(h : ℝ)) * Nt.c₁ * distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w)
            ≤ Real.exp (-(h : ℝ)) * Nt.c₁ * (Dm + aa * (τ * ρ * Nt.Cx)) :=
              mul_le_mul_of_nonneg_left hdw hec
          _ = Real.exp (-(h : ℝ)) * Nt.c₁ * Dm +
                Nt.c₁ * (Real.exp (-(h : ℝ)) * aa) * Nt.Cx * (τ * ρ) := by ring
          _ = Real.exp (-(h : ℝ)) * Nt.c₁ * Dm + Nt.c₁ * Nt.Ca * Nt.Cx * (τ * ρ) := by
              rw [hehaa]
          _ ≤ Nt.Cm * r + Nt.c₁ * Nt.Ca * Nt.Cx * (Nt.Cnx * r) :=
              add_le_add hmain (mul_le_mul_of_nonneg_left hδ2
                (mul_nonneg (mul_nonneg hc₁ hC) hCx))
      have hterm2 : aa * aa * (τ * ρ) ≤ Nt.Ca ^ 2 * (Nt.Cnx * r) := by
        rw [haa2]
        calc Nt.Ca ^ 2 * Real.exp (2 * h) * (τ * ρ) = Nt.Ca ^ 2 * (τ * ρ * Real.exp (2 * h)) := by
              ring
          _ ≤ Nt.Ca ^ 2 * (Nt.Cnx * r) := mul_le_mul_of_nonneg_left hδ1 (sq_nonneg _)
      have hsum : 2 * (Real.exp (-(h : ℝ)) * Nt.c₁ *
          distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w) + aa * aa * (τ * ρ)) ≤
          2 * (Nt.Cm + Nt.c₁ * Nt.Ca * Nt.Cx * Nt.Cnx + Nt.Ca ^ 2 * Nt.Cnx) * r := by
        nlinarith
      calc Nt.Lz * (2 * (Real.exp (-(h : ℝ)) * Nt.c₁ *
            distTo ((Epl N j ω).map A.mulVecLin) (A *ᵥ w) + aa * aa * (τ * ρ)))
          ≤ Nt.Lz * (2 * (Nt.Cm + Nt.c₁ * Nt.Ca * Nt.Cx * Nt.Cnx + Nt.Ca ^ 2 * Nt.Cnx) * r) :=
            mul_le_mul_of_nonneg_left hsum Nt.hLz
        _ = (Nt.Lz * (2 * (Nt.Cm + Nt.c₁ * Nt.Ca * Nt.Cx * Nt.Cnx + Nt.Ca ^ 2 * Nt.Cnx))) * r := by
            ring
        _ ≤ Rn * r := mul_le_mul_of_nonneg_right Nt.hRn hr.le

/-- **The inputs of Lemma 9.6 with two groups of coordinates** (the field of the stage that
replaces `NearTestsG`).

*Group 1, the full plane* ("The full plane", tex 3885–3894): the objects are the parameters of
the structure, as for `NearTestsG` (source planes `Epl`, partner planes `Ppl`, frame `Fr`, graph
increment `Gi`, first-row coordinates `cx`, pairing `J`, second row `S.y`, test scale `ρs`), in
the space `Fin K.d → ℝ` with the block matrix itself.  Chosen by the prover (D): the number
`n₁` of coordinates of the group, the smooth coordinates `zc₁` of the full plane, their place
`e₁` among the grid coordinates and the mesh `ms₁` (for the paper `c_r e^{-(j+h)}`).  `T₁` are
the test inputs of the group (classes in `NearTestsGrp`).

*Group 2, the projection* ("The absolute plane", tex 3871–3883: "Apply Lemma 9.6 first to `E = P`
in absolute coordinates, with `A = A_a` and `r_* = cD_j`"): **all objects are chosen by the
prover** and are not pinned to the plaque here: the space `Fin d₂ → ℝ`, the induced map `Am`, the
planes `Epl₂`, `Ppl₂`, the coordinates `zc₂`, `e₂`, the mesh `ms₂` (for the paper `c e^{-m'}` with
`m'` the integer of the next message), the frame, increment, row, pairing and test scale.  `T₂` are
the test inputs; `hρ₂`, `hE₂`, `hFi₂`, `hP₂` are (D/G) (the planes are spanned by the frame, the
frame is injective, the partner plane is the graph of the increment); `htest₂` is: the first part
of (eq:tests) through success, "By (eq:tests) take `[w] ∈ G^⊥/P` of size `O(cD_j)` and
`η_* ≪ e^{-10h}`" (tex 3873–3874); `hsec₂` is (G): "since `Ω(πx, πy) = 1`" (tex 3874).  For group 1
the corresponding statements are proved on the stratum and are hypotheses of `NearTwo.hnear`.

`hcov` (D): every grid coordinate belongs to one of the two groups.

Status: group 2 is an input in generic form. -/
structure NearTwo (S : Skeleton K p₀) {h : ℕ} (G : ChartGrid S h) (Rn : ℝ)
    (Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)) (Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ))
    (Sc : ℕ → ℕ → S.X → Set S.Pt) {k : ℕ}
    (Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ)
    (Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin K.d) (Fin k) ℝ)
    (cx : ℕ → ℕ → S.X → Fin k → ℝ) (J : Matrix (Fin K.d) (Fin K.d) ℝ)
    (ρs : ℕ → ℕ → S.X → ℝ) (τ : ℝ) where
  n₁ : ℕ
  zc₁ : Submodule ℝ (Fin K.d → ℝ) → Fin n₁ → ℝ
  e₁ : Fin n₁ → Fin G.n
  ms₁ : ℕ → G.α → ℝ
  T₁ : NearTestsGrp S G Rn (fun B => B) Epl Ppl zc₁ e₁ ms₁ Sc Fr Gi cx J
    (fun N j ω => S.y N j ω) ρs
  d₂ : ℕ
  Am : Matrix (Fin K.d) (Fin K.d) ℝ → Matrix (Fin d₂) (Fin d₂) ℝ
  Epl₂ : ℕ → ℕ → S.X → Submodule ℝ (Fin d₂ → ℝ)
  Ppl₂ : S.Pt → Submodule ℝ (Fin d₂ → ℝ)
  n₂ : ℕ
  zc₂ : Submodule ℝ (Fin d₂ → ℝ) → Fin n₂ → ℝ
  e₂ : Fin n₂ → Fin G.n
  ms₂ : ℕ → G.α → ℝ
  k₂ : ℕ
  Fr₂ : ℕ → ℕ → S.X → Matrix (Fin d₂) (Fin k₂) ℝ
  Gi₂ : ℕ → ℕ → S.X → S.Pt → Matrix (Fin d₂) (Fin k₂) ℝ
  cx₂ : ℕ → ℕ → S.X → Fin k₂ → ℝ
  J₂ : Matrix (Fin d₂) (Fin d₂) ℝ
  yv₂ : ℕ → ℕ → S.X → Fin d₂ → ℝ
  ρs₂ : ℕ → ℕ → S.X → ℝ
  T₂ : NearTestsGrp S G Rn Am Epl₂ Ppl₂ zc₂ e₂ ms₂ Sc Fr₂ Gi₂ cx₂ J₂ yv₂ ρs₂
  hρ₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → 0 ≤ ρs₂ N j ω
  hE₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    ∀ v, v ∈ Epl₂ N j ω ↔ ∃ c, v = Fr₂ N j ω *ᵥ c
  hFi₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    IsUnit ((Fr₂ N j ω).transpose * Fr₂ N j ω).det
  hP₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
    ∀ x ∈ Ppl₂ a, ∃ c, x = Fr₂ N j ω *ᵥ c + Gi₂ N j ω a *ᵥ c
  htest₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
    ∃ w : Fin d₂ → ℝ, ∀ c, eucl (Gi₂ N j ω a *ᵥ c -
      ((Fr₂ N j ω *ᵥ c) ⬝ᵥ J₂ *ᵥ yv₂ N j ω) • w) ≤ τ * ρs₂ N j ω * eucl (Fr₂ N j ω *ᵥ c)
  hsec₂ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
    (Fr₂ N j ω *ᵥ cx₂ N j ω) ⬝ᵥ J₂ *ᵥ yv₂ N j ω = 1
  hcov : ∀ i : Fin G.n, (∃ i₁, e₁ i₁ = i) ∨ ∃ i₂, e₂ i₂ = i

/-- **The hypothesis `hnear` of the ordinary successor count from the two groups** (Lemma 9.6
applied in the full space and in the projection, `NearTestsGrp.toNearGroup`,
`NearGroup.hnear`, `hnear_of_two`).  Hypotheses: the tolerance `τ ≤ e^{-10h}` and, for group 1,
the statements proved on the stratum (as for `NearTestsG.toNearPinned`). -/
theorem NearTwo.hnear {S : Skeleton K p₀} {h : ℕ} {G : ChartGrid S h} {Rn : ℝ}
    {Epl : ℕ → ℕ → S.X → Submodule ℝ (Fin K.d → ℝ)} {Ppl : S.Pt → Submodule ℝ (Fin K.d → ℝ)}
    {Sc : ℕ → ℕ → S.X → Set S.Pt} {k : ℕ}
    {Fr : ℕ → ℕ → S.X → Matrix (Fin K.d) (Fin k) ℝ}
    {Gi : ℕ → ℕ → S.X → S.Pt → Matrix (Fin K.d) (Fin k) ℝ}
    {cx : ℕ → ℕ → S.X → Fin k → ℝ} {J : Matrix (Fin K.d) (Fin K.d) ℝ}
    {ρs : ℕ → ℕ → S.X → ℝ} {τ : ℝ}
    (D : NearTwo S G Rn Epl Ppl Sc Fr Gi cx J ρs τ)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ Real.exp (-(10 * (h : ℝ))))
    (hρ : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → 0 ≤ ρs N j ω)
    (hE : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      ∀ v, v ∈ Epl N j ω ↔ ∃ c, v = Fr N j ω *ᵥ c)
    (hFi : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      IsUnit ((Fr N j ω).transpose * Fr N j ω).det)
    (hP : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
      ∀ x ∈ Ppl a, ∃ c, x = Fr N j ω *ᵥ c + Gi N j ω a *ᵥ c)
    (htest : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) → ∀ a ∈ Sc N j ω,
      ∃ w : Fin K.d → ℝ, ∀ c, eucl (Gi N j ω a *ᵥ c -
        ((Fr N j ω *ᵥ c) ⬝ᵥ J *ᵥ S.y N j ω) • w) ≤ τ * ρs N j ω * eucl (Fr N j ω *ᵥ c))
    (hsec : ∀ N j ω, ω ∈ S.Ret N j → ω ∈ S.Ret N (j + h) →
      (Fr N j ω *ᵥ cx N j ω) ⬝ᵥ J *ᵥ S.y N j ω = 1)
    (hSc : ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ ω,
      (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → a ∈ Sc N j ω) :
    ∀ N ζ j m, ∀ᵐ a ∂(S.κ N ζ j m), ∀ B : Matrix (Fin K.d) (Fin K.d) ℝ, ∀ k : G.α,
      ∃ ctr : Fin G.n → ℝ, ∀ ω, (ω ∈ S.Lab ζ ∩ S.Ret N j ∩ S.Ret N (j + h) ∧ S.msg N j ω = m) →
        a ∈ S.Suc N j ω → S.A (S.out N j (j + h) ω) = B →
        G.key (S.msgOf (S.out N j (j + h) ω)) = k →
        ∀ i, |G.z (S.msgOf (S.out N j (j + h) ω)) i - ctr i| ≤ (Rn + 1) * G.r k :=
  hnear_of_two G D.e₁ D.e₂ D.hcov
    ((D.T₁.toNearGroup hτ0 hτ hρ hE hFi hP htest hsec).hnear hSc)
    ((D.T₂.toNearGroup hτ0 hτ D.hρ₂ D.hE₂ D.hFi₂ D.hP₂ D.htest₂ D.hsec₂).hnear hSc)

end NearTwoMesh
end RationalBilliards
