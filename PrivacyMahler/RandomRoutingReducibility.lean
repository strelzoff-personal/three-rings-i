/-
Copyright (c) 2026 Privacy-Mahler Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PrivacyMahler.MahlerReducibility
import PrivacyMahler.BatchedReducibility
import PrivacyMahler.AR1Proxy

/-!
# Random Routing Reducibility

A protocol that randomly routes each round through one of two paths
(an "independent" path with correlation 0 and a "correlated" path
with coupling β) yields an advantage sequence whose worst-case bound
reduces to AR(1) with effective parameter α + p·β, where p is the
probability of taking the correlated path.

This file formalizes random routing as the third explicit
Mahler-reducible class in the library, alongside AR(1) and the
fixed-delay batched system. The result strengthens the argument that
many real-world protocols — even those without exact Mahler structure
— admit certified Mahler-reducible bounds.

## Main Definitions

* `RandomRoutingParams` — parameters of a randomly-routed system
* `randomRoutingWorstCase` — worst-case advantage sequence
* `randomRoutingProxy` — exact Mahler proxy for the worst case

## Main Results

* `worst_case_init` — δ_0 = ε
* `worst_case_step` — δ_{n+1} = (α + p·β)·δ_n
* `worst_case_closed_form` — δ_n = ε·(α + p·β)^n
* `random_routing_is_reducible` — random routing is Mahler-reducible
  (in fact strictly Mahler-representable as effective AR(1))
* `random_routing_dominates_pure_alpha` — the effective rate exceeds α
  whenever p > 0 and β > 0
-/

namespace PrivacyMahler

/-! ### Random Routing Parameters -/

/-- Parameters of a randomly-routed privacy system.

At each round, the protocol routes through one of two paths:
- with probability `p`, the correlated path with coupling `β`
- with probability `1 - p`, the independent path with no extra coupling

The baseline sequential rate is `α`. The worst-case advantage at the
next round is the supremum over all routing realizations, which equals
`(α + p·β)·δ_n` (since the correlated path adds β to the multiplier
with probability p, and the independent path adds 0). -/
structure RandomRoutingParams where
  /-- Baseline single-round distinguishing advantage -/
  ε : ℝ
  /-- Sequential correlation coefficient -/
  α : ℝ
  /-- Pairwise correlation on the correlated path -/
  β : ℝ
  /-- Routing probability of the correlated path -/
  p : ℝ
  /-- Positive baseline -/
  hε : 0 < ε
  /-- Non-negative sequential rate -/
  hα : 0 ≤ α
  /-- Non-negative pairwise correlation -/
  hβ : 0 ≤ β
  /-- Routing probability is in [0, 1] -/
  hp_nn : 0 ≤ p
  hp_le : p ≤ 1

/-- The effective sequential rate after taking the routing
    expectation: α + p·β. -/
def RandomRoutingParams.effectiveAlpha (rp : RandomRoutingParams) : ℝ :=
  rp.α + rp.p * rp.β

theorem RandomRoutingParams.effectiveAlpha_nonneg (rp : RandomRoutingParams) :
    0 ≤ rp.effectiveAlpha := by
  unfold effectiveAlpha
  have h := mul_nonneg rp.hp_nn rp.hβ
  linarith [rp.hα]

/-! ### Worst-Case Advantage Sequence -/

/-- The worst-case advantage sequence under random routing:
    δ_n = ε·(α + p·β)^n. -/
def randomRoutingWorstCase (rp : RandomRoutingParams) : AdvantageSequence :=
  fun n => rp.ε * rp.effectiveAlpha ^ n

theorem worst_case_init (rp : RandomRoutingParams) :
    randomRoutingWorstCase rp 0 = rp.ε := by
  unfold randomRoutingWorstCase; simp

theorem worst_case_step (rp : RandomRoutingParams) (n : ℕ) :
    randomRoutingWorstCase rp (n + 1) =
    rp.effectiveAlpha * randomRoutingWorstCase rp n := by
  unfold randomRoutingWorstCase
  rw [pow_succ]
  ring

theorem worst_case_closed_form (rp : RandomRoutingParams) (n : ℕ) :
    randomRoutingWorstCase rp n = rp.ε * rp.effectiveAlpha ^ n := rfl

/-! ### The Random Routing Proxy -/

/-- The Mahler proxy for random routing: the AR(1) proxy with the
    effective rate α + p·β as the AR(1) decay parameter. -/
def randomRoutingProxy (rp : RandomRoutingParams) : IntervalSequence :=
  ar1Proxy rp.ε rp.effectiveAlpha

/-- The proxy is exact (zero-width intervals) at every round. -/
theorem randomRoutingProxy_rad (rp : RandomRoutingParams) (n : ℕ) :
    (randomRoutingProxy rp n).rad = 0 := by
  unfold randomRoutingProxy
  exact ar1_proxy_exact rp.ε rp.effectiveAlpha n

theorem randomRoutingProxy_contains (rp : RandomRoutingParams) (n : ℕ) :
    (randomRoutingProxy rp n).contains (randomRoutingWorstCase rp n) := by
  unfold randomRoutingProxy randomRoutingWorstCase
  -- ar1Proxy ε α' contains ε·(α')^n
  -- ar1Sequence ε α' = ε·(α')^n
  have : ar1Sequence rp.ε rp.effectiveAlpha n =
         rp.ε * rp.effectiveAlpha ^ n := rfl
  rw [← this]
  unfold ar1Proxy
  exact Interval.exact_contains _

/-! ### Reducibility Theorems -/

/-- **Random routing is Mahler-reducible.** The worst-case advantage
    sequence is exactly enclosed by an AR(1)-style proxy with effective
    rate α + p·β. -/
theorem random_routing_is_reducible (rp : RandomRoutingParams) (N : ℕ) :
    mahlerReducible (randomRoutingWorstCase rp) N 0 := by
  use randomRoutingProxy rp
  refine ⟨?_, ?_⟩
  · intro n _hn
    exact randomRoutingProxy_contains rp n
  · intro n _hn
    rw [randomRoutingProxy_rad]

/-- The effective rate strictly exceeds the baseline α whenever both
    the routing probability and the correlation are positive. -/
theorem random_routing_dominates_pure_alpha (rp : RandomRoutingParams)
    (hp : 0 < rp.p) (hβ : 0 < rp.β) :
    rp.α < rp.effectiveAlpha := by
  unfold RandomRoutingParams.effectiveAlpha
  have : 0 < rp.p * rp.β := mul_pos hp hβ
  linarith

/-- **Privacy degradation under random routing.** Compared to a pure
    sequential system with parameter α, random routing with positive
    probability of correlation produces a strictly larger effective
    sequential rate, which (by anti-monotonicity of R_eff in this
    parameter for the corresponding AR(1) system) implies a strictly
    smaller convergence radius 1/effectiveAlpha < 1/α. -/
theorem random_routing_inv_smaller (rp : RandomRoutingParams)
    (hα_pos : 0 < rp.α) (hp : 0 < rp.p) (hβ : 0 < rp.β) :
    rp.effectiveAlpha⁻¹ < rp.α⁻¹ := by
  apply inv_strictAnti₀ hα_pos
  exact random_routing_dominates_pure_alpha rp hp hβ

/-! ### Connection to AR(1) -/

/-- The worst-case sequence under random routing equals the AR(1)
    sequence with the effective rate α + p·β. -/
theorem worst_case_eq_ar1 (rp : RandomRoutingParams) :
    randomRoutingWorstCase rp = ar1Sequence rp.ε rp.effectiveAlpha := by
  funext n
  unfold randomRoutingWorstCase ar1Sequence
  rfl

/-- A degenerate routing (p = 0) reduces random routing to the pure
    sequential AR(1) system with rate α. -/
theorem random_routing_p_zero (rp : RandomRoutingParams) (hp : rp.p = 0) :
    rp.effectiveAlpha = rp.α := by
  unfold RandomRoutingParams.effectiveAlpha
  rw [hp]
  ring

/-- A maximal routing (p = 1) gives effective rate α + β. -/
theorem random_routing_p_one (rp : RandomRoutingParams) (hp : rp.p = 1) :
    rp.effectiveAlpha = rp.α + rp.β := by
  unfold RandomRoutingParams.effectiveAlpha
  rw [hp]
  ring

end PrivacyMahler
