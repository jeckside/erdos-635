# Reading the formal proof

Start with [the statement audit](checks/Codex635Statement.lean). It checks the forbidden-pair predicate directly against consecutive multiples. It also checks the maximum and gives both constants, with the quantifiers in the order used in Theorem 1.1.

| Part of the argument | Source declaration |
| --- | --- |
| Real thresholds and the two conclusions | [`admissible_iff`](lean/Codex635Maximum.lean#L19), [`M_one`](lean/Codex635Maximum.lean#L59), [`M_excess`](lean/Codex635Maximum.lean#L66) |
| The finite maximum and its witnesses | [`M`](lean/Codex635Maximum.lean#L46), [`attained`](lean/Codex635Maximum.lean#L48), [`card_le`](lean/Codex635Maximum.lean#L56) |
| §2. Integer condition and counting by odd neighbors | [`IsValidSet`](lean/Erdos635/Basic.lean#L45), [`card_le_of_weight_assignment`](lean/Erdos635/Basic.lean#L351) |
| §3. Upper constant for all sizes | [`C_main`](lean/Erdos635/Main.lean#L34) |
| §4. Recovery of a step lost on both sides | [`double_loss_restoration`](lean/Erdos635/Reservations.lean#L619) |
| §§5–6. Selecting one marker and charging the rest | [`markerWinner`](lean/Erdos635/MarkerSetup.lean#L1028), [`removed_marker_sum`](lean/Erdos635/CodexMarkerBridge.lean#L161) |
| §6. Capacity at a single odd vertex | [`totalWeight_cap`](lean/Erdos635/SlotCapacity.lean#L1355) |
| §7. Dyadic counting and ordinary senders | [`binary_windows_sum_bound`](lean/Erdos635/Windows.lean#L144), [`ordinary_shortfall_sum_le`](lean/Erdos635/CodexOrdinaryBridge.lean#L60) |
| §7. Discarded vertices, boundary strip and large primes | [`discarded_shortfall_sum_le`](lean/Erdos635/StripAndLPShortfall.lean#L220), [`strip_shortfall_sum_le`](lean/Erdos635/StripAndLPShortfall.lean#L658), [`upperLP_shortfall_sum_le`](lean/Erdos635/StripAndLPShortfall.lean#L1360) |
| §7. Shifted steps in the last class | [`shift_balance`](lean/Erdos635/CodexE1Balances.lean#L89), [`e1_shortfall_sum_le`](lean/Erdos635/CodexE1Shortfall.lean#L67) |
| §7. Total deficit and integer maximum | [`totalWeight_shortfall_le`](lean/Erdos635/Main.lean#L66), [`maxCard`](lean/Erdos635/Main.lean#L222), [`erdos_635_maxCard_theta`](lean/Erdos635/Main.lean#L236) |

## How to interpret the checks

* [The bridge](checks/Codex635Bridge.lean) equates the real and integer definitions on integral thresholds and checks local statements corresponding to [Formal Conjectures PR 7346](https://github.com/google-deepmind/formal-conjectures/pull/7346) at revision `4bc2265a`. It imports only this project.
* [The dependency audit](checks/Codex635Axioms.lean) visits all 54 local modules and rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`. With the pinned sources it inspects 1,881 declarations, including 1,677 theorem declarations. The Lean kernel checks the formal statements. Relating the exposition to those statements also requires mathematical reading.
* [The extra finite tests](checks/crosscheck.py) generate the compatibility graph directly, compute maximum cliques by coloring and compare the optima with both solvers in `verify_all.py`. They check 480 witnesses, 5,000 prefixes of the lower construction and all 589,824 pairs of a threshold in 1 through 9 and a subset of 16 vertices. They also check rational certificates and a lower estimate for the explicit upper constant at threshold two. The finite certificates use surrogate weights. The asymptotic proof is in Lean.
