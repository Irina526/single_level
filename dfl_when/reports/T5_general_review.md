# T5. Referee and novelty check of theory_general.md (17 December 2026)

Two AI agents: one refereed Draft 1 by hand, one searched the web. Their findings are worked into Draft 2. This is the list of what changed.

**Wrong in Draft 1, corrected**
- Theorem 13(b): the active certain normals must be independent everywhere, otherwise the normal cone can collapse at single contexts.
- "In the excess form spreads drop out": only for threshold 0.
- Every-context remark after Theorem 11: needs the size calibrated in each context.
- Corollary 1 for the excess form with a fixed threshold: false.
- Test y s = s_0: does not apply if the cost is certain at the one-size decision (inventory).
- Theorem 14(b): the assumption could not hold with a free promise. Now a local estimate.
- Theorem 14(c), lower bound for the joint count: false. Now a remark for single risks.

**Confirmed:** Theorems 10, 11, 12, 13(a), 14(a), the newsvendor lemma, Proposition 15.

**Open**
- Nobody has gone over the corrections.
- Analyticity (Theorem 13(a)) is not shown for the LRO examples.
- Cited theorems were checked from memory only: Rockafellar-Wets 14.60, Mityagin, Uryasev, van Ackooij-Henrion.
- To read by hand: Conformal Robustness Control (ICLR 2026), Wang, Fu, Zeng 2018 (PMC6051551).

Novelty: see Section 9 of theory_general.md.
