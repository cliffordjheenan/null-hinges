# Attack on papers/sheet-waves, 2026-12-23
By Claude, who also wrote the paper: not an independent referee. Scripts and output: `papers/sheet-waves/attack/`.
| Step | Test | Result |
|---|---|---|
| Theorem 1, determinants | all 24 orders, random phi | holds |
| Null hinges as a limit | lengths of a strong wave shaken by 1e-3 to 1e-6 | bends change in proportion: continuous |
| y^m, m to 5 | m = 1 to 7 | holds to 5, fails at 6 and 7 |
| Theorem 3 as printed | full equations, new shapes; NULL: sizes off by 0.01 | 8e-15; NULL fails, 2e-1 |
| Identity (11) | symbolic, general triangle | holds |
| Relations (20) | unknown bends, closure and turn only; NULL: no turn | forced; NULL not forced |
| F has a simple zero on the axis | full matrix, kappa 0.4, 0.6 | zero there, growing in proportion off it; at 1/3 zero everywhere sampled, to about 0.1 against 3 to 60 elsewhere |
Corrected: "requires only traceless" (it suffices); "focuses" (a size that is not positive; the smooth wave focuses to a line); "alone" (the turn is needed too).
Not tested: the degree count of section 4 of the first paper, re-read only. Not done: a reading by a person.
Found at the last proofread: "fills a bounded part of each sheet" said more than Proposition 2 shows. A solution on a half-plane that decays away from its edge meets the bound (tested on 200 by 59 points); the sentence now says "only a part".
