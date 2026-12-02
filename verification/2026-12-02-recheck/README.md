# JSP-000978 Lean recheck

On December 2, 2026, a fresh Windows checkout of `7c7a362c0f426ddb3e55e9e43a5a51f859a4e0ca` passed the Lake build with warnings treated as errors, the expanded statement check, and all five transitive axiom checks. The stock Lean checker replayed `StatementAudit` and its import closure into a fresh kernel and exited successfully after 189.29 seconds.

The project modules were built from source. The run reused compiled package artifacts after verifying all nine dependency revisions against `lake-manifest.json`. The checker was the one distributed with Lean 4.34.1 (compiler revision `5045d0056413266e57c625dcd7c365b10e377c52`). The five declared targets depend on `propext`, `Classical.choice`, and `Quot.sound`. The expanded target covers GCH, self-avoidance, the exact image-size and pairwise intersection bounds, and the absence of a free set of the requested successor cardinality.

From a clean checkout of the submitted revision, run the following commands.

```sh
lake exe cache get
lake --wfail build
lake env lean StatementAudit.lean
lake env leanchecker --fresh --verbose StatementAudit
```

The logs record the result for the original GCH problem. The paper also proves a stated generalization to singular cardinals of countable cofinality.

| Log | SHA-256 |
| --- | --- |
| [build.log](build.log) | f07cb1dae33f937070b09c2b8797a814a2de500256126600668f6f6883213725 |
| [audit.log](audit.log) | bd8cafed2cb9aec1bd6ee452ea60eed96181a1536673f18e6d84031a5b53306f |
| [replay.log](replay.log) | 370f4b0b07985d91c7e47d550679f5368ae454ca34a68bc12e45e828d6a1397a |
