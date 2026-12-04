# Exceptional Hodge classes on the conductor-seven Mumford fourfold

Version 1.0 of the Lean formalization verifies Example 4.1 of *Exceptional Hodge Classes on Mumford Fourfolds* from the stated classical results and a marked split-corestriction representation of the fourfold. This example uses the Gaussian construction over the real cubic subfield of the seventh cyclotomic field. [Manuscript](../papers/mumford-fourfolds.pdf)

The proof first establishes algebraic curve support for sixteen specified degree-five Betti classes on the Gaussian auxiliary product. It then constructs the rational codimension-two cycles $Z(\mu)$ and $Z(\mu^2)$ on the square $A\times A$ of the marked non-CM fourfold, where $\mu^3+\mu^2-2\mu-1=0$. The Betti classes of these cycles form a basis of the middle Künneth Hodge classes modulo products of divisors. [Lean endpoint](upstream/Mumford1969ClassicalEndpoint.lean)

Lean checks how the classical inputs apply to the explicit cubic and its two singularities, the surface classes carried by finite Hilbert multisections, and the boundary of the compact auxiliary model. The formal proof then uses independent contractions in the three factors of the corestriction representation to reach the two classes on $A\times A$. The classical theorems and comparison constructions are stated in `Mumford1969ClassicalTheory`. Formalizing this infrastructure is the next stage. [Lean input declarations](upstream/Mumford1969ClassicalTheory.lean) · [References and applications](v1/classical-inputs.md)

## Verification and replay

The recorded end-to-end run used stock Lean 4.34.1 with the pinned Mathlib and OpenAI Math revisions and a populated dependency build. The two endpoint theorems depend on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The classical results enter as explicit theorem parameters. [Kernel audit](v1/endpoint-audit.log)

To replay with the verified toolchain, provide the OpenAI Math checkout and an empty build directory on your Lean build server.

```sh
bash formalization/v1/replay.sh proof-pinned /path/to/openai-math /path/to/lean-build
```

The replay notes give the exact dependency revisions, the optional dependency cache, and the commands for the smaller audits. [Replay notes](v1/README.md)
