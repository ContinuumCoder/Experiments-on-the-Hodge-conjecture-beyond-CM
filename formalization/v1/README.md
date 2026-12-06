# The conductor-seven Mumford fourfold in Lean

Version 1.0 verifies the proof of Example 4.1 of *Exceptional Hodge Classes on Mumford Fourfolds* from the stated classical inputs. The example uses the real cubic subfield of the seventh cyclotomic field, with a generator `μ` satisfying `μ³ + μ² − 2μ − 1 = 0`, and the Gaussian auxiliary construction. [Manuscript](../../papers/mumford-fourfolds.pdf)

## The two endpoint theorems

- `exists_classicalGaussianSupports_of_classical_theory` constructs a nonempty branch open and proves algebraic curve support for the sixteen specified degree-five Betti classes on the actual auxiliary product. The proof applies filtered comparison to the two singularities of the explicit cubic, transports a surface basis through finite Hilbert multisections, and computes the projected boundary trace.
- `exists_mumford_1969_exceptional_basis_of_classical_theory` constructs two rational codimension-two cycles on the actual square of the marked non-CM fourfold. After extension to the marked splitting field, their Betti classes are the combinations of the three exceptional projectors with coefficients given by the embeddings of `μ` and `μ²`, with the polarization factor of the manuscript. Their images form a basis of the middle Künneth Hodge subspace modulo products of divisors. [Lean endpoint](../upstream/Mumford1969ClassicalEndpoint.lean)

The mathematical inputs consist of the marked split corestriction representation on the fourfold's rational first cohomology and the classical theorem statements in `Mumford1969ClassicalTheory`. The proof constructs the rational basis it uses from the marked representation. The support statement, the algebraic correspondences on the Gaussian auxiliary model, and the two cycles are conclusions of the checked proof. [Classical input declarations](../upstream/Mumford1969ClassicalTheory.lean) · [References and applications](classical-inputs.md)

## Replay

The end-to-end check uses Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, and OpenAI Math `3344da59991ed94f9ba711217b29c1d760badfa6`. Both endpoint theorems replayed with stock Lean and a populated dependency build. Their axiom audit lists only `propext`, `Classical.choice`, and `Quot.sound`. [Endpoint audit](endpoint-audit.log) · [OpenAI Math revision](https://github.com/openai/math/tree/3344da59991ed94f9ba711217b29c1d760badfa6)

Check out the version 1.0 source snapshot at tag `mumford-1969-lean-v1.0` for this replay. On a build server with Bash, Git, Elan and Lake, pass the OpenAI checkout and a new empty build directory. [Version 1.0 source snapshot](https://github.com/ContinuumCoder/Experiments-on-the-Hodge-conjecture-beyond-CM/tree/mumford-1969-lean-v1.0)

```sh
bash formalization/v1/replay.sh proof-pinned /path/to/openai-math /path/to/lean-build
```

`MUMFORD_LAKE_PACKAGES` can point to a populated Lake package directory for the selected profile. The replay builds the endpoint and checks both theorem-level axiom reports. The `core` and `geometry` profiles provide smaller audits. The `proof` profile targets the same endpoint with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. It also pins the Hodge Computer sextic examples at `28ac591b9ace3ecbb52dfd6f14c25d84b1cd992c`. The 1.0 endpoint audit records the original 4.34.1 build. [Core audit](../upstream/Mumford1969V1CoreAudit.lean) · [Geometry audit](../upstream/Mumford1969V1GeometryAudit.lean) · [Hodge Computer source](https://github.com/hodge-computer/sextics/tree/28ac591b9ace3ecbb52dfd6f14c25d84b1cd992c/formal/lean/HodgeComputer/Constructions/CechDeRham)
