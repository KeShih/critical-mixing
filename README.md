# Optimal mixing at the tree uniqueness threshold

We completely resolve the open problem of Chen, Chen, Yin and Zhang (STOC 2025) on the optimal mixing time of the critical hard-core and zero-field Ising models.

Let $G$ range over simple graphs on $n$ vertices of maximum degree $\Delta \ge 3$. Each step resamples one uniformly chosen vertex from its conditional law. The mixing time uses total variation threshold $1/4$ and the worst starting state of positive weight. The [joint theorem](CriticalMixing/Optimal.lean) uses one pair of absolute constants.

## [Zero-field Ising](CriticalMixing/Ising/Main.lean)

The weight of $x$ is $\beta^{m(x)}$, where $m(x)$ counts monochromatic edges. The [ferromagnetic and antiferromagnetic thresholds](CriticalMixing/Ising/Polynomial.lean) give, respectively,

$$
\beta_+ = \frac{\Delta}{\Delta-2}, \qquad \max_G t_{\mathrm{mix}}(G,\beta_+) = \Theta\left(n^{3/2}\right),
$$

$$
\beta_- = \frac{\Delta-2}{\Delta}, \qquad \max_G t_{\mathrm{mix}}(G,\beta_-) = \Theta\left(n^{3/2}\frac{1+\log \rho}{\rho}\right),
$$

where $\rho = \max\lbrace 1,\sqrt{n}(1-n/(2\Delta))\rbrace$. For $2\Delta \le n$, both rates have order $n^{3/2}$.

## [Hard-core](CriticalMixing/HardCore/Main.lean)

An independent set $I$ has weight $\lambda^{|I|}$. At the critical activity,

$$
\lambda_{\mathrm{c}} = \frac{(\Delta-1)^{\Delta-1}}{(\Delta-2)^\Delta}, \qquad \max_G t_{\mathrm{mix}}(G,\lambda_{\mathrm{c}}) = \Theta\left(\frac{n^{3/2}}{\sqrt{\Delta}} + n\log n\right).
$$

All upper bounds hold for graphs of maximum degree at most $\Delta$. The hard-core upper bound also allows [site-dependent activities](CriticalMixing/Verification/Inhomogeneous.lean) $0 \le \lambda_i \le \lambda_{\mathrm{c}}$. The lower bounds use graphs of maximum degree exactly $\Delta$, connected for the ferromagnet and bipartite for the other two models.

## Verification

Both branches use the same 14 comparison targets. [lean-toolchain](lean-toolchain) pins Lean and [lake-manifest.json](lake-manifest.json) pins Mathlib and its dependencies.

- [`main`](https://github.com/KeShih/critical-mixing/tree/main) uses [Lean 4.37.1](https://github.com/leanprover/lean4/commit/6be762c4573d467cf3159beda61a8e74cc269a36) and [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/commit/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). We ran [`lake check --paranoid`](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) from source on Linux arm64 with sandboxing enabled and the dependency cache in `../packages`. Lean's default kernel, its paranoid checker, Lean4Lean, nanoda, con-leche and con-ron all accepted the library.
- [`lean-4.33.1`](https://github.com/KeShih/critical-mixing/tree/lean-4.33.1) uses [Lean 4.33.1](https://github.com/leanprover/lean4/commit/819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and [Mathlib v4.33.1](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). We rebuilt all 254 library modules from source and replayed the import closure in a fresh kernel environment.

### Reproduce the checks

With [elan](https://github.com/leanprover/elan) installed, run these commands from the root of either branch.

```sh
lake env lean --version
lake exe cache get
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) prints the definitions, checks the joint mixing and [entropy](CriticalMixing/Verification/Dissipation.lean) theorems and lists the axioms used by 14 comparison targets and 9 component results. All 23 proofs depend only on `propext`, `Classical.choice` and `Quot.sound`.

On `lean-4.33.1`, run `lake env leanchecker --fresh CriticalMixing` to replay the proofs. For the whole-library check on `main`, use a fresh checkout on Linux with `bubblewrap` installed. Run as an unprivileged user.

```sh
git clone --branch main https://github.com/KeShih/critical-mixing.git critical-mixing-437
cd critical-mixing-437
lake check --paranoid
```

### Statement checks

[The second formulation](CriticalMixing/Verification/Model.lean) iterates explicit update probabilities from a point mass. It verifies stationarity and support, then bounds total variation at integer times. Lean relates these bounds to the [mixing-time definition](CriticalMixing/Statement.lean) and proves the [dense antiferromagnetic rate](CriticalMixing/Verification/Dense.lean) using both parametrizations. The [entropy theorem](CriticalMixing/Verification/Conditional.lean) uses a single absolute constant for both Ising signs and all admissible hard-core activities.

In a separate audit, [Lake Comparator](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/#lake-comparator) matched 14 targets against separately compiled specifications. We ran `lake comparator --paranoid` from source on 4.37.1. The 4.33.1 exports used a compatible Lean4Lean build. Three negative controls were rejected on both versions. Each test made a single change, replacing $1/4$ with $1/8$, dropping the divisor in the dense rate or disallowing `Classical.choice`.
