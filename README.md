# Optimal mixing at the tree uniqueness threshold

Both [theorems](CriticalMixing/Statement.lean) concern single-site Glauber dynamics on $n$-vertex graphs of maximum degree $\Delta \ge 3$. The constants are absolute.

**Ising.** For the zero-field ferromagnetic Ising model at $\beta_c(\Delta) = \frac{1}{2}\log\frac{\Delta}{\Delta-2}$, the worst-case mixing time is $\Theta(n^{3/2})$. [`isingMixing`](CriticalMixing/Ising/Main.lean)

**Hard-core.** For the hard-core model at $\lambda_c(\Delta) = \frac{(\Delta-1)^{\Delta-1}}{(\Delta-2)^{\Delta}}$, the worst-case mixing time is $\Theta(n^{3/2}/\sqrt{\Delta} + n\log n)$. [`hardCoreMixing`](CriticalMixing/HardCore/Main.lean)

## Verification

With [elan](https://github.com/leanprover/elan) installed, run from the repository root.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) should report only `propext`, `Classical.choice` and `Quot.sound` for both theorems.
