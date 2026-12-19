# Optimal mixing at the tree uniqueness threshold

Let $G$ range over simple graphs on $n$ vertices with maximum degree $\Delta \ge 3$. For single-site Glauber dynamics at total variation threshold $1/4$, [both bounds](CriticalMixing/Statement.lean) hold with absolute constants.

## [Zero-field ferromagnetic Ising model](CriticalMixing/Ising/Main.lean)

$$
\beta_{\mathrm{c}} = \frac{1}{2}\log\frac{\Delta}{\Delta-2}, \qquad \max_G t_{\mathrm{mix}}(G,\beta_{\mathrm{c}}) = \Theta\left(n^{3/2}\right).
$$

## [Hard-core model](CriticalMixing/HardCore/Main.lean)

$$
\lambda_{\mathrm{c}} = \frac{(\Delta-1)^{\Delta-1}}{(\Delta-2)^{\Delta}}, \qquad \max_G t_{\mathrm{mix}}(G,\lambda_{\mathrm{c}}) = \Theta\left(\frac{n^{3/2}}{\sqrt{\Delta}} + n\log n\right).
$$

## Verification

With [elan](https://github.com/leanprover/elan) installed, run these commands from the repository root.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

[Check.lean](Check.lean) should report only `propext`, `Classical.choice` and `Quot.sound` for `isingMixing` and `hardCoreMixing`.
