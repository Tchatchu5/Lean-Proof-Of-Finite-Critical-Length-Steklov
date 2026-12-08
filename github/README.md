# Finite critical lengths of Steklov eigenvalues

This repository contains the Lean formalization accompanying the article *Finite critical lengths of Steklov eigenvalues of hypersurfaces of revolution in Euclidean space*.

For the explicit family of mixed Steklov eigenvalues, the formalization proves finite critical length for sufficiently large indices, the sharp transition, and the asymptotic formula for the least eventual finite-attainment index. The identification of this family with the geometric Steklov bound remains to be formalized.

## Building the project

With Lean’s toolchain manager (elan) installed, open a terminal in the directory containing `lean-toolchain` and run

```sh
lake exe cache get
lake build
```

The first command downloads precompiled dependencies for Mathlib. The second checks the project.

## Reading the proofs

[Steklov.lean](Steklov.lean) imports the proof modules. The [formalization overview](FORMALIZATION.md) describes the main theorems and their scope. The [reading guide](READING_GUIDE.md) explains how the modules fit together.
