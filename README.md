# PhysicsLean

PhysicsLean is an English-language Lean 4 project for formally specifying and
proving results in classical physics. The current MVP focuses on
one-dimensional classical mechanics and is designed to grow without mixing
physical assumptions with their mathematical consequences.

## Current scope

- Typed models of time, position, motion, force, potential, and positive mass.
- Position, velocity, and acceleration defined with Mathlib derivatives.
- Kinetic, potential, and total mechanical energy.
- Newton's second law as a structure over differentiable functions.
- A proof that total energy is constant for conservative one-dimensional
  motion.
- An explicit harmonic oscillator model with Hooke's law, a quadratic
  potential, and a specialized energy-conservation theorem.
- Compiling examples for the unit harmonic oscillator.

All modeled physical assumptions are documented at their definitions. In
particular, Newton's law and the conservative-force relation are hypotheses;
they are not asserted as mathematical theorems about every function.

## Building

Install [Elan](https://github.com/leanprover/elan), then run:

```sh
lake update
lake build
```

The Mathlib dependency is pinned by `lean-toolchain` and `lake-manifest.json`.
The library entry point is `PhysicsLean.lean`. The calculus examples and all
proofs are checked by a normal `lake build`.

## Layout

```text
PhysicsLean.lean                     library entry point
PhysicsLean/OneDimensional.lean      mechanics definitions and core theorem
PhysicsLean/HarmonicOscillator.lean   explicit oscillator and specialization
PhysicsLean/Examples.lean            small compiling examples
```

## Roadmap

The following are intentionally future work, not part of this MVP:

1. Multidimensional mechanics, Euclidean coordinates, and vector forces.
2. Symmetries, conservation laws, and Noether-style results.
3. Lagrangian and Hamiltonian mechanics.
4. Thermodynamics and statistical mechanics.
5. Quantum mechanics and operators.
6. Units, dimensional analysis, and a broader library of models.

Contributions should keep definitions documented in English, identify
physical assumptions explicitly, and avoid `sorry`, `admit`, or
success-shaped placeholders.
