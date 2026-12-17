/-
Copyright (c) 2026 PAMF2. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PAMF2
-/
module

public import PhysicsLean.OneDimensional
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Harmonic oscillator

A harmonic oscillator is modeled by a positive mass and a nonnegative spring
constant. The spring force is Hooke's law and the potential is its corresponding
quadratic energy.
-/

@[expose] public section

namespace PhysicsLean

/-- A one-dimensional harmonic oscillator, specified by Hooke's law. -/
structure HarmonicOscillator where
  /-- The oscillating mass. -/
  mass : Mass
  /-- The spring constant. -/
  springConstant : ℝ
  /-- A conventional restoring spring has positive stiffness. -/
  springConstant_pos : 0 < springConstant

namespace HarmonicOscillator

/-- The signed restoring force, `F(q) = -kq`. -/
def force (model : HarmonicOscillator) : Force :=
  fun q => -model.springConstant * q

/-- The elastic potential energy, `V(q) = ½ k q²`. -/
noncomputable def potential (model : HarmonicOscillator) : Potential :=
  fun q => (model.springConstant / 2) * q ^ 2

/-- The force derived from the harmonic potential is the stated Hooke force. -/
theorem conservative (model : HarmonicOscillator) :
    IsConservative model.force model.potential := by
  intro q
  have hq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * q) q := by
    simpa using hasDerivAt_pow 2 q
  have hp :
      HasDerivAt model.potential
        ((model.springConstant / 2) * (2 * q)) q := by
    change HasDerivAt
      (fun x : ℝ => (model.springConstant / 2) * x ^ 2)
      ((model.springConstant / 2) * (2 * q)) q
    exact HasDerivAt.const_mul (model.springConstant / 2) hq
  rw [hp.deriv]
  simp only [force]
  ring

/-- Every position in the harmonic potential is differentiable, with the
expected derivative. -/
theorem potential_hasDerivAt (model : HarmonicOscillator) (q : Position) :
    HasDerivAt model.potential (deriv model.potential q) q := by
  have hq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * q) q := by
    simpa using hasDerivAt_pow 2 q
  have hp :
      HasDerivAt model.potential
        ((model.springConstant / 2) * (2 * q)) q := by
    change HasDerivAt
      (fun x : ℝ => (model.springConstant / 2) * x ^ 2)
      ((model.springConstant / 2) * (2 * q)) q
    exact HasDerivAt.const_mul (model.springConstant / 2) hq
  rw [hp.deriv]
  exact hp

/-- Energy conservation specialized to any Newtonian trajectory of the
harmonic oscillator. -/
theorem totalEnergy_conserved
    (model : HarmonicOscillator)
    (motion : NewtonianMotion model.mass model.force)
    (s t : Time) :
    totalEnergy model.mass model.potential motion.position s =
      totalEnergy model.mass model.potential motion.position t :=
  motion.totalEnergy_conserved model.conservative model.potential_hasDerivAt s t

end HarmonicOscillator

end PhysicsLean
