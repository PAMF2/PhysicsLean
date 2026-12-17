/-
Copyright (c) 2026 PAMF2. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PAMF2
-/
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# One-dimensional classical mechanics

This file models a point particle moving on the real line. A force field and a
potential are functions of position, while kinematic quantities are functions
of time. Newtonian dynamics is represented as an explicit physical assumption;
the conservation statements below are mathematical consequences of that
assumption together with the conservative-force and differentiability
hypotheses.
-/

@[expose] public section

namespace PhysicsLean

/-- Time in the one-dimensional model. It is represented by a real number. -/
abbrev Time := ℝ

/-- Position on the real line. -/
abbrev Position := ℝ

/-- A motion assigns a position to every time. -/
abbrev Motion := Time → Position

/-- A force field assigns the signed scalar force at a position. -/
abbrev Force := Position → ℝ

/-- A scalar potential assigns a potential energy to a position. -/
abbrev Potential := Position → ℝ

/-- A positive mass, in arbitrary but fixed units. -/
structure Mass where
  /-- The numerical value of the mass. -/
  value : ℝ
  /-- Mass is required to be strictly positive. -/
  pos : 0 < value

namespace Motion

/-- Velocity is the derivative of position with respect to time. -/
noncomputable def velocity (position : Motion) : Time → ℝ :=
  deriv position

/-- Acceleration is the derivative of velocity with respect to time. -/
noncomputable def acceleration (position : Motion) : Time → ℝ :=
  deriv (velocity position)

end Motion

/-- Kinetic energy of a particle at a given time. -/
noncomputable def kineticEnergy (mass : Mass) (position : Motion) (t : Time) : ℝ :=
  (mass.value / 2) * Motion.velocity position t ^ 2

/-- Potential energy of a motion at a given time. -/
noncomputable def potentialEnergy (potential : Potential) (position : Motion) (t : Time) : ℝ :=
  potential (position t)

/-- Total mechanical energy, the sum of kinetic and potential energies. -/
noncomputable def totalEnergy
    (mass : Mass) (potential : Potential) (position : Motion) (t : Time) : ℝ :=
  kineticEnergy mass position t + potentialEnergy potential position t

/-- A force field is conservative when it is the negative derivative of a
specified potential. This is a model assumption, not a consequence of Newton's
law. -/
def IsConservative (force : Force) (potential : Potential) : Prop :=
  ∀ q : Position, force q = -deriv potential q

/--
Newton's second law for a differentiable one-dimensional motion.

The two derivative fields state the regularity needed to interpret position,
velocity, and acceleration. The `newton` field is the physical axiom of the
model; the positive-mass condition is carried by `Mass`.
-/
structure NewtonianMotion (mass : Mass) (force : Force) where
  /-- The particle's position as a function of time. -/
  position : Motion
  /-- Position has its modeled velocity as derivative. -/
  hasDerivAt_position :
    ∀ t : Time, HasDerivAt position (Motion.velocity position t) t
  /-- Velocity has acceleration as derivative. -/
  hasDerivAt_velocity :
    ∀ t : Time, HasDerivAt (Motion.velocity position) (Motion.acceleration position t) t
  /-- Newton's second law, `F = m a`. -/
  newton :
    ∀ t : Time, mass.value * Motion.acceleration position t = force (position t)

namespace NewtonianMotion

/-- For a conservative force, the instantaneous time derivative of total energy
vanishes. -/
theorem hasDerivAt_totalEnergy
    {mass : Mass} {force : Force} {motion : NewtonianMotion mass force}
    {potential : Potential}
    (hconservative : IsConservative force potential)
    (hpotential : ∀ q : Position, HasDerivAt potential (deriv potential q) q)
    (t : Time) :
    HasDerivAt (totalEnergy mass potential motion.position) 0 t := by
  have hv := motion.hasDerivAt_velocity t
  have hv2 :
      HasDerivAt
        (fun s => Motion.velocity motion.position s ^ 2)
        (2 * Motion.velocity motion.position t * Motion.acceleration motion.position t)
        t := by
    convert hv.mul hv using 1
    · funext s
      simp [pow_two]
    · ring
  have hkinetic :
      HasDerivAt
        (kineticEnergy mass motion.position)
        (mass.value * Motion.velocity motion.position t *
          Motion.acceleration motion.position t)
        t := by
    unfold kineticEnergy
    convert hv2.const_mul (mass.value / 2) using 1; ring
  have hpotentialAt :
      HasDerivAt
        (potentialEnergy potential motion.position)
        (deriv potential (motion.position t) * Motion.velocity motion.position t)
        t := by
    unfold potentialEnergy
    exact HasDerivAt.comp t
      (hpotential (motion.position t)) (motion.hasDerivAt_position t)
  change HasDerivAt
    (fun s => kineticEnergy mass motion.position s +
      potentialEnergy potential motion.position s) 0 t
  convert hkinetic.add hpotentialAt using 1
  have hpot :
      deriv potential (motion.position t) = -force (motion.position t) := by
    linarith [hconservative (motion.position t)]
  rw [hpot, ← motion.newton t]
  ring

/-- The work-energy consequence of Newton's law for a conservative force:
total mechanical energy has the same value at every pair of times. -/
theorem totalEnergy_conserved
    {mass : Mass} {force : Force} (motion : NewtonianMotion mass force)
    {potential : Potential}
    (hconservative : IsConservative force potential)
    (hpotential : ∀ q : Position, HasDerivAt potential (deriv potential q) q)
    (s t : Time) :
    totalEnergy mass potential motion.position s =
      totalEnergy mass potential motion.position t := by
  apply is_const_of_deriv_eq_zero
  · intro u
    exact (motion.hasDerivAt_totalEnergy hconservative hpotential u).differentiableAt
  · intro u
    exact (motion.hasDerivAt_totalEnergy hconservative hpotential u).deriv

end NewtonianMotion

end PhysicsLean
