/-
Copyright (c) 2026 PAMF2. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PAMF2
-/
module

public import PhysicsLean.HarmonicOscillator

/-!
# Examples

Small compile-time checks for the explicit harmonic oscillator model.
-/

@[expose] public section

namespace PhysicsLean

/-- A concrete unit-mass, unit-stiffness oscillator. -/
def unitHarmonicOscillator : HarmonicOscillator :=
  ⟨⟨1, by norm_num⟩, 1, by norm_num⟩

example (q : ℝ) :
    unitHarmonicOscillator.force q = -q := by
  simp [unitHarmonicOscillator, HarmonicOscillator.force]

example (q : ℝ) :
    unitHarmonicOscillator.potential q = q ^ 2 / 2 := by
  simp [unitHarmonicOscillator, HarmonicOscillator.potential]
  ring

end PhysicsLean
