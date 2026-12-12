import Mathlib

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 0 < d →
    let Mat := Matrix (Fin d) (Fin d) ℂ
    let isDensity : Mat → Prop := fun ρ =>
      Matrix.conjTranspose ρ = ρ ∧ Matrix.trace ρ = 1 ∧
        ∀ v : Fin d → ℂ,
          0 ≤ Complex.re (Finset.sum (Finset.univ : Finset (Fin d))
            (fun i => star (v i) * Matrix.mulVec ρ v i))
    let expectation : Mat → Mat → ℝ := fun ρ A =>
      Complex.re (Matrix.trace (ρ * A))
    let outcomeProjector : Mat → Bool → Mat := fun P label =>
      if label then P else 1 - P
    let recordDistance : Mat → Mat → Mat → ℝ := fun P Q ρ =>
      (Finset.sum (Finset.univ : Finset (Bool × Bool)) (fun labels =>
        let Pa := outcomeProjector P labels.1
        let Qb := outcomeProjector Q labels.2
        abs (expectation ρ (Pa * Qb * Pa) - expectation ρ (Qb * Pa * Qb)))) / 2
    let isStateMaximum : (Mat → ℝ) → ℝ → Prop := fun f m =>
      (∃ ρ : Mat, isDensity ρ ∧ f ρ = m) ∧
        (∀ ρ : Mat, isDensity ρ → f ρ ≤ m)
    ∀ P : Fin 5 → Mat,
      (∀ i : Fin 5, Matrix.conjTranspose (P i) = P i ∧ P i * P i = P i) →
      (∀ i : Fin 5, P i * P (i + 1) = 0) →
      ∃ largestEigenvalue : ℝ, ∃ chordScore : Fin 5 → ℝ, ∃ maxProduct : ℝ,
        isStateMaximum (fun ρ => expectation ρ (Finset.sum Finset.univ P)) largestEigenvalue ∧
        (∀ i : Fin 5,
          isStateMaximum (recordDistance (P i) (P (i + 2))) (chordScore i)) ∧
        (∃ i : Fin 5, chordScore i * chordScore (i + 1) = maxProduct) ∧
        (∀ i : Fin 5, chordScore i * chordScore (i + 1) ≤ maxProduct) ∧
        largestEigenvalue - 2 ≤ maxProduct
