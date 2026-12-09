import Mathlib

open scoped BigOperators symmDiff

abbrev ElderLafreniere49.Point (m n : ℕ) := Fin m × Fin n

/-- A complete enumeration with strictly larger points visited first. -/
def ElderLafreniere49.ReverseExtension {P : Type*} [PartialOrder P] {N : ℕ}
    (e : Fin N ≃ P) : Prop :=
  ∀ x y : P, x < y → (e.symm y).val < (e.symm x).val

/-- Toggle membership when the resulting set is interval-closed. -/
noncomputable def ElderLafreniere49.toggle {P : Type*} [PartialOrder P]
    (x : P) (S : Set P) : Set P := by
  classical
  exact if (S ∆ {x}).OrdConnected then S ∆ {x} else S

/-- The first N steps apply each toggle once. The state then stays fixed. -/
noncomputable def ElderLafreniere49.trace {P : Type*} [PartialOrder P] {N : ℕ}
    (e : Fin N ≃ P) (I : Set P) : ℕ → Set P
  | 0 => I
  | k + 1 =>
    if h : k < N then
      ElderLafreniere49.toggle (e ⟨k, h⟩) (ElderLafreniere49.trace e I k)
    else ElderLafreniere49.trace e I k

/-- The distinct sets reached by iterating the complete rowmotion step. -/
noncomputable def ElderLafreniere49.literalOrbit {m n N : ℕ}
    (e : Fin N ≃ ElderLafreniere49.Point m n) (I : Set (ElderLafreniere49.Point m n)) :
    Finset (Set (ElderLafreniere49.Point m n)) := by
  classical
  exact Finset.univ.filter (fun S => ∃ k : ℕ, (fun T => ElderLafreniere49.trace e T N)^[k] I = S)

/-- The integer difference between the number of maximal and minimal members. -/
noncomputable def ElderLafreniere49.maxMinusMin {m n : ℕ}
    (I : Set (ElderLafreniere49.Point m n)) : ℤ := by
  classical
  exact ((Finset.univ.filter (fun a => Maximal (· ∈ I) a)).card : ℤ) -
    ((Finset.univ.filter (fun u => Minimal (· ∈ I) u)).card : ℤ)

/-- Conjecture 4.9 of Elder, Lafrenière, McNicholas, Striker and Welch. -/
def wishpool_target_prop : Prop :=
  ∀ (m n N : ℕ), 0 < m → 0 < n →
    ∀ (e : Fin N ≃ ElderLafreniere49.Point m n), ElderLafreniere49.ReverseExtension e →
      ∀ (I : Set (ElderLafreniere49.Point m n)), I.OrdConnected →
        ∑ S ∈ ElderLafreniere49.literalOrbit e I, ElderLafreniere49.maxMinusMin S = 0
