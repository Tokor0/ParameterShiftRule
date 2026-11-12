import Mathlib.Tactic
import Mathlib.Algebra.Star.Unitary
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Quantum gates

Gates on `n` states are modelled as unitary matrices.
-/

variable {n : ℕ}

#check Matrix.unitaryGroup (Fin n) ℂ
