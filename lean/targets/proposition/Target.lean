import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.Ring

/- Definitions adapted from TrureTuring's ExcedanceMatrixDifferences.lean
   at 1161e97e2525bf5f234321685d4420c8c52f30a4 (Apache-2.0). -/

open MvPolynomial
open scoped BigOperators

variable (R : Type*) [CommRing R]

abbrev Excedance910Poly := MvPolynomial Bool R
noncomputable abbrev excedance910X : Excedance910Poly R := X false
noncomputable abbrev excedance910Y : Excedance910Poly R := X true

noncomputable def excedance910ShiftArg (v w : Bool) : Excedance910Poly R :=
  if w = v then X w + 1 else X w

noncomputable def excedance910Shift (v : Bool) : Excedance910Poly R →ₐ[R] Excedance910Poly R :=
  aeval (excedance910ShiftArg R v)

noncomputable def excedance910ShiftLinear (v : Bool) : Module.End R (Excedance910Poly R) :=
  (excedance910Shift R v).toLinearMap

noncomputable def excedance910Delta (v : Bool) : Module.End R (Excedance910Poly R) :=
  excedance910ShiftLinear R v - LinearMap.id

-- Left multiplication on the symbols for the ordered monomials.
noncomputable def excedance910Left (v : Bool) : Module.End R (Excedance910Poly R) :=
  match v with
  | false => LinearMap.mulLeft R (excedance910X R)
  | true =>
      LinearMap.mulLeft R (excedance910Y R) +
        (LinearMap.mulLeft R (excedance910X R + excedance910Y R)).comp (excedance910Delta R false)

private theorem excedance910LeftA (p : Excedance910Poly R) :
    excedance910Left R false p = excedance910X R * p := rfl

private theorem excedance910LeftB (p : Excedance910Poly R) :
    excedance910Left R true p =
      excedance910Y R * p +
        (excedance910X R + excedance910Y R) * (excedance910Shift R false p - p) := rfl

theorem excedance910LeftRelation :
    excedance910Left R true * excedance910Left R false =
      excedance910Left R false * excedance910Left R true +
        excedance910Left R false + excedance910Left R true := by
  apply LinearMap.ext
  intro p
  simp only [Module.End.mul_apply, LinearMap.add_apply, excedance910LeftA, excedance910LeftB,
    map_mul]
  rw [show excedance910Shift R false (excedance910X R) = excedance910X R + 1 by
    simp [excedance910Shift, excedance910ShiftArg]]
  ring

abbrev Excedance910Rel := FreeAlgebra ℤ Bool → FreeAlgebra ℤ Bool → Prop

-- The single relation in the integral excedance algebra.
inductive Excedance910Relation : FreeAlgebra ℤ Bool → FreeAlgebra ℤ Bool → Prop
  | ba : Excedance910Relation (FreeAlgebra.ι ℤ true * FreeAlgebra.ι ℤ false)
      (FreeAlgebra.ι ℤ false * FreeAlgebra.ι ℤ true + FreeAlgebra.ι ℤ false + FreeAlgebra.ι ℤ true)

def Excedance910Respects (r : Excedance910Rel) : Prop :=
  ∀ p q, r p q →
    FreeAlgebra.lift ℤ (excedance910Left ℤ) p = FreeAlgebra.lift ℤ (excedance910Left ℤ) q

theorem excedance910RespectsRelation : Excedance910Respects Excedance910Relation := by
  intro p q h
  cases h
  simpa only [map_mul, map_add, FreeAlgebra.lift_ι_apply] using excedance910LeftRelation ℤ

noncomputable def excedance910Generator (r : Excedance910Rel) (v : Bool) : RingQuot r :=
  RingQuot.mkAlgHom ℤ r (FreeAlgebra.ι ℤ v)

noncomputable def excedance910Action (r : Excedance910Rel) (h : Excedance910Respects r) :
    RingQuot r →ₐ[ℤ] Module.End ℤ (Excedance910Poly ℤ) :=
  RingQuot.liftAlgHom ℤ ⟨FreeAlgebra.lift ℤ (excedance910Left ℤ), h⟩

-- Apply the quotient action to 1 to read the ordered polynomial.
noncomputable def excedance910Normal (r : Excedance910Rel) (h : Excedance910Respects r) :
    RingQuot r →ₗ[ℤ] Excedance910Poly ℤ :=
  (LinearMap.applyₗ (1 : Excedance910Poly ℤ)).comp (excedance910Action r h).toLinearMap

def excedance910Words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => (excedance910Words k).image (false :: ·) ∪ (excedance910Words k).image (true :: ·)

def excedance910WordsOfCounts (m n : ℕ) : Finset (List Bool) :=
  (excedance910Words (m + n)).filter fun w => w.count false = m ∧ w.count true = n

noncomputable def excedance910EvalWord (r : Excedance910Rel) : List Bool → RingQuot r
  | [] => 1
  | v :: w => excedance910Generator r v * excedance910EvalWord r w

noncomputable def excedance910WordSum (r : Excedance910Rel) (m n : ℕ) : RingQuot r :=
  ∑ w ∈ excedance910WordsOfCounts m n, excedance910EvalWord r w

noncomputable def excedance910Exponent (i j : ℕ) : Bool →₀ ℕ :=
  Finsupp.single false i + Finsupp.single true j

noncomputable def excedance910Entries (r : Excedance910Rel) (h : Excedance910Respects r)
    (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) : ℤ :=
  (excedance910Normal r h (excedance910WordSum r m n)).coeff (excedance910Exponent i j)

noncomputable def excedance910Matrix (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) : ℤ :=
  excedance910Entries Excedance910Relation excedance910RespectsRelation m n i j

abbrev Excedance910Weight := Excedance910Poly ℚ

-- The outer variables are X and Y. The coefficients are polynomials in s and t.
noncomputable def excedance910Difference :
    Module.End Excedance910Weight (Excedance910Poly Excedance910Weight) :=
  LinearMap.mulLeft Excedance910Weight
      (C (excedance910X ℚ) * excedance910X Excedance910Weight +
        C (excedance910Y ℚ) * excedance910Y Excedance910Weight) +
    (C (1 / 2 : ℚ) : Excedance910Weight) •
      ((LinearMap.mulLeft Excedance910Weight
          (excedance910X Excedance910Weight + excedance910Y Excedance910Weight)).comp
        (excedance910X ℚ • excedance910Delta Excedance910Weight true +
          excedance910Y ℚ • excedance910Delta Excedance910Weight false))

noncomputable def excedance910DifferenceEntry (m n : ℕ)
    (i : Fin (m + 1)) (j : Fin (n + 1)) : ℚ :=
  (((excedance910Difference ^ (m + n)) 1).coeff (excedance910Exponent i j)).coeff
    (excedance910Exponent m n)

def wishpool_target_prop : Prop :=
  ∀ (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)),
    (excedance910Matrix m n i j : ℚ) = excedance910DifferenceEntry m n i j
