-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences

open D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences

private theorem excedance910Relation_eq : Excedance910Relation = Relation ℤ := by
  funext p q
  apply propext
  constructor
  · intro h
    cases h
    exact Relation.ba
  · intro h
    cases h
    exact Excedance910Relation.ba

private theorem excedance910Entries_congr {r r' : Excedance910Rel} (hr : r = r')
    (h : Excedance910Respects r) (h' : Excedance910Respects r')
    (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    excedance910Entries r h m n i j = excedance910Entries r' h' m n i j := by
  subst r'
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro m n i j
  have respectsUpstream : Excedance910Respects (Relation ℤ) := by
    intro p q h
    cases h
    simpa only [map_mul, map_add, FreeAlgebra.lift_ι_apply] using excedance910LeftRelation ℤ
  change (excedance910Entries Excedance910Relation excedance910RespectsRelation m n i j : ℚ) =
    excedance910DifferenceEntry m n i j
  rw [excedance910Entries_congr excedance910Relation_eq excedance910RespectsRelation
    respectsUpstream m n i j]
  calc
    _ = (excedanceMatrix m n i j : ℚ) := rfl
    _ = differenceEntry m n i j := matrix_entry m n i j
    _ = _ := rfl
