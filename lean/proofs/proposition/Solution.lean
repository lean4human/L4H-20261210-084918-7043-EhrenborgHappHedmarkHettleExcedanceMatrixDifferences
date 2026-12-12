-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences

open D5.S3.Combinatorics.Permutation.ExcedanceMatrixDifferences

private theorem ExcedanceBridge.difference_eq : excedance910Difference = difference := by
  rfl

private theorem ExcedanceBridge.words_eq (k : ℕ) : excedance910Words k = words k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [excedance910Words, words, ih]

private theorem ExcedanceBridge.left_eq (v : Bool) : excedance910Left ℤ v = leftOp ℤ v := by
  cases v <;> rfl

private theorem ExcedanceBridge.word_action_eq (w : List Bool) :
    excedance910Action Excedance910Relation excedance910RespectsRelation
      (excedance910EvalWord Excedance910Relation w) =
      act ℤ (evalWord ℤ w) := by
  induction w with
  | nil => simp only [excedance910EvalWord, evalWord, map_one]
  | cons v w ih =>
    rw [excedance910EvalWord, evalWord, map_mul, map_mul, ih]
    congr 1
    have hLocal : excedance910Action Excedance910Relation excedance910RespectsRelation
        (excedance910Generator Excedance910Relation v) = excedance910Left ℤ v := by
      exact (RingQuot.liftAlgHom_mkAlgHom_apply ℤ
        (FreeAlgebra.lift ℤ (excedance910Left ℤ)) (s := Excedance910Relation)
        (fun _ _ h => excedance910RespectsRelation _ _ h) (FreeAlgebra.ι ℤ v)).trans
          (FreeAlgebra.lift_ι_apply _ _)
    rw [hLocal, ExcedanceBridge.left_eq]
    unfold act A quotient
    rw [RingQuot.liftAlgHom_mkAlgHom_apply]
    exact (FreeAlgebra.lift_ι_apply (leftOp ℤ) v).symm

private theorem ExcedanceBridge.matrix_eq (m n : ℕ) (i : Fin (m + 1)) (j : Fin (n + 1)) :
    excedance910Matrix m n i j = excedanceMatrix m n i j := by
  unfold excedance910Matrix excedance910Entries excedanceMatrix
  unfold excedance910Normal normal excedance910WordSum wordSum
  have h : excedance910WordsOfCounts m n = wordsOfCounts m n := by
    simp only [excedance910WordsOfCounts, wordsOfCounts, ExcedanceBridge.words_eq]
  rw [h]
  change ((excedance910Action Excedance910Relation excedance910RespectsRelation)
    (∑ w ∈ wordsOfCounts m n, excedance910EvalWord Excedance910Relation w) 1).coeff
    (excedance910Exponent i j) =
    (act ℤ (∑ w ∈ wordsOfCounts m n, evalWord ℤ w) 1).coeff (exponent i j)
  simp only [map_sum, ExcedanceBridge.word_action_eq]
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro m n i j
  rw [ExcedanceBridge.matrix_eq, matrix_entry]
  unfold excedance910DifferenceEntry
  rw [ExcedanceBridge.difference_eq]
  rfl
