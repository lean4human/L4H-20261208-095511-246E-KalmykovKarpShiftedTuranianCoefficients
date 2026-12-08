-- trureturing-ref: 319003fd4fb142c40fd66dcc33ac1295944461b1
import Target
import D5.S3.Analytic.HypergeometricShiftTuran.Result

open D5.S3.Analytic.HypergeometricShiftTuran
open scoped BigOperators

private theorem kkHalfParameterCancellation (t : ℝ) (ht : 1 ≤ t) :
    Defs.coeff (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 7 => (1 / 2 : ℝ)) t =
      Defs.coeff (fun _ : Fin 0 => 0) (fun _ : Fin 6 => (1 / 2 : ℝ)) t := by
  have hGamma : Real.Gamma (1 / 2 + t) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  simp only [Defs.coeff, Finset.prod_const, Finset.card_fin, pow_one, pow_zero]
  rw [show (7 : ℕ) = 6 + 1 by decide, pow_succ]
  field_simp [hGamma]

private theorem kkNonemptyHalfParameterCondition :
    Defs.cond13 (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 7 => (1 / 2 : ℝ)) := by
  intro j hj
  have hj0 : j = 0 := Nat.lt_one_iff.mp hj
  subst j
  norm_num [Defs.esymm_const]

private theorem kkNonemptyHalfParameterNegative :
    Defs.turanCoeff (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 7 => (1 / 2 : ℝ))
      1 (1 / 2) (1 / 2) 1 < 0 := by
  have hEq :
      Defs.turanCoeff (fun _ : Fin 1 => (1 / 2 : ℝ)) (fun _ : Fin 7 => (1 / 2 : ℝ))
        1 (1 / 2) (1 / 2) 1 =
      Defs.turanCoeff (fun _ : Fin 0 => 0) (fun _ : Fin 6 => (1 / 2 : ℝ))
        1 (1 / 2) (1 / 2) 1 := by
    unfold Defs.turanCoeff
    apply Finset.sum_congr rfl
    intro k _
    have hkNonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hmkNonneg : (0 : ℝ) ≤ ((1 - k : ℕ) : ℝ) := Nat.cast_nonneg (1 - k)
    simp only [kkHalfParameterCancellation _ (by linarith : 1 ≤ 1 + (1 / 2 : ℝ) + k),
      kkHalfParameterCancellation _ (by linarith : 1 ≤ 1 + (1 / 2 : ℝ) + ((1 - k : ℕ) : ℝ)),
      kkHalfParameterCancellation _ (by linarith : 1 ≤ 1 + (k : ℝ)),
      kkHalfParameterCancellation _
        (by linarith : 1 ≤ 1 + (1 / 2 : ℝ) + 1 / 2 + ((1 - k : ℕ) : ℝ))]
  rw [hEq]
  exact Result.half_parameter_family_neg 6 (by norm_num)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hnonneg := h 1 7 (fun _ => (1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ))
    (by norm_num) (by intro i; norm_num) (by intro j; norm_num) kkNonemptyHalfParameterCondition
    1 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1
  exact (not_lt_of_ge hnonneg) kkNonemptyHalfParameterNegative
