-- trureturing-ref: 6eb5271714ba13bf6265c8c97df946d08674a97a
import Target
import D5.S3.Analytic.ChammamHermiteIndex
import Lean.Elab.Tactic.Omega

open Polynomial
open scoped Nat
open D5.S3.Analytic.ChammamCauchyPositivity

noncomputable section

theorem wishpool_solution : wishpool_target_prop := by
  let w := D5.S3.Analytic.ChammamHermiteIndex.hermiteFunctional
  obtain ⟨hEven, hOdd, hIp, hJ, hStrict⟩ :=
    D5.S3.Analytic.ChammamHermiteIndex.chammam_q7_2
  have hSeries : series w = ChammamHermiteIndexTarget.series := by
    ext n
    simp only [series, ChammamHermiteIndexTarget.series, PowerSeries.coeff_mk, moment]
    by_cases hmod : n % 2 = 0
    · have hn : n = 2 * (n / 2) := by omega
      calc
        w.val (X ^ n) = w.val (X ^ (2 * (n / 2))) :=
          congrArg (fun k => w.val (X ^ k)) hn
        _ = ((2 * (n / 2))! : ℝ) / (4 ^ (n / 2) * ((n / 2)! : ℝ)) := hEven _
        _ = ChammamHermiteIndexTarget.moment n := by
          simp only [ChammamHermiteIndexTarget.moment, ite_eq_left hmod]
          rw [hn]
          simp
    · have hn : n = 2 * (n / 2) + 1 := by omega
      calc
        w.val (X ^ n) = w.val (X ^ (2 * (n / 2) + 1)) :=
          congrArg (fun k => w.val (X ^ k)) hn
        _ = 0 := hOdd _
        _ = ChammamHermiteIndexTarget.moment n := by
          simp [ChammamHermiteIndexTarget.moment, hmod]
  have hPower (s : ℝ) :
      (cauchyPower w s).val = ChammamHermiteIndexTarget.cauchyPower s := by
    change (Polynomial.basisMonomials ℝ).constr ℝ (fun n =>
      PowerSeries.coeff n
        ((PowerSeries.exp ℝ).subst (s • PowerSeries.logOf (series w)))) =
      ChammamHermiteIndexTarget.cauchyPower s
    rw [hSeries]
    rfl
  have hPos : ChammamHermiteIndexTarget.positivitySet = Ip w := by
    ext s
    change (0 ≤ s ∧ ∀ p : Polynomial ℝ,
      0 ≤ ChammamHermiteIndexTarget.cauchyPower s (p ^ 2)) ↔
      (0 ≤ s ∧ ∀ p : Polynomial ℝ, 0 ≤ (cauchyPower w s).val (p ^ 2))
    rw [hPower]
  have hStrictTarget : ChammamHermiteIndexTarget.positiveDefinitenessSet =
      {s : ℝ | 0 < s ∧ ∀ p : Polynomial ℝ, p ≠ 0 →
        0 < (cauchyPower w s).val (p ^ 2)} := by
    ext s
    change (0 < s ∧ ∀ p : Polynomial ℝ, p ≠ 0 →
      0 < ChammamHermiteIndexTarget.cauchyPower s (p ^ 2)) ↔
      (0 < s ∧ ∀ p : Polynomial ℝ, p ≠ 0 → 0 < (cauchyPower w s).val (p ^ 2))
    rw [hPower]
  have hIndex : ChammamHermiteIndexTarget.positivityIndex = J w := by
    unfold ChammamHermiteIndexTarget.positivityIndex J
    rw [hPos]
  exact ⟨hIndex.trans hJ, hPos.trans hIp, hStrictTarget.trans hStrict⟩

end
