import CannasHarness.Chapter11ViterboActualShellPlateau
import CannasHarness.Chapter11ViterboActualPositiveEnergyBand
import CannasHarness.Chapter11ViterboActualQuadraticOffsetAnalytic

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped RealInnerProductSpace NNReal ContDiff
open CannasHarness.Smooth
open Ch11ViterboActualShellPlateau Ch11ViterboActualPositiveEnergyBand
open Ch11ViterboActualCriticalActionDensity Ch11ViterboActualQuadraticOffsetAnalytic
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualNativeDualAction
open Ch11ViterboActualFenchelConjugate Ch11ViterboActualSmoothPeriodicInverse

theorem auditNativeExteriorCannotExplainPositiveCriticalAction
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (J : E→L[ℝ]E) (hJ : ∀x,J (J x)=-x) (hJi : ∀x,‖J x‖=‖x‖)
    (g : E→ℝ) (q : E→E) (hq : ∀x,HasFDerivAt g (innerSL ℝ (q x)) x)
    (hg : ∀x,g x∈Icc (0:ℝ) 1) (B a C : ℝ) (ha : 0<a) (hC : 0<C) (hC' : a*(B+1)≤C)
    (hOutside : ∀x,B<‖x‖^2→g x=1)
    {L k : ℝ≥0} (hK : L<k) (hL : LipschitzWith L (actualViterboShellP q B a C))
    (T : ℝ) (hT : 0<T) (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (u : ActualViterboLpForcing E T) :
    let H := actualViterboShellH g B a C
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)
    fderiv ℝ Ψ u=0 → 0<Ψ u →
      ∀t∈Icc 0 T,g (actualViterboPeriodicInverse J (k:ℝ) T u t)∈Ioo (0:ℝ) 1 := by
  dsimp only
  intro hu hpos
  let H := actualViterboShellH g B a C
  let p := actualViterboShellP q B a C
  let x := actualViterboPeriodicInverse J (k:ℝ) T u
  have hBad : ∀x,H x≤0 ∨ C≤H x→actualViterboCriticalActionDensity H p x≤0 :=
    actual_viterbo_shell_off_band_action_nonpositive g q hq hg B a C ha hC hC' hOutside
  obtain ⟨h0,hE⟩ := actual_viterbo_positive_native_critical_selects_open_energy_band J hJ hJi hK
    T hT hn H p (actual_viterbo_shell_hasFDerivAt g q hq B a C) hL 0 C hBad u hu hpos
  intro t ht
  have hT0 : H (x t)∈Ioo 0 C := by rw [hE t ht]; exact h0
  exact (actual_viterbo_shell_open_band_literal_collar g B a C hC ha hOutside hT0).1

#print axioms auditNativeExteriorCannotExplainPositiveCriticalAction
#print axioms actual_viterbo_native_critical_full_action_density
#print axioms actual_viterbo_actual_constant_offset_quadratic_analytic

