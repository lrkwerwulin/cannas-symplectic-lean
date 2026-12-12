import CannasHarness.Chapter30ActualLiteralLiouvilleWholeAC
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! The exact same original Liouville source is used for the whole
pushforward and the regular-window polynomial. This module consumes
the actual output law of the already certified local/connected-window
theorem in its genuine coordinates; it does not provide polynomial
existence for a new geometric scope. -/
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30LiteralLiouville
open Ch30DirectRegularSource Ch30ActualAffineSupport
open CannasHarness.Chapter29StandardCircleProductManifold

variable {I : Type} [Fintype I]
local notation "Y" => (I→ℝ)

omit [Fintype I] in
private theorem book_polynomial_eval_continuous (P : MvPolynomial I ℝ) :
    Continuous (fun x : Y => MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous (fun _ : Y => a))
  | add p q hp hq =>
    have h : (fun x : Y => MvPolynomial.eval x (p+q)) =
        ((fun x : Y => MvPolynomial.eval x p) + fun x : Y => MvPolynomial.eval x q) := by
      funext x
      exact map_add (MvPolynomial.eval x) p q
    exact h.symm ▸ hp.add hq
  | mul_X p i hp =>
    have h : (fun x : Y => MvPolynomial.eval x (p*MvPolynomial.X i)) =
        ((fun x : Y => MvPolynomial.eval x p) * fun x : Y => x i) := by
      funext x
      change MvPolynomial.eval x (p*MvPolynomial.X i)=MvPolynomial.eval x p*x i
      rw [map_mul,MvPolynomial.eval_X]
    exact h.symm ▸ hp.mul (continuous_apply i)

variable {n : ℕ} {M : Type*}
  [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
  [MeasurableSpace M] [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M]
local notation "ES" => RealCoordinates (2*n)
local notation "D" => CircleProductModel I
local notation "T" => (I→Circle)
local notation "TD" => (CircleProductModel I→L[ℝ]ℝ)

theorem actual_original_liouville_window_density_agrees_ae
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (f : M→Y) (U : Set Y) (hU : MeasurableSet U)
    (P : MvPolynomial I ℝ) (hPos : ∀ x∈U, 0≤MvPolynomial.eval x P)
    (hP : (duistermaatHeckmanMeasure η f).restrict U=
      ((volume : Measure Y).restrict U).withDensity (fun x => ENNReal.ofReal (MvPolynomial.eval x P)))
    (r : Y→ℝ≥0∞) (hr : Measurable r)
    (hR : duistermaatHeckmanMeasure η f=(volume : Measure Y).withDensity r) :
    (r =ᵐ[(volume : Measure Y).restrict U] fun x => ENNReal.ofReal (MvPolynomial.eval x P)) ∧
    ((fun x => (r x).toReal) =ᵐ[(volume : Measure Y).restrict U] fun x => MvPolynomial.eval x P) := by
  let ν : Measure Y := (volume : Measure Y).restrict U
  have hEq : ν.withDensity r=ν.withDensity (fun x => ENNReal.ofReal (MvPolynomial.eval x P)) :=
    (restrict_withDensity hU r).symm.trans
      ((congrArg (fun m : Measure Y => m.restrict U) hR.symm).trans hP)
  have hMP : Measurable (fun x : Y => ENNReal.ofReal (MvPolynomial.eval x P)) :=
    (book_polynomial_eval_continuous P).measurable.ennreal_ofReal
  have hAE := (withDensity_eq_iff_of_sigmaFinite (μ:=ν) hr.aemeasurable hMP.aemeasurable).mp hEq
  refine ⟨hAE,?_⟩
  filter_upwards [hAE,ae_restrict_mem hU] with x hx hxu
  exact (congrArg ENNReal.toReal hx).trans (ENNReal.toReal_ofReal (hPos x hxu))

variable [BorelSpace M] [SecondCountableTopology M]
local instance volumeWindowStockAtlas : ChartedSpace (CircleProductModel I) (I→Circle) :=
  standardCircleProductChartedSpace I

/-- A genuinely regular-value window of the same original moment
map: only the regular SOURCE contributes. This equality and its local
AC are valid regardless of the actual global kernel. -/
theorem actual_original_liouville_regular_value_window_eq_and_ac
    (ψ : SmoothAction D T ES M) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (e : TD ≃L[ℝ]Y)
    (U : Set Y) (hU : MeasurableSet U)
    (hReg : (e ∘ μ) ⁻¹' U ⊆ actualNativeRegularSource (E:=ES) (e ∘ μ)) :
    (duistermaatHeckmanMeasure η (e ∘ μ)).restrict U=
      (Measure.map (e ∘ μ) (η.measure.restrict (actualNativeRegularSource (E:=ES) (e ∘ μ)))).restrict U ∧
    (duistermaatHeckmanMeasure η (e ∘ μ)).restrict U ≪ (volume : Measure Y) := by
  have hf : ContMDiff 𝓘(ℝ,ES) 𝓘(ℝ,Y) ∞ (e ∘ μ) :=
    e.contDiff.contMDiff.comp hμ.smooth
  exact actual_native_regular_value_restriction_eq_and_ac (e ∘ μ) hf η.measure volume
    (actual_original_liouville_native_chart_haar_ac w η) (volume : Measure Y) U hU hReg

variable [T2Space M] [PreconnectedSpace M] [Nonempty M]
  [MeasurableSpace (CircleProductModel I→L[ℝ]ℝ)] [BorelSpace (CircleProductModel I→L[ℝ]ℝ)]

/-- Carry the already verified polynomial result in its ACTUAL
coordinates to the regular-source restriction of the same named
book measure, retaining the exact coefficient polynomial, degree,
and pointwise sign. Whole AC is simultaneously characterized, but
no finite-kernel hypothesis is needed for the conditional local data
and no assertion is made about any singular window. -/
theorem actual_original_liouville_regular_window_and_whole_AC_interface
    (ψ : SmoothAction D T ES M) (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (μ : M→TD) (hμ : IsMomentMap ψ w μ) (e : TD ≃L[ℝ]Y)
    (U : Set Y) (hU : MeasurableSet U)
    (hReg : (e ∘ μ) ⁻¹' U ⊆ actualNativeRegularSource (E:=ES) (e ∘ μ))
    (P : MvPolynomial I ℝ) (hDeg : P.totalDegree≤n-Fintype.card I)
    (hPos : ∀ x∈U, 0≤MvPolynomial.eval x P)
    (hP : (duistermaatHeckmanMeasure η (e ∘ μ)).restrict U=
      ((volume : Measure Y).restrict U).withDensity (fun x => ENNReal.ofReal (MvPolynomial.eval x P))) :
    (duistermaatHeckmanMeasure η (e ∘ μ) ≪ (volume : Measure Y) ↔
      Finite (actualGlobalSmoothActionKernel ψ)) ∧
    P.totalDegree≤n-Fintype.card I ∧ (∀ x∈U, 0≤MvPolynomial.eval x P) ∧
    (Measure.map (e ∘ μ) (η.measure.restrict (actualNativeRegularSource (E:=ES) (e ∘ μ)))).restrict U=
      ((volume : Measure Y).restrict U).withDensity (fun x => ENNReal.ofReal (MvPolynomial.eval x P)) :=
  ⟨actual_original_liouville_whole_DH_in_linear_coordinates_ac_iff_finite_kernel
      ψ w η μ hμ e volume,hDeg,hPos,
    (actual_original_liouville_regular_value_window_eq_and_ac ψ w η μ hμ e U hU hReg).1.symm.trans hP⟩

#print axioms actual_original_liouville_window_density_agrees_ae
#print axioms actual_original_liouville_regular_value_window_eq_and_ac
#print axioms actual_original_liouville_regular_window_and_whole_AC_interface
end CannasHarness.Smooth.Ch30LiteralLiouville
