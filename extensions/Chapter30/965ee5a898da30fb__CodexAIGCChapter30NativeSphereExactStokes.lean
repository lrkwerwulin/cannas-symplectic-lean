import CannasHarness.CodexAIGCChapter30NativeSphereOrientedCoefficient
import CannasHarness.CodexAIGCChapter30NativeEuclideanInnerChartStokes

/-! Genuine global Stokes on the actual outward-oriented unit sphere:
a true finite smooth partition localizes the primitive, not its
derivative, and each signed local derivative integral vanishes. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Set Filter Metric Module MeasureTheory
open ContinuousLinearMap ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeHigherWeight

variable {m : ℕ}

def sphereOrientedIntegral (A : Form (SphereModel m) (Sphere m) (m*2+1)) : ℝ :=
  ∫ q : Sphere m, sphereOrientedDensity A q ∂sphereArea m

theorem sphereOrientedDensity_integrable (A : Form (SphereModel m) (Sphere m) (m*2+1))
    (hA : A.IsSmooth) : Integrable (sphereOrientedDensity A) (sphereArea m) := by
  haveI : IsFiniteMeasure (sphereArea m) := by unfold sphereArea; infer_instance
  exact (sphereOrientedDensity_continuous A hA).integrable_of_hasCompactSupport
    (isClosed_closure.isCompact)

theorem sphereOrientedDensity_add (A B : Form (SphereModel m) (Sphere m) (m*2+1)) :
    sphereOrientedDensity (A+B) = sphereOrientedDensity A + sphereOrientedDensity B := by
  funext q
  unfold sphereOrientedDensity
  change ((A q) (sphereChartBasis m) + (B q) (sphereChartBasis m)) /
    (sphereOutwardVolume m q) (sphereChartBasis m) =
    (A q) (sphereChartBasis m) / (sphereOutwardVolume m q) (sphereChartBasis m) +
      (B q) (sphereChartBasis m) / (sphereOutwardVolume m q) (sphereChartBasis m)
  rw [add_div]

theorem sphereOrientedDensity_smul (r : ℝ) (A : Form (SphereModel m) (Sphere m) (m*2+1)) :
    sphereOrientedDensity (r • A) = r • sphereOrientedDensity A := by
  funext q
  unfold sphereOrientedDensity
  change (r * (A q) (sphereChartBasis m)) / (sphereOutwardVolume m q) (sphereChartBasis m) =
    r * ((A q) (sphereChartBasis m) / (sphereOutwardVolume m q) (sphereChartBasis m))
  rw [mul_div_assoc]

def sphereOrientedIntegralLinear (m : ℕ) :
    SmoothForms (E := SphereModel m) (M := Sphere m) (m*2+1) →ₗ[ℝ] ℝ where
  toFun A := sphereOrientedIntegral A.1
  map_add' A B := by
    change sphereOrientedIntegral (A.1+B.1) = sphereOrientedIntegral A.1 + sphereOrientedIntegral B.1
    unfold sphereOrientedIntegral
    rw [sphereOrientedDensity_add]
    exact integral_add (sphereOrientedDensity_integrable A.1 A.2) (sphereOrientedDensity_integrable B.1 B.2)
  map_smul' r A := by
    change sphereOrientedIntegral (r • A.1) = r • sphereOrientedIntegral A.1
    unfold sphereOrientedIntegral
    rw [sphereOrientedDensity_smul]
    exact integral_smul r (sphereOrientedDensity A.1)

theorem sphereOrientedIntegral_exteriorDerivative_singleChart_eq_zero
    (A : Form (SphereModel m) (Sphere m) (m*2)) (hA : A.IsSmooth) (p : Sphere m)
    {K : Set (Sphere m)} (hc : IsCompact K) (hs : K ⊆ (chartAt (SphereModel m) p).source)
    (hz : ∀ q ∉ K, A q = 0) :
    sphereOrientedIntegral A.exteriorDerivative = 0 := by
  let e := chartAt (SphereModel m) p
  have hd : ∀ q ∉ e.source, sphereOrientedDensity A.exteriorDerivative q = 0 := by
    intro q hq
    unfold sphereOrientedDensity
    rw [exteriorDerivative_eq_zero_off_closed A hc.isClosed hz (fun h => hq (hs h))]
    exact zero_div _
  unfold sphereOrientedIntegral
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hd, sphereOriented_setIntegral_chart]
  have hsign : EqOn (sphereSignedChartCoeff A.exteriorDerivative p)
      (fun y => sphereChartSign p *
        topFormCoefficient (sphereChartBasis m) A.exteriorDerivative p y) e.target :=
    fun y _ => sphereSignedChartCoeff_fixedSign A.exteriorDerivative p y
  rw [setIntegral_congr_fun e.open_target.measurableSet hsign,integral_const_mul]
  change sphereChartSign p * topFormChartIntegral volume (l2Frame (m*2))
    A.exteriorDerivative p e.target = 0
  rw [nativeChartIntegral_exteriorDerivative_eq_zero_l2 A hA p hc hs hz,mul_zero]

/-- Stokes for the literal smooth boundaryless outward-oriented unit
sphere, for every smooth primitive of top degree. The partition and all
support conditions are constructed, not added as theorem hypotheses. -/
theorem sphereOrientedIntegral_exteriorDerivative_eq_zero
    (A : Form (SphereModel m) (Sphere m) (m*2)) (hA : A.IsSmooth) :
    sphereOrientedIntegral A.exteriorDerivative = 0 := by
  classical
  let E := SphereModel m
  let S := Sphere m
  let P := (compactChartCutoffs (E := E) (M := S)).2
  let B : SmoothForms (E := E) (M := S) (m*2) := ⟨A,hA⟩
  let d := smoothExteriorDerivative (E := E) (M := S) (k := m*2) (n := m*2+1) rfl
  let I := sphereOrientedIntegralLinear m
  change I (d B) = 0
  rw [← smoothExteriorDerivative_sum_weighted rfl P B,_root_.map_sum]
  apply Finset.sum_eq_zero
  intro i _
  change sphereOrientedIntegral (weightForm (P.weight i) A).exteriorDerivative = 0
  apply sphereOrientedIntegral_exteriorDerivative_singleChart_eq_zero _
    (weightForm_isSmooth _ (P.smooth i) A hA) (P.center i) (P.compact i) (P.subordinate i)
  intro q hq
  have hzero : P.weight i q = 0 := by
    by_contra h
    exact hq (subset_tsupport _ h)
  simp [weightForm,hzero]

end CannasHarness.Smooth.NativeHigherWeight
