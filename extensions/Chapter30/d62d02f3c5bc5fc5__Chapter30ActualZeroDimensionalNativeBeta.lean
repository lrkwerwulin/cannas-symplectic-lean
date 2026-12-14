import CannasHarness.Chapter30ActualBetaNativeWindowMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The same native reduced-beta density used in the original
coarea packets is exactly one in degree zero. On a genuine
chart neighborhood containing its center it is the unit Dirac
mass of that center, not an arbitrary normalized measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
noncomputable section
open Set Function Topology TopologicalSpace Manifold MeasureTheory Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30ToricZeroBeta
open Ch30ActualReducedBeta Ch30ActualIsotropyBetaRefinement Ch30ActualInvariantBeta

variable {E L : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace L] [ChartedSpace E L]
local notation "Z" => RealCoordinates (2*0)

private theorem zero_euclidean_subsingleton : Subsingleton Z :=
  (Module.finrank_zero_iff (R:=ℝ) (M:=Z)).mp
    (show finrank ℝ (EuclideanSpace ℝ (Fin (2*0)))=0 by simp)

theorem actual_zero_beta_chart_domain (a : Z≃L[ℝ]E) (p : L) :
    actualBetaChartDomain (m:=0) a p=univ := by
  letI := zero_euclidean_subsingleton
  apply Set.eq_univ_of_forall
  intro y
  rw [show y=actualBetaChartCoord a p p from Subsingleton.elim _ _]
  exact (actual_beta_coord_maps_in_domain_and_param_inverse a p p (mem_chart_source E p)).1

theorem actual_zero_beta_chart_param (a : Z≃L[ℝ]E) (p : L) (y : Z) :
    actualBetaChartParam (m:=0) a p y=p := by
  letI := zero_euclidean_subsingleton
  rw [show y=actualBetaChartCoord a p p from Subsingleton.elim _ _]
  exact (actual_beta_coord_maps_in_domain_and_param_inverse a p p (mem_chart_source E p)).2

/-- This is the actual coefficient of the accepted normalized
β^0/0!, computed as the determinant of the empty skew matrix. -/
theorem actual_zero_native_beta_density [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ L]
    (β : SymplecticForm E L) (a : Z≃L[ℝ]E) (p : L) (y : Z) :
    actualBetaChartDensity (m:=0) β a p y=1 := by
  have h : y∈actualBetaChartDomain (m:=0) a p := by rw [actual_zero_beta_chart_domain]; exact mem_univ _
  rw [actual_beta_chart_density_sqrt_skew_det β a p y h,Matrix.det_isEmpty,Real.sqrt_one]

omit [NormedSpace ℝ E] in
theorem actual_subsingleton_native_chart_open_eq_singleton
    [Subsingleton E] (p : L) (V : Opens L) (hp : p∈V)
    (hV : (V:Set L)⊆(chartAt E p).source) :
    (V:Set L)={p} := by
  ext q
  constructor
  · intro h
    exact mem_singleton_iff.mpr
      ((chartAt E p).injOn (hV h) (mem_chart_source E p) (Subsingleton.elim _ _))
  · intro h
    rw [mem_singleton_iff.mp h]
    exact hp

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ L]

theorem actual_zero_native_beta_weighted_coordinates (β : SymplecticForm E L)
    (a : Z≃L[ℝ]E) (p : L) :
    actualBetaWeightedCoordinates (m:=0) β a p=(Measure.dirac 0 : Measure Z) := by
  have h : (fun y : Z=>ENNReal.ofReal (actualBetaChartDensity (m:=0) β a p y))=1 := by
    funext y
    rw [actual_zero_native_beta_density,ENNReal.ofReal_one]
    rfl
  rw [actualBetaWeightedCoordinates,h,withDensity_one]
  simpa only [Nat.mul_zero] using (volume_euclideanSpace_eq_dirac (Fin 0))

variable [MeasurableSpace L] [BorelSpace L]

/-- An actual native chart around a zero-dimensional level
point carries its true unit volume. The dimension is separately
computed from the native product derivative in toric windows. -/
theorem actual_zero_native_beta_window_dirac {m : ℕ} (hm : m=0)
    (β : SymplecticForm E L) (a : RealCoordinates (2*m)≃L[ℝ]E) (p : L) (V : Opens L)
    (hp : p∈V) : actualBetaNativeWindowMeasure β a p V=Measure.dirac p := by
  subst m
  ext B hB
  rw [actual_beta_native_window_measure_apply _ _ _ _ _ hB,actual_zero_native_beta_weighted_coordinates,
    Measure.dirac_apply' p hB]
  have hA : actualShrunkenChartCoordinates (m:=0) a p V=univ := by
    ext y
    change y∈actualBetaChartDomain (m:=0) a p ∧ actualBetaChartParam (m:=0) a p y∈V ↔ y∈univ
    rw [actual_zero_beta_chart_domain,actual_zero_beta_chart_param]
    simp [hp]
  rw [hA,univ_inter]
  by_cases h : p∈B
  · have he : (actualBetaChartParam (m:=0) a p) ⁻¹' B=univ := by
      ext y
      simp [actual_zero_beta_chart_param,h]
    rw [he,Measure.dirac_apply_of_mem (mem_univ _)]
    simp [h]
  · have he : (actualBetaChartParam (m:=0) a p) ⁻¹' B=∅ := by
      ext y
      simp [actual_zero_beta_chart_param,h]
    rw [he,measure_empty]
    simp [h]

#print axioms actual_zero_beta_chart_domain
#print axioms actual_zero_beta_chart_param
#print axioms actual_zero_native_beta_density
#print axioms actual_subsingleton_native_chart_open_eq_singleton
#print axioms actual_zero_native_beta_weighted_coordinates
#print axioms actual_zero_native_beta_window_dirac
end CannasHarness.Smooth.Ch30ToricZeroBeta
