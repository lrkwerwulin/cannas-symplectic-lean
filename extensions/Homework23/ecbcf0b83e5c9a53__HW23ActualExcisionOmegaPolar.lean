import CannasHarness.HW23ActualFixedPointExcision
import CannasHarness.HW23ActualSmallCircleMetricLimit

/-! Native area two-form coefficient in the true excision disk.
The polar map uses the original ordinary inverse chart and actual
radian clock, not the group orbit. This is coefficient geometry and
uniform control, not integration or Stokes. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold ContinuousLinearMap Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualExcisionOmegaPolar
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.HW23ActualFixedPointExcision

private theorem planeSkew_pair_coordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] ℂ) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ u v : E, A u v = -A v u) (u v : E) :
    A u v = ((e u).re*(e v).im-(e u).im*(e v).re) * A (e.symm 1) (e.symm Complex.I) := by
  let a := e.symm (1 : ℂ)
  let b := e.symm Complex.I
  have hExpand (x : E) : x = (e x).re • a + (e x).im • b := by
    apply e.injective
    rw [map_add,map_smul,map_smul,
      show e a = 1 from e.apply_symm_apply 1,
      show e b = Complex.I from e.apply_symm_apply Complex.I]
    apply Complex.ext <;> simp [Complex.real_smul]
  have hDiag (x : E) : A x x = 0 := by linarith only [hA x x]
  have hBA := hA b a
  calc
    A u v = A ((e u).re • a + (e u).im • b) ((e v).re • a + (e v).im • b) :=
      congrArg₂ (fun x y : E => A x y) (hExpand u) (hExpand v)
    _ = _ := by
      change _ = _ * A a b
      simp only [map_add,map_smul,add_apply,smul_apply,smul_eq_mul,hDiag,hBA,mul_zero,add_zero,zero_add]
      ring

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
variable (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
local notation "c" => extChartAt IE p
local notation "z₀" => extChartAt IE p p

/-- The literal inverse-chart disk parameter, in coordinates (r,t)
with direct positive radius and positive radian time. -/
def actualExcisionNativePolarPoint (r t : ℝ) : M :=
  (c).symm (ordinaryFixedPointChartCircle p e r t)

/-- Native radius derivative at the actual inverse-chart disk point. -/
theorem actualExcisionNativePolar_radiusDerivative (r t : ℝ)
    (hy : ordinaryFixedPointChartCircle p e r t ∈ (c).target) :
    (show ℝ →L[ℝ] E from mfderiv IR IE
      (fun s : ℝ => actualExcisionNativePolarPoint p e s t) r) 1 =
    ordinaryChartInverseD p (ordinaryFixedPointChartCircle p e r t) (e.symm (ordinaryUnitClock t)) := by
  let ρ : ℝ → E := fun s => ordinaryFixedPointChartCircle p e s t
  have hρ : HasDerivAt ρ (e.symm (ordinaryUnitClock t)) r := by
    simpa only [ρ,ordinaryFixedPointChartCircle,id_eq,one_smul] using
      (((hasDerivAt_id r).smul_const (e.symm (ordinaryUnitClock t))).const_add z₀)
  have hInv : ContMDiffAt IE IE ∞ (c).symm (ρ r) := by
    apply (contMDiffWithinAt_extChartAt_symm_range p hy).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have h : (show ℝ →L[ℝ] E from mfderiv IR IE ((c).symm ∘ ρ) r) =
      (ordinaryChartInverseD p (ρ r)).comp (show ℝ →L[ℝ] E from mfderiv IR IE ρ r) :=
    mfderiv_comp r (hInv.mdifferentiableAt (by simp)) hρ.differentiableAt.mdifferentiableAt
  have hval := congrArg (fun L : ℝ →L[ℝ] E => L 1) h
  rw [ContinuousLinearMap.comp_apply,mfderiv_eq_fderiv,fderiv_apply_one_eq_deriv,hρ.deriv] at hval
  exact hval

/-- Evaluate the actual native field Ω on the two true polar derivatives
at the same disk point. No supplied coordinate tensor or area density is
used to define this coefficient. -/
def actualExcisionNativePolarCoefficient
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ) (r t : ℝ) : ℝ :=
  let q := actualExcisionNativePolarPoint p e r t
  let v := (show ℝ →L[ℝ] E from mfderiv IR IE
    (fun s : ℝ => actualExcisionNativePolarPoint p e s t) r) 1
  let w := (show ℝ →L[ℝ] E from mfderiv IR IE
    (fun s : ℝ => actualExcisionNativePolarPoint p e r s) t) 1
  Ω q v w

/-- Exact positive radian-polar coefficient of the original Ω.
The factor is r, rather than a period-one or squared-radius factor. -/
theorem actualExcisionNativePolarCoefficient_eq
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (r t : ℝ) (hy : ordinaryFixedPointChartCircle p e r t ∈ (c).target) :
    actualExcisionNativePolarCoefficient p e Ω r t =
      r * ordinaryChartMetric p Ω (ordinaryFixedPointChartCircle p e r t) (e.symm 1) (e.symm Complex.I) := by
  let y := ordinaryFixedPointChartCircle p e r t
  let a := ordinaryUnitClock t
  let A := ordinaryChartMetric p Ω y
  have hA (u v : E) : A u v = -A v u := hSkew _ _ _
  unfold actualExcisionNativePolarCoefficient
  dsimp only
  rw [actualExcisionNativePolar_radiusDerivative p e r t hy]
  have hVel := ordinaryNativeFixedPointCircle_velocity p e r t hy
  change (show ℝ →L[ℝ] E from mfderiv IR IE
    (fun s : ℝ => actualExcisionNativePolarPoint p e r s) t) 1 =
    ordinaryChartInverseD p y (r • e.symm (Complex.I * a)) at hVel
  rw [hVel]
  change A (e.symm a) (r • e.symm (Complex.I*a)) = r * A (e.symm 1) (e.symm Complex.I)
  rw [map_smul,smul_eq_mul,planeSkew_pair_coordinates e A hA,
    e.apply_symm_apply,e.apply_symm_apply,Complex.I_mul_re,Complex.I_mul_im]
  have hUnit : a.re*a.re-a.im*(-a.im) = 1 := by
    have h := Complex.sq_norm a
    rw [ordinaryUnitClock_norm t,one_pow,Complex.normSq_apply] at h
    linarith only [h]
  rw [hUnit,one_mul]

/-- On a sufficiently small radius the genuine signed density has
uniform linear radial control, with the sharp coefficient at the actual
fixed-point tangent frame. Only the needed native chart coefficient
must be continuous at the center. The bound includes the collapsed
radius zero and all real clock times. -/
theorem actualExcisionNativePolarCoefficient_uniform
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hCont : ContinuousAt (fun y : E => ordinaryChartMetric p Ω y (e.symm 1) (e.symm Complex.I)) z₀) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 ≤ r → r < δ → ∀ t : ℝ,
      ordinaryFixedPointChartCircle p e r t ∈ (c).target ∧
      |actualExcisionNativePolarCoefficient p e Ω r t - r * Ω p (e.symm 1) (e.symm Complex.I)| ≤ r*ε := by
  intro ε hε
  let f : E → ℝ := fun y => ordinaryChartMetric p Ω y (e.symm 1) (e.symm Complex.I)
  obtain ⟨δ,hδ,hClose⟩ := (Metric.continuousAt_iff (f := f) (a := z₀)).mp hCont ε hε
  have hT : (c).target ∈ 𝓝 z₀ := (isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)
  obtain ⟨δ',hδ',hTarget⟩ := Metric.mem_nhds_iff.mp hT
  refine ⟨min δ δ',lt_min hδ hδ',?_⟩
  intro r hr hrd t
  let y := ordinaryFixedPointChartCircle p e r t
  have hDist : dist y z₀ = r := by
    change dist (z₀ + r • e.symm (ordinaryUnitClock t)) z₀ = r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,
      e.symm.norm_map,ordinaryUnitClock_norm,mul_one]
  have hy : y ∈ (c).target := hTarget (mem_ball.mpr (hDist ▸ hrd.trans_le (min_le_right _ _)))
  refine ⟨hy,?_⟩
  have hNear : dist y z₀ < δ := by rw [hDist]; exact hrd.trans_le (min_le_left _ _)
  have hf : f z₀ = Ω p (e.symm 1) (e.symm Complex.I) :=
    ordinaryChartMetric_atCenter p Ω _ _
  have hScalar : |f y - f z₀| < ε := by
    simpa only [Real.dist_eq] using hClose hNear
  rw [actualExcisionNativePolarCoefficient_eq p e Ω hSkew r t hy,← hf]
  change |r * f y - r * f z₀| ≤ r*ε
  rw [← mul_sub,abs_mul,abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_left hScalar.le hr

variable [ProperSpace E] [T2Space M] [AddAction RadianCircle M]

/-- Uniform control on the simultaneous true disjoint excision disks.
Every represented point of radius s ≤ r belongs to the literal removed
closed disk, and the density for the actual pair of tangent vectors is
bounded by s times the true centered coefficient, uniformly in angle.
This is the geometric small-disk input; this theorem makes no claim
about an integral or a measure on the manifold. -/
theorem actualExcisionDisks_nativePolarDensity_common
    (hF : (actualSurfaceFixedSet M).Finite)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hCont : ∀ p ∈ actualSurfaceFixedSet M,
      ContinuousAt (fun y : E => ordinaryChartMetric p Ω y (e.symm 1) (e.symm Complex.I))
        (extChartAt IE p p)) :
    ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
      (actualSurfaceFixedSet M).PairwiseDisjoint (fun p : M => actualFixedClosedDisk (E := E) p r) ∧
      ∀ p ∈ actualSurfaceFixedSet M, ∀ s : ℝ, 0 ≤ s → s ≤ r → ∀ t : ℝ,
        ordinaryFixedPointChartCircle p e s t ∈ (extChartAt IE p).target ∧
        actualExcisionNativePolarPoint p e s t ∈ actualFixedClosedDisk (E := E) p r ∧
        |actualExcisionNativePolarCoefficient p e Ω s t - s * Ω p (e.symm 1) (e.symm Complex.I)| ≤ s*ε ∧
        |actualExcisionNativePolarCoefficient p e Ω s t| ≤
          s*(|Ω p (e.symm 1) (e.symm Complex.I)|+ε) := by
  intro ε hε
  let C := actualSurfaceFixedSet M
  let P : M → ℝ → Prop := fun p ρ => ∀ s : ℝ, 0 ≤ s → s ≤ ρ → ∀ t : ℝ,
    ordinaryFixedPointChartCircle p e s t ∈ (extChartAt IE p).target ∧
    |actualExcisionNativePolarCoefficient p e Ω s t - s*Ω p (e.symm 1) (e.symm Complex.I)| ≤ s*ε
  have hP (p : M) (hp : p ∈ C) : ∀ᶠ ρ in 𝓝 (0:ℝ), P p ρ := by
    obtain ⟨δ,hδ,h⟩ := actualExcisionNativePolarCoefficient_uniform p e Ω hSkew (hCont p hp) ε hε
    filter_upwards [Iio_mem_nhds hδ] with ρ hρ
    intro s hs hsr t
    exact h s hs (hsr.trans_lt hρ) t
  have hAll : ∀ᶠ ρ in 𝓝 (0:ℝ), ∀ p ∈ C, P p ρ := hF.eventually_all.mpr hP
  obtain ⟨R₁,hR₁,hSmall⟩ := Metric.mem_nhds_iff.mp hAll
  obtain ⟨R₂,hR₂,hDisks⟩ := actualFiniteFixedDisks_commonRadius (E := E) hF
  refine ⟨min R₁ R₂,lt_min hR₁ hR₂,?_⟩
  intro r hr hrr
  have hrBall : r ∈ ball (0:ℝ) R₁ := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hr]
    exact hrr.trans_le (min_le_left _ _)
  refine ⟨(hDisks r hr (hrr.le.trans (min_le_right _ _))).1,?_⟩
  intro p hp s hs hsr t
  obtain ⟨hy,hErr⟩ := hSmall hrBall p hp s hs hsr t
  have hDisk : actualExcisionNativePolarPoint p e s t ∈ actualFixedClosedDisk (E := E) p r := by
    refine ⟨ordinaryFixedPointChartCircle p e s t,mem_closedBall.mpr ?_,rfl⟩
    change dist (extChartAt IE p p + s • e.symm (ordinaryUnitClock t)) (extChartAt IE p p) ≤ r
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs,
      e.symm.norm_map,ordinaryUnitClock_norm,mul_one]
    exact hsr
  refine ⟨hy,hDisk,hErr,?_⟩
  let v := actualExcisionNativePolarCoefficient p e Ω s t
  let k := Ω p (e.symm 1) (e.symm Complex.I)
  change |v| ≤ s * (|k| + ε)
  change |v - s*k| ≤ s*ε at hErr
  calc
    |v| = |(v-s*k)+s*k| := by rw [sub_add_cancel]
    _ ≤ |v-s*k|+|s*k| := abs_add_le _ _
    _ ≤ s*ε+|s*k| := by linarith only [hErr]
    _ = _ := by rw [abs_mul,abs_of_nonneg hs]; ring

#print axioms actualExcisionNativePolar_radiusDerivative
#print axioms actualExcisionNativePolarCoefficient_eq
#print axioms actualExcisionNativePolarCoefficient_uniform
#print axioms actualExcisionDisks_nativePolarDensity_common
end CannasHarness.Smooth.HW23ActualExcisionOmegaPolar
