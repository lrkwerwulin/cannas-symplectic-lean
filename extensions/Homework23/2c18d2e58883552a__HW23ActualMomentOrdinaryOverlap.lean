import CannasHarness.HW23ActualChartMetricMomentPrimitive

/-! The same measured negative-moment primitive has an ordinary signed
exterior derivative independent of the actual ordinary chart. The
inhomogeneous jet of the chart change cancels by symmetry, with no
orientation or Stokes premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold ContinuousLinearMap
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualMomentOrdinaryOverlap
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualRadianMovingChartJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualChartMetricMomentPrimitive
open CannasHarness.Smooth.HW23ActualFixedRadiusBoundaryContinuity

/-- The literal antisymmetric derivative of a one-covector pullback.
The terms involving the second derivative of the actual map cancel. -/
theorem ordinarySignedCovectorDerivative_pullback
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E → F) (b : F → F →L[ℝ] ℝ) (y : E)
    (hT : ContDiffAt ℝ 2 T y) (hb : DifferentiableAt ℝ b (T y))
    (u v : E) :
    let a := fun z : E => (b (T z)).comp (fderiv ℝ T z)
    fderiv ℝ a y u v - fderiv ℝ a y v u =
      fderiv ℝ b (T y) (fderiv ℝ T y u) (fderiv ℝ T y v) -
        fderiv ℝ b (T y) (fderiv ℝ T y v) (fderiv ℝ T y u) := by
  let A := fun z : E => (b (T z)).comp (fderiv ℝ T z)
  have hD : DifferentiableAt ℝ (fderiv ℝ T) y :=
    (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hT' := (hT.differentiableAt (by norm_num)).hasFDerivAt
  have hB := hb.hasFDerivAt.comp y hT'
  have hComp : DifferentiableAt ℝ A y := hB.differentiableAt.clm_comp hD
  have hEval (w t : E) : fderiv ℝ A y t w =
      fderiv ℝ b (T y) (fderiv ℝ T y t) (fderiv ℝ T y w) +
        b (T y) (fderiv ℝ (fderiv ℝ T) y t w) := by
    have hW := (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp y hD.hasFDerivAt
    have h0 := ((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp y hComp.hasFDerivAt).fderiv
    have h1 := (hB.clm_apply hW).fderiv
    change fderiv ℝ (fun z => A z w) y = _ at h0
    change fderiv ℝ (fun z => A z w) y = _ at h1
    have heq := congrArg (fun L : E →L[ℝ] ℝ => L t) (h0.symm.trans h1)
    change fderiv ℝ A y t w =
      b (T y) (fderiv ℝ (fderiv ℝ T) y t w) +
        fderiv ℝ b (T y) (fderiv ℝ T y t) (fderiv ℝ T y w) at heq
    linarith only [heq]
  have hS : fderiv ℝ (fderiv ℝ T) y u v = fderiv ℝ (fderiv ℝ T) y v u :=
    (hT.isSymmSndFDerivAt (by norm_num [minSmoothness_of_isRCLikeNormedField])).eq u v
  change fderiv ℝ A y u v - fderiv ℝ A y v u = _
  rw [hEval,hEval,hS]
  ring

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable (p q : M)
local notation "c" => extChartAt IE p
local notation "d" => extChartAt IE q
private def actualOrdinaryChartTransition (z : E) : E := (d) ((c).symm z)
local notation "T" => actualOrdinaryChartTransition p q

/-- Actual ordinary chart-transition smoothness and inverse tangent
composition at every point of the true overlap. -/
theorem ordinaryChartTransition_inverseD
    (y : E) (hy : y ∈ (c).target) (hq : (c).symm y ∈ (d).source) :
    ContDiffAt ℝ ∞ T y ∧ T y ∈ (d).target ∧
      (d).symm (T y) = (c).symm y ∧
      (ordinaryChartInverseD q (T y)).comp (fderiv ℝ T y) = ordinaryChartInverseD p y := by
  have hInv : ContMDiffAt IE IE ∞ (c).symm y := by
    apply (contMDiffWithinAt_extChartAt_symm_range p hy).contMDiffAt
    simp only [modelWithCornersSelf_coe,range_id,univ_mem]
  have hRead : ContMDiffAt IE IE ∞ d ((c).symm y) := by
    apply contMDiffAt_extChartAt'
    rwa [← extChartAt_source (I := IE)]
  have hT : ContMDiffAt IE IE ∞ T y := hRead.comp y hInv
  have hY : T y ∈ (d).target := (d).map_source hq
  have hSame : (d).symm (T y) = (c).symm y := (d).left_inv hq
  have hInvD : (ordinaryChartInverseD q (T y)).comp
      (show E →L[ℝ] E from mfderiv IE IE d ((c).symm y)) = ContinuousLinearMap.id ℝ E := by
    have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := IE) hY
    rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ,hSame] at h
    exact h
  have hChain : fderiv ℝ T y =
      (show E →L[ℝ] E from mfderiv IE IE d ((c).symm y)).comp (ordinaryChartInverseD p y) := by
    rw [← mfderiv_eq_fderiv]
    change mfderiv IE IE ((⇑(d)) ∘ ⇑(c).symm) y = _
    exact mfderiv_comp y (hRead.mdifferentiableAt (by simp)) (hInv.mdifferentiableAt (by simp))
  refine ⟨hT.contDiffAt,hY,hSame,?_⟩
  rw [hChain,← ContinuousLinearMap.comp_assoc,hInvD,ContinuousLinearMap.id_comp]

variable [AddAction RadianCircle M]

/-- The two ordinary coefficients of the exact same negative moment
primitive agree by pullback on the actual ordinary atlas overlap. -/
theorem actualChartMinusMomentPrimitive_pullback_on_overlap
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ)
    (y : E) (hy : y ∈ (c).target) (hq : (c).symm y ∈ (d).source) :
    let βp := fun z : E => -(μ ((c).symm z)) • actualRadianChartNormalizedCovector p G z
    let βq := fun z : E => -(μ ((d).symm z)) • actualRadianChartNormalizedCovector q G z
    βp y = (βq (T y)).comp (fderiv ℝ T y) := by
  obtain ⟨_,hY,hSame,hD⟩ := ordinaryChartTransition_inverseD p q y hy hq
  ext v
  change -(μ ((c).symm y)) * actualRadianChartNormalizedCovector p G y v =
    -(μ ((d).symm (T y))) * actualRadianChartNormalizedCovector q G (T y) (fderiv ℝ T y v)
  rw [actualRadianChartNormalizedCovector_is_pullback p hA G y v hy,
    actualRadianChartNormalizedCovector_is_pullback q hA G (T y) _ hY,hSame]
  have hDv := congrArg (fun L : E →L[ℝ] E => L v) hD
  change ordinaryChartInverseD q (T y) (fderiv ℝ T y v) = ordinaryChartInverseD p y v at hDv
  rw [hDv]

/-- Pointwise differentiability of the same chart representative,
under only the actual nonzero generator and positive metric. -/
theorem actualChartMinusMomentPrimitive_differentiableAt
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ)
    (y : E) (hy : y ∈ (c).target)
    (hMove : actualNativeRadianField (E := E) ((c).symm y) ≠ 0)
    (hPos : ∀ v : E, v ≠ 0 → 0 < G ((c).symm y) v v)
    (hMetric : DifferentiableAt ℝ (ordinaryChartMetric p G) y)
    (hMu : DifferentiableAt ℝ (fun z => μ ((c).symm z)) y) :
    DifferentiableAt ℝ (fun z : E => -(μ ((c).symm z)) •
      actualRadianChartNormalizedCovector p G z) y := by
  let X := actualRadianChartField (E := E) p
  let B := ordinaryChartMetric p G
  have hX : DifferentiableAt ℝ X y :=
    (actualRadianChartField_smoothAt_target p hA y hy).differentiableAt (by simp)
  have hDen : B y (X y) (X y) ≠ 0 := by
    rw [show B y (X y) (X y) = ordinaryChartMetric p G y (actualRadianChartField p y)
      (actualRadianChartField p y) from rfl,ordinaryChartMetric_apply,
      ordinaryChartInverseD_map_radianField p hA y hy]
    exact (hPos _ hMove).ne'
  have hθ : DifferentiableAt ℝ (actualRadianChartNormalizedCovector p G) y :=
    (((hMetric.clm_apply hX).clm_apply hX).inv hDen).smul (hMetric.clm_apply hX)
  exact hMu.neg.smul hθ

/-- Signed exterior coefficients of the actual −μθ in two overlapping
ordinary charts are the same two-form under the genuine chart change.
Only the single output chart needs the displayed differentiability
hypotheses; the source germ is recovered by pullback. -/
theorem actualChartMinusMomentPrimitive_signedDerivative_on_overlap
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ)
    (y : E) (hy : y ∈ (c).target) (hq : (c).symm y ∈ (d).source)
    (hMove : actualNativeRadianField (E := E) ((c).symm y) ≠ 0)
    (hPos : ∀ v : E, v ≠ 0 → 0 < G ((c).symm y) v v)
    (hMetric : DifferentiableAt ℝ (ordinaryChartMetric q G) (T y))
    (hMu : DifferentiableAt ℝ (fun z => μ ((d).symm z)) (T y))
    (u v : E) :
    let βp := fun z : E => -(μ ((c).symm z)) • actualRadianChartNormalizedCovector p G z
    let βq := fun z : E => -(μ ((d).symm z)) • actualRadianChartNormalizedCovector q G z
    fderiv ℝ βp y u v - fderiv ℝ βp y v u =
      fderiv ℝ βq (T y) (fderiv ℝ T y u) (fderiv ℝ T y v) -
        fderiv ℝ βq (T y) (fderiv ℝ T y v) (fderiv ℝ T y u) := by
  let βp := fun z : E => -(μ ((c).symm z)) • actualRadianChartNormalizedCovector p G z
  let βq := fun z : E => -(μ ((d).symm z)) • actualRadianChartNormalizedCovector q G z
  obtain ⟨hT,hY,hSame,_⟩ := ordinaryChartTransition_inverseD p q y hy hq
  have hNear : ∀ᶠ z in 𝓝 y, (c).symm z ∈ (d).source :=
    (continuousAt_extChartAt_symm'' hy).eventually
      ((isOpen_extChartAt_source q).mem_nhds hq)
  have hLoc : βp =ᶠ[𝓝 y] (fun z => (βq (T z)).comp (fderiv ℝ T z)) := by
    filter_upwards [(isOpen_extChartAt_target p).mem_nhds hy,hNear] with z hz hzq
    exact actualChartMinusMomentPrimitive_pullback_on_overlap p q hA G μ z hz hzq
  have hB : DifferentiableAt ℝ βq (T y) :=
    actualChartMinusMomentPrimitive_differentiableAt q hA G μ (T y) hY
      (by rwa [hSame]) (by rwa [hSame]) hMetric hMu
  change fderiv ℝ βp y u v - fderiv ℝ βp y v u = _
  rw [hLoc.fderiv_eq]
  exact ordinarySignedCovectorDerivative_pullback T βq y (hT.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))) hB u v

#print axioms ordinarySignedCovectorDerivative_pullback
#print axioms ordinaryChartTransition_inverseD
#print axioms actualChartMinusMomentPrimitive_pullback_on_overlap
#print axioms actualChartMinusMomentPrimitive_differentiableAt
#print axioms actualChartMinusMomentPrimitive_signedDerivative_on_overlap
end CannasHarness.Smooth.HW23ActualMomentOrdinaryOverlap
