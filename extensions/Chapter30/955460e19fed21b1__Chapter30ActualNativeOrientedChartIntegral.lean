import CannasHarness.Chapter30ActualNativeOrientedTopRatio
import CannasHarness.Chapter30ActualLiouvilleLocalFiniteness
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! True signed integrals on the symplectically oriented native
manifold using the same actual Liouville measure. In a sign-controlled
Borel chart region this is the usual signed coefficient integral, using exact
Borel measure transport on the whole restricted chart, not formal
pointwise substitution in an integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Function Filter Topology Manifold MeasureTheory Module
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch30NativeVolume
open Ch30ActualTopWedge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates (2*n)) M]
local notation "ES" => RealCoordinates (2*n)
local notation "IE" => 𝓘(ℝ,ES)
variable [IsManifold 𝓘(ℝ,RealCoordinates (2*n)) ∞ M] [MeasurableSpace M] [BorelSpace M]

def actualOrientedTopIntegral (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (A : Form ES M (2*n)) : ℝ :=
  ∫ x, actualOrientedTopRatio w A x ∂η.measure

omit [BorelSpace M] in
theorem actual_oriented_top_integral_reference (w : SymplecticForm ES M) (η : LiouvilleMeasure w) :
    actualOrientedTopIntegral w η (actualOriginalSmoothSymplecticVolume w) =
      (η.measure Set.univ).toReal := by
  simp [actualOrientedTopIntegral, measureReal_def]

theorem actual_oriented_top_integrable [CompactSpace M]
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) (A : Form ES M (2*n)) (hA : A.IsSmooth) :
    Integrable (actualOrientedTopRatio w A) η.measure := by
  letI := Ch30IndependentUpstairsDensity.actual_native_Liouville_locally_finite w η
  letI : IsFiniteMeasure η.measure := CompactSpace.isFiniteMeasure
  exact (actual_oriented_top_ratio_continuous w A hA).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem actual_oriented_top_integral_finsetSum [CompactSpace M] {ι : Type*}
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) (T : Finset ι)
    (A : ι → Form ES M (2*n)) (hA : ∀ i∈T, (A i).IsSmooth) :
    actualOrientedTopIntegral w η (∑ i∈T, A i) =
      ∑ i∈T, actualOrientedTopIntegral w η (A i) := by
  simp only [actualOrientedTopIntegral, actual_oriented_top_ratio_finsetSum]
  exact integral_finsetSum T (fun i hi => actual_oriented_top_integrable w η (A i) (hA i hi))

theorem actual_oriented_top_chart_map
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w) (p : M)
    (U : Set ES) (hU : MeasurableSet U) (hT : U ⊆ (chartAt ES p).target) :
    let c := chartAt ES p
    haveI : DecidablePred (· ∈ U) := Classical.decPred _
    let g := U.piecewise c.symm (fun _ => p)
    Measurable g ∧
      Measure.map g ((volume.restrict U).withDensity
          (fun y => ENNReal.ofReal |actualSignedLiouvilleInChart w p y|)) =
        η.measure.restrict (c.symm '' U) := by
  classical
  dsimp
  let c := chartAt ES p
  let g := U.piecewise c.symm (fun _ => p)
  have hg : Measurable g :=
    (c.continuousOn_symm.mono hT).measurable_piecewise continuousOn_const hU
  refine ⟨hg,?_⟩
  apply Measure.ext
  intro V hV
  have hEval : c.symm '' (g ⁻¹' V ∩ U) = V ∩ (c.symm '' U) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨?_,⟨y,hy.2,rfl⟩⟩
      simpa [g,Set.piecewise_eq_of_mem U _ _ hy.2] using hy.1
    · rintro ⟨hx,⟨y,hy,rfl⟩⟩
      refine ⟨y,⟨?_,hy⟩,rfl⟩
      change g y ∈ V
      simpa [g,Set.piecewise_eq_of_mem U _ _ hy] using hx
  change Measure.map g _ V = η.measure.restrict (c.symm '' U) V
  rw [Measure.map_apply hg hV,withDensity_apply _ (hg hV),
    Measure.restrict_restrict (hg hV),Measure.restrict_apply hV,←hEval,
    η.local_density p _ ((hg hV).inter hU) (inter_subset_right.trans hT)]
  apply setLIntegral_congr_fun ((hg hV).inter hU)
  intro y hy
  exact congrArg ENNReal.ofReal (actual_signed_liouville_chart_abs w p y (hT hy.2))

theorem actual_oriented_top_set_integral_chart
    (w : SymplecticForm ES M) (η : LiouvilleMeasure w)
    (A : Form ES M (2*n)) (hA : A.IsSmooth) (p : M)
    (U : Set ES) (hU : MeasurableSet U) (hT : U ⊆ (chartAt ES p).target)
    (ε : ℝ) (hε : ∀ y∈U, |actualSignedLiouvilleInChart w p y| = ε * actualSignedLiouvilleInChart w p y) :
    ∫ x in (chartAt ES p).symm '' U, actualOrientedTopRatio w A x ∂η.measure =
      ε * ∫ y in U, Form.inChart A p y (actualLiouvilleOrderedBasis n) ∂volume := by
  classical
  let c := chartAt ES p
  let g := U.piecewise c.symm (fun _ => p)
  let a := fun y => ENNReal.ofReal |actualSignedLiouvilleInChart w p y|
  have hD : AEMeasurable a (volume.restrict U) :=
    ((actual_signed_liouville_chart_continuousOn w p).abs.mono hT).aemeasurable
      hU |>.ennreal_ofReal
  obtain ⟨hg,hMap⟩ := actual_oriented_top_chart_map w η p U hU hT
  have hMeas : AEStronglyMeasurable (actualOrientedTopRatio w A)
      (Measure.map g ((volume.restrict U).withDensity a)) :=
    (actual_oriented_top_ratio_continuous w A hA).aestronglyMeasurable
  change (∫ x, actualOrientedTopRatio w A x ∂η.measure.restrict (c.symm '' U)) = _
  rw [← hMap, integral_map hg.aemeasurable hMeas,
    integral_withDensity_eq_integral_toReal_smul₀ hD (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _,
    ← integral_const_mul]
  apply setIntegral_congr_fun hU
  intro y hy
  change (a y).toReal • actualOrientedTopRatio w A (g y) = ε * Form.inChart A p y (actualLiouvilleOrderedBasis n)
  have hG : g y = c.symm y := Set.piecewise_eq_of_mem U _ _ hy
  rw [hG, show (a y).toReal = |actualSignedLiouvilleInChart w p y| from
    ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, hε y hy,
    actual_oriented_top_ratio_chart_mul w A p y (hT hy)]
  change (ε * actualSignedLiouvilleInChart w p y) * actualOrientedTopRatio w A (c.symm y) =
    ε * (actualOrientedTopRatio w A (c.symm y) * actualSignedLiouvilleInChart w p y)
  ring

#print axioms actual_oriented_top_integral_reference
#print axioms actual_oriented_top_integrable
#print axioms actual_oriented_top_integral_finsetSum
#print axioms actual_oriented_top_chart_map
#print axioms actual_oriented_top_set_integral_chart
end CannasHarness.Smooth.Ch30NativeVolume
