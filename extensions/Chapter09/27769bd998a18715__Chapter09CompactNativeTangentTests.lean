import CannasHarness.Chapter09NativeCoordinateDerivative
import CannasHarness.Chapter09CompactEntourageControl
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch09CompactNativeTangentTests
open Ch09FiniteNativeChartBalls Ch09NativeCoordinateDerivative
variable {E N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
local notation "IE" => 𝓘(ℝ,E)
local notation "TN" => TangentBundle IE N

def chartTrivialization (d : BallData (E := E) (N := N)) :
    Trivialization E (π E (TangentSpace IE : N → Type _)) :=
  trivializationAt E (TangentSpace IE) d.center

local instance chartTrivialization_linear (d : BallData (E := E) (N := N)) :
    (chartTrivialization d).IsLinear ℝ := by
  dsimp [chartTrivialization]
  infer_instance

def tangentCoordinate (d : BallData (E := E) (N := N)) (q : TN) : E :=
  (chartTrivialization d q).2

def parameterSet (d : BallData (E := E) (N := N)) : Set (E × E) :=
  Metric.closedBall ((chartAt E d.center) d.center) (2*d.radius) ×ˢ Metric.closedBall (0:E) 1

/-- True native tangent vectors obtained by the actual inverse chart
trivialization, including the entire unit ball in each tangent fiber. -/
def testMap (d : BallData (E := E) (N := N)) (z : E × E) : TN :=
  (chartTrivialization d).toOpenPartialHomeomorph.symm ((chartAt E d.center).symm z.1,z.2)

def testSet (d : BallData (E := E) (N := N)) : Set TN := testMap d '' parameterSet d

omit [NormedSpace ℝ E] [IsManifold 𝓘(ℝ,E) ∞ N] in
theorem parameter_target (d : BallData (E := E) (N := N)) (z : E × E) (hz : z ∈ parameterSet d) :
    z.1 ∈ (chartAt E d.center).target := by
  apply d.outer_subset
  have h := hz.1
  change dist z.1 ((chartAt E d.center) d.center) ≤ 2*d.radius at h
  change dist z.1 ((chartAt E d.center) d.center) ≤ 3*d.radius
  linarith [d.radius_pos]

theorem testMap_eq_mk (d : BallData (E := E) (N := N)) (z : E × E)
    (hz : z.1 ∈ (chartAt E d.center).target) :
    testMap d z = ⟨(chartAt E d.center).symm z.1,
      (chartTrivialization d).symmL ℝ ((chartAt E d.center).symm z.1) z.2⟩ := by
  have hb : (chartAt E d.center).symm z.1 ∈ (chartTrivialization d).baseSet :=
    (chartAt E d.center).map_target hz
  exact (chartTrivialization d).symm_apply_eq_mk_continuousLinearEquivAt_symm
    ((chartAt E d.center).symm z.1) hb z.2

theorem testMap_base (d : BallData (E := E) (N := N)) (z : E × E)
    (hz : z.1 ∈ (chartAt E d.center).target) :
    (testMap d z).proj = (chartAt E d.center).symm z.1 := by
  rw [testMap_eq_mk d z hz]

theorem testMap_coordinate (d : BallData (E := E) (N := N)) (z : E × E)
    (hz : z.1 ∈ (chartAt E d.center).target) : tangentCoordinate d (testMap d z) = z.2 := by
  have hb : (chartAt E d.center).symm z.1 ∈ (chartTrivialization d).baseSet :=
    (chartAt E d.center).map_target hz
  exact congrArg Prod.snd ((chartTrivialization d).toOpenPartialHomeomorph.right_inv
    ((chartTrivialization d).mem_target.mpr hb))

theorem tangentCoordinate_continuousOn (d : BallData (E := E) (N := N)) :
    ContinuousOn (tangentCoordinate d) {q : TN | q.proj ∈ (chartAt E d.center).source} :=
  (chartTrivialization d).continuousOn.snd

theorem testMap_continuousOn (d : BallData (E := E) (N := N)) :
    ContinuousOn (testMap d) (parameterSet d) := by
  have hInv : ContinuousOn (chartAt E d.center).symm
      (Metric.closedBall ((chartAt E d.center) d.center) (2*d.radius)) := by
    apply (chartAt E d.center).continuousOn_symm.mono
    intro x hx
    exact parameter_target d (x,0) ⟨hx,by simp⟩
  have hPair : ContinuousOn (fun z : E × E => ((chartAt E d.center).symm z.1,z.2)) (parameterSet d) :=
    (hInv.comp continuous_fst.continuousOn (fun _ hz => hz.1)).prodMk continuous_snd.continuousOn
  apply (chartTrivialization d).toOpenPartialHomeomorph.continuousOn_symm.comp hPair
  intro z hz
  exact (chartTrivialization d).mem_target.mpr ((chartAt E d.center).map_target (parameter_target d z hz))

theorem testSet_compact [FiniteDimensional ℝ E] (d : BallData (E := E) (N := N)) :
    IsCompact (testSet d) :=
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn (testMap_continuousOn d)

theorem testSet_in_chart (d : BallData (E := E) (N := N)) :
    testSet d ⊆ {q : TN | q.proj ∈ (chartAt E d.center).source} := by
  rintro _ ⟨z,hz,rfl⟩
  change (testMap d z).proj ∈ (chartAt E d.center).source
  rw [testMap_base d z (parameter_target d z hz)]
  exact (chartAt E d.center).map_target (parameter_target d z hz)

/-- Actual coordinate of a true tangent vector is the genuine derivative
of the original chart, not a formal fiber value with assumed transport. -/
theorem tangentCoordinate_native (d : BallData (E := E) (N := N))
    (q : TN) (hq : q.proj ∈ (chartAt E d.center).source) :
    tangentCoordinate d q =
      (show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center) q.proj) (show E from q.snd) := by
  have hb : q.proj ∈ (chartTrivialization d).baseSet := hq
  have hL : (chartTrivialization d).continuousLinearMapAt ℝ q.proj =
      (show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center) q.proj) := by
    simpa only [chartTrivialization,extChartAt_coe,modelWithCornersSelf_coe,Function.id_comp]
      using (TangentBundle.continuousLinearMapAt_trivializationAt (I := IE) hq)
  rw [← hL]
  exact ((chartTrivialization d).continuousLinearMapAt_apply_of_mem ℝ hb q.snd).symm

/-- The ACTUAL coordinate derivative evaluated on v is the true tangent-map
image of the corresponding native unit test vector, including genuine base
point movement. -/
theorem coordinate_derivative_test (d : BallData (E := E) (N := N))
    (f : N → N) (hf : ContMDiff IE IE ∞ f)
    (hImage : ∀ x ∈ coordinateDomain d, f ((chartAt E d.center).symm x) ∈ (chartAt E d.center).source)
    (x : E) (hx : x ∈ coordinateDomain d) (v : E) :
    fderiv ℝ (coordinateMap d f) x v =
      tangentCoordinate d (tangentMap IE IE f (testMap d (x,v))) := by
  let q := (chartAt E d.center).symm x
  have hxt := coordinateDomain_subset d hx
  have hq : q ∈ (chartAt E d.center).source := (chartAt E d.center).map_target hxt
  have hB : (show E →L[ℝ] E from (chartTrivialization d).symmL ℝ q) =
      (show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center).symm x) := by
    have hb := TangentBundle.symmL_trivializationAt (I := IE) hq
    have hcx : (chartAt E d.center) q = x := (chartAt E d.center).right_inv hxt
    have hb' : (show E →L[ℝ] E from (chartTrivialization d).symmL ℝ q) =
        (show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center).symm ((chartAt E d.center) q)) := by
      simpa only [chartTrivialization,extChartAt_coe_symm,extChartAt_coe,modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm,range_id,mfderivWithin_univ,Function.id_comp,Function.comp_id] using hb
    rw [hcx] at hb'
    exact hb'
  have hT : (tangentMap IE IE f (testMap d (x,v))).proj ∈ (chartAt E d.center).source := by
    change f ((testMap d (x,v)).proj) ∈ (chartAt E d.center).source
    rw [testMap_base d (x,v) hxt]
    exact hImage x hx
  rw [tangentCoordinate_native d _ hT, testMap_eq_mk d (x,v) hxt]
  rw [coordinateMap_native_derivative d f hf hImage x hx]
  change (show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center) (f q))
      ((show E →L[ℝ] E from mfderiv IE IE f q) ((show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center).symm x) v)) =
    (show E →L[ℝ] E from mfderiv IE IE (chartAt E d.center) (f q))
      ((show E →L[ℝ] E from mfderiv IE IE f q) ((show E →L[ℝ] E from (chartTrivialization d).symmL ℝ q) v))
  rw [hB]

#print axioms testMap_eq_mk
#print axioms testMap_base
#print axioms testMap_coordinate
#print axioms tangentCoordinate_continuousOn
#print axioms testMap_continuousOn
#print axioms testSet_compact
#print axioms testSet_in_chart
#print axioms tangentCoordinate_native
#print axioms coordinate_derivative_test
end CannasHarness.Smooth.Ch09CompactNativeTangentTests
