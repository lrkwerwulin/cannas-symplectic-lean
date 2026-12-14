import CannasHarness.HW23ActualChartMetricContraction
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! The actual radian generator is equivariant under the true circle
action. The normalized metric covector is invariant because both
its actual numerator and denominator are invariant. The native
transport is compared with the exact spatial derivative of the
ordinary action chart, with no assumed linear action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
noncomputable section
open Set Filter Topology Function ChartedSpace IsManifold ContinuousLinearMap
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualRadianInvariantMetricTransport
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ RadianCircle := actualAddCircleChartedSpace _ Real.two_pi_pos
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Native derivative of the true circle translation at the actual
point, acting between the actual model tangent fibers. -/
def actualRadianActionTangent (g : RadianCircle) (q : M) : E →L[ℝ] E :=
  mfderiv IE IE (fun w : M => g +ᵥ w) q

/-- The literal ambient metric invariance condition for the original
circle action, with its actual native derivative in both slots. -/
def ActualRadianMetricInvariant (G : M → E →L[ℝ] E →L[ℝ] ℝ) : Prop :=
  ∀ (g : RadianCircle) (q : M) (u v : E),
    G (g +ᵥ q) (actualRadianActionTangent g q u) (actualRadianActionTangent g q v) = G q u v

/-- Every genuine real-time radian orbit is smooth. -/
theorem actualRadianOrbit_smooth (hA : ActualRadianActionSmooth (E := E) (M := M)) (q : M) :
    ContMDiff IR IE ∞ (fun t : ℝ => (t : RadianCircle) +ᵥ q) :=
  (show ContMDiff ((IR).prod IE) IE ∞ (fun gq : RadianCircle × M => gq.1 +ᵥ gq.2) from hA).comp
    (actualRadianCircle_coe_smooth.prodMk contMDiff_const)

/-- The native generator is equivariant at every actual point, not
only in a fixed tangent representation: translate the true radian
orbit, commute the actual circle elements, and use the native chain. -/
theorem actualNativeRadianField_equivariant
    (hA : ActualRadianActionSmooth (E := E) (M := M)) (g : RadianCircle) (q : M) :
    actualNativeRadianField (E := E) (g +ᵥ q) =
      actualRadianActionTangent g q (actualNativeRadianField (E := E) q) := by
  let φ : ℝ → M := fun t => (t : RadianCircle) +ᵥ q
  let a : M → M := fun w => g +ᵥ w
  have hφ : MDifferentiableAt IR IE φ 0 :=
    (actualRadianOrbit_smooth hA q).contMDiffAt.mdifferentiableAt (by simp)
  have ha : MDifferentiableAt IE IE a q :=
    (actualFixedActionSlice_smooth IE hA g).contMDiffAt.mdifferentiableAt (by simp)
  have h0 : φ 0 = q := zero_vadd RadianCircle q
  have hComm : (fun t : ℝ => (t : RadianCircle) +ᵥ (g +ᵥ q)) = a ∘ φ := by
    funext t
    change (t : RadianCircle) +ᵥ (g +ᵥ q) = g +ᵥ ((t : RadianCircle) +ᵥ q)
    calc
      _ = ((t : RadianCircle) + g) +ᵥ q := (add_vadd _ _ _).symm
      _ = (g + (t : RadianCircle)) +ᵥ q := by rw [add_comm]
      _ = _ := add_vadd _ _ _
  unfold actualNativeRadianField
  rw [hComm]
  exact mfderiv_comp_apply_of_eq (0 : ℝ) ha hφ h0 (1 : ℝ)

/-- Invariance of the original intrinsic normalized metric covector.
The formula is meaningful on the moving locus; no nonvanishing
assumption is needed for this algebraic naturality identity, which
also holds for the totalized zero-field definition. -/
theorem actualNativeNormalizedCovector_invariant_metric
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (hG : ActualRadianMetricInvariant G)
    (g : RadianCircle) (q : M) (v : E) :
    actualNativeNormalizedCovector G (g +ᵥ q) (actualRadianActionTangent g q v) =
      actualNativeNormalizedCovector G q v := by
  rw [actualNativeNormalizedCovector_apply,actualNativeNormalizedCovector_apply]
  rw [actualNativeRadianField_equivariant hA g q,hG g q,hG g q]

variable [IsManifold 𝓘(ℝ,E) ∞ M] (p : M)
local notation "c" => extChartAt IE p

/-- Spatial differential of the actual chart action compared to the
original tangent derivative through the two inverse-chart derivatives.
Both domain and translated point lie in their actual native charts. -/
theorem actualRadianChartSpaceDerivative_native_transport
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (g : RadianCircle) (y v : E) (hy : y ∈ (c).target)
    (htrans : g +ᵥ (c).symm y ∈ (c).source) :
    let F := fun z : E => c (g +ᵥ (c).symm z)
    let y' := F y
    ordinaryChartInverseD p y' (fderiv ℝ F y v) =
      actualRadianActionTangent g ((c).symm y) (ordinaryChartInverseD p y v) := by
  let q := (c).symm y
  let r := g +ᵥ q
  let y' := c r
  let a : M → M := fun m => g +ᵥ m
  let F : E → E := c ∘ (a ∘ (c).symm)
  have hy' : y' ∈ (c).target := (c).map_source htrans
  have htrans' : r ∈ (chartAt E p).source := by
    rw [← extChartAt_source (I := IE)]
    exact htrans
  have hinv : MDifferentiableAt IE IE (c).symm y :=
    ((contMDiffOn_extChartAt_symm (I := IE) (n := ∞) p) y hy).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hy) |>.mdifferentiableAt (by simp)
  have ha : MDifferentiableAt IE IE a q :=
    (actualFixedActionSlice_smooth IE hA g).contMDiffAt.mdifferentiableAt (by simp)
  have hread : MDifferentiableAt IE IE c r := mdifferentiableAt_extChartAt htrans'
  have hmid : MDifferentiableAt IE IE (a ∘ (c).symm) y := ha.comp y hinv
  let D := (actualRadianActionTangent g q).comp (ordinaryChartInverseD p y)
  let A : E →L[ℝ] E := mfderiv IE IE c r
  have hDmid : (mfderiv IE IE (a ∘ (c).symm) y : E →L[ℝ] E) = D :=
    mfderiv_comp y ha hinv
  have hOut : (mfderiv IE IE F y : E →L[ℝ] E) = A.comp
      (mfderiv IE IE (a ∘ (c).symm) y : E →L[ℝ] E) :=
    mfderiv_comp y hread hmid
  have hd : fderiv ℝ F y = A.comp D := by
    rw [← mfderiv_eq_fderiv]
    exact hOut.trans (congrArg (fun L : E →L[ℝ] E => A.comp L) hDmid)
  have hInverse : (ordinaryChartInverseD p y').comp A = ContinuousLinearMap.id ℝ E := by
    have hh := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := IE) hy'
    rw [modelWithCornersSelf_coe,range_id,mfderivWithin_univ] at hh
    have hqr : (c).symm y' = r := (c).left_inv htrans
    rwa [hqr] at hh
  change ordinaryChartInverseD p y' (fderiv ℝ F y v) = D v
  rw [hd]
  exact congrArg (fun L : E →L[ℝ] E => L (D v)) hInverse

/-- The intrinsic normalized covector pulled into the actual
ordinary chart is preserved by the genuine short-radian action germ.
The translated point stays in the same actual target, without an
assumption that the chart or its source is invariant. -/
theorem actualNativeNormalizedCovector_localChartPullback_metric
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (hG : ActualRadianMetricInvariant G)
    (y : E) (hy : y ∈ (c).target) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      let z := actualRadianActionInChart p (t,y)
      z ∈ (c).target ∧ ∀ v : E,
        actualNativeNormalizedCovector G ((c).symm z) (ordinaryChartInverseD p z
          (fderiv ℝ (fun w => actualRadianActionInChart p (t,w)) y v)) =
        actualNativeNormalizedCovector G ((c).symm y) (ordinaryChartInverseD p y v) := by
  let q := (c).symm y
  let φ : ℝ → M := fun t => (t : RadianCircle) +ᵥ q
  have h0 : φ 0 = q := zero_vadd RadianCircle q
  have hφ : Tendsto φ (𝓝 0) (𝓝 q) := by
    rw [← h0]
    exact (actualRadianOrbit_smooth hA q).continuous.continuousAt
  have hq : q ∈ (c).source := (c).map_target hy
  have hN : ∀ᶠ t in 𝓝 0, φ t ∈ (c).source :=
    hφ.eventually ((isOpen_extChartAt_source p).mem_nhds hq)
  filter_upwards [hN] with t ht
  let g : RadianCircle := (t : RadianCircle)
  let z := c (g +ᵥ q)
  have hz : z ∈ (c).target := (c).map_source ht
  have hq' : (c).symm z = g +ᵥ q := (c).left_inv ht
  change z ∈ (c).target ∧ _
  refine ⟨hz,?_⟩
  intro v
  let D := fderiv ℝ (fun w : E => actualRadianActionInChart p (t,w)) y v
  have hd : ordinaryChartInverseD p z D =
      actualRadianActionTangent g q (ordinaryChartInverseD p y v) :=
    actualRadianChartSpaceDerivative_native_transport p hA g y v hy ht
  change actualNativeNormalizedCovector G ((c).symm z) (ordinaryChartInverseD p z D) =
    actualNativeNormalizedCovector G q (ordinaryChartInverseD p y v)
  rw [hq',hd]
  exact actualNativeNormalizedCovector_invariant_metric hA G hG g q (ordinaryChartInverseD p y v)

#print axioms actualRadianOrbit_smooth
#print axioms actualNativeRadianField_equivariant
#print axioms actualNativeNormalizedCovector_invariant_metric
#print axioms actualRadianChartSpaceDerivative_native_transport
#print axioms actualNativeNormalizedCovector_localChartPullback_metric
end CannasHarness.Smooth.HW23ActualRadianInvariantMetricTransport
