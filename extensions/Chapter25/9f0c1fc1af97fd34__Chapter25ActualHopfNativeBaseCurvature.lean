import CannasHarness.Chapter25ActualHopfNativeCapCurvature
import CannasHarness.Chapter25ActualHopfNativeTotalCurvature

/-! The literal round Hopf base has one smooth, pointwise alternating
curvature field. It uses the same native tangent vectors on the
original cap overlap, not a transported auxiliary carrier. Its
three-direction coordinate exterior vanishes in complex dimension one. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4750000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeBaseCurvature
open Set Function Filter Complex ComplexConjugate
open scoped ContDiff Manifold Topology
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativePrincipalTransitions
open CannasHarness.Chapter25ActualHopfNativeCapCurvature
open CannasHarness.Chapter25ActualHopfNativeConnectionCoordinates
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
  (bookRoundSphereDenominator bookRoundSphereDenominator_pos)
attribute [local instance] bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "D" => bookRoundSphereDenominator

private theorem openBaseInclusion_derivative (U : TopologicalSpace.Opens HopfS2) (x : U) :
    (show ℂ →L[ℝ] ℂ from mfderiv IB IB (Subtype.val : U → HopfS2) x) =
      ContinuousLinearMap.id ℝ ℂ := by
  have h : HasMFDerivAt IB IB (Subtype.val : U → HopfS2) x
      (ContinuousLinearMap.id ℝ ℂ) := by
    refine ⟨continuous_subtype_val.continuousAt, ?_⟩
    let e := chartAt ℂ x.val
    have he : e.symm =ᶠ[𝓝 (e x.val)] (Subtype.val : U → HopfS2) ∘ (chartAt ℂ x).symm :=
      U.chartAt_subtype_val_symm_eventuallyEq
    have hr : (fun w : ℂ => e (e.symm w)) =ᶠ[𝓝 (e x.val)] id :=
      e.eventually_right_inverse (mem_chart_target ℂ x.val)
    have hF : (fun w : ℂ => e (((chartAt ℂ x).symm w).val)) =ᶠ[𝓝 (e x.val)] id :=
      (he.fun_comp e).symm.trans hr
    have hh := (hasFDerivAt_id (𝕜 := ℝ) (e x.val)).congr_of_eventuallyEq hF
    change HasFDerivWithinAt (fun w : ℂ => e (((chartAt ℂ x).symm w).val))
      (ContinuousLinearMap.id ℝ ℂ) (range IB) (e x.val)
    exact hh.hasFDerivWithinAt
  exact h.mfderiv

private def ambientCapReadDerivative (i : Fin 2) (b : HopfS2) : ℂ →L[ℝ] ℂ :=
  mfderiv IB IB (actualCapStereo i) b

private theorem ambientCapReadDerivative_restrict (U : TopologicalSpace.Opens HopfS2)
    (x : U) (i : Fin 2) (h : x.val ∈ cap i) (v : ℂ) :
    (show ℂ from mfderiv IB IB (fun b : U => actualCapStereo i b.val) x v) =
      ambientCapReadDerivative i x.val v := by
  have hF : ContMDiffAt IB IB ∞ (actualCapStereo i) x.val :=
    contMDiffAt_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i))
      ((actualCapStereo_source i).symm ▸ h)
  have hf := hF.mdifferentiableAt (by simp)
  have hG : ContMDiff IB IB ∞ (Subtype.val : U → HopfS2) := contMDiff_subtype_val (U := U)
  have hg := hG.mdifferentiableAt (x := x) (by simp)
  have hA := mfderiv_comp_apply x hf hg v
  have hI : (show ℂ from mfderiv IB IB (Subtype.val : U → HopfS2) x v) = v :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (openBaseInclusion_derivative U x)
  change (show ℂ from mfderiv IB IB (fun b : U => actualCapStereo i b.val) x v) =
    ambientCapReadDerivative i x.val (mfderiv IB IB (Subtype.val : U → HopfS2) x v) at hA
  exact hA.trans (congrArg (ambientCapReadDerivative i x.val) hI)

/-- A genuinely continuous bilinear tensor on the actual ambient
base tangent space (the formula is needed only where b lies in cap i). -/
def actualHopfBaseCapTensor (i : Fin 2) (b : HopfS2) :
    TangentSpace IB b →L[ℝ] TangentSpace IB b →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ).flip (ambientCapReadDerivative i b)).comp
    ((actualHopfStereoCurvature (actualCapStereo i b)).comp (ambientCapReadDerivative i b))

theorem actualHopfBaseCapTensor_apply (i : Fin 2) (b : HopfS2) (u v : TangentSpace IB b) :
    actualHopfBaseCapTensor i b u v =
      actualHopfStereoCurvature (actualCapStereo i b)
        (mfderiv IB IB (actualCapStereo i) b u) (mfderiv IB IB (actualCapStereo i) b v) := rfl

/-- The original north-south comparison works on ambient native tangent
vectors, because the open overlap inclusion has the actual identity
differential in the preferred native charts. -/
theorem actualHopfBaseCapTensor_overlap (b : HopfS2)
    (hN : b ∈ cap 0) (hS : b ∈ cap 1) :
    actualHopfBaseCapTensor 1 b = actualHopfBaseCapTensor 0 b := by
  let O := actualHopfNativeCapOverlap 0 1
  let x : O := ⟨b,hN,hS⟩
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  have huS := ambientCapReadDerivative_restrict O x 1 hS u
  have hvS := ambientCapReadDerivative_restrict O x 1 hS v
  have huN := ambientCapReadDerivative_restrict O x 0 hN u
  have hvN := ambientCapReadDerivative_restrict O x 0 hN v
  have h := actualHopfOverlapStereo_curvature_bilinear x u v
  change actualHopfStereoCurvature (actualCapStereo 1 b)
    (mfderiv IB IB (fun y : O => actualCapStereo 1 y.val) x u)
    (mfderiv IB IB (fun y : O => actualCapStereo 1 y.val) x v) =
    actualHopfStereoCurvature (actualCapStereo 0 b)
    (mfderiv IB IB (fun y : O => actualCapStereo 0 y.val) x u)
    (mfderiv IB IB (fun y : O => actualCapStereo 0 y.val) x v) at h
  exact ((congrArg₂ (fun y w : ℂ => actualHopfStereoCurvature (actualCapStereo 1 b) y w) huS hvS).symm.trans h).trans
    (congrArg₂ (fun y w : ℂ => actualHopfStereoCurvature (actualCapStereo 0 b) y w) huN hvN)

/-- One base field on the original round S². The selector does not
change its value on the overlap. -/
def actualHopfBaseCurvature (b : HopfS2) :
    TangentSpace IB b →L[ℝ] TangentSpace IB b →L[ℝ] ℝ := by
  classical
  exact if b ∈ cap 0 then actualHopfBaseCapTensor 0 b else actualHopfBaseCapTensor 1 b

theorem actualHopfBaseCurvature_in_cap (i : Fin 2) (b : HopfS2) (h : b ∈ cap i) :
    actualHopfBaseCurvature b = actualHopfBaseCapTensor i b := by
  classical
  fin_cases i
  · change b ∈ cap 0 at h
    change actualHopfBaseCurvature b = actualHopfBaseCapTensor 0 b
    rw [actualHopfBaseCurvature,if_pos h]
  · change b ∈ cap 1 at h
    change actualHopfBaseCurvature b = actualHopfBaseCapTensor 1 b
    by_cases h₀ : b ∈ cap 0
    · rw [actualHopfBaseCurvature,if_pos h₀,actualHopfBaseCapTensor_overlap b h₀ h]
    · rw [actualHopfBaseCurvature,if_neg h₀]

theorem actualHopfBaseCurvature_alternating (b : HopfS2) (u : TangentSpace IB b) :
    actualHopfBaseCurvature b u u = 0 := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, b ∈ cap i := by
    rcases actualCaps_cover b with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  rw [actualHopfBaseCurvature_in_cap i b hi,actualHopfBaseCapTensor_apply]
  exact actualHopfStereoCurvature_alt _ _

/-- The actual cap chart inverse, with the original base point rather
than the open subtype, used to express the global field in native charts. -/
def actualHopfBaseCapParam (i : Fin 2) (w : ℂ) : HopfS2 :=
  (actualCapStereoInverse i w).val

private theorem baseCapParam_contMDiff (i : Fin 2) :
    ContMDiff IB IB ∞ (actualHopfBaseCapParam i) :=
  (contMDiff_subtype_val (U := hopfCapOpen i)).comp (actualCapStereoInverse_contMDiff i)

private theorem baseCapParam_mfderiv (i : Fin 2) (w v : ℂ) :
    ambientCapReadDerivative i (actualHopfBaseCapParam i w)
      (mfderiv IB IB (actualHopfBaseCapParam i) w v) = v := by
  have h := (actualCapStereoInverse i w).property
  have hF : ContMDiffAt IB IB ∞ (actualCapStereo i) (actualHopfBaseCapParam i w) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (actualCapStereo_atlas i))
      ((actualCapStereo_source i).symm ▸ h)
  have hf := hF.mdifferentiableAt (by simp)
  have hg := (baseCapParam_contMDiff i).mdifferentiableAt (x := w) (by simp)
  have he : (actualCapStereo i : HopfS2 → ℂ) ∘ actualHopfBaseCapParam i = id :=
    funext (actualCapStereo_inverse_right i)
  have hc := mfderiv_comp_apply w hf hg v
  rw [he,mfderiv_id] at hc
  exact hc.symm

theorem actualHopfBaseCurvature_stereo (i : Fin 2) (w u v : ℂ) :
    actualHopfBaseCurvature (actualHopfBaseCapParam i w)
      (mfderiv IB IB (actualHopfBaseCapParam i) w u)
      (mfderiv IB IB (actualHopfBaseCapParam i) w v) = actualHopfStereoCurvature w u v := by
  rw [actualHopfBaseCurvature_in_cap i (actualHopfBaseCapParam i w) (actualCapStereoInverse i w).property]
  let b := actualHopfBaseCapParam i w
  let U : ℂ := ambientCapReadDerivative i b (mfderiv IB IB (actualHopfBaseCapParam i) w u)
  let V : ℂ := ambientCapReadDerivative i b (mfderiv IB IB (actualHopfBaseCapParam i) w v)
  change actualHopfStereoCurvature (actualCapStereo i b) U V = _
  have hu : U = u := baseCapParam_mfderiv i w u
  have hv : V = v := baseCapParam_mfderiv i w v
  exact (congrArg (fun q : ℂ => actualHopfStereoCurvature q U V)
    (actualCapStereo_inverse_right i w)).trans (congrArg₂ (fun y z : ℂ => actualHopfStereoCurvature w y z) hu hv)

/-- Smooth joint evaluation of the global base field in each of its two
actual native stereographic charts. This is a coordinate smooth
field, not an assertion about a bundled library exterior. -/
theorem actualHopfBaseCurvature_nativeEvaluation_smooth (i : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℂ × (ℂ × ℂ) =>
      actualHopfBaseCurvature (actualHopfBaseCapParam i p.1)
        (mfderiv IB IB (actualHopfBaseCapParam i) p.1 p.2.1)
        (mfderiv IB IB (actualHopfBaseCapParam i) p.1 p.2.2)) := by
  have he : (fun p : ℂ × (ℂ × ℂ) =>
      actualHopfBaseCurvature (actualHopfBaseCapParam i p.1)
        (mfderiv IB IB (actualHopfBaseCapParam i) p.1 p.2.1)
        (mfderiv IB IB (actualHopfBaseCapParam i) p.1 p.2.2)) =
      fun p => actualHopfStereoCurvature p.1 p.2.1 p.2.2 :=
    funext fun p => actualHopfBaseCurvature_stereo i p.1 p.2.1 p.2.2
  rw [he]
  exact actualHopfStereoCurvature_eval_contDiff

private def curvScale (w : ℂ) : ℝ := (-2 : ℝ) / (D w)^2

private theorem curvScale_diff (w : ℂ) : DifferentiableAt ℝ curvScale w := by
  have hD : ContDiff ℝ ∞ D := by
    change ContDiff ℝ ∞ (fun w : ℂ => 1 + (w.re*w.re + w.im*w.im))
    exact contDiff_const.add ((Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff))
  have hC : ContDiffAt ℝ ∞ curvScale w := by
    unfold curvScale
    exact contDiff_const.contDiffAt.div (hD.contDiffAt.pow 2)
      (pow_ne_zero 2 (bookRoundSphereDenominator_pos w).ne')
  exact hC.differentiableAt (by simp)

private theorem curvDerivative_eval (w u v q : ℂ) :
    fderiv ℝ (fun y : ℂ => actualHopfStereoCurvature y u v) w q =
      fderiv ℝ curvScale w q * complexOrientedPairing u v := by
  have he : (fun y : ℂ => actualHopfStereoCurvature y u v) =
      fun y : ℂ => curvScale y * complexOrientedPairing u v := rfl
  rw [he]
  have hd := ((curvScale_diff w).hasFDerivAt.mul_const (complexOrientedPairing u v)).fderiv
  have hh := congrArg (fun L : ℂ →L[ℝ] ℝ => L q) hd
  change _ = complexOrientedPairing u v * fderiv ℝ curvScale w q at hh
  exact hh.trans (mul_comm _ _)

private theorem realLinear_as_components (L : ℂ →L[ℝ] ℝ) (u : ℂ) :
    L u = u.re * L 1 + u.im * L Complex.I := by
  have he : u = u.re • (1 : ℂ) + u.im • Complex.I := by
    calc
      _ = ((u.re : ℂ) + (u.im : ℂ) * Complex.I) := (Complex.re_add_im u).symm
      _ = _ := by
        change (↑u.re : ℂ) + ↑u.im * Complex.I = ↑u.re * 1 + ↑u.im * Complex.I
        rw [mul_one]
  exact (congrArg L he).trans (by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul])

private theorem twoDimensional_cyclic (L : ℂ →L[ℝ] ℝ) (u v q : ℂ) :
    L u * complexOrientedPairing v q - L v * complexOrientedPairing u q +
      L q * complexOrientedPairing u v = 0 := by
  rw [realLinear_as_components L u,realLinear_as_components L v,realLinear_as_components L q]
  simp only [complexOrientedPairing,Complex.mul_im,Complex.conj_im,Complex.conj_re]
  ring

/-- The actual third alternating coordinate derivative of the same
cap curvature vanishes. Its three directions are the constant
directions of the true complex stereo chart. -/
theorem actualHopfStereoCurvature_chartExterior_zero (w u v q : ℂ) :
    fderiv ℝ (fun y : ℂ => actualHopfStereoCurvature y v q) w u -
    fderiv ℝ (fun y : ℂ => actualHopfStereoCurvature y u q) w v +
    fderiv ℝ (fun y : ℂ => actualHopfStereoCurvature y u v) w q = 0 := by
  rw [curvDerivative_eval,curvDerivative_eval,curvDerivative_eval]
  exact twoDimensional_cyclic _ u v q

/-- The original assembled field in the specified actual cap
coordinates, with both arguments on the original projected tangent. -/
def actualHopfBaseCurvature_in_stereo (i : Fin 2) (w u v : ℂ) : ℝ :=
  actualHopfBaseCurvature (actualHopfBaseCapParam i w)
    (mfderiv IB IB (actualHopfBaseCapParam i) w u)
    (mfderiv IB IB (actualHopfBaseCapParam i) w v)

theorem actualHopfBaseCurvature_in_stereo_closed (i : Fin 2) (w u v q : ℂ) :
    fderiv ℝ (fun y : ℂ => actualHopfBaseCurvature_in_stereo i y v q) w u -
    fderiv ℝ (fun y : ℂ => actualHopfBaseCurvature_in_stereo i y u q) w v +
    fderiv ℝ (fun y : ℂ => actualHopfBaseCurvature_in_stereo i y u v) w q = 0 := by
  have he (x y : ℂ) : (fun s : ℂ => actualHopfBaseCurvature_in_stereo i s x y) =
      fun s => actualHopfStereoCurvature s x y :=
    funext (fun s => actualHopfBaseCurvature_stereo i s x y)
  rw [he v q,he u q,he u v]
  exact actualHopfStereoCurvature_chartExterior_zero w u v q

#print axioms actualHopfBaseCapTensor_overlap
#print axioms actualHopfBaseCurvature_in_cap
#print axioms actualHopfBaseCurvature_alternating
#print axioms actualHopfBaseCurvature_stereo
#print axioms actualHopfBaseCurvature_nativeEvaluation_smooth
#print axioms actualHopfStereoCurvature_chartExterior_zero
#print axioms actualHopfBaseCurvature_in_stereo_closed
/-! Pointwise global pullback of the assembled base field. Its
restriction on each original cap is the already proved exterior of
the same α in every true native clock chart. -/
section GlobalPullback
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeTotalCurvature
attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
local notation "IT" => 𝓘(ℝ,X3)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IBR" => ModelWithCorners.prod IB IR

/-- The literal pointwise pullback from the original base to the
original round Hopf total space, not a new form on another bundle. -/
def actualHopfGlobalPulledCurvature (z : HopfS3) (u v : TangentSpace IT z) : ℝ :=
  actualHopfBaseCurvature (actualHopfRound z) (mfderiv IT IB actualHopfRound z u)
    (mfderiv IT IB actualHopfRound z v)

theorem actualHopfGlobalPulledCurvature_local (i : Fin 2) (z : HopfS3)
    (hz : actualHopfRound z ∈ cap i) (u v : TangentSpace IT z) :
    actualHopfGlobalPulledCurvature z u v = actualHopfTotalCapForm i z u v := by
  rw [actualHopfGlobalPulledCurvature,actualHopfBaseCurvature_in_cap i (actualHopfRound z) hz,
    actualHopfBaseCapTensor_apply,actualHopfTotalCapForm_pullback i z hz]

/-- The same globally defined pointwise pullback represents the
actual α exterior in each of the covering native real clock charts. -/
theorem actualHopfGlobalPulledCurvature_in_clock (i : Fin 2) (a : ℝ) (p u v : ℂ × ℝ) :
    fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q v) p u -
      fderiv ℝ (fun q => actualHopfClockConnectionCoeff i a q u) p v =
    actualHopfGlobalPulledCurvature ((actualHopfCapClockChart i a).symm p).val
      (mfderiv IBR IT (fun q => ((actualHopfCapClockChart i a).symm q).val) p u)
      (mfderiv IBR IT (fun q => ((actualHopfCapClockChart i a).symm q).val) p v) := by
  let z := (actualHopfCapClockChart i a).symm p
  have hz : actualHopfRound z.val ∈ cap i := z.property
  exact (actualHopfClockExterior_eq_pullback i a p u v).trans
    (actualHopfGlobalPulledCurvature_local i z.val hz _ _).symm

theorem actualHopfGlobalPulledCurvature_basic (z : HopfS3) (u v : TangentSpace IT z) :
    (u ∈ (mfderiv IT IB actualHopfRound z).ker →
      actualHopfGlobalPulledCurvature z u v = 0 ∧ actualHopfGlobalPulledCurvature z v u = 0) ∧
    (∀ g : RadianGroup,
      actualHopfGlobalPulledCurvature (rotate g z) (mfderiv IT IT (rotate g) z u)
        (mfderiv IT IT (rotate g) z v) = actualHopfGlobalPulledCurvature z u v) := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, actualHopfRound z ∈ cap i := by
    rcases actualCaps_cover (actualHopfRound z) with h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
  constructor
  · rw [actualHopfGlobalPulledCurvature_local i z hi u v,
      actualHopfGlobalPulledCurvature_local i z hi v u]
    exact actualHopfTotalCapForm_on_vertical i z hi u v
  · intro g
    have h : actualHopfRound (rotate g z) ∈ cap i := (actualHopfRound_rotation g z).symm ▸ hi
    rw [actualHopfGlobalPulledCurvature_local i z hi,actualHopfGlobalPulledCurvature_local i (rotate g z) h]
    exact actualHopfTotalCapForm_phase_invariant i g z hi u v

#print axioms actualHopfGlobalPulledCurvature_local
#print axioms actualHopfGlobalPulledCurvature_in_clock
#print axioms actualHopfGlobalPulledCurvature_basic
end GlobalPullback

end CannasHarness.Chapter25ActualHopfNativeBaseCurvature
