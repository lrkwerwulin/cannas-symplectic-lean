import CannasHarness.Chapter17ActualFlatTorusNativeTangentFrame
import CannasHarness.Chapter17ActualFlatTorusEuclideanKahlerPairing

/-! Actual Euclidean Kähler data on the original additive full-lattice
quotient. The genuine chart inverse derivative in both slots gives the
literal constant Euclidean alternating form, hence smoothness and
closedness. The complex structure is the actual i in every chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

noncomputable section
open Set Function
open scoped ContDiff BigOperators Manifold ComplexConjugate

namespace CannasHarness.Ch17ActualFlatComplexTorus

variable {n : ℕ}
local notation "I₀" => 𝓘(ℝ,FlatTorusComplexPlane n)

def flatTorusNativeOmega (L : FlatTorusMark n) (p : ActualFlatComplexTorus L) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  let K : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n := flatTorusNativeReadout L p
  show FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ
  from (flatEuclideanOmega n).bilinearComp K K

def flatTorusNativeJ (L : FlatTorusMark n) (p : ActualFlatComplexTorus L) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p :=
  (flatTorusNativeFrame L p).comp ((flatEuclideanJ n).comp (flatTorusNativeReadout L p))

theorem flatTorusNativeOmega_slots (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) :
    flatTorusNativeOmega L p u v =
      flatEuclideanOmega n (flatTorusNativeReadout L p u) (flatTorusNativeReadout L p v) := rfl

theorem flatTorusNativeReadout_injective (L : FlatTorusMark n) (p : ActualFlatComplexTorus L) :
    Injective (flatTorusNativeReadout L p) := by
  have h := (flatTorusNativeFrame_exact_inverse L p).2
  have hi : LeftInverse (flatTorusNativeFrame L p) (flatTorusNativeReadout L p) := fun x =>
    congrArg (fun f : TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p => f x) h
  exact hi.injective

theorem flatTorusNativeJ_readout (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u : TangentSpace I₀ p) :
    flatTorusNativeReadout L p (flatTorusNativeJ L p u) =
      flatEuclideanJ n (flatTorusNativeReadout L p u) := by
  let w := flatEuclideanJ n (flatTorusNativeReadout L p u)
  exact congrArg (fun f : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n => f w)
    (flatTorusNativeFrame_exact_inverse L p).1

theorem flatTorusNativeJ_sq (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u : TangentSpace I₀ p) :
    flatTorusNativeJ L p (flatTorusNativeJ L p u) = -u := by
  apply flatTorusNativeReadout_injective L p
  rw [flatTorusNativeJ_readout,flatTorusNativeJ_readout,flatEuclideanJ_sq,map_neg]

theorem flatTorusNativeOmega_skew (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) :
    flatTorusNativeOmega L p u v = -flatTorusNativeOmega L p v u :=
  flatEuclideanOmega_skew (flatTorusNativeReadout L p u) (flatTorusNativeReadout L p v)

theorem flatTorusNativeOmega_J_invariant (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u v : TangentSpace I₀ p) :
    flatTorusNativeOmega L p (flatTorusNativeJ L p u) (flatTorusNativeJ L p v) =
      flatTorusNativeOmega L p u v := by
  simp only [flatTorusNativeOmega_slots,flatTorusNativeJ_readout,flatEuclideanOmega_J_compatible]

theorem flatTorusNativeOmega_J_positive (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u : TangentSpace I₀ p) (hu : u≠0) :
    0 < flatTorusNativeOmega L p u (flatTorusNativeJ L p u) := by
  rw [flatTorusNativeOmega_slots,flatTorusNativeJ_readout]
  apply flatEuclideanOmega_J_positive
  intro h
  exact hu (flatTorusNativeReadout_injective L p (h.trans (flatTorusNativeReadout L p).map_zero.symm))

theorem flatTorusNativeOmega_nondegenerate (L : FlatTorusMark n) (p : ActualFlatComplexTorus L)
    (u : TangentSpace I₀ p) (hu : ∀ v : TangentSpace I₀ p, flatTorusNativeOmega L p u v=0) :
    u=0 := by
  by_contra h
  have hv := flatTorusNativeOmega_J_positive L p u h
  rw [hu] at hv
  exact (lt_irrefl _ hv)

def flatTorusNativeChartOmega (L : FlatTorusMark n) (a z : FlatTorusComplexPlane n) :
    FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ :=
  let C := (flatTorusBoxChart L a).symm
  let D : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n := mfderiv I₀ I₀ C z
  let Ω : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n →L[ℝ] ℝ := flatTorusNativeOmega L (C z)
  Ω.bilinearComp D D

theorem flatTorusNativeChartOmega_exact_euclidean (L : FlatTorusMark n) (a z : FlatTorusComplexPlane n) :
    flatTorusNativeChartOmega L a z = flatEuclideanOmega n := by
  have hπ : ((flatTorusBoxChart L a).symm : FlatTorusComplexPlane n → ActualFlatComplexTorus L) =
    flatTorusProjection L := funext (flatTorusBoxChart_inverse_literal L a)
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  change flatTorusNativeOmega L ((flatTorusBoxChart L a).symm z)
    (mfderiv I₀ I₀ (flatTorusBoxChart L a).symm z u)
    (mfderiv I₀ I₀ (flatTorusBoxChart L a).symm z v) = flatEuclideanOmega n u v
  rw [hπ]
  let p := flatTorusProjection L z
  have h := (flatTorusNativeFrame_exact_inverse L p).1
  have hu : flatTorusNativeReadout L p (flatTorusNativeFrame L p u) = u :=
    congrArg (fun f : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n => f u) h
  have hv : flatTorusNativeReadout L p (flatTorusNativeFrame L p v) = v :=
    congrArg (fun f : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n => f v) h
  change flatTorusNativeOmega L p (mfderiv I₀ I₀ (flatTorusProjection L) z u)
    (mfderiv I₀ I₀ (flatTorusProjection L) z v) = flatEuclideanOmega n u v
  rw [flatTorusNativeOmega_slots,← flatTorusNativeFrame_projection_exact L z]
  change flatEuclideanOmega n (flatTorusNativeReadout L p (flatTorusNativeFrame L p u))
    (flatTorusNativeReadout L p (flatTorusNativeFrame L p v)) = flatEuclideanOmega n u v
  rw [hu,hv]

theorem flatTorusNativeJ_original_chart (L : FlatTorusMark n) (a z u : FlatTorusComplexPlane n) :
    let C := (flatTorusBoxChart L a).symm
    let D := mfderiv I₀ I₀ C z
    flatTorusNativeJ L (C z) (D u) = D (flatEuclideanJ n u) := by
  have hπ : ((flatTorusBoxChart L a).symm : FlatTorusComplexPlane n → ActualFlatComplexTorus L) =
    flatTorusProjection L := funext (flatTorusBoxChart_inverse_literal L a)
  change flatTorusNativeJ L ((flatTorusBoxChart L a).symm z) (mfderiv I₀ I₀ (flatTorusBoxChart L a).symm z u) =
    mfderiv I₀ I₀ (flatTorusBoxChart L a).symm z (flatEuclideanJ n u)
  rw [hπ,← flatTorusNativeFrame_projection_exact L z]
  let p := flatTorusProjection L z
  have hu : flatTorusNativeReadout L p (flatTorusNativeFrame L p u) = u :=
    congrArg (fun f : FlatTorusComplexPlane n →L[ℝ] FlatTorusComplexPlane n => f u)
      (flatTorusNativeFrame_exact_inverse L p).1
  change flatTorusNativeFrame L p (flatEuclideanJ n (flatTorusNativeReadout L p (flatTorusNativeFrame L p u))) =
    flatTorusNativeFrame L p (flatEuclideanJ n u)
  rw [hu]

theorem flatTorusNativeChartOmega_contDiff (L : FlatTorusMark n) (a : FlatTorusComplexPlane n) :
    ContDiff ℝ ∞ (flatTorusNativeChartOmega L a) := by
  have h : flatTorusNativeChartOmega L a = fun _ => flatEuclideanOmega n :=
    funext (flatTorusNativeChartOmega_exact_euclidean L a)
  rw [h]
  exact contDiff_const

theorem flatTorusNativeChartOmega_signed_closed (L : FlatTorusMark n)
    (a z u v w : FlatTorusComplexPlane n) :
    fderiv ℝ (flatTorusNativeChartOmega L a) z u v w -
      fderiv ℝ (flatTorusNativeChartOmega L a) z v u w +
      fderiv ℝ (flatTorusNativeChartOmega L a) z w u v = 0 := by
  have h : flatTorusNativeChartOmega L a = fun _ => flatEuclideanOmega n :=
    funext (flatTorusNativeChartOmega_exact_euclidean L a)
  rw [h]
  simp

theorem flatTorusNativeChartOmega_complex_normalization (L : FlatTorusMark n)
    (a z u v : FlatTorusComplexPlane n) :
    (↑(flatTorusNativeChartOmega L a z u v) : ℂ) =
      (Complex.I * (↑((1:ℝ)/2):ℂ)) * ∑ j : Fin n, (u j * conj (v j)-v j * conj (u j)) := by
  rw [flatTorusNativeChartOmega_exact_euclidean]
  exact flatEuclideanOmega_complex_wedge_normalization u v

#print axioms flatTorusNativeReadout_injective
#print axioms flatTorusNativeJ_readout
#print axioms flatTorusNativeJ_sq
#print axioms flatTorusNativeOmega_skew
#print axioms flatTorusNativeOmega_J_invariant
#print axioms flatTorusNativeOmega_J_positive
#print axioms flatTorusNativeOmega_nondegenerate
#print axioms flatTorusNativeChartOmega_exact_euclidean
#print axioms flatTorusNativeJ_original_chart
#print axioms flatTorusNativeChartOmega_contDiff
#print axioms flatTorusNativeChartOmega_signed_closed
#print axioms flatTorusNativeChartOmega_complex_normalization

end CannasHarness.Ch17ActualFlatComplexTorus
