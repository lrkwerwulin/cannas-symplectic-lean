import CannasHarness.Chapter30ActualNativeOrientedCompactStokes

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
noncomputable section
open scoped ContDiff Manifold
open Set MeasureTheory Manifold
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch30NativeVolume CannasHarness.Smooth.Ch30ActualTopWedge

namespace IndependentGate
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (RealCoordinates 2) M]
  [IsManifold 𝓘(ℝ,RealCoordinates 2) ∞ M] [MeasurableSpace M] [BorelSpace M]
local notation "E₂" => RealCoordinates 2

theorem literal_negative_chart (w : SymplecticForm E₂ M) (μ : LiouvilleMeasure (n:=1) w)
    (A : Form E₂ M 2) (hA : A.IsSmooth) (p : M)
    (U : Set E₂) (hU : MeasurableSet U) (hT : U ⊆ (chartAt E₂ p).target)
    (hs : ∀ x∈U,actualSignedLiouvilleInChart (n:=1) w p x<0) :
    ∫ x in (chartAt E₂ p).symm '' U, actualOrientedTopRatio (n:=1) w A x ∂μ.measure =
      -∫ y in U,Form.inChart A p y (actualLiouvilleOrderedBasis 1) ∂volume := by
  have hε (y : E₂) (hy : y∈U) :
      |actualSignedLiouvilleInChart (n:=1) w p y|=(-1)*actualSignedLiouvilleInChart (n:=1) w p y := by
    simp [abs_of_neg (hs y hy)]
  simpa only [neg_mul,one_mul] using
    actual_oriented_top_set_integral_chart (n:=1) w μ A hA p U hU hT (-1) hε

theorem literal_compact_surface_stokes [T2Space M] [CompactSpace M]
    (w : SymplecticForm E₂ M) (μ : LiouvilleMeasure (n:=1) w)
    (A : Form E₂ M 1) (hA : A.IsSmooth) :
    (∫ x,actualOrientedTopRatio (n:=1) w (Form.exteriorDerivative A) x ∂μ.measure)=0 :=
  actual_oriented_native_compact_stokes (n:=1) (k:=1) rfl w μ A hA

theorem literal_compact_surface_same_integral [T2Space M] [CompactSpace M]
    (w : SymplecticForm E₂ M) (μ : LiouvilleMeasure (n:=1) w)
    (V : Form E₂ M 2) (hV : V.IsSmooth) (A : Form E₂ M 1) (hA : A.IsSmooth) :
    (∫ x,actualOrientedTopRatio (n:=1) w (V+Form.exteriorDerivative A) x ∂μ.measure) =
      ∫ x,actualOrientedTopRatio (n:=1) w V x ∂μ.measure :=
  actual_oriented_top_integral_exact_add (n:=1) (k:=1) rfl w μ V hV A hA

#print axioms literal_negative_chart
#print axioms literal_compact_surface_stokes
#print axioms literal_compact_surface_same_integral
end IndependentGate
