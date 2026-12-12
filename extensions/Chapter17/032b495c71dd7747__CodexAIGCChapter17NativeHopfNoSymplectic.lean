import CannasHarness.CodexAIGCChapter17NativeHopfDegreeTwoExact
import CannasHarness.CodexAIGCChapter17NativePowersNonzero
import CannasHarness.CodexAIGCChapter30NativeLinearRechartCore
import CannasHarness.CodexAIGCChapter30NativeLiouvilleByDimension

/-! Literal scalar Hopf surface obstruction, frozen Chapter 17 PDF 110 b014.
The standard smooth product gives degree-two exactness on the exact
quotient; actual compact Stokes was already proved in §17.2(3). -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric Module IsManifold TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch17Hopf
open Ch17Sphere Ch17SymplecticPowers Ch30CartanPrincipal Ch30NativeMoser Ch30CouplingNearZero

local notation "I4" => 𝓘(ℝ,V 4)
local instance hopfObstructionOriginalChart : ChartedSpace C2 HopfSurface := hopfComplexChartedSpace
local instance hopfObstructionOriginalManifold : IsManifold IR ∞ HopfSurface := hopfUnderlyingRealManifold

private def hopfEuclidean : C2 ≃L[ℝ] V 4 :=
  ContinuousLinearEquiv.ofFinrankEq (ambient_finrank_real.trans finrank_euclideanSpace_fin.symm)

local instance hopfEuclideanChart : ChartedSpace (V 4) HopfSurface := linearRechart hopfEuclidean
local instance hopfEuclideanManifold : IsManifold I4 ∞ HopfSurface :=
  linearRechart_isManifold hopfEuclidean

private def hopfEuclideanRechart : HopfSurface ≃ₘ⟮I4,IR⟯ HopfSurface :=
  nativeLinearRechart_diffeomorph hopfEuclidean

private theorem hopfEuclidean_closed_two_has_primitive (A : Form (V 4) HopfSurface 2)
    (hA : A.IsSmooth) (hc : A.IsClosed) :
    ∃ B : Form (V 4) HopfSurface 1, B.IsSmooth ∧ B.exteriorDerivative = A :=
  closed_primitive_of_diffeo hopfEuclideanRechart hopf_closed_two_has_primitive A hA hc

private theorem hopfEuclidean_realDeRhamTwo_zero :
    Subsingleton (DeRhamCohomology (V 4) HopfSurface univ 2) := by
  apply Submodule.Quotient.subsingleton_iff.mpr
  apply eq_top_iff.mpr
  intro v _
  have h : deRhamCocycles (V 4) HopfSurface univ 2 ≤
      deRhamBoundaries (V 4) HopfSurface univ 2 := by
    apply Submodule.span_le.mpr
    intro A hA
    have hS : A.IsSmooth := by
      intro p
      simpa only [preimage_univ,inter_univ] using hA.1 p
    have hd : A.exteriorDerivative = 0 := funext (fun p ↦ hA.2 p (mem_univ p))
    obtain ⟨B,hB,hbd⟩ := hopfEuclidean_closed_two_has_primitive A hS
      (nativeForm_closed_of_exteriorDerivative_zero A hS hd)
    apply Submodule.subset_span
    refine ⟨B,?_,fun p _ ↦ (congrFun hbd p).symm⟩
    intro p
    simpa only [preimage_univ,inter_univ] using hB p
  exact h v.2

/-- The printed scalar Hopf surface C²\{0}/(z~2z) in its actual
standard real smooth structure admits no symplectic form. -/
theorem hopfSurface_no_symplectic : IsEmpty (SymplecticForm C2 HopfSurface) := by
  letI : CompactSpace HopfSurface := hopfCompact
  letI : T2Space HopfSurface := hopfHausdorff
  letI : Nonempty HopfSurface := ⟨projection witness⟩
  refine ⟨fun w ↦ ?_⟩
  letI : ChartedSpace (RealCoordinates (2*2)) HopfSurface := hopfEuclideanChart
  letI : IsManifold 𝓘(ℝ, RealCoordinates (2*2)) ∞ HopfSurface := hopfEuclideanManifold
  let w' : SymplecticForm (V 4) HopfSurface :=
    nativeSymplecticForm_pullback_diffeomorph hopfEuclideanRechart w
  obtain ⟨c,_,hnz⟩ := native_compactSymplecticPowersNonzero (d := 2) w' 1 (by decide)
  exact hnz (hopfEuclidean_realDeRhamTwo_zero.elim _ _)

end CannasHarness.Smooth.Ch17Hopf
