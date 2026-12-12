import CannasHarness.Chapter28AmbientNativeOneParameterComparison

/-! Transport a TRUE full period basis between two constructed native
ambient exponentials, preserving every ORIGINAL D vector literally. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeAmbientBasisTransport
open CannasHarness.Chapter28OriginalAmbientExponential
open CannasHarness.Chapter28AmbientNativeOneParameterComparison
variable {D G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
variable (A B : NativeAmbientPeriodData D G)

/-- Exact same vectors of original D and exact same full return kernel;
no abstract isomorphism of unrelated lattices is substituted. -/
def actualAmbientPeriodKernelEquiv : B.lattice≃+A.lattice where
  toFun b := ⟨b.val,by
    rw [actual_native_ambient_period_lattices_agree A B]
    exact b.property⟩
  invFun a := ⟨a.val,by
    rw [← actual_native_ambient_period_lattices_agree A B]
    exact a.property⟩
  left_inv b := Subtype.ext rfl
  right_inv a := Subtype.ext rfl
  map_add' a b := Subtype.ext rfl

theorem actualAmbientPeriodKernelEquiv_value (b : B.lattice) :
    (actualAmbientPeriodKernelEquiv A B b).val=b.val := rfl

/-- A local fixed-point full-G basis becomes an actual Z-basis of the
ONE globally selected original ambient return lattice. -/
def actualAmbientTransportedIntegralBasis : Basis (Fin B.dimension) ℤ A.lattice :=
  B.integralBasis.map (actualAmbientPeriodKernelEquiv A B).toIntLinearEquiv

theorem actualAmbientTransportedIntegralBasis_value (i : Fin B.dimension) :
    (actualAmbientTransportedIntegralBasis A B i).val=B.realBasis i := by
  change (B.integralBasis i).val=B.realBasis i
  exact B.basis_values i

end CannasHarness.Chapter28NativeAmbientBasisTransport
