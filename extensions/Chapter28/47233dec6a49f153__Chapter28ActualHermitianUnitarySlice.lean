import CannasHarness.Chapter28NativeHermitianUnitaryLift
import CannasHarness.Chapter28ActualNativeComplexSliceRepresentation

/-! True positive Hermitian pairing/norm and genuine unitary action
of the ORIGINAL entire stabilizer on a separate actual slice model.
Its old/new real topology comparison and action continuity are proved;
finite/disconnected stabilizers are preserved. No unitary model input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28OrbitInvariantRelativePrimitive
open CannasHarness.Chapter28ActualEffectiveCanonicalSlice
open CannasHarness.Chapter28ActualSliceHaarMetric
open CannasHarness.Chapter28ActualInvariantSliceComplex
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28NativeHermitianUnitaryLift
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G] [IsMulCommutative G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))

/-- EVERY compatibility field is supplied by an actual frozen proof
from original geometry, not by a new geometric assumption. -/
def actualSliceHermitianData : NativeCompatibleHermitianData S.W where
  B := actualSliceForm eta S
  J := (actualSliceCompatibleJ eta S).toLinearMap
  alternating := actualSliceForm_alt eta S
  square_neg := actualSliceCompatibleJ_square eta S
  compatible_symmetric := actualSliceCompatibleJ_compatible_symmetric eta S
  compatible_positive := actualSliceCompatibleJ_compatible_positive eta S

omit [FiniteDimensional ℝ D] [IsMulCommutative G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space M] in
include hPres in
/-- Literal full-H original-form preservation on the actual slice. -/
theorem actualSlice_original_B_preserved (h : ↥(ψ.stabilizer p)) (u v : S.W) :
    actualSliceForm eta S (actualCanonicalSliceLinearRepresentation eta S h u)
      (actualCanonicalSliceLinearRepresentation eta S h v)=actualSliceForm eta S u v := by
  have hB := originalPointPreservation (p := p) eta hPres h.val u.val v.val
  rw [h.property] at hB
  exact hB

/-- The actual native derivative, NOT a selected diagonal representation,
now truly unitary for the constructed positive Hermitian norm. -/
def actualHermitianSliceUnitaryRepresentation :
    ↥(ψ.stabilizer p)→*(NativeHermitianModel (actualSliceHermitianData eta S)≃ₗᵢ[ℂ]
      NativeHermitianModel (actualSliceHermitianData eta S)) :=
  nativeHermitianUnitaryRepresentation (actualSliceHermitianData eta S)
    (actualCanonicalSliceLinearRepresentation eta S)
    (actualSliceCompatibleJ_full_H eta hPres S)
    (actualSlice_original_B_preserved eta hPres S)

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
/-- Full action comparison to the original manifold derivative. -/
theorem actualHermitianSliceUnitaryRepresentation_native (h : ↥(ψ.stabilizer p))
    (x : NativeHermitianModel (actualSliceHermitianData eta S)) :
    (actualHermitianSliceUnitaryRepresentation eta hPres S h x).down.val=
      mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h.val) p x.down.val := rfl

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
/-- True Hermitian real part equals the ACTUAL positive compatible metric. -/
theorem actualHermitianSlice_pair_real
    (x y : NativeHermitianModel (actualSliceHermitianData eta S)) :
    (inner ℂ x y).re=actualSliceForm eta S x.down (actualSliceCompatibleJ eta S y.down) := rfl

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
/-- True imaginary part is the original ambient symplectic pairing,
with no sign change and no reinterpretation of the arbitrary old norm. -/
theorem actualHermitianSlice_pair_imaginary
    (x y : NativeHermitianModel (actualSliceHermitianData eta S)) :
    (inner ℂ x y).im=eta.form p ![x.down.val,y.down.val] :=
  originalFormBilinear_apply eta.form p x.down.val y.down.val

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
theorem actualHermitianSlice_norm_squared
    (x : NativeHermitianModel (actualSliceHermitianData eta S)) :
    ‖x‖^2=actualSliceForm eta S x.down (actualSliceCompatibleJ eta S x.down) :=
  norm_sq_eq_re_inner (𝕜 := ℂ) x

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
/-- Native FULL-H orbit continuity for the genuine Hermitian topology,
derived using a real continuous linear old/new topology comparison. -/
theorem actualHermitianSliceUnitaryRepresentation_orbit_continuous
    (x : NativeHermitianModel (actualSliceHermitianData eta S)) :
    Continuous (fun h : ↥(ψ.stabilizer p) ↦ actualHermitianSliceUnitaryRepresentation eta hPres S h x) :=
  nativeHermitianUnitaryRepresentation_orbit_continuous _ _ _ _
    (actualSliceRepresentation_orbit_continuous eta S) x

omit [FiniteDimensional ℝ D] in
include hPres in
/-- ACTUAL original effectiveness gives genuine unitary faithfulness,
including every finite or disconnected full-stabilizer component. -/
theorem actualHermitianSliceUnitaryRepresentation_faithful [PreconnectedSpace M]
    (hEff : ∀ g : G,(∀ q : M,ψ.action g q=q)→g=1) :
    Function.Injective (actualHermitianSliceUnitaryRepresentation eta hPres S) := by
  apply nativeHermitianUnitaryRepresentation_injective
  intro h k he
  apply actual_effective_sliceRepresentation_injective eta hPres S hEff
  apply ContinuousLinearEquiv.ext
  funext w
  exact DFunLike.congr_fun he w

end CannasHarness.Chapter28ActualHermitianUnitarySlice
