import CannasHarness.Chapter28ActualHermitianUnitarySlice
import CannasHarness.Chapter28NativeCharacterCoordinates
import CannasHarness.Chapter28NativeToricSliceDimension

/-! The actual native FULL stabilizer representation has a constructed
continuous-character decomposition and a faithful closed-subgroup
embedding, including all components. No character/eigenbasis is input;
no connectedness, integral basis or full torus conclusion is claimed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualHermitianSliceCharacters
open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28NativeCharacterCoordinates
open CannasHarness.Chapter28NativeToricSliceDimension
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


/-- ACTUALLY obtained from original compact abelian action and form. -/
def actualHermitianSliceCharacterDecomposition :
    NativeCharacterDecomposition (actualHermitianSliceUnitaryRepresentation eta hPres S) :=
  nativeCharacterDecomposition (actualHermitianSliceUnitaryRepresentation eta hPres S)
    (actualHermitianSliceUnitaryRepresentation_orbit_continuous eta hPres S)

def actualFullStabilizerCharacterHom :
    ↥(ψ.stabilizer p)→ₜ*(Fin (Module.finrank ℂ (NativeHermitianModel (actualSliceHermitianData eta S)))→Circle) :=
  nativeCharacterCoordinateHom _ (actualHermitianSliceCharacterDecomposition eta hPres S)

omit [FiniteDimensional ℝ D] in
/-- Literal action in the ORIGINAL tangent space at p: no diagonal
representation is silently substituted for the native derivative. -/
theorem actualFullStabilizerCharacter_action (h : ↥(ψ.stabilizer p))
    (i : Fin (Module.finrank ℂ (NativeHermitianModel (actualSliceHermitianData eta S)))) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action h.val) p
      ((actualHermitianSliceCharacterDecomposition eta hPres S).basis i).down.val =
      (((actualHermitianSliceCharacterDecomposition eta hPres S).character i h : ℂ)•
        (actualHermitianSliceCharacterDecomposition eta hPres S).basis i).down.val := by
  exact congrArg (fun x : NativeHermitianModel (actualSliceHermitianData eta S) ↦ x.down.val)
    ((actualHermitianSliceCharacterDecomposition eta hPres S).action h i)

omit [FiniteDimensional ℝ D] in
include hPres in
theorem actualFullStabilizerCharacterHom_injective [PreconnectedSpace M]
    (hEff : ∀ g : G,(∀ q : M,ψ.action g q=q)→g=1) :
    Function.Injective (actualFullStabilizerCharacterHom eta hPres S) :=
  nativeCharacterCoordinates_injective _ _
    (actualHermitianSliceUnitaryRepresentation_faithful eta hPres S hEff)

omit [FiniteDimensional ℝ D] in
include hPres in
/-- ACTUAL compact full H is homeomorphic to a CLOSED subgroup of a
torus of precisely the actual complex-slice dimension. Not presumed
connected or surjective: these are genuinely separate lattice steps. -/
theorem actualFullStabilizerCharacterHom_closedEmbedding [PreconnectedSpace M]
    (hEff : ∀ g : G,(∀ q : M,ψ.action g q=q)→g=1) :
    IsClosedEmbedding (actualFullStabilizerCharacterHom eta hPres S) :=
  nativeCharacterCoordinates_closedEmbedding _ _
    (actualHermitianSliceUnitaryRepresentation_faithful eta hPres S hEff)

omit [FiniteDimensional ℝ D] [IsMulCommutative G] in
/-- Actual Hermitian topology has the OLD real dimension, not an
unjustified equality of the old and new arbitrary norms. -/
theorem actualHermitianSlice_real_dimension :
    Module.finrank ℝ (NativeHermitianModel (actualSliceHermitianData eta S))=Module.finrank ℝ S.W :=
  (nativeHermitianModelRealEquiv (actualSliceHermitianData eta S)).finrank_eq

omit [IsMulCommutative G] in
/-- The number of actual character lines equals the dimension of the
native orbit kernel under the ORIGINAL toric half-dimension equation.
This DOES NOT imply a lattice basis or connected stabilizer. -/
theorem actualHermitianSlice_toric_dimension
    (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E) :
    Module.finrank ℂ (NativeHermitianModel (actualSliceHermitianData eta S))=
      Module.finrank ℝ (actualToricOrbitLinear ψ p).ker := by
  have hm := Module.finrank_mul_finrank ℝ ℂ (NativeHermitianModel (actualSliceHermitianData eta S))
  rw [Complex.finrank_real_complex,actualHermitianSlice_real_dimension eta S] at hm
  have hs := actual_toric_slice_twice_native_kernel eta S hHalf
  omega

end CannasHarness.Chapter28ActualHermitianSliceCharacters
