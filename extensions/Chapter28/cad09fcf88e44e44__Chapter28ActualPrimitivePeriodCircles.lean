import CannasHarness.Chapter28ActualNativePeriodLattice
/-! True primitive standard Circle subgroups, native period-one tangent
basis, exact 2π character rates and ORIGINAL signed quadratic calibration.
No global Delzant or actual nonlinear moment-cone claim. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold InnerProductSpace
namespace CannasHarness.Chapter28ActualPrimitivePeriodCircles

def nativeCircleCoordinateInsertion {n : ℕ} (i : Fin n) : Circle→ₜ*(Fin n→Circle) where
  toFun z j := if j=i then z else 1
  map_one' := by
    funext j
    change (if j=i then (1 : Circle) else 1)=1
    split_ifs <;>rfl
  map_mul' z w := by
    funext j
    change (if j=i then z*w else 1)=(if j=i then z else 1)*(if j=i then w else 1)
    by_cases h : j=i
    · rw [if_pos h,if_pos h,if_pos h]
    · rw [if_neg h,if_neg h,if_neg h,one_mul]
  continuous_toFun := continuous_pi (fun j ↦ by
    change Continuous (fun z : Circle ↦ if j=i then z else 1)
    by_cases h : j=i
    · simp only [if_pos h]
      exact continuous_id
    · simp only [if_neg h]
      exact continuous_const)

theorem nativeCircleCoordinateInsertion_self {n : ℕ} (i : Fin n) (z : Circle) :
    nativeCircleCoordinateInsertion i z i=z := by
  change (if i=i then z else 1)=z
  exact if_pos rfl

open CannasHarness.Smooth
open CannasHarness.Chapter28NativeTwoBilinear
open CannasHarness.Chapter28RawCanonicalOrbitFiber
open CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28ActualHermitianUnitarySlice
open CannasHarness.Chapter28ActualOrbitLocalFactorization
open CannasHarness.Chapter28ActualOrbitReadoutKernel
open CannasHarness.Chapter28ActualStabilizerKernelCurves
open CannasHarness.Chapter28ActualNativeAngularWeights
open CannasHarness.Chapter28TrueCharacterOrthogonalSpaces
open CannasHarness.Chapter28NativeCharacterCoordinates
open CannasHarness.Chapter28ActualCharacterNativeFullRank
open CannasHarness.Chapter28CircleProductOpenImage
open CannasHarness.Chapter28ActualFullStabilizerProductTorus
open CannasHarness.Chapter28ActualCircleProductPeriods
open CannasHarness.Chapter28ActualNativeStabilizerExponential
open CannasHarness.Chapter28ActualNativePeriodLattice
open CannasHarness.Chapter28ActualSliceQuadraticMomentum
variable {D E G : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {ψ : SmoothAction D G E M} {p : M}
  (eta : SymplecticForm E M)
  (hPres : ∀ (a : G) (x : M) (u v : E), eta.form (ψ.action a x)
    ![mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x u,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action a) x v] = eta.form x ![u,v])
  (S : ActualCanonicalOrbitFiber ψ p (originalFormBilinear eta.form p))
  (F : ActualOrbitLocalFactorization ψ p)
local notation "N" => NativeHermitianModel (actualSliceHermitianData eta S)
local notation "K" => nativeOrbitKernel (ψ := ψ) (p := p)
local notation "rhoN" => actualHermitianSliceUnitaryRepresentation eta hPres S


variable [IsMulCommutative G]
local notation "hcN" => actualHermitianSliceUnitaryRepresentation_orbit_continuous eta hPres S
local notation "eN" => nativeTrueCharacterOrthonormalBasis rhoN hcN




variable [FiniteDimensional ℝ D] [PreconnectedSpace M]
  (hEff : ∀g : G,(∀q : M,ψ.action g q=q)→g=1)
  (hHalf : 2*Module.finrank ℝ D=Module.finrank ℝ E)





/-- The two previously proved comparisons have the SAME inverse;
continuity is not silently attached to an unrelated algebraic inverse. -/
theorem actualCharacterProductInverse_agrees (z : Fin (Module.finrank ℂ N)→Circle) :
    (actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf).symm z=
      (actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).symm z := by
  apply actualFullStabilizerCharacterHom_injective eta hPres S hEff
  exact ((actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf).apply_symm_apply z).trans
    ((actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).apply_symm_apply z).symm

/-- Actual primitive continuous Circle subgroup inside the unchanged
full H, through the actual full-H character comparison. -/
def actualNativePrimitiveCircle (i : Fin (Module.finrank ℂ N)) : Circle→ₜ*↥(ψ.stabilizer p) where
  __ := (actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf).symm.toMonoidHom.comp
    (nativeCircleCoordinateInsertion i).toMonoidHom
  continuous_toFun := by
    have he : (fun z : Circle ↦ (actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf).symm
        (nativeCircleCoordinateInsertion i z))=
      (fun z : Circle ↦ (actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).symm
        (nativeCircleCoordinateInsertion i z)) := funext (fun z ↦ actualCharacterProductInverse_agrees eta hPres S hEff hHalf _)
    change Continuous (fun z : Circle ↦ (actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf).symm
      (nativeCircleCoordinateInsertion i z))
    rw [he]
    exact (actualFullStabilizerProductHomeomorph eta hPres S hEff hHalf).symm.continuous.comp
      (nativeCircleCoordinateInsertion i).continuous

theorem actualNativePrimitiveCircle_coordinates (i : Fin (Module.finrank ℂ N)) (z : Circle) :
    actualOrthonormalCharacterHom eta hPres S (actualNativePrimitiveCircle eta hPres S hEff hHalf i z)=
      nativeCircleCoordinateInsertion i z :=
  (actualFullStabilizerProductMulEquiv eta hPres S hEff hHalf).apply_symm_apply _

theorem actualNativePrimitiveCircle_injective (i : Fin (Module.finrank ℂ N)) :
    Function.Injective (actualNativePrimitiveCircle eta hPres S hEff hHalf i) := by
  intro z w h
  have he := congrArg (fun u ↦ actualOrthonormalCharacterHom eta hPres S u i) h
  simpa only [actualNativePrimitiveCircle_coordinates,nativeCircleCoordinateInsertion_self] using he

/-- Native 2π angular normalization in the ACTUAL period-one tangent
basis. This is where radians become genuine integral weights. -/
theorem actualNativePeriodBasis_character_phase (i j : Fin (Module.finrank ℂ N)) (t : ℝ) :
    actualNativeOrthonormalCharacter eta hPres S j
      (actualNativeStabilizerOneParameter eta hPres S F hEff hHalf
        (actualNativePeriodRealBasis eta hPres S F hEff hHalf i) t)=
      if j=i then Circle.exp (2*Real.pi*t) else 1 := by
  rw [actualNativeStabilizerOneParameter_coordinates,actualNativePeriodRealBasis_angular]
  by_cases h : i=j
  · simp [h,mul_comm]
  · simp [h,Ne.symm h]

/-- True actual circle and the globally smooth ORIGINAL-G one-parameter
map agree for EVERY real parameter, not merely as an abstract group. -/
theorem actualNativePeriodBasis_standardCircle (i : Fin (Module.finrank ℂ N)) (t : ℝ) :
    actualNativeStabilizerOneParameter eta hPres S F hEff hHalf
      (actualNativePeriodRealBasis eta hPres S F hEff hHalf i) t=
      actualNativePrimitiveCircle eta hPres S hEff hHalf i (Circle.exp (2*Real.pi*t)) := by
  apply actualFullStabilizerCharacterHom_injective eta hPres S hEff
  rw [actualNativePrimitiveCircle_coordinates]
  funext j
  exact actualNativePeriodBasis_character_phase eta hPres S F hEff hHalf i j t

/-- Fundamental period is exactly ONE: no nonprimitive multiple or
finite kernel is hidden in the chosen circle generator. -/
theorem actualNativePeriodBasis_unit_time_kernel (i : Fin (Module.finrank ℂ N)) (t : ℝ) :
    actualNativeStabilizerOneParameter eta hPres S F hEff hHalf
      (actualNativePeriodRealBasis eta hPres S F hEff hHalf i) t=1 ↔
      ∃m : ℤ,t=(m : ℝ) := by
  rw [actualNativePeriodBasis_standardCircle]
  rw [← map_one (actualNativePrimitiveCircle eta hPres S hEff hHalf i),
    (actualNativePrimitiveCircle_injective eta hPres S hEff hHalf i).eq_iff,Circle.exp_eq_one]
  constructor
  · rintro ⟨m,hm⟩
    refine ⟨m,?_⟩
    rw [mul_comm (m : ℝ) (2*Real.pi)] at hm
    exact mul_left_cancel₀ (ne_of_gt Real.two_pi_pos) hm
  · rintro ⟨m,rfl⟩
    exact ⟨m,mul_comm _ _⟩

/-- Exact inherited sign: i_Xω=dμ, Im(inner)=original B, and the
primitive positive circle has angular speed2π, so coefficient is -π. -/
theorem actualNativePeriodBasis_signed_quadratic
    (i : Fin (Module.finrank ℂ N)) (v : N) :
    actualSliceQuadraticMomentum F (originalFormBilinear eta.form p) S.W v.down
      (actualNativePeriodRealBasis eta hPres S F hEff hHalf i)=
      -Real.pi*‖(eN).repr v i‖^2 := by
  classical
  rw [actualNativeAngularWeight_signed_quadratic eta hPres S F]
  change -(1/2 : ℝ)*∑j : Fin (Module.finrank ℂ N),
    actualNativeAngularCoordinateJet eta hPres S F
      (actualNativePeriodRealBasis eta hPres S F hEff hHalf i) j*‖(eN).repr v j‖^2=_
  simp_rw [actualNativePeriodRealBasis_angular]
  have hs : (∑j : Fin (Module.finrank ℂ N),(if i=j then 2*Real.pi else 0)*‖(eN).repr v j‖^2)=
      (2*Real.pi)*‖(eN).repr v i‖^2 := by simp
  rw [hs]
  ring

end CannasHarness.Chapter28ActualPrimitivePeriodCircles
