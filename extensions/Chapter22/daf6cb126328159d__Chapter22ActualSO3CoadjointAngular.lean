import CannasHarness.Chapter22ActualSO3GramAdjoint
import CannasHarness.Chapter22ActualSO3NativeAngular

/-! Cannas da Silva §22.4, actual coadjoint equivariance of angular
momentum on the original native cotangent bundle. The proof uses
the genuine group orbit and its actual inverse-conjugation differential. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

noncomputable section
open Set Function Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology
namespace CannasHarness.Chapter22ActualSO3CoadjointAngular

open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentJoint Chapter22ActualSO3CotangentExterior
  Chapter22ActualSO3NativeAngular

local notation "IG" => (𝓘(ℝ,Skew))
local notation "IT" => (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem actualSO3Orbit_one (q : NativeCotangent) : actualSO3Orbit q 1 = q :=
  nativeCotangentRotation_one q

/-- The actual group relation on the genuine cotangent space,
before taking any derivative. -/
theorem actualSO3Orbit_conjugation (h : Chapter22ActualSO3GramIdentityChart.SO3)
    (q : NativeCotangent) :
    actualSO3Orbit (nativeCotangentRotation h q) =
      nativeCotangentRotation h ∘ actualSO3Orbit q ∘ actualSO3Conjugation h⁻¹ := by
  funext g
  change nativeCotangentRotation g (nativeCotangentRotation h q) =
    nativeCotangentRotation h (nativeCotangentRotation (h⁻¹*g*(h⁻¹)⁻¹) q)
  rw [← nativeCotangentRotation_mul,← nativeCotangentRotation_mul,inv_inv]
  have hh : h*(h⁻¹*g*h) = g*h := by simp [← mul_assoc]
  rw [hh]

/-- Differentiate the true orbit relation at the identity in the
actual subgroup atlas, preserving all the original carriers. -/
theorem actualSO3Orbit_derivative_conjugation
    (h : Chapter22ActualSO3GramIdentityChart.SO3) (q : NativeCotangent) :
    mfderiv IG IT (actualSO3Orbit (nativeCotangentRotation h q)) 1 =
      (mfderiv IT IT (nativeCotangentRotation h) q).comp
        ((mfderiv IG IT (actualSO3Orbit q) 1).comp (actualSO3Adjoint h⁻¹)) := by
  have hA : HasMFDerivAt IG IG (actualSO3Conjugation h⁻¹) 1 (actualSO3Adjoint h⁻¹) :=
    (actualSO3Conjugation_hasMFDerivAt_one h⁻¹).congr_mfderiv
      (actualSO3Adjoint_identified h⁻¹).symm
  have hO : HasMFDerivAt IG IT (actualSO3Orbit q) (actualSO3Conjugation h⁻¹ 1)
      (mfderiv IG IT (actualSO3Orbit q) 1) := by
    rw [actualSO3Conjugation_one]
    exact (actualSO3Orbit_hasMFDerivAt_one q).congr_mfderiv
      (actualSO3Orbit_hasMFDerivAt_one q).mfderiv.symm
  have hR : HasMFDerivAt IT IT (nativeCotangentRotation h)
      (actualSO3Orbit q (actualSO3Conjugation h⁻¹ 1))
      (mfderiv IT IT (nativeCotangentRotation h) q) := by
    rw [actualSO3Conjugation_one,actualSO3Orbit_one]
    exact ((nativeCotangentRotation_smooth h q).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [actualSO3Orbit_conjugation]
  exact (hR.comp (1:Chapter22ActualSO3GramIdentityChart.SO3)
    (hO.comp (1:Chapter22ActualSO3GramIdentityChart.SO3) hA)).mfderiv

/-- Genuine angular momentum valued in the continuous dual of
the actual Gram tangent space, via the true tautological contraction. -/
def actualSO3AngularDual (q : NativeCotangent) : NativeSkewDual :=
  (nativeTautological q).comp (mfderiv IG IT (actualSO3Orbit q) 1)

theorem actualSO3AngularDual_axial_component (q : NativeCotangent) (a : Position) :
    actualSO3AngularDual q (bookAxialSkew a) = actualNativeAngularMomentumComponent a q := by
  change nativeTautological q
    (mfderiv IG IT (actualSO3Orbit q) 1 (bookAxialSkew a)) = _
  rw [actualSO3Orbit_derivative_axial]
  change nativeAngularHamiltonian a q = actualNativeAngularMomentumComponent a q
  rw [actualNativeAngularMomentumComponent_eq]

/-- The original angular momentum is equivariant for the dual of
the genuine inverse conjugation differential, not a rotation asserted
on a separately postulated Euclidean target. -/
theorem actualSO3AngularDual_equivariant (g : Chapter22ActualSO3GramIdentityChart.SO3)
    (q : NativeCotangent) :
    actualSO3AngularDual (nativeCotangentRotation g q) =
      actualSO3Coadjoint g (actualSO3AngularDual q) := by
  apply ContinuousLinearMap.ext
  intro A
  change nativeTautological (nativeCotangentRotation g q)
    (mfderiv IG IT (actualSO3Orbit (nativeCotangentRotation g q)) 1 A) =
      nativeTautological q (mfderiv IG IT (actualSO3Orbit q) 1 (actualSO3Adjoint g⁻¹ A))
  rw [actualSO3Orbit_derivative_conjugation]
  change nativeTautologicalRotationPullback g q
    (mfderiv IG IT (actualSO3Orbit q) 1 (actualSO3Adjoint g⁻¹ A)) = _
  rw [nativeCotangentRotation_preserves_tautological]

/-- Every genuine skew tangent is one of the printed axial matrices,
so the printed component theorem determines the entire true dual. -/
theorem bookAxialSkew_surjective : Surjective bookAxialSkew := by
  intro A
  let a : Position := WithLp.toLp 2 ![A.val 2 1,A.val 0 2,A.val 1 0]
  refine ⟨a,?_⟩
  have ht := (skewModel_mem_iff A.val).mp A.property
  have h (i j : Fin 3) : A.val j i = -A.val i j := congrFun (congrFun ht i) j
  have hdiag (i : Fin 3) : A.val i i = 0 := by linarith [h i i]
  have h01 : -A.val 1 0 = A.val 0 1 := (h 1 0).symm
  have h12 : -A.val 2 1 = A.val 1 2 := (h 2 1).symm
  have h20 : -A.val 0 2 = A.val 2 0 := (h 0 2).symm
  apply Subtype.ext
  change (!![0,-a 2,a 1; a 2,0,-a 0; -a 1,a 0,0] : Mat) = A.val
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a,hdiag,h01,h12,h20]

/-- The native Hamilton equation now holds for every skew element,
stated with the same genuine dual used for coadjoint equivariance. -/
theorem actualSO3AngularDual_Hamilton (A : Skew) (q : NativeCotangent) (v : W) :
    nativeCanonicalTwo q ![mfderiv IG IT (actualSO3Orbit q) 1 A,v] =
      mfderiv IT (𝓘(ℝ,ℝ)) (fun s ↦ actualSO3AngularDual s A) q v := by
  obtain ⟨a,rfl⟩ := bookAxialSkew_surjective A
  have h : (fun s ↦ actualSO3AngularDual s (bookAxialSkew a)) =
      actualNativeAngularMomentumComponent a :=
    funext fun s ↦ actualSO3AngularDual_axial_component s a
  rw [h]
  exact actualSO3Orbit_matches_actual_angular_Hamilton_equation a q v

#print axioms actualSO3Orbit_conjugation
#print axioms actualSO3Orbit_derivative_conjugation
#print axioms actualSO3AngularDual_axial_component
#print axioms actualSO3AngularDual_equivariant
#print axioms bookAxialSkew_surjective
#print axioms actualSO3AngularDual_Hamilton
end CannasHarness.Chapter22ActualSO3CoadjointAngular
