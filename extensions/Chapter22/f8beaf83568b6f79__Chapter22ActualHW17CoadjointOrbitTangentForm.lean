import CannasHarness.Chapter22ActualHW17CoadjointOrbitValueGeometry
import CannasHarness.Chapter22ActualHW17KksNativeOrbitTangent

/-! Cannas HW17 (4): the true tangent of the actual smooth quotient orbit
is identified with the differential image in the original dual, and the
signed KKS form on that actual tangent is alternating and nondegenerate. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Function
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup
open scoped CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "R[" η "]" => OrbitHorzAt I η (1 : G)
local notation "J[" η "]" => 𝓘(ℝ,R[η])
local notation "JD" => 𝓘(ℝ,D)
local notation "𝔤" => GroupLieAlgebra I G

local instance nativeFiniteDual : FiniteDimensional ℝ D :=
  (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] D).finiteDimensional

/-- Tangent map from the original quotient model at the coset of 1,
or equivalently at the original covector via the actual value map. -/
def actualNativeInitialValueDerivative (ξ : D) : R[ξ] →L[ℝ] D :=
  mfderiv J[ξ] JD (nativeOrbitValue (G := G) I ξ) (nativeOrbitProjection I ξ 1)

def actualNativeInitialProjectionDerivative (ξ : D) : E →L[ℝ] R[ξ] :=
  mfderiv I J[ξ] (nativeOrbitProjection (G := G) I ξ) 1

theorem actualNativeInitialValueDerivative_injective (ξ : D) :
    Function.Injective (actualNativeInitialValueDerivative (G := G) I ξ) :=
  actualNativeOrbitValue_derivative_injective I ξ (nativeOrbitProjection I ξ (1 : G))

theorem actualNativeInitialProjectionDerivative_surjective (ξ : D) :
    Function.Surjective (actualNativeInitialProjectionDerivative (G := G) I ξ) :=
  actualNativeOrbitProjection_derivative_surjective I ξ (1 : G)

theorem actualNativeInitialDerivative_transport (ξ : D) :
    actualCoadjointOrbitDerivative (G := G) I ξ =
      (actualNativeInitialValueDerivative (G := G) I ξ).comp
        (actualNativeInitialProjectionDerivative (G := G) I ξ) := by
  have he : MDifferentiableAt J[ξ] JD (nativeOrbitValue (G := G) I ξ)
      (nativeOrbitProjection I ξ (1 : G)) :=
    (actualNativeOrbitValue_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have hp : MDifferentiableAt I J[ξ] (nativeOrbitProjection (G := G) I ξ) 1 :=
    (actualNativeOrbitProjection_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  exact mfderiv_comp (1 : G) he hp

theorem actualNativeValueDerivative_range (ξ : D) :
    LinearMap.range (actualNativeInitialValueDerivative (G := G) I ξ).toLinearMap =
      NativeVelocitySubspace (G := G) I ξ := by
  ext w
  have h := actualNativeInitialDerivative_transport (G := G) I ξ
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨b,hb⟩ := actualNativeInitialProjectionDerivative_surjective (G := G) I ξ a
    refine ⟨b,?_⟩
    change actualCoadjointOrbitDerivative (G := G) I ξ b = w
    have hcomp := congrArg (fun T : E →L[ℝ] D => T b) h
    exact hcomp.trans ((congrArg (actualNativeInitialValueDerivative (G := G) I ξ) hb).trans ha)
  · rintro ⟨b,hb⟩
    refine ⟨actualNativeInitialProjectionDerivative (G := G) I ξ b,?_⟩
    have hh := congrArg (fun T : E →L[ℝ] D => T b) h
    exact hh.symm.trans hb

/-- The intrinsic native tangent is exactly the full derivative image in
the original dual under the actual value differential. -/
def actualNativeInitialTangentEquiv (ξ : D) :
    R[ξ] ≃L[ℝ] NativeVelocitySubspace (G := G) I ξ :=
  let A := actualNativeInitialValueDerivative (G := G) I ξ
  let a := LinearEquiv.ofInjective A.toLinearMap (actualNativeInitialValueDerivative_injective (G := G) I ξ)
  let b := LinearEquiv.ofEq _ _ (actualNativeValueDerivative_range (G := G) I ξ)
  LinearEquiv.toContinuousLinearEquiv (𝕜 := ℝ) (E := R[ξ]) (F := NativeVelocitySubspace (G := G) I ξ)
    (a.trans b)

theorem actualNativeInitialTangentEquiv_generator (ξ : D) (X : 𝔤) :
    actualNativeInitialTangentEquiv (G := G) I ξ
        (actualNativeInitialProjectionDerivative (G := G) I ξ X) = nativeOrbitVelocity I ξ X := by
  apply Subtype.ext
  have h := congrArg (fun T : E →L[ℝ] D => T X) (actualNativeInitialDerivative_transport (G := G) I ξ)
  exact h.symm

/-- The signed KKS form on the actual native tangent space, not just an
algebraically specified surrogate for that tangent. -/
def actualNativeInitialKksForm (ξ : D) : R[ξ] →ₗ[ℝ] R[ξ] →ₗ[ℝ] ℝ :=
  let e := (actualNativeInitialTangentEquiv (G := G) I ξ).toLinearEquiv.toLinearMap
  ((actualNativeVelocityKksForm (G := G) I ξ).compl₂ e).comp e

theorem actualNativeInitialKksForm_generator (ξ : D) (X Y : 𝔤) :
    actualNativeInitialKksForm (G := G) I ξ
      (actualNativeInitialProjectionDerivative (G := G) I ξ X)
      (actualNativeInitialProjectionDerivative (G := G) I ξ Y) =
      ξ (show E from (⁅X,Y⁆ : 𝔤)) := by
  change actualNativeVelocityKksForm (G := G) I ξ
    (actualNativeInitialTangentEquiv I ξ (actualNativeInitialProjectionDerivative (G := G) I ξ X))
    (actualNativeInitialTangentEquiv I ξ (actualNativeInitialProjectionDerivative (G := G) I ξ Y)) = _
  rw [actualNativeInitialTangentEquiv_generator,actualNativeInitialTangentEquiv_generator,
    actualNativeVelocityKksForm_generator]

theorem actualNativeInitialKksForm_alternating (ξ : D) (v : R[ξ]) :
    actualNativeInitialKksForm (G := G) I ξ v v = 0 :=
  actualNativeVelocityKksForm_alternating (G := G) I ξ _

theorem actualNativeInitialKksForm_nondegenerate (ξ : D) {v : R[ξ]}
    (hv : ∀ w : R[ξ], actualNativeInitialKksForm (G := G) I ξ v w = 0) : v = 0 := by
  let e := actualNativeInitialTangentEquiv (G := G) I ξ
  apply e.injective
  rw [map_zero]
  apply actualNativeVelocityKksForm_nondegenerate (G := G) I ξ
  intro w
  obtain ⟨a,rfl⟩ := e.surjective w
  exact hv a

/-- Cannas HW17 (4) on the actual smooth coadjoint quotient at its native
basepoint. The two-form is named above, has the printed signs on the true
fundamental velocities, and is alternating and nondegenerate. -/
theorem homework17_4_actual_orbit_tangent_nondegenerate (ξ : D) :
    (∀ X Y : 𝔤,
      actualNativeInitialKksForm (G := G) I ξ
        (actualNativeInitialProjectionDerivative (G := G) I ξ X)
        (actualNativeInitialProjectionDerivative (G := G) I ξ Y) =
        ξ (show E from (⁅X,Y⁆ : 𝔤))) ∧
    (∀ v : R[ξ], actualNativeInitialKksForm (G := G) I ξ v v = 0) ∧
    (∀ v : R[ξ], (∀ w : R[ξ], actualNativeInitialKksForm (G := G) I ξ v w = 0) → v = 0) :=
  ⟨actualNativeInitialKksForm_generator I ξ,actualNativeInitialKksForm_alternating (G := G) I ξ,
    fun _ h => actualNativeInitialKksForm_nondegenerate (G := G) I ξ h⟩

#print axioms actualNativeInitialDerivative_transport
#print axioms actualNativeValueDerivative_range
#print axioms actualNativeInitialTangentEquiv_generator
#print axioms homework17_4_actual_orbit_tangent_nondegenerate
end CannasHarness.Smooth.Ch22HW17.NativeGroup
