import CannasHarness.Chapter22ActualHW17CoadjointOrbitTangentForm

/-! The pointwise KKS form on every point of the original smooth
coadjoint orbit, independent of a choice of group representative. It
uses the differential of the original value map and the literal
right-translated infinitesimal group action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff CannasHarness.Smooth.Ch22HW17.NativeGroup
open Function
namespace CannasHarness.Smooth.Ch22HW17.NativeGroup

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G] [I.Boundaryless]

local notation "D" => (E →L[ℝ] ℝ)
local notation "Q[" η "]" => NativeCoadjointOrbit (G := G) I η
local notation "R[" η "]" => OrbitHorzAt I η (1 : G)
local notation "J[" η "]" => 𝓘(ℝ,R[η])
local notation "JD" => 𝓘(ℝ,D)
local notation "𝔤" => GroupLieAlgebra I G

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
theorem rightTranslation_native_derivative_surjective (g : G) :
    Function.Surjective (show E →L[ℝ] E from mfderiv I I (fun h : G => h*g) (1 : G)) := by
  let T : G → G := fun h => h*g
  let S : G → G := fun h => h*g⁻¹
  have h0 : S g = (1 : G) := mul_inv_cancel g
  have ht : MDifferentiableAt I I T (1 : G) :=
    (contMDiff_mul_right (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hs : MDifferentiableAt I I S g :=
    (contMDiff_mul_right (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have h := mfderiv_comp_of_eq ht hs h0
  have he : T ∘ S = id := by funext z; simp [T,S,mul_assoc]
  rw [he,mfderiv_id,h0] at h
  intro v
  exact ⟨mfderiv I I S g v,(congrArg (fun L : E →L[ℝ] E => L v) h).symm⟩

/-- The differential of the true fundamental orbit germ h ↦ [hg]. -/
def actualNativeOrbitRightGenerator (ξ : D) (g : G) : E →L[ℝ] R[ξ] :=
  mfderiv I J[ξ] (fun h : G => nativeOrbitProjection (G := G) I ξ (h*g)) (1 : G)

theorem actualNativeOrbitRightGenerator_surjective (ξ : D) (g : G) :
    Function.Surjective (actualNativeOrbitRightGenerator I ξ g) := by
  let p := nativeOrbitProjection (G := G) I ξ
  let T : G → G := fun h => h*g
  have ht : MDifferentiableAt I I T (1 : G) :=
    (contMDiff_mul_right (I := I) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hp : MDifferentiableAt I J[ξ] p g :=
    (actualNativeOrbitProjection_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have h0 : T (1 : G) = g := one_mul g
  have h := mfderiv_comp_of_eq hp ht h0
  rw [h0] at h
  change actualNativeOrbitRightGenerator I ξ g =
    (mfderiv I J[ξ] p g).comp (mfderiv I I T (1 : G)) at h
  rw [h]
  exact (actualNativeOrbitProjection_derivative_surjective I ξ g).comp
    (rightTranslation_native_derivative_surjective I g)

def actualNativeOrbitValueDerivative (ξ : D) (q : Q[ξ]) : R[ξ] →L[ℝ] D :=
  mfderiv J[ξ] JD (nativeOrbitValue (G := G) I ξ) q

theorem actualNativeOrbitPointDerivative_transport (ξ : D) (g : G) :
    actualCoadjointOrbitDerivative (G := G) I (actualCoadjoint I g ξ) =
      (actualNativeOrbitValueDerivative I ξ (nativeOrbitProjection I ξ g)).comp
        (actualNativeOrbitRightGenerator I ξ g) := by
  let p := nativeOrbitProjection (G := G) I ξ
  let v := nativeOrbitValue (G := G) I ξ
  let T : G → Q[ξ] := fun h => p (h*g)
  have ht : MDifferentiableAt I J[ξ] T (1 : G) :=
    ((actualNativeOrbitProjection_smooth I ξ).comp
      (contMDiff_mul_right (I := I) (n := ∞))).contMDiffAt.mdifferentiableAt (by simp)
  have hv : MDifferentiableAt J[ξ] JD v (p g) :=
    (actualNativeOrbitValue_smooth I ξ).contMDiffAt.mdifferentiableAt (by simp)
  have he : v ∘ T = (fun h : G => actualCoadjoint I h (actualCoadjoint I g ξ)) := by
    funext h
    change v (p (h*g)) = _
    exact (nativeOrbitValue_projection I ξ (h*g)).trans (actualCoadjoint_mul I h g ξ)
  have h0 : T (1 : G) = p g := congrArg p (one_mul g)
  have h := mfderiv_comp_of_eq hv ht h0
  rw [he,h0] at h
  exact h

theorem actualNativeOrbitPointValue_range (ξ : D) (q : Q[ξ]) :
    LinearMap.range (actualNativeOrbitValueDerivative I ξ q).toLinearMap =
      NativeVelocitySubspace (G := G) I (nativeOrbitValue I ξ q) := by
  obtain ⟨g,rfl⟩ := nativeOrbitProjection_surjective (G := G) I ξ q
  let A := actualNativeOrbitValueDerivative I ξ (nativeOrbitProjection I ξ g)
  let T := actualNativeOrbitRightGenerator I ξ g
  let C := actualCoadjointOrbitDerivative (G := G) I (actualCoadjoint I g ξ)
  have h : C = A.comp T := actualNativeOrbitPointDerivative_transport I ξ g
  rw [nativeOrbitValue_projection]
  ext w
  change (∃ a : R[ξ], A a = w) ↔ (∃ z : E, C z = w)
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨z,hz⟩ := actualNativeOrbitRightGenerator_surjective I ξ g a
    exact ⟨z,(congrArg (fun L : E →L[ℝ] D => L z) h).trans ((congrArg A hz).trans ha)⟩
  · rintro ⟨z,hz⟩
    exact ⟨T z,(congrArg (fun L : E →L[ℝ] D => L z) h).symm.trans hz⟩

def actualNativeOrbitPointTangentEquiv (ξ : D) (q : Q[ξ]) :
    R[ξ] ≃ₗ[ℝ] NativeVelocitySubspace (G := G) I (nativeOrbitValue I ξ q) :=
  (LinearEquiv.ofInjective (actualNativeOrbitValueDerivative I ξ q).toLinearMap
      (actualNativeOrbitValue_derivative_injective I ξ q)).trans
    (LinearEquiv.ofEq _ _ (actualNativeOrbitPointValue_range I ξ q))

theorem actualNativeOrbitPointTangentEquiv_generator (ξ : D) (g : G) (X : 𝔤) :
    actualNativeOrbitPointTangentEquiv I ξ (nativeOrbitProjection I ξ g)
        (actualNativeOrbitRightGenerator I ξ g X) =
      nativeOrbitVelocity (G := G) I (nativeOrbitValue I ξ (nativeOrbitProjection I ξ g)) X := by
  apply Subtype.ext
  have h := congrArg (fun T : E →L[ℝ] D => T X) (actualNativeOrbitPointDerivative_transport I ξ g)
  change actualNativeOrbitValueDerivative I ξ (nativeOrbitProjection I ξ g)
    (actualNativeOrbitRightGenerator I ξ g X) =
      actualCoadjointOrbitDerivative (G := G) I (nativeOrbitValue I ξ (nativeOrbitProjection I ξ g)) X
  rw [nativeOrbitValue_projection]
  exact h.symm

/-- The same literal form at every point of the actual quotient, with
no definition by a choice of representative g. -/
def actualNativeOrbitPointKksForm (ξ : D) (q : Q[ξ]) : R[ξ] →ₗ[ℝ] R[ξ] →ₗ[ℝ] ℝ :=
  let e := (actualNativeOrbitPointTangentEquiv I ξ q).toLinearMap
  ((actualNativeVelocityKksForm (G := G) I (nativeOrbitValue I ξ q)).compl₂ e).comp e

theorem actualNativeOrbitPointKksForm_generator (ξ : D) (g : G) (X Y : 𝔤) :
    actualNativeOrbitPointKksForm I ξ (nativeOrbitProjection I ξ g)
      (actualNativeOrbitRightGenerator I ξ g X) (actualNativeOrbitRightGenerator I ξ g Y) =
      actualCoadjoint I g ξ (show E from (⁅X,Y⁆ : 𝔤)) := by
  let q := nativeOrbitProjection I ξ g
  let e := actualNativeOrbitPointTangentEquiv I ξ q
  let η := nativeOrbitValue I ξ q
  let T := actualNativeOrbitRightGenerator I ξ g
  change actualNativeVelocityKksForm (G := G) I η (e (T X)) (e (T Y)) = _
  rw [show e (T X) = nativeOrbitVelocity (G := G) I η X from
      actualNativeOrbitPointTangentEquiv_generator I ξ g X,
    show e (T Y) = nativeOrbitVelocity (G := G) I η Y from
      actualNativeOrbitPointTangentEquiv_generator I ξ g Y,
    actualNativeVelocityKksForm_generator]
  rfl

theorem actualNativeOrbitPointKksForm_alternating (ξ : D) (q : Q[ξ]) (u : R[ξ]) :
    actualNativeOrbitPointKksForm I ξ q u u = 0 :=
  actualNativeVelocityKksForm_alternating (G := G) I (nativeOrbitValue I ξ q) _

set_option maxHeartbeats 500000 in
theorem actualNativeOrbitPointKksForm_nondegenerate (ξ : D) (q : Q[ξ]) {u : R[ξ]}
    (hu : ∀ v : R[ξ], actualNativeOrbitPointKksForm I ξ q u v = 0) : u = 0 := by
  let e := actualNativeOrbitPointTangentEquiv I ξ q
  apply e.injective
  rw [map_zero]
  apply actualNativeVelocityKksForm_nondegenerate (G := G) I (nativeOrbitValue I ξ q)
  intro v
  obtain ⟨a,rfl⟩ := e.surjective v
  exact hu a

#print axioms actualNativeOrbitRightGenerator_surjective
#print axioms actualNativeOrbitPointDerivative_transport
#print axioms actualNativeOrbitPointValue_range
#print axioms actualNativeOrbitPointKksForm_generator
#print axioms actualNativeOrbitPointKksForm_nondegenerate
end CannasHarness.Smooth.Ch22HW17.NativeGroup
