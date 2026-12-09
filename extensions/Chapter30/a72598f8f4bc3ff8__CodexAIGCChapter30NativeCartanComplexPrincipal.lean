import CannasHarness.CodexAIGCChapter30NativeCartanComplexCohomology
import CannasHarness.CodexAIGCChapter30NativeCartanComplexRealHomotopy

/-! Cannas Homework 23(2c) with its actual complex scalar coefficients.
The quotient uses the native smooth base and the true invariant forms of
the supplied smooth principal circle projection. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 2000000
noncomputable section
open scoped Manifold ContDiff TensorProduct Polynomial
open TensorProduct CannasHarness.Smooth

namespace CannasHarness.Smooth.Ch30CartanPrincipal

variable {E F M B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace F B] [IsManifold 𝓘(ℝ,F) ∞ B]
  {a : NativeCircleAction E M}

variable (P : NativeCircleProjection (F := F) a B) (H : P.SectionsSmoothOnOpen)
  (θ : NativeCircleConnection a)

abbrev NativeBookCartan (a : NativeCircleAction E M) :=
  Polynomial ℂ ⊗[ℝ] InvariantRealFormFamily a

/-- Literal textbook differential on the actual invariant tensors. -/
def nativeBookCartanD : NativeBookCartan a →ₗ[ℂ] NativeBookCartan a :=
  actualComplexCartanTensorD (V := InvariantRealFormFamily a)
    (invariantFamilyD (a := a)) (invariantFamilyInsertion (a := a))

def nativeBookCartanGrade : ℤ → Submodule ℂ (NativeBookCartan a) :=
  complexTensorGrade (V := InvariantRealFormFamily a) (invariantRealFormsGrade a)

include P H θ in
theorem nativeBookCartanD_square_zero :
    ∀ x, nativeBookCartanD (a := a) (nativeBookCartanD (a := a) x) = 0 :=
  complexCartanTensor_square_zero (V := InvariantRealFormFamily a)
    (invariantFamilyD (a := a)) (invariantFamilyInsertion (a := a))
    (nativeRealCartanD_squared P H θ)

include P H θ in
theorem nativeBookCartanD_grade :
    DDegree (nativeBookCartanGrade (a := a)) (nativeBookCartanD (a := a)) :=
  actualComplexCartanTensor_raises (V := InvariantRealFormFamily a) (invariantRealFormsGrade a)
    (invariantFamilyD (a := a)) (invariantFamilyInsertion (a := a)) (nativeRealCartan_raises P H θ)

abbrev nativeComplexBaseGrade (F B : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace B] [ChartedSpace F B] (j : ℤ) : Submodule ℂ (ℂ ⊗[ℝ] RealFormFamily F B) :=
  (realFormsGrade F B j).baseChange ℂ

abbrev nativeComplexBaseD : (ℂ ⊗[ℝ] RealFormFamily F B) →ₗ[ℂ] (ℂ ⊗[ℝ] RealFormFamily F B) :=
  (realFormFamilyD (E := F) (M := B)).baseChange ℂ

/-- The actual complex-linear graded de Rham comparison of Homework 23(2c)
under a specified genuine smooth principal circle projection and connection. -/
def nativeBookComplexCartanCohomEquiv (j : ℤ) :
    actualDegreeH (nativeComplexBaseGrade F B) (nativeComplexBaseD (F := F) (B := B))
      (baseChange_square_zero _ realFormFamilyD_squared) (baseChange_DDgree _ _ realFormFamilyD_raises) j ≃ₗ[ℂ]
    actualDegreeH (nativeBookCartanGrade (a := a)) (nativeBookCartanD (a := a))
      (nativeBookCartanD_square_zero P H θ) (nativeBookCartanD_grade P H θ) j :=
  complexCartanCohomEquiv (A := RealFormFamily F B) (V := InvariantRealFormFamily a)
    (D := invariantFamilyD (a := a)) (ins := invariantFamilyInsertion (a := a))
    (nativeRealCartanRetraction P H θ)
    realFormFamilyD_squared (nativeRealCartanD_squared P H θ)
    realFormFamilyD_raises (nativeRealCartan_raises P H θ) j

/-- The actual cochain map inducing the book's complex cohomology
comparison. -/
def nativeBookComplexCartanIncl :
    (ℂ ⊗[ℝ] RealFormFamily F B) →ₗ[ℂ] NativeBookCartan a :=
  complexCartanIncl (A := RealFormFamily F B) (V := InvariantRealFormFamily a)
    (D := invariantFamilyD (a := a)) (ins := invariantFamilyInsertion (a := a))
    (nativeRealCartanRetraction P H θ)

theorem nativeBookComplexCartanIncl_tmul (c : ℂ) (x : RealFormFamily F B) :
    nativeBookComplexCartanIncl P H θ (c ⊗ₜ[ℝ] x) =
      Polynomial.C c ⊗ₜ[ℝ] nativeRealSplitFamily P H θ (x,0) := by
  let R := nativeRealCartanRetraction P H θ
  let T := complexCartanBaseChangeEquiv (V := InvariantRealFormFamily a)
  change T (R.inc.baseChange ℂ (c ⊗ₜ[ℝ] x)) = _
  rw [LinearMap.baseChange_tmul, nativeRealCartanRetraction_inc]
  exact complexCartanBaseChange_mono c 0 _

theorem nativeBookComplexCartanCohomEquiv_mk (j : ℤ)
    (x : degreeCycles (nativeComplexBaseGrade F B) (nativeComplexBaseD (F := F) (B := B)) j) :
    nativeBookComplexCartanCohomEquiv P H θ j (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (mapDegreeCycles
        (nativeComplexBaseGrade F B) (nativeBookCartanGrade (a := a))
        (nativeComplexBaseD (F := F) (B := B)) (nativeBookCartanD (a := a))
        (nativeBookComplexCartanIncl P H θ)
        (complexCartanIncl_chain (nativeRealCartanRetraction P H θ))
        (complexCartanIncl_grade (nativeRealCartanRetraction P H θ)) j x) := rfl

end CannasHarness.Smooth.Ch30CartanPrincipal
