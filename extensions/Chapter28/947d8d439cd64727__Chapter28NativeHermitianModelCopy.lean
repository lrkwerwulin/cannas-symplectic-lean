import CannasHarness.Chapter28NativeHermitianCoreFromCompatible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! A SEPARATE true Hermitian model copy of the real vector space.
The original real norm is untouched. The genuine Hermitian norm on
this copy is related to the old real topology by an actual finite-
dimensional continuous linear equivalence, not an assumed equality. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped InnerProductSpace
namespace CannasHarness.Chapter28NativeHermitianModelCopy
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (P : NativeCompatibleHermitianData V)

/-- Distinct model type; no preexisting real norm is relabeled complex. -/
def NativeHermitianModel (_P : NativeCompatibleHermitianData V) : Type _ := ULift.{0} V

instance nativeHermitianModelAddGroup : AddCommGroup (NativeHermitianModel P) :=
  inferInstanceAs (AddCommGroup (ULift.{0} V))

instance nativeHermitianModelRealModule : Module ℝ (NativeHermitianModel P) :=
  inferInstanceAs (Module ℝ (ULift.{0} V))

instance nativeHermitianModelComplexModule : Module ℂ (NativeHermitianModel P) := by
  letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
  exact inferInstanceAs (Module ℂ (ULift.{0} V))

instance nativeHermitianModelCore : InnerProductSpace.Core ℂ (NativeHermitianModel P) := by
  letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
  let c := nativeHermitianCore P
  exact {
    inner := fun x y ↦ nativeHermitianPairing P x.down y.down
    conj_inner_symm := fun x y ↦ c.conj_inner_symm x.down y.down
    re_inner_nonneg := fun x ↦ c.re_inner_nonneg x.down
    add_left := fun x y z ↦ c.add_left x.down y.down z.down
    smul_left := fun x y z ↦ c.smul_left x.down y.down z
    definite := fun x hx ↦ ULift.ext _ _ (c.definite x.down hx) }

instance nativeHermitianModelNormedGroup : NormedAddCommGroup (NativeHermitianModel P) :=
  (nativeHermitianModelCore P).toNormedAddCommGroup

instance nativeHermitianModelInner : InnerProductSpace ℂ (NativeHermitianModel P) := by
  letI : InnerProductSpace.Core ℂ (NativeHermitianModel P) := nativeHermitianModelCore P
  exact InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (NativeHermitianModel P))

/-- No implicit scalar-restriction change of the old REAL action. -/
instance nativeHermitianModelScalarTower : IsScalarTower ℝ ℂ (NativeHermitianModel P) := by
  letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
  letI : IsScalarTower ℝ ℂ V := nativeJComplexScalarTower P.J P.square_neg
  constructor
  intro r z x
  apply ULift.ext
  exact smul_assoc r z x.down

instance nativeHermitianModelRealNormedSpace : NormedSpace ℝ (NativeHermitianModel P) where
  __ := nativeHermitianModelRealModule P
  norm_smul_le r x := by
    have hScalar : (r : ℂ)•x=r•x := IsScalarTower.algebraMap_smul ℂ r x
    apply le_of_eq
    calc
      ‖r•x‖ = ‖(r : ℂ)•x‖ := congrArg norm hScalar.symm
      _ = ‖(r : ℂ)‖*‖x‖ := norm_smul _ _
      _ = ‖r‖*‖x‖ := by rw [Complex.norm_real]

/-- Literal real coordinate identity to the old vectors; it does not
claim that the two norms are identical. -/
def nativeHermitianModelRealEquiv : NativeHermitianModel P≃ₗ[ℝ]V where
  toFun := ULift.down
  invFun := ULift.up
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance nativeHermitianModelFiniteReal [FiniteDimensional ℝ V] :
    FiniteDimensional ℝ (NativeHermitianModel P) :=
  FiniteDimensional.of_injective (nativeHermitianModelRealEquiv P).toLinearMap
    (nativeHermitianModelRealEquiv P).injective

instance nativeHermitianModelFiniteComplex [FiniteDimensional ℝ V] :
    FiniteDimensional ℂ (NativeHermitianModel P) :=
  Module.Finite.of_restrictScalars_finite ℝ ℂ (NativeHermitianModel P)

/-- Actual finite-dimensional native topology comparison. -/
def nativeHermitianModelRealContinuousEquiv [FiniteDimensional ℝ V] :
    NativeHermitianModel P≃L[ℝ]V := (nativeHermitianModelRealEquiv P).toContinuousLinearEquiv

/-- Exact new Hermitian pairing, including its imaginary symplectic part. -/
theorem nativeHermitianModel_inner (x y : NativeHermitianModel P) :
    inner ℂ x y=nativeHermitianPairing P x.down y.down := rfl

/-- Actual old-to-new and new-to-old maps are continuous; no topological
identification is simply assumed when later deriving character continuity. -/
theorem nativeHermitianModel_down_continuous [FiniteDimensional ℝ V] :
    Continuous (fun x : NativeHermitianModel P ↦ x.down) :=
  (nativeHermitianModelRealContinuousEquiv P).continuous

theorem nativeHermitianModel_up_continuous [FiniteDimensional ℝ V] :
    @Continuous V (NativeHermitianModel P) (inferInstance : TopologicalSpace V)
      (inferInstance : TopologicalSpace (NativeHermitianModel P))
      (fun x : V ↦ ULift.up x) :=
  (nativeHermitianModelRealContinuousEquiv P).symm.continuous

end CannasHarness.Chapter28NativeHermitianModelCopy
