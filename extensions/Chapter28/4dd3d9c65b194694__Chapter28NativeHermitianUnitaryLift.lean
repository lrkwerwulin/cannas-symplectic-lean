import CannasHarness.Chapter28NativeHermitianModelCopy

/-! Real original symmetries are lifted to TRUE unitary symmetries of
the separate Hermitian model. Unitarity/complex linearity is derived
from actual B preservation and J commutation, not assumed as a model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped InnerProductSpace
namespace CannasHarness.Chapter28NativeHermitianUnitaryLift
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible
open CannasHarness.Chapter28NativeHermitianModelCopy
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (P : NativeCompatibleHermitianData V)

/-- Actual complex-linear lift of the real operator, with its actual
inverse; no diagonalized action is supplied. -/
def nativeHermitianModelLinearEquiv (e : V≃ₗ[ℝ]V)
    (hJ : ∀ v : V,e (P.J v)=P.J (e v)) :
    NativeHermitianModel P≃ₗ[ℂ]NativeHermitianModel P := by
  letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
  let ec := nativeComplexLinearEquivOfCommutes P.J P.square_neg e hJ
  exact {
    toFun := fun x ↦ ULift.up (ec x.down)
    invFun := fun x ↦ ULift.up (ec.symm x.down)
    left_inv := fun x ↦ ULift.ext _ _ (ec.symm_apply_apply x.down)
    right_inv := fun x ↦ ULift.ext _ _ (ec.apply_symm_apply x.down)
    map_add' := fun x y ↦ ULift.ext _ _ (ec.map_add x.down y.down)
    map_smul' := fun z x ↦ ULift.ext _ _ (ec.map_smul z x.down) }

theorem nativeHermitianModelLinearEquiv_actual (e : V≃ₗ[ℝ]V)
    (hJ : ∀ v : V,e (P.J v)=P.J (e v)) (x : NativeHermitianModel P) :
    (nativeHermitianModelLinearEquiv P e hJ x).down=e x.down := rfl

/-- A genuine linear isometric equivalence for the ACTUAL Hermitian
norm, preserving both real compatible and imaginary original form. -/
def nativeHermitianModelIsometry (e : V≃ₗ[ℝ]V)
    (hJ : ∀ v : V,e (P.J v)=P.J (e v))
    (hB : ∀ u v : V,P.B (e u) (e v)=P.B u v) :
    NativeHermitianModel P≃ₗᵢ[ℂ]NativeHermitianModel P :=
  (nativeHermitianModelLinearEquiv P e hJ).isometryOfInner (fun x y ↦ by
    change nativeHermitianPairing P (e x.down) (e y.down)=nativeHermitianPairing P x.down y.down
    exact nativeHermitianPairing_invariant P e hB hJ x.down y.down)

theorem nativeHermitianModelIsometry_actual (e : V≃ₗ[ℝ]V)
    (hJ : ∀ v : V,e (P.J v)=P.J (e v))
    (hB : ∀ u v : V,P.B (e u) (e v)=P.B u v) (x : NativeHermitianModel P) :
    (nativeHermitianModelIsometry P e hJ hB x).down=e x.down := rfl

variable {H : Type*} [Group H]
  (rho : H→*(V≃ₗ[ℝ]V))
  (hJ : ∀ h : H,∀ v : V,rho h (P.J v)=P.J (rho h v))
  (hB : ∀ h : H,∀ u v : V,P.B (rho h u) (rho h v)=P.B u v)

/-- GENUINE unitary representation of the ENTIRE original group.
Finite/disconnected groups are not excluded. -/
def nativeHermitianUnitaryRepresentation : H→*(NativeHermitianModel P≃ₗᵢ[ℂ]NativeHermitianModel P) where
  toFun h := nativeHermitianModelIsometry P (rho h) (hJ h) (hB h)
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro x
    apply ULift.ext
    change rho 1 x.down=x.down
    exact DFunLike.congr_fun (map_one rho) x.down
  map_mul' h k := by
    apply LinearIsometryEquiv.ext
    intro x
    apply ULift.ext
    change rho (h*k) x.down=rho h (rho k x.down)
    exact DFunLike.congr_fun (map_mul rho h k) x.down

theorem nativeHermitianUnitaryRepresentation_actual (h : H) (x : NativeHermitianModel P) :
    (nativeHermitianUnitaryRepresentation P rho hJ hB h x).down=rho h x.down := rfl

/-- Actual faithfulness survives the genuine scalar/norm construction;
no faithful unitary or character realization is supplied. -/
theorem nativeHermitianUnitaryRepresentation_injective (hFaithful : Function.Injective rho) :
    Function.Injective (nativeHermitianUnitaryRepresentation P rho hJ hB) := by
  intro h k he
  apply hFaithful
  apply LinearEquiv.ext
  intro v
  have hh := DFunLike.congr_fun he (ULift.up v : NativeHermitianModel P)
  exact congrArg ULift.down hh

/-- Character continuity later uses this ACTUAL old/new topology bridge,
not a hidden assumption that the new norm equals the arbitrary old norm. -/
theorem nativeHermitianUnitaryRepresentation_orbit_continuous
    [TopologicalSpace H] [FiniteDimensional ℝ V]
    (hc : ∀ v : V,Continuous (fun h : H ↦ rho h v)) (x : NativeHermitianModel P) :
    Continuous (fun h : H ↦ nativeHermitianUnitaryRepresentation P rho hJ hB h x) :=
  (nativeHermitianModel_up_continuous P).comp (hc x.down)

end CannasHarness.Chapter28NativeHermitianUnitaryLift
