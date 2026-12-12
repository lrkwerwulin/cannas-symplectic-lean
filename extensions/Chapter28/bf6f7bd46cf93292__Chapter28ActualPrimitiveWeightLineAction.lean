import CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 11000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module
namespace CannasHarness.Chapter28ActualPrimitiveWeightLineAction
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

variable {I K H V:Type} [Fintype I] [Fintype K] [DecidableEq I] [Group H] [TopologicalSpace H]
  [AddCommGroup V] [Module ℝ V]
  {χ:H≃*(I→Circle)} {φ:K→H→ₜ*Circle} {A:Matrix K I ℤ}

def actualPrimitiveWeightPath (L:ActualIntegralSliceCharacterBasis χ φ A) (k:K) (t:ℝ) : H :=
  χ.symm (actualTorusPeriodization (t • realIntegerLatticePoint (L.primitive k)))

theorem actualPrimitiveWeightPath_phase_same (L:ActualIntegralSliceCharacterBasis χ φ A) (k:K) (t:ℝ) :
    L.fullPhase (actualPrimitiveWeightPath L k t) k=Circle.exp (2*Real.pi*t) := by
  classical
  unfold actualPrimitiveWeightPath
  rw [L.primitive_phase]
  change Circle.exp (2*Real.pi*((t • Pi.basisFun ℝ K k) k))=_
  rw [Pi.smul_apply,Pi.basisFun_apply,Pi.single_eq_same,smul_eq_mul,mul_one]

theorem actualPrimitiveWeightPath_phase_other (L:ActualIntegralSliceCharacterBasis χ φ A)
    {j k:K} (h:j≠k) (t:ℝ) :
    L.fullPhase (actualPrimitiveWeightPath L k t) j=1 := by
  classical
  unfold actualPrimitiveWeightPath
  rw [L.primitive_phase]
  change Circle.exp (2*Real.pi*((t • Pi.basisFun ℝ K k) j))=_
  rw [Pi.smul_apply,Pi.basisFun_apply,Pi.single_eq_of_ne h,smul_eq_mul,mul_zero,mul_zero,Circle.exp_zero]

/-- Each genuine complex eigenline is stable, with the same scalar action
not merely on its chosen basis vector. Quarter-turn in the actual full group
recovers the literal original J-vector from the given native realization. -/
theorem actualWeightLineAction_scalar (L:ActualIntegralSliceCharacterBasis χ φ A)
    (P:NativeCompatibleHermitianData V) (Q:H→*(V≃ₗ[ℝ]V)) :
    letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
    ∀ (b:Basis K ℂ V),
      (∀ (j:K) (h:H),Q h (b j)=(L.fullPhase h j:ℂ) • b j) →
      ∀ (j:K) (h:H) (a:ℂ),Q h (a • b j)=(L.fullPhase h j:ℂ) • (a • b j) := by
  letI : Module ℂ V := nativeJComplexModule P.J P.square_neg
  intro b hb j h a
  let q := actualPrimitiveWeightPath L j (1/4:ℝ)
  have hq : (L.fullPhase q j:ℂ)=Complex.I := by
    change (L.fullPhase (actualPrimitiveWeightPath L j (1/4:ℝ)) j:ℂ)=_
    rw [actualPrimitiveWeightPath_phase_same,Circle.coe_exp,show (2:ℝ)*Real.pi*(1/4)=Real.pi/2 by ring]
    rw [Complex.ofReal_div,Complex.ofReal_ofNat]
    exact Complex.exp_pi_div_two_mul_I
  have hJ : Q q (b j)=P.J (b j) := by
    rw [hb,hq,nativeJComplex_I_smul]
  have hJc : Q h (P.J (b j))=P.J (Q h (b j)) := by
    rw [←hJ]
    change (Q h * Q q) (b j)=_
    rw [←map_mul,hb,←nativeJComplex_I_smul]
    rw [map_mul]
    change ((L.fullPhase h j:ℂ)*(L.fullPhase q j:ℂ)) • b j=
      Complex.I • Q h (b j)
    rw [hq,hb,smul_smul,mul_comm]
  calc
    Q h (a • b j)=a • Q h (b j) := by
      rw [nativeJComplex_smul_formula,nativeJComplex_smul_formula,map_add,map_smul,map_smul,hJc]
    _ = (L.fullPhase h j:ℂ) • (a • b j) := by rw [hb,smul_smul,smul_smul,mul_comm]

#print axioms actualPrimitiveWeightPath_phase_same
#print axioms actualPrimitiveWeightPath_phase_other
#print axioms actualWeightLineAction_scalar
end CannasHarness.Chapter28ActualPrimitiveWeightLineAction
