import CannasHarness.Chapter11HoferNativeStandardRealBoundaryReflection

/-! For the real boundary conjugation K, the actual reflected
coefficient is -KBK, not KBK. Exact compatibility, reflected CR,
and the jump bound are independent of any holomorphic upgrade. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 490000
noncomputable section
open Function Set
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "W" => V×V

def nativeHoferReflectedCoefficient (B : W→L[ℝ]W) : W→L[ℝ]W :=
  -((nativeHoferTargetConjugation : W→L[ℝ]W).comp (B.comp nativeHoferTargetConjugation))

def nativeHoferBoundaryAnticommutes (B : W→L[ℝ]W) : Prop :=
  ∀ w,nativeHoferTargetConjugation (B w)= -(B (nativeHoferTargetConjugation w))

theorem native_hofer_reflected_coefficient_apply (B : W→L[ℝ]W) (w : W) :
    nativeHoferReflectedCoefficient B w=
      -(nativeHoferTargetConjugation (B (nativeHoferTargetConjugation w))) := rfl

theorem native_hofer_reflected_coefficient_eq_iff (B : W→L[ℝ]W) :
    nativeHoferReflectedCoefficient B=B ↔ nativeHoferBoundaryAnticommutes B := by
  let K : W→L[ℝ]W := nativeHoferTargetConjugation
  constructor
  · intro h w
    have h' := congrArg (fun T : W→L[ℝ]W=>T (K w)) h
    change -(K (B (K (K w))))=B (K w) at h'
    rw [show K (K w)=w from native_hofer_target_conjugation_involutive w] at h'
    change K (B w)= -(B (K w))
    simpa only [neg_neg] using congrArg Neg.neg h'
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    change -(K (B (K w)))=B w
    rw [show K (B (K w))= -(B (K (K w))) from h (K w),neg_neg,
      show K (K w)=w from native_hofer_target_conjugation_involutive w]

theorem native_hofer_reflection_fixes_standard_coefficient :
    nativeHoferReflectedCoefficient (nativeHoferBoundaryStandardJ : W→L[ℝ]W)=nativeHoferBoundaryStandardJ :=
  (native_hofer_reflected_coefficient_eq_iff _).mpr native_hofer_target_conjugation_anticommutes

theorem native_hofer_reflected_coefficient_continuous :
    Continuous (nativeHoferReflectedCoefficient : (W→L[ℝ]W)→(W→L[ℝ]W)) :=
  (continuous_const.clm_comp (continuous_id.clm_comp continuous_const)).neg

theorem native_hofer_reflected_coefficient_square (B : W→L[ℝ]W)
    (hB : ∀ w,B (B w)=-w) (w : W) :
    nativeHoferReflectedCoefficient B (nativeHoferReflectedCoefficient B w)=-w := by
  have hK (v : W) : nativeHoferTargetConjugation (nativeHoferTargetConjugation v)=v :=
    native_hofer_target_conjugation_involutive v
  simp only [native_hofer_reflected_coefficient_apply,map_neg,hK,neg_neg,hB]

theorem native_hofer_mirrored_derivative_preserves_variable_CR (B : W→L[ℝ]W) (D : P→L[ℝ]W)
    (h : D domainT=B (D domainS)) :
    nativeHoferMirroredDerivative D domainT=
      nativeHoferReflectedCoefficient B (nativeHoferMirroredDerivative D domainS) := by
  have hK (v : W) : nativeHoferTargetConjugation (nativeHoferTargetConjugation v)=v :=
    native_hofer_target_conjugation_involutive v
  simp only [native_hofer_mirrored_derivative_tangent,native_hofer_mirrored_derivative_normal,h,
    native_hofer_reflected_coefficient_apply,map_neg,hK,neg_neg]

/-- Compatibility follows from exact boundary anti-commutation,
the original real trace derivative, the left CR equation and J²=-1. -/
theorem native_hofer_variable_CR_gives_mirror_compatibility (B : W→L[ℝ]W)
    (hB : ∀ w,B (B w)=-w) (hBedge : nativeHoferBoundaryAnticommutes B)
    (D : P→L[ℝ]W) (hCR : D domainT=B (D domainS)) (hReal : (D domainT).2=0) :
    nativeHoferMirroredDerivative D=D := by
  let K : W→L[ℝ]W := nativeHoferTargetConjugation
  let x := D domainS
  let y := D domainT
  have hx : x= -(B y) := by
    change x= -(B (D domainT))
    rw [hCR,hB,neg_neg]
  have hy : K y=y := native_hofer_target_conjugation_fixed hReal
  have hk : K x=-x := by
    calc
      _=K (-(B y)) := congrArg K hx
      _=B (K y) := by rw [map_neg,show K (B y)= -(B (K y)) from hBedge y,neg_neg]
      _=B y := congrArg B hy
      _=-x := by change B (D domainT)= -x; rw [hCR,hB]
  have h₀ : -x.1=x.1 := (congrArg Prod.fst hk).symm
  have h₂ : (2:ℝ) • x.1=0 := by
    calc
      _=x.1+x.1 := two_smul ℝ _
      _=(-x.1)+x.1 := congrArg (fun w : V=>w+x.1) h₀.symm
      _=0 := neg_add_cancel _
  exact (native_hofer_mirrored_derivative_eq_iff D).mpr
    ⟨(smul_eq_zero.mp h₂).resolve_left (by norm_num),hReal⟩

theorem native_hofer_target_conjugation_norm_apply (w : W) :
    ‖nativeHoferTargetConjugation w‖=‖w‖ := by
  rw [native_hofer_target_conjugation_apply,Prod.norm_mk,Prod.norm_mk,norm_neg]

theorem native_hofer_reflected_coefficient_norm_le (B : W→L[ℝ]W) :
    ‖nativeHoferReflectedCoefficient B‖≤‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro w
  rw [native_hofer_reflected_coefficient_apply,norm_neg,native_hofer_target_conjugation_norm_apply,
    ←native_hofer_target_conjugation_norm_apply w]
  exact B.le_opNorm _

theorem native_hofer_reflected_coefficient_sub (B C : W→L[ℝ]W) :
    nativeHoferReflectedCoefficient (B-C)=nativeHoferReflectedCoefficient B-nativeHoferReflectedCoefficient C := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [native_hofer_reflected_coefficient_apply,sub_apply,map_sub]
  abel

/-- C⁰ smallness controls the size of the jump, never forces equality
of the two exact one-sided limits. -/
theorem native_hofer_reflection_jump_norm_bound (B : W→L[ℝ]W) :
    ‖nativeHoferReflectedCoefficient B-B‖≤2*‖B-nativeHoferBoundaryStandardJ‖ := by
  let S : W→L[ℝ]W := nativeHoferBoundaryStandardJ
  have hEq : nativeHoferReflectedCoefficient B-B=nativeHoferReflectedCoefficient (B-S)-(B-S) := by
    rw [native_hofer_reflected_coefficient_sub,show nativeHoferReflectedCoefficient S=S from
      native_hofer_reflection_fixes_standard_coefficient]
    abel
  rw [hEq]
  calc
    _≤‖nativeHoferReflectedCoefficient (B-S)‖+‖B-S‖ := norm_sub_le _ _
    _≤‖B-S‖+‖B-S‖ := add_le_add (native_hofer_reflected_coefficient_norm_le _) le_rfl
    _=2*‖B-S‖ := (two_mul _).symm

#print axioms native_hofer_reflected_coefficient_eq_iff
#print axioms native_hofer_reflection_fixes_standard_coefficient
#print axioms native_hofer_reflected_coefficient_continuous
#print axioms native_hofer_reflected_coefficient_square
#print axioms native_hofer_mirrored_derivative_preserves_variable_CR
#print axioms native_hofer_variable_CR_gives_mirror_compatibility
#print axioms native_hofer_reflection_jump_norm_bound
end CannasHarness.Smooth.Ch11HoferNativeBoundary
