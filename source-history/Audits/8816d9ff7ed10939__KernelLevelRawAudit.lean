import CannasHarness.Chapter29ActualKernelLevelFree
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
noncomputable section
open Set Module
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29ActualKernelLevelFree
namespace CannasHarness.KernelLevelRawAudit.Kernel
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [Fintype J]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (s : Finset I) (B B' : Basis J ℤ Gamma)
example (z : s→Circle) (hz : literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s) z=1)
    (f : Module.Dual ℤ Gamma) : (∏i,z i^(f (normal i.val)))=1 :=
  actual_basis_kernel_all_characters Gamma normal s B z hz f
example : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s)).ker=
    (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B' s)).ker :=
  actual_normal_torus_kernel_basis_independent Gamma normal s B B'
example (c : I→ℝ) (P : Set (D→L[ℝ]ℝ)) (q : D→L[ℝ]ℝ)
    (A : ActualActiveNormalsBasisExtension (J := J) Gamma normal c P s q)
    (z : s→Circle) (hz : literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B s) z=1)
    (hAway : ∀i : s,q (normal i.val).val≠c i.val→z i=1) : z=1 :=
  actual_active_coordinate_torus_kernel_trivial Gamma normal s c P q B A z hz hAway
end CannasHarness.KernelLevelRawAudit.Kernel
namespace CannasHarness.KernelLevelRawAudit.Affine
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (c : I→ℝ) (s : Finset I)
example (i : s) : actualOriginalRealNormalMap Gamma normal s ((Pi.basisFun ℝ s) i)=(normal i.val).val :=
  actualOriginalRealNormalMap_unit Gamma normal s i
example (z : s→ℂ) (i : s) : actualAffineAmbientMoment c s z ((Pi.basisFun ℝ s) i)=c i.val-Complex.normSq (z i)/2 :=
  actualAffineAmbientMoment_unit c s z i
example (z : s→ℂ) : actualRestrictedKernelMoment Gamma normal c s z=0 ↔
    ∃q : D→L[ℝ]ℝ,∀i : s,Complex.normSq (z i)=2*(c i.val-q (normal i.val).val) :=
  actual_restricted_zero_iff_original_covector Gamma normal c s z
example (P : Set (D→L[ℝ]ℝ))
    (hP : P=selectedHalfspaceCarrier (actualOriginalNormalEvaluation Gamma normal) c s) (z : s→ℂ) :
    actualRestrictedKernelMoment Gamma normal c s z=0 ↔
    ∃q∈P,∀i : s,Complex.normSq (z i)=2*(c i.val-q (normal i.val).val) :=
  actual_restricted_zero_iff_feasible_covector Gamma normal c s P hP z
example (z : s→ℂ) (q : D→L[ℝ]ℝ)
    (hq : ∀i : s,Complex.normSq (z i)=2*(c i.val-q (normal i.val).val)) (i : s) :
    z i=0 ↔ q (normal i.val).val=c i.val := actual_zero_coordinate_iff_active Gamma normal c s z q hq i
example (q : D→L[ℝ]ℝ) (hq : ∀i∈s,q (normal i).val≤c i) (i : s) :
    Complex.normSq (actualMomentLevelPoint Gamma normal c s q i)=2*(c i.val-q (normal i.val).val) :=
  actualMomentLevelPoint_squared_norm Gamma normal c s q hq i
example (q : D→L[ℝ]ℝ) (hq : ∀i∈s,q (normal i).val≤c i) :
    actualRestrictedKernelMoment Gamma normal c s (actualMomentLevelPoint Gamma normal c s q)=0 :=
  actualMomentLevelPoint_restricted_zero Gamma normal c s q hq
example (q : D→L[ℝ]ℝ) (hq : ∀i∈s,q (normal i).val≤c i) :
    Nonempty (actualComplexKernelMomentLevel Gamma normal c s) :=
  ⟨actualComplexKernelLevelPoint Gamma normal c s q hq⟩
end CannasHarness.KernelLevelRawAudit.Affine
namespace CannasHarness.KernelLevelRawAudit.Free
variable {D I J : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Fintype J] [DecidableEq J]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (c : I→ℝ) (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P)
  (hCompact : IsCompact P) (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := J) Gamma P p))
  (B : Basis J ℤ Gamma)
example : Continuous (fun p :
    (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)).ker ×
      actualComplexKernelMomentLevel Gamma normal c S.indices ↦ p.1•p.2) :=
  actual_kernel_level_action_continuous Gamma normal c S.indices B
example (g h : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)).ker)
    (z : actualComplexKernelMomentLevel Gamma normal c S.indices) : (g*h)•z=g•(h•z) := mul_smul g h z
example (z : actualComplexKernelMomentLevel Gamma normal c S.indices) :
    (1 : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)).ker)•z=z := one_smul _ z
include hCompact hPrim hCharts in
example (z : actualComplexKernelMomentLevel Gamma normal c S.indices)
    (g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)).ker)
    (hFix : g•z=z) : g=1 :=
  actual_kernel_moment_level_action_free Gamma normal c P S hCompact hPrim hCharts B z g hFix
include hCompact hPrim hCharts in
example (z : actualComplexKernelMomentLevel Gamma normal c S.indices) :
    MulAction.stabilizer (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S.indices)).ker z=⊥ :=
  actual_kernel_moment_level_stabilizer_eq_bot Gamma normal c P S hCompact hPrim hCharts B z
example (hP : P.Nonempty) : Nonempty (actualComplexKernelMomentLevel Gamma normal c S.indices) :=
  actual_complex_kernel_level_nonempty Gamma normal c P S hP
include hCompact hCharts in
example [Fintype I] (hP : P={x | ∀i,x (normal i).val≤c i})
    (hPrimitive : ∀i,normal i≠0→∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k) :
    let S0 := actualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) c P hP
    ∀z : actualComplexKernelMomentLevel Gamma normal c S0.indices,
    ∀g : (literalIntegerTorusMap (actualSelectedNormalCoordinates Gamma normal B S0.indices)).ker,
    g•z=z→g=1 :=
  actual_raw_finite_halfspace_kernel_level_free Gamma normal c P hCompact hCharts hP hPrimitive B
end CannasHarness.KernelLevelRawAudit.Free
namespace CannasHarness.KernelLevelRawAudit.SphereCalibration
def SphereNormals : Fin 2→(⊤ : AddSubgroup ℝ) :=
  fun i ↦ ⟨if i=0 then 1 else -1,by trivial⟩
/-- This concrete original real-kernel zero set is the actual radius-2
three-sphere equation, not a supplied feasible-covector witness. -/
theorem original_sphere_zero_iff (z : ↥(Finset.univ : Finset (Fin 2))→ℂ) :
    actualRestrictedKernelMoment (⊤ : AddSubgroup ℝ) SphereNormals (fun _ ↦ 1) Finset.univ z=0 ↔
    Complex.normSq (z ⟨0,by simp⟩)+Complex.normSq (z ⟨1,by simp⟩)=4 := by
  rw [actual_restricted_zero_iff_original_covector]
  constructor
  · rintro ⟨q,hq⟩
    have h0 := hq ⟨0,by simp⟩
    have h1 := hq ⟨1,by simp⟩
    simp [SphereNormals] at h0 h1
    linarith
  · intro h
    refine ⟨(1-Complex.normSq (z ⟨0,by simp⟩)/2)•ContinuousLinearMap.id ℝ ℝ,?_⟩
    intro i
    have hi : i.val=0 ∨ i.val=1 := by omega
    rcases hi with hi|hi
    · have he : i=⟨0,by simp⟩ := Subtype.ext hi
      subst i
      simp only [SphereNormals,ite_true,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,mul_one]
      ring
    · have he : i=⟨1,by simp⟩ := Subtype.ext hi
      subst i
      simp only [SphereNormals,show (1 : Fin 2)≠0 by decide,ite_false,smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
      linarith
example (z : ↥(Finset.univ : Finset (Fin 2))→ℂ)
    (hz : Complex.normSq (z ⟨0,by simp⟩)+Complex.normSq (z ⟨1,by simp⟩)=4) :
    actualRestrictedKernelMoment (⊤ : AddSubgroup ℝ) SphereNormals (fun _ ↦ 1) Finset.univ z=0 :=
  (original_sphere_zero_iff z).mpr hz
end CannasHarness.KernelLevelRawAudit.SphereCalibration
#print axioms CannasHarness.Chapter29ActiveCoordinateTorusIntersection.actualNormalCharacterEvaluation
#print axioms CannasHarness.Chapter29ActiveCoordinateTorusIntersection.actual_basis_kernel_all_characters
#print axioms CannasHarness.Chapter29ActiveCoordinateTorusIntersection.actual_normal_torus_kernel_basis_independent
#print axioms CannasHarness.Chapter29ActiveCoordinateTorusIntersection.actual_active_coordinate_torus_kernel_trivial
#print axioms CannasHarness.Chapter29ActualKernelLevelFree.actualComplexKernelMomentLevel
#print axioms CannasHarness.Chapter29ActualKernelLevelFree.actualComplexKernelLevelPoint
#print axioms CannasHarness.Chapter29ActualKernelLevelFree.actual_kernel_level_action_continuous
#print axioms CannasHarness.Chapter29ActualKernelLevelFree.actual_diagonal_kernel_stabilizer_trivial
#print axioms CannasHarness.Chapter29ActualKernelLevelFree.actual_kernel_moment_level_action_free
#print axioms CannasHarness.Chapter29ActualKernelLevelFree.actual_kernel_moment_level_stabilizer_eq_bot
#print axioms CannasHarness.Chapter29ActualKernelLevelFree.actual_complex_kernel_level_nonempty
#print axioms CannasHarness.Chapter29ActualKernelLevelFree.actual_raw_finite_halfspace_kernel_level_free
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actualOriginalRealNormalMap
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actualAffineAmbientMoment
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actualRestrictedKernelMoment
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actualOriginalRealNormalMap_unit
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actualAffineAmbientMoment_unit
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actual_restricted_zero_iff_original_covector
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actual_restricted_zero_iff_feasible_covector
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actual_zero_coordinate_iff_active
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actualMomentLevelPoint
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actualMomentLevelPoint_squared_norm
#print axioms CannasHarness.Chapter29AffineKernelMomentZero.actualMomentLevelPoint_restricted_zero
#print axioms CannasHarness.KernelLevelRawAudit.SphereCalibration.SphereNormals
#print axioms CannasHarness.KernelLevelRawAudit.SphereCalibration.original_sphere_zero_iff
