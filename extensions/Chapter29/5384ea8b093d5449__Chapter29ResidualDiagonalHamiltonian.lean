import CannasHarness.Chapter29OriginalResidualSymplecticAction

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Module
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter29ResidualDiagonalHamiltonian
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch25InvariantWedge
open CannasHarness.Smooth.Ch25BasicDescent
open CannasHarness.Chapter28IntegerTorusKernel
open CannasHarness.Chapter28ActualNormalTorusExactness
open CannasHarness.Chapter28MinimalHalfspaceSelection
open CannasHarness.Chapter28SelectedIntegralSurjectivity
open CannasHarness.Chapter28AnyActiveBasisExtension
open CannasHarness.Chapter29AffineKernelMomentZero
open CannasHarness.Chapter29NativeKernelMomentDerivative
open CannasHarness.Chapter29KernelHamiltonianTensor
open CannasHarness.Chapter29OriginalKernelTorusCoordinates
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter29OriginalKernelLieGroup
open CannasHarness.Chapter29OriginalKernelCompactFreeAction
open CannasHarness.Chapter29OriginalLevelFixedModel
open CannasHarness.Chapter29OriginalKernelZeroManifold
open CannasHarness.Chapter29OriginalZeroNativeTangents
open CannasHarness.Chapter29OriginalZeroOrbitQuotient
open CannasHarness.Chapter29OriginalZeroNativeSubmersion
open CannasHarness.Chapter29OriginalQuotientCharacteristic
open CannasHarness.Chapter29ActiveRealNormalKernel
open CannasHarness.Chapter29OriginalKernelPivotData
open CannasHarness.Chapter29ActiveCoordinateTorusIntersection
open CannasHarness.Chapter29OriginalKernelLieCalibration
open CannasHarness.Chapter29ActualZeroFixedKernelDiffeomorph
open CannasHarness.Chapter29OriginalComplexStandardForm
open CannasHarness.Chapter29ConstantNativeFormPullback
open CannasHarness.Chapter29OriginalLevelBasicForm
open CannasHarness.Chapter29OriginalResidualMoment
open CannasHarness.Chapter29OriginalResidualTorusAction
open CannasHarness.Chapter29OriginalResidualSymplecticAction
open CannasHarness.Chapter29OriginalKernelPivotData

section Diagonal
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) (s : Finset I)

/-- Actual diagonal radian velocity for EVERY real coordinate vector,
not only the previously studied original normal-kernel vectors. -/
def actualDiagonalVelocity (z : s→ℂ) (a : s→ℝ) : s→ℂ :=
  fun i↦(a i : ℂ)*Complex.I*z i

/-- ALL diagonal coordinate rotations are tangent to the literal
original restricted-moment level. No kernel condition on a is needed. -/
theorem actualDiagonalVelocity_tangent (z : s→ℂ) (a : s→ℝ) :
    actualKernelMomentDifferential Gamma normal s z (actualDiagonalVelocity s z a)=0 := by
  ext v
  rw [actualKernelMomentDifferential_value]
  apply neg_eq_zero.mpr
  apply Finset.sum_eq_zero
  intro i _
  simp only [actualDiagonalVelocity,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

/-- The full actual diagonal Hamiltonian equation in the ambient
original positive omega0 and affine c-|z|^2/2 convention. -/
theorem actualDiagonalComponent_hasFDerivAt (z : s→ℂ) (a : s→ℝ) :
    HasFDerivAt (fun w : s→ℂ↦∑i,a i*(bounds i.val-Complex.normSq (w i)/2))
      (actualComplexStandardOmega s (actualDiagonalVelocity s z a)) z := by
  have h := HasFDerivAt.sum (u := Finset.univ) (fun i _↦
    (actualScalarMoment_hasFDerivAt bounds s z i).const_mul (a i))
  convert! h using 1
  · funext w
    simp only [Finset.sum_apply]
  · apply ContinuousLinearMap.ext
    intro w
    rw [actualComplexStandardOmega_value]
    simp only [sum_apply,smul_apply,smul_eq_mul]
    change (∑i,((actualDiagonalVelocity s z a i).re*(w i).im-
      (actualDiagonalVelocity s z a i).im*(w i).re))=(∑i,a i*(actualScalarMomentDifferential s z i w))
    apply Finset.sum_congr rfl
    intro i _
    simp only [actualDiagonalVelocity,actualScalarMomentDifferential,
      add_apply,smul_apply,ContinuousLinearMap.comp_apply,
      Complex.reCLM_apply,Complex.imCLM_apply,ContinuousLinearMap.proj_apply,smul_eq_mul,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    ring
end Diagonal
variable {D I : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  (Gamma : AddSubgroup D) (normal : I→Gamma) (bounds : I→ℝ) {m n : ℕ}
  (Z0 : Basis (Fin m) ℤ Gamma) (R0 : Basis (Fin m) ℝ D) (h0 : ∀i,(Z0 i).val=R0 i)
  (P : Set (D→L[ℝ]ℝ))
  (S : ActualIrredundantHalfspaceSelection (actualOriginalNormalEvaluation Gamma normal) bounds P)
  (hCompact : IsCompact P) (q : D→L[ℝ]ℝ) (hq : q∈P)
  (hPrim : ∀i∈S.indices,∀k : ℤ,∀v : Gamma,normal i=k•v→IsUnit k)
  (hCharts : ∀p∈P.extremePoints ℝ,Nonempty (ActualOriginalIntegralOrthantGerm (J := Fin n) Gamma P p))
local notation "N0" => OriginalNativeKernel Gamma normal Z0 S.indices
local notation "Z" => ActualOriginalKernelZeroLevel Gamma normal bounds S.indices
local notation "HN" => CircleProductModel (ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts)
local notation "HZ" => ActualKernelLevelModel Gamma normal S.indices
local notation "HQ" => EuclideanSpace ℝ (Fin (Module.finrank ℝ HZ-Module.finrank ℝ HN))
local notation "CSN" => actualOriginalKernelChartedSpace Gamma normal Z0 bounds P S hCompact q hq hPrim hCharts
local notation "B0" => actualOriginalKernelZeroManifold Gamma normal bounds Z0 R0 h0 P S hCompact hPrim hCharts
local notation "psi" => actualOriginalKernelZeroSmoothAction Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "hfree" => actualOriginalKernelZeroSmoothAction_free Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

local notation "Q0" => ActualOriginalZeroOrbitQuotient Gamma normal bounds Z0 P S
local notation "pi0" => actualOriginalZeroQuotientProjection Gamma normal bounds Z0 P S
local notation "CSQ" => actualOriginalZeroQuotientChartedSpace Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts



local notation "G0" => actualOriginalNormalPivotData Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "C0" => ActualOriginalKernelFreePhaseIndex Gamma normal bounds P S hCompact q hq hPrim hCharts
local notation "eP" => actualPivotIndexEquiv (G0).index
local notation "B1" => actualResidualRealBasis Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "muA" => actualResidualAmbientMoment Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts
local notation "secT" => actualResidualTorusSection Gamma normal bounds P S hCompact q hq hPrim hCharts

/-- Actual continuous-linear infinitesimal lift from ORIGINAL D into
the original Td coordinate Lie algebra, constructed by derived pivots. -/
def actualResidualRealLift : D→L[ℝ](S.indices→ℝ) :=
  ContinuousLinearMap.pi (fun i↦Sum.elim (fun k : Fin n↦((B1).coord k).toContinuousLinearMap)
    (fun _ : C0↦0) ((eP).symm i))
local notation "liftR" => actualResidualRealLift Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts

theorem actualResidualRealLift_pivot (v : D) (k : Fin n) :
    liftR v ((G0).index k)=(B1).coord k v := by
  change (Sum.elim (fun k : Fin n↦((B1).coord k).toContinuousLinearMap)
    (fun _ : C0↦0) ((eP).symm ((eP) (Sum.inl k)))) v=_
  rw [Equiv.symm_apply_apply]
  rfl

theorem actualResidualRealLift_free (v : D) (c : C0) : liftR v c.val=0 := by
  change (Sum.elim (fun k : Fin n↦((B1).coord k).toContinuousLinearMap)
    (fun _ : C0↦0) ((eP).symm ((eP) (Sum.inr c)))) v=0
  rw [Equiv.symm_apply_apply]
  rfl

/-- TRUE Lie splitting F(lift(v))=v in the original real D. -/
theorem actualResidualRealLift_rightInverse (v : D) :
    actualOriginalRealNormalMap Gamma normal S.indices (liftR v)=v := by
  change (∑i : S.indices,liftR v i•(normal i.val).val)=v
  rw [←(eP).sum_comp (fun i : S.indices↦liftR v i•(normal i.val).val),Fintype.sum_sum_type]
  simp only [actualPivotIndexEquiv_pivot,actualPivotIndexEquiv_free,
    actualResidualRealLift_pivot,actualResidualRealLift_free,zero_smul,Finset.sum_const_zero,add_zero]
  have hn (k : Fin n) : (normal ((G0).index k).val).val=(B1) k := by
    rw [(G0).normal_value]
    exact (actualPeriodBasisRealExtension_value Gamma Z0 R0 h0 (G0).basis k).symm
  simp_rw [hn]
  exact (B1).sum_repr v

/-- Native exponential compatibility with the actual GLOBAL torus
section; the convention is true radians, not period-one relabeling. -/
theorem actualResidualRealLift_exp (v : D) :
    secT (nativeProductExp (fun k : Fin n↦(B1).coord k v))=nativeProductExp (liftR v) := by
  funext i
  obtain ⟨k|c,rfl⟩ := (eP).surjective i
  · rw [actualPivotIndexEquiv_pivot,actualResidualTorusSection_pivot]
    change Circle.exp ((B1).coord k v)=Circle.exp (liftR v ((G0).index k))
    rw [actualResidualRealLift_pivot]
  · rw [actualPivotIndexEquiv_free,actualResidualTorusSection_free]
    change 1=Circle.exp (liftR v c.val)
    rw [actualResidualRealLift_free,Circle.exp_zero]

/-- Literal equality of residual scalar moment with the actual FULL
coordinate Hamiltonian of the constructed infinitesimal lift. -/
theorem actualResidualMoment_component_phase (z : S.indices→ℂ) (v : D) :
    (∑i : S.indices,liftR v i*(bounds i.val-Complex.normSq (z i)/2))=muA z v := by
  rw [←(eP).sum_comp (fun i : S.indices↦liftR v i*(bounds i.val-Complex.normSq (z i)/2)),Fintype.sum_sum_type]
  simp only [actualPivotIndexEquiv_pivot,actualPivotIndexEquiv_free,
    actualResidualRealLift_pivot,actualResidualRealLift_free,zero_mul,Finset.sum_const_zero,add_zero]
  simp only [actualResidualAmbientMoment,sum_apply,smul_apply,smul_eq_mul]
  change (∑k : Fin n,((B1).coord k v)*(bounds ((G0).index k).val-Complex.normSq (z ((G0).index k))/2))=
    (∑k : Fin n,(bounds ((G0).index k).val-Complex.normSq (z ((G0).index k))/2)*((B1).coord k v))
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- TRUE native Frechet derivative of the original residual affine
moment paired with any ORIGINAL D direction. -/
theorem actualResidualMoment_component_hasFDerivAt (z : S.indices→ℂ) (v : D) :
    HasFDerivAt (fun w : S.indices→ℂ↦muA w v)
      (actualComplexStandardOmega S.indices (actualDiagonalVelocity S.indices z (liftR v))) z := by
  apply (actualDiagonalComponent_hasFDerivAt bounds S.indices z (liftR v)).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall (fun w↦(actualResidualMoment_component_phase Gamma normal bounds Z0 R0 h0 P S hCompact q hq hPrim hCharts w v).symm)

end CannasHarness.Chapter29ResidualDiagonalHamiltonian
