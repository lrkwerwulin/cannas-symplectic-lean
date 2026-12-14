import CannasHarness.Chapter28ActualPhysicalGaugeSumOnCuts
import CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Topology
namespace CannasHarness.Chapter28ActualIntegralPhysicalAffine
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualPhysicalGeneratingPotentialTransport
open CannasHarness.Chapter28ActualPhysicalGaugeAngleEquiv
open CannasHarness.Chapter28ActualPhysicalGaugeWithinGradient
open CannasHarness.Chapter28ActualPhysicalPotentialPeriodCalibration

variable {N : Type} [Fintype N]
local notation "V" => (CircleProductModel N →L[ℝ] ℝ)
local notation "G" => (N → Circle)

/-- Use a fixed physical origin, rather than a new origin for
each overlap. The coefficient is a genuine integral angle slope
and an independent real affine constant. -/
abbrev IntegralPhysicalAffine (N : Type) := (N → ℤ) × ℝ

def actualIntegerAngle (k : N → ℤ) : N → ℝ := fun i ↦ (k i : ℝ)

def actualIntegralAffineSlope (a : IntegralPhysicalAffine N) : V →L[ℝ] ℝ :=
  actualOriginalPhysicalAngleCovector (actualIntegerAngle a.1)

def actualIntegralAffineEval (a : IntegralPhysicalAffine N) (v : V) : ℝ :=
  a.2 + actualIntegralAffineSlope a v

omit [Fintype N] in
theorem actualIntegerAngle_injective : Injective (actualIntegerAngle (N := N)) := by
  intro a b h
  funext i
  have hR : (a i : ℝ) = (b i : ℝ) := congrFun h i
  exact_mod_cast hR

theorem actualIntegralAffineSlope_add (a b : IntegralPhysicalAffine N) :
    actualIntegralAffineSlope (a+b) = actualIntegralAffineSlope a + actualIntegralAffineSlope b := by
  have he : actualIntegerAngle ((a+b).1) = actualIntegerAngle a.1 + actualIntegerAngle b.1 := by
    ext i
    exact Int.cast_add _ _
  simp only [actualIntegralAffineSlope,he,←actualOriginalPhysicalAngleEquiv_apply,map_add]

theorem actualIntegralAffineSlope_sub (a b : IntegralPhysicalAffine N) :
    actualIntegralAffineSlope (a-b) = actualIntegralAffineSlope a - actualIntegralAffineSlope b := by
  have he : actualIntegerAngle ((a-b).1) = actualIntegerAngle a.1 - actualIntegerAngle b.1 := by
    ext i
    exact Int.cast_sub _ _
  simp only [actualIntegralAffineSlope,he,←actualOriginalPhysicalAngleEquiv_apply,map_sub]

theorem actualIntegralAffineEval_zero (v : V) :
    actualIntegralAffineEval (0 : IntegralPhysicalAffine N) v = 0 := by
  have he : actualIntegerAngle (0 : N → ℤ) = 0 := by ext i; exact Int.cast_zero
  simp only [actualIntegralAffineEval,Prod.fst_zero,Prod.snd_zero,actualIntegralAffineSlope,he,
    map_zero,_root_.zero_apply,add_zero]

theorem actualIntegralAffineEval_add (a b : IntegralPhysicalAffine N) (v : V) :
    actualIntegralAffineEval (a+b) v = actualIntegralAffineEval a v + actualIntegralAffineEval b v := by
  simp only [actualIntegralAffineEval,Prod.snd_add,actualIntegralAffineSlope_add,_root_.add_apply]
  abel

theorem actualIntegralAffineEval_sub (a b : IntegralPhysicalAffine N) (v : V) :
    actualIntegralAffineEval (a-b) v = actualIntegralAffineEval a v - actualIntegralAffineEval b v := by
  simp only [actualIntegralAffineEval,Prod.snd_sub,actualIntegralAffineSlope_sub,_root_.sub_apply]
  abel

theorem actualIntegralAffineEval_hasFDerivAt (a : IntegralPhysicalAffine N) (v : V) :
    HasFDerivAt (actualIntegralAffineEval a) (actualIntegralAffineSlope a) v :=
  (actualIntegralAffineSlope a).hasFDerivAt.const_add a.2

theorem actualIntegralAffineEval_smooth (a : IntegralPhysicalAffine N) :
    ContDiff ℝ ∞ (actualIntegralAffineEval a) :=
  contDiff_const.add (actualIntegralAffineSlope a).contDiff

/-- Equality on a single nonempty true open cut of a full
physical range fixes both the actual lattice slope and the real
constant. No model coordinates away from the cut are read. -/
theorem actualIntegralAffine_eq_of_eqOn
    (P U : Set V) (hP : Convex ℝ P) (hi : (interior P).Nonempty) (ho : IsOpen U)
    (hne : (P ∩ U).Nonempty) (a b : IntegralPhysicalAffine N)
    (hEq : EqOn (actualIntegralAffineEval a) (actualIntegralAffineEval b) (P ∩ U)) : a = b := by
  obtain ⟨v,hv⟩ := hne
  have hUni := ((uniqueDiffOn_convex hP hi).inter ho) v hv
  have hOne := (actualIntegralAffineEval_hasFDerivAt a v).hasFDerivWithinAt (s := P ∩ U)
  have hTwo := ((actualIntegralAffineEval_hasFDerivAt b v).hasFDerivWithinAt (s := P ∩ U)).congr' hEq hv
  have hS : actualIntegralAffineSlope a = actualIntegralAffineSlope b :=
    (hOne.fderivWithin hUni).symm.trans (hTwo.fderivWithin hUni)
  have hK : a.1 = b.1 := by
    apply actualIntegerAngle_injective
    apply (actualOriginalPhysicalAngleEquiv (N := N)).injective
    simpa only [actualIntegralAffineSlope,←actualOriginalPhysicalAngleEquiv_apply] using hS
  have h0 := hEq hv
  change a.2 + actualIntegralAffineSlope a v = b.2 + actualIntegralAffineSlope b v at h0
  rw [hS] at h0
  exact Prod.ext hK (add_right_cancel h0)

/-- Subtracting a genuine integral affine coefficient changes no
physical phase on the entire original pair window, not just at
its anchor. -/
theorem actualIntegralAffine_sub_preservesPhase
    (Q : Set V) (f : V → ℝ) (a : IntegralPhysicalAffine N) (v : V)
    (hu : UniqueDiffWithinAt ℝ Q v) (hf : DifferentiableWithinAt ℝ f Q v) :
    actualPhysicalPotentialPhase Q (fun w ↦ f w - actualIntegralAffineEval a w) 1 v =
      actualPhysicalPotentialPhase Q f 1 v := by
  have h : ∀i : N, actualIntegerAngle a.1 i ∈ range (Int.cast : ℤ → ℝ) := fun i ↦ ⟨a.1 i,rfl⟩
  have hP := actualSubtractPhysicalAffine_phase Q f (0:V) (actualIntegerAngle a.1) a.2
    (actualStockPeriodExp_of_integer _ h) v hu hf
  have he : actualSubtractPhysicalAffine f (0:V) (actualIntegerAngle a.1) a.2 =
      (fun w ↦ f w - actualIntegralAffineEval a w) := by
    funext w
    simp only [actualSubtractPhysicalAffine,sub_zero,actualIntegralAffineEval,actualIntegralAffineSlope]
  rw [he] at hP
  exact hP

#print axioms actualIntegralAffineEval_add
#print axioms actualIntegralAffineEval_sub
#print axioms actualIntegralAffineEval_hasFDerivAt
#print axioms actualIntegralAffine_eq_of_eqOn
#print axioms actualIntegralAffine_sub_preservesPhase
end CannasHarness.Chapter28ActualIntegralPhysicalAffine
