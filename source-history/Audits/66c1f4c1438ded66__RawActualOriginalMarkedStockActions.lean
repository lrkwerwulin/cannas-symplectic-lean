import CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped Manifold ContDiff
namespace CannasHarness.OriginalMarkedStockActionsRAW
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions
open CannasHarness.Chapter28ActualConnectedStabilizerTorusSplit
open CannasHarness.Chapter28ActualMarkedIntegerBasisTorusEquivalence
open CannasHarness.Chapter29StandardCircleProductManifold

local notation "K" => (Fin 1)
local notation "P" => (K⊕K)
local notation "V" => (Fin 2)
local notation "L" => (K→Circle)
local notation "T" => (V→Circle)
local notation "IK" => 𝓘(ℝ,CircleProductModel K)
local notation "IP" => 𝓘(ℝ,CircleProductModel P)
local notation "IT" => 𝓘(ℝ,CircleProductModel V)
local instance rawAtlasK : ChartedSpace (CircleProductModel K) L := standardCircleProductChartedSpace K
local instance rawAtlasP : ChartedSpace (CircleProductModel P) (P→Circle) := standardCircleProductChartedSpace P
local instance rawAtlasT : ChartedSpace (CircleProductModel V) T := standardCircleProductChartedSpace V
local instance rawLieK : LieGroup IK ∞ L := standardCircleProductLieGroup K

def actualTwoCircleBasis : Basis P ℤ (V→ℤ) :=
  (Pi.basisFun ℤ V).reindex (@finSumFinEquiv 1 1).symm

local notation "F" => actualStockBasisTorusIso actualTwoCircleBasis

def actualTwoCircleRawRight : T→*L where
  toFun := fun a j↦(F).symm a (Sum.inr j)
  map_one' := by funext j; rw [map_one]; rfl
  map_mul' a b := by funext j; rw [map_mul]; rfl

theorem actualTwoCircleRawRight_smooth : ContMDiff IT IK ∞ actualTwoCircleRawRight := by
  have hp : ContMDiff IP IK ∞ (fun a : P→Circle↦fun j : K↦a (Sum.inr j)) :=
    standardCircleProduct_contMDiff_of_coords K IP _ (fun j↦standardCircleProduct_eval_contMDiff P (Sum.inr j))
  exact hp.comp (actualStockBasisTorusIso_symm_smooth actualTwoCircleBasis)

/-- The literal two-circle action on the actual mode circle,
with the full first circle as its stabilizer. -/
def actualRawTwoCircleAction : SmoothAction (CircleProductModel V) T (CircleProductModel K) L where
  action a z := actualTwoCircleRawRight a*z
  one z := by rw [map_one,one_mul]
  mul a b z := by rw [map_mul,mul_assoc]
  smooth := (actualTwoCircleRawRight_smooth.comp contMDiff_fst).mul contMDiff_snd

/-- No stipulated full stabilizer: compute it on the original
action using the exact integral phase equivalence. -/
theorem raw_full_stabilizer :
    range (actualOriginalStockLeftMark actualTwoCircleBasis)=
      (actualRawTwoCircleAction.stabilizer (1:L):Set T) := by
  ext a
  constructor
  · rintro ⟨h,rfl⟩
    change actualTwoCircleRawRight ((F) (stockLeftCirclePart (J:=K) h))*1=1
    rw [mul_one]
    funext j
    change (F).symm ((F) (stockLeftCirclePart (J:=K) h)) (Sum.inr j)=_
    rw [MulEquiv.symm_apply_apply]
    rfl
  · intro ha
    change actualTwoCircleRawRight a*1=1 at ha
    rw [mul_one] at ha
    refine ⟨fun j↦(F).symm a (Sum.inl j),?_⟩
    change (F) (stockLeftCirclePart (J:=K) (fun j↦(F).symm a (Sum.inl j)))=a
    have e : stockLeftCirclePart (J:=K) (fun j↦(F).symm a (Sum.inl j))=(F).symm a := by
      funext j
      cases j with
      | inl j => rfl
      | inr j => exact (congrFun ha j).symm
    rw [e,MulEquiv.apply_symm_apply]

theorem raw_actual_right_orbit_injective :
    Injective fun l : L↦(actualOriginalStockMarkedRightAction actualTwoCircleBasis actualRawTwoCircleAction).action l (1:L) :=
  actualOriginalStockMarkedRightOrbit_injective actualTwoCircleBasis actualRawTwoCircleAction 1 raw_full_stabilizer

theorem raw_actual_left_fixes_owner (h : L) :
    (actualOriginalStockMarkedLeftAction actualTwoCircleBasis actualRawTwoCircleAction).action h (1:L)=1 :=
  actualOriginalStockMarkedLeftAction_fixed actualTwoCircleBasis actualRawTwoCircleAction 1 raw_full_stabilizer h

theorem raw_actual_right_orbit_value (l : L) :
    (actualOriginalStockMarkedRightAction actualTwoCircleBasis actualRawTwoCircleAction).action l (1:L)=l := by
  change actualTwoCircleRawRight ((F) (stockRightCirclePart (I:=K) l))*1=l
  rw [mul_one]
  funext j
  change (F).symm ((F) (stockRightCirclePart (I:=K) l)) (Sum.inr j)=_
  rw [MulEquiv.symm_apply_apply]
  rfl

end CannasHarness.OriginalMarkedStockActionsRAW

#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualStockLeftCirclePartHom
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualStockRightCirclePartHom
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualStockLeftCirclePart_smooth
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualStockRightCirclePart_smooth
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockLeftMark
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockRightMark
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockLeftMark_smooth
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockRightMark_smooth
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockLeftMark_injective
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockRightMark_injective
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockMarkedLeftAction
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockMarkedRightAction
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockMarkedActions_commute
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockMarkedLeftAction_fixed
#print axioms CannasHarness.Chapter28ActualOriginalMarkedStockSplitActions.actualOriginalStockMarkedRightOrbit_injective
#print axioms CannasHarness.OriginalMarkedStockActionsRAW.raw_full_stabilizer
#print axioms CannasHarness.OriginalMarkedStockActionsRAW.raw_actual_right_orbit_injective
#print axioms CannasHarness.OriginalMarkedStockActionsRAW.raw_actual_left_fixes_owner
#print axioms CannasHarness.OriginalMarkedStockActionsRAW.raw_actual_right_orbit_value
